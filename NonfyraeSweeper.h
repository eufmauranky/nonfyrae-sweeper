#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <random>
#include <unordered_map>
#include <utility>
#include <vector>

namespace nonfyrae {

using Lit = int;
constexpr Lit LIT_UNDEF = 0;

inline constexpr int var_of(Lit l) noexcept { return l < 0 ? -l : l; }
inline constexpr Lit neg_lit(Lit l) noexcept { return -l; }

struct SweeperConfig {
    double max_time_ms = 5000.0;
    size_t max_vars_supported = 2000000;
    size_t max_gate_fanout = 128;
    size_t max_gauss_vars = 2048;
    size_t max_gauss_rows = 2048;
    size_t max_xor_cone_leaves = 4096;
    bool enable_fraig_sim = true;
};

struct AIGNode {
    enum class Op : uint8_t { INPUT, AND2, XOR2, XOR3, MAJ3, MUX3 };
    Op op = Op::INPUT;
    Lit in[3] = {LIT_UNDEF, LIT_UNDEF, LIT_UNDEF};
};

class AnyWidthGuardedSweeper {
public:
    explicit AnyWidthGuardedSweeper(int num_vars, SweeperConfig cfg = {})
        : num_vars_(num_vars),
          cfg_(cfg),
          const_true_(num_vars + 1),
          const_false_(-(num_vars + 1)),
          aborted_by_budget_(false) {
        if (num_vars <= 0 || static_cast<size_t>(num_vars_) > cfg_.max_vars_supported) {
            aborted_by_budget_ = true;
            return;
        }
        nodes_.resize(num_vars_ + 1);
        parent_.resize(2 * num_vars_ + 3, 0);
        neg_and2_first_.assign(num_vars_ + 1, LIT_UNDEF);
        neg_and2_second_.assign(num_vars_ + 1, LIT_UNDEF);

        for (int l = -num_vars_; l <= num_vars_; ++l) {
            if (l != 0) parent_[idx(l)] = l;
        }
        parent_[idx(const_true_)] = const_true_;
        parent_[idx(const_false_)] = const_false_;
    }

    Lit const_true() const noexcept { return const_true_; }
    Lit const_false() const noexcept { return const_false_; }
    bool was_aborted_by_budget() const noexcept { return aborted_by_budget_; }

    Lit find(Lit x) noexcept {
        if (x == 0 || aborted_by_budget_) return x;
        Lit curr = x;
        while (parent_[idx(curr)] != curr) {
            Lit p = parent_[idx(curr)];
            Lit gp = parent_[idx(p)];
            parent_[idx(curr)] = gp;
            parent_[idx(-curr)] = -gp;
            curr = gp;
        }
        return curr;
    }

    bool unite(Lit x, Lit y) noexcept {
        x = find(x);
        y = find(y);
        if (x == y) return true;
        if (x == -y) return false;
        if (var_of(y) == const_true_) {
            std::swap(x, y);
        } else if (var_of(x) != const_true_ && var_of(x) > var_of(y)) {
            std::swap(x, y);
        }
        parent_[idx(y)] = x;
        parent_[idx(-y)] = -x;
        return true;
    }

    bool build_from_cnf(const std::vector<std::vector<Lit>>& clauses) {
        if (aborted_by_budget_) return true;
        start_time_ = std::chrono::steady_clock::now();

        std::vector<std::vector<Lit>> bin_adj(2 * num_vars_ + 3);
        std::vector<std::array<Lit, 3>> ternaries;
        std::vector<std::array<Lit, 4>> quaternaries;
        ternaries.reserve(clauses.size() / 2);

        for (size_t ci = 0; ci < clauses.size(); ++ci) {
            if ((ci & 0x7FFF) == 0 && check_timeout()) return true;
            const auto& c = clauses[ci];
            if (c.empty()) return false;

            if (c.size() == 1) {
                Lit target = (c[0] > 0) ? const_true_ : const_false_;
                if (!unite(var_of(c[0]), target)) return false;
            } else if (c.size() == 2) {
                if (bin_adj[idx(c[0])].size() < cfg_.max_gate_fanout)
                    bin_adj[idx(c[0])].push_back(c[1]);
                if (bin_adj[idx(c[1])].size() < cfg_.max_gate_fanout)
                    bin_adj[idx(c[1])].push_back(c[0]);
            } else if (c.size() == 3) {
                std::array<Lit, 3> t = {c[0], c[1], c[2]};
                std::sort(t.begin(), t.end());
                ternaries.push_back(t);
            } else if (c.size() == 4) {
                std::array<Lit, 4> q = {c[0], c[1], c[2], c[3]};
                std::sort(q.begin(), q.end());
                quaternaries.push_back(q);
            }
        }

        for (auto& adj : bin_adj) {
            if (!adj.empty()) {
                std::sort(adj.begin(), adj.end());
                adj.erase(std::unique(adj.begin(), adj.end()), adj.end());
            }
        }

        auto has_bin = [&](Lit u, Lit v) noexcept -> bool {
            const auto& vec = bin_adj[idx(u)];
            return std::binary_search(vec.begin(), vec.end(), v);
        };

        for (int l = -num_vars_; l <= num_vars_; ++l) {
            if (l == 0) continue;
            for (Lit other : bin_adj[idx(-l)]) {
                if (has_bin(l, -other) && !unite(l, other)) return false;
            }
        }

        if (check_timeout()) return true;
        std::sort(ternaries.begin(), ternaries.end());
        ternaries.erase(std::unique(ternaries.begin(), ternaries.end()), ternaries.end());

        auto has_tern = [&](Lit a, Lit b, Lit c) -> bool {
            std::array<Lit, 3> q = {a, b, c};
            std::sort(q.begin(), q.end());
            return std::binary_search(ternaries.begin(), ternaries.end(), q);
        };

        for (size_t ti = 0; ti < ternaries.size(); ++ti) {
            if ((ti & 0x7FFF) == 0 && check_timeout()) return true;
            const auto& t = ternaries[ti];
            for (int i = 0; i < 3; ++i) {
                Lit y = t[i], a = -t[(i + 1) % 3], b = -t[(i + 2) % 3];
                int vy = var_of(y), va = var_of(a), vb = var_of(b);
                if (vy != va && vy != vb && va != vb &&
                    has_bin(-y, a) && has_bin(-y, b)) {
                    register_and2(y, a, b);
                }
            }
        }

        for (size_t ti = 0; ti < ternaries.size(); ++ti) {
            if ((ti & 0x7FFF) == 0 && check_timeout()) return true;
            const auto& t = ternaries[ti];
            for (int i = 0; i < 3; ++i) {
                Lit y = t[i], a = t[(i + 1) % 3], b = t[(i + 2) % 3];
                int vy = var_of(y), va = var_of(a), vb = var_of(b);
                if (vy > va && vy > vb && va != vb &&
                    has_tern(y, -a, -b) && has_tern(-y, -a, b) && has_tern(-y, a, -b)) {
                    register_xor2(y, a, b);
                }
            }
        }

        if (!check_timeout()) extract_maj3_bounded(ternaries);
        if (!check_timeout() && !quaternaries.empty()) extract_xor3_bounded(quaternaries);

        candidate_long_clauses_.clear();
        for (const auto& c : clauses) {
            if (c.size() >= 4) candidate_long_clauses_.push_back(c);
        }
        return true;
    }

    bool sweep() {
        if (aborted_by_budget_ || check_timeout()) return true;
        canonicalize_structures();

        miter_clauses_.clear();
        for (const auto& c : candidate_long_clauses_) {
            bool all_gate = true;
            for (Lit l : c) {
                int v = var_of(l);
                if (nodes_[v].op == AIGNode::Op::INPUT &&
                    neg_and2_first_[v] == LIT_UNDEF && find(v) == v) {
                    all_gate = false;
                    break;
                }
            }
            if (all_gate) miter_clauses_.push_back(c);
        }

        bool changed = true;
        int pass = 0;
        bool gauss_tried = false;
        std::unordered_map<uint64_t, Lit> strash;
        strash.reserve(static_cast<size_t>(num_vars_) * 2);

        while (changed && pass++ < 256) {
            if (check_timeout()) return true;
            changed = false;
            strash.clear();

            for (int v = 1; v <= num_vars_; ++v) {
                if ((v & 0x7FFF) == 0 && check_timeout()) return true;
                auto& node = nodes_[v];

                if (node.op == AIGNode::Op::INPUT) {
                    if (neg_and2_first_[v] == LIT_UNDEF) continue;
                    Lit fv = find(v);
                    Lit f0 = find(neg_and2_first_[v]);
                    Lit f1 = find(neg_and2_second_[v]);
                    if (f0 > f1) std::swap(f0, f1);

                    if (f0 == f1) {
                        if (!unite(v, -f0)) return false;
                        if (fv != -f0) changed = true;
                        continue;
                    }
                    if (f0 == -f1 || f0 == const_false_ || f1 == const_false_) {
                        if (!unite(v, const_true_)) return false;
                        if (fv != const_true_) changed = true;
                        continue;
                    }
                    if (f0 == const_true_) {
                        if (!unite(v, -f1)) return false;
                        if (fv != -f1) changed = true;
                        continue;
                    }
                    if (f1 == const_true_) {
                        if (!unite(v, -f0)) return false;
                        if (fv != -f0) changed = true;
                        continue;
                    }
                    if (fv == const_false_) {
                        bool diff = (f0 != const_true_) || (f1 != const_true_);
                        if (!unite(f0, const_true_) || !unite(f1, const_true_)) return false;
                        if (diff) changed = true;
                        continue;
                    }
                    if (fv == const_true_) continue;

                    uint64_t key = hash_gate(AIGNode::Op::AND2, f0, f1, 0);
                    auto [it, ins] = strash.emplace(key, -v);
                    if (!ins && find(-v) != find(it->second)) {
                        if (!unite(-v, it->second)) return false;
                        changed = true;
                    }
                    continue;
                }

                Lit fv = find(v);
                Lit f0 = find(node.in[0]), f1 = find(node.in[1]);
                Lit f2 = (node.op == AIGNode::Op::XOR3 ||
                          node.op == AIGNode::Op::MAJ3 ||
                          node.op == AIGNode::Op::MUX3)
                             ? find(node.in[2])
                             : LIT_UNDEF;

                if (node.op == AIGNode::Op::AND2) {
                    if (f0 > f1) std::swap(f0, f1);
                    if (f0 == f1) {
                        if (!unite(v, f0)) return false;
                        if (fv != f0) changed = true;
                        continue;
                    }
                    if (f0 == -f1 || f0 == const_false_ || f1 == const_false_) {
                        if (!unite(v, const_false_)) return false;
                        if (fv != const_false_) changed = true;
                        continue;
                    }
                    if (f0 == const_true_) {
                        if (!unite(v, f1)) return false;
                        if (fv != f1) changed = true;
                        continue;
                    }
                    if (f1 == const_true_) {
                        if (!unite(v, f0)) return false;
                        if (fv != f0) changed = true;
                        continue;
                    }
                    if (fv == const_true_) {
                        bool diff = (f0 != const_true_) || (f1 != const_true_);
                        if (!unite(f0, const_true_) || !unite(f1, const_true_)) return false;
                        if (diff) changed = true;
                        continue;
                    }
                    if (fv == const_false_) continue;

                    uint64_t key = hash_gate(AIGNode::Op::AND2, f0, f1, 0);
                    auto [it, ins] = strash.emplace(key, v);
                    if (!ins && find(v) != find(it->second)) {
                        if (!unite(v, it->second)) return false;
                        changed = true;
                    }
                } else if (node.op == AIGNode::Op::XOR2) {
                    bool flip = false;
                    if (f0 < 0) { f0 = -f0; flip = !flip; }
                    if (f1 < 0) { f1 = -f1; flip = !flip; }
                    if (f0 > f1) std::swap(f0, f1);

                    Lit target = flip ? -v : v;
                    Lit ftarget = find(target);

                    if (f0 == f1) {
                        if (!unite(target, const_false_)) return false;
                        if (ftarget != const_false_) changed = true;
                        continue;
                    }
                    if (f0 == const_true_) {
                        if (!unite(target, -f1)) return false;
                        if (ftarget != -f1) changed = true;
                        continue;
                    }
                    if (f1 == const_true_) {
                        if (!unite(target, -f0)) return false;
                        if (ftarget != -f0) changed = true;
                        continue;
                    }
                    if (f0 == const_false_) {
                        if (!unite(target, f1)) return false;
                        if (ftarget != f1) changed = true;
                        continue;
                    }
                    if (f1 == const_false_) {
                        if (!unite(target, f0)) return false;
                        if (ftarget != f0) changed = true;
                        continue;
                    }
                    if (ftarget == const_false_) {
                        bool diff = (f0 != f1);
                        if (!unite(f0, f1)) return false;
                        if (diff) changed = true;
                        continue;
                    }
                    if (ftarget == const_true_) {
                        bool diff = (f0 != -f1);
                        if (!unite(f0, -f1)) return false;
                        if (diff) changed = true;
                        continue;
                    }

                    uint64_t key = hash_gate(AIGNode::Op::XOR2, f0, f1, 0);
                    auto [it, ins] = strash.emplace(key, target);
                    if (!ins && find(target) != find(it->second)) {
                        if (!unite(target, it->second)) return false;
                        changed = true;
                    }
                } else if (node.op == AIGNode::Op::XOR3) {
                    bool flip = false;
                    if (f0 < 0) { f0 = -f0; flip = !flip; }
                    if (f1 < 0) { f1 = -f1; flip = !flip; }
                    if (f2 < 0) { f2 = -f2; flip = !flip; }
                    Lit arr[3] = {f0, f1, f2};
                    std::sort(arr, arr + 3);
                    f0 = arr[0]; f1 = arr[1]; f2 = arr[2];

                    Lit target = flip ? -v : v;
                    Lit ftarget = find(target);

                    if (f0 == f1) {
                        if (!unite(target, f2)) return false;
                        if (ftarget != f2) changed = true;
                        continue;
                    }
                    if (f1 == f2) {
                        if (!unite(target, f0)) return false;
                        if (ftarget != f0) changed = true;
                        continue;
                    }
                    if (f0 == const_false_) {
                        node.op = AIGNode::Op::XOR2;
                        node.in[0] = flip ? -f1 : f1;
                        node.in[1] = f2;
                        changed = true;
                        continue;
                    }
                    if (f0 == const_true_) {
                        node.op = AIGNode::Op::XOR2;
                        node.in[0] = flip ? f1 : -f1;
                        node.in[1] = f2;
                        changed = true;
                        continue;
                    }
                    if (var_of(ftarget) == const_true_) continue;

                    uint64_t key = hash_gate(AIGNode::Op::XOR3, f0, f1, f2);
                    auto [it, ins] = strash.emplace(key, target);
                    if (!ins && find(target) != find(it->second)) {
                        if (!unite(target, it->second)) return false;
                        changed = true;
                    }
                } else if (node.op == AIGNode::Op::MAJ3) {
                    Lit arr[3] = {f0, f1, f2};
                    std::sort(arr, arr + 3);
                    f0 = arr[0]; f1 = arr[1]; f2 = arr[2];

                    if (f0 == f1 || f0 == -f1) {
                        Lit res = (f0 == f1) ? f0 : f2;
                        if (!unite(v, res)) return false;
                        if (fv != res) changed = true;
                        continue;
                    }
                    if (f1 == f2 || f1 == -f2) {
                        Lit res = (f1 == f2) ? f1 : f0;
                        if (!unite(v, res)) return false;
                        if (fv != res) changed = true;
                        continue;
                    }
                    if (var_of(fv) == const_true_) continue;

                    uint64_t key = hash_gate(AIGNode::Op::MAJ3, f0, f1, f2);
                    auto [it, ins] = strash.emplace(key, v);
                    if (!ins && find(v) != find(it->second)) {
                        if (!unite(v, it->second)) return false;
                        changed = true;
                    }
                } else if (node.op == AIGNode::Op::MUX3) {
                    if (f0 == const_true_) {
                        if (!unite(v, f1)) return false;
                        if (fv != f1) changed = true;
                        continue;
                    }
                    if (f0 == const_false_) {
                        if (!unite(v, f2)) return false;
                        if (fv != f2) changed = true;
                        continue;
                    }
                    if (f1 == f2) {
                        if (!unite(v, f1)) return false;
                        if (fv != f1) changed = true;
                        continue;
                    }
                    if (f1 == -f2) {
                        node.op = AIGNode::Op::XOR2;
                        node.in[0] = f0;
                        node.in[1] = f2;
                        changed = true;
                        continue;
                    }
                    if (f1 == const_false_ || f0 == -f1) {
                        node.op = AIGNode::Op::AND2;
                        node.in[0] = -f0;
                        node.in[1] = f2;
                        changed = true;
                        continue;
                    }
                    if (f2 == const_false_ || f0 == f2) {
                        node.op = AIGNode::Op::AND2;
                        node.in[0] = f0;
                        node.in[1] = f1;
                        changed = true;
                        continue;
                    }
                    if (var_of(fv) == const_true_) continue;

                    if (f0 < 0) {
                        f0 = -f0;
                        std::swap(f1, f2);
                    }
                    uint64_t key = hash_gate(AIGNode::Op::MUX3, f0, f1, f2);
                    auto [it, ins] = strash.emplace(key, v);
                    if (!ins && find(v) != find(it->second)) {
                        if (!unite(v, it->second)) return false;
                        changed = true;
                    }
                }
            }

            if (!changed && !sweep_fast_xor_cones(changed)) return false;
            if (!changed && dynamic_recanonicalize()) changed = true;
            if (!changed && !gauss_tried && !miter_is_refuted()) {
                gauss_tried = true;
                if (!solve_gf2_gauss_sparse(changed)) return false;
            }
        }
        return !miter_is_refuted();
    }

    bool miter_is_refuted() noexcept {
        for (const auto& mc : miter_clauses_) {
            bool any_true = false, any_unassigned = false;
            for (Lit d : mc) {
                Lit r = find(d);
                if (r == const_true_) { any_true = true; break; }
                if (r != const_false_) any_unassigned = true;
            }
            if (!any_true && !any_unassigned) return true;
        }
        return false;
    }

    std::vector<std::pair<Lit, Lit>> find_fraig_candidates(size_t max_pairs = 256) {
        std::vector<std::pair<Lit, Lit>> candidates;
        if (!cfg_.enable_fraig_sim || num_vars_ <= 0 || num_vars_ > 100000) return candidates;

        std::vector<int> topo = get_topological_order();

        constexpr int WORDS = 8;
        std::vector<std::array<uint64_t, WORDS>> sim(num_vars_ + 2);
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL);

        for (int w = 0; w < WORDS; ++w) sim[const_true_][w] = ~0ULL;

        for (int v = 1; v <= num_vars_; ++v) {
            Lit r = find(v);
            if (r == const_true_) {
                for (int w = 0; w < WORDS; ++w) sim[v][w] = ~0ULL;
            } else if (r == const_false_) {
                for (int w = 0; w < WORDS; ++w) sim[v][w] = 0ULL;
            } else {
                for (int w = 0; w < WORDS; ++w) sim[v][w] = rng();
            }
        }

        auto get_sim = [&](Lit l, int w) -> uint64_t {
            Lit r = find(l);
            if (r == const_true_) return ~0ULL;
            if (r == const_false_) return 0ULL;
            uint64_t val = sim[var_of(r)][w];
            return (r < 0) ? ~val : val;
        };

        for (int u : topo) {
            Lit r = find(u);
            if (r != u) {
                for (int w = 0; w < WORDS; ++w) sim[u][w] = get_sim(r, w);
                continue;
            }
            const auto& n = nodes_[u];
            if (n.op == AIGNode::Op::AND2) {
                for (int w = 0; w < WORDS; ++w)
                    sim[u][w] = get_sim(n.in[0], w) & get_sim(n.in[1], w);
            } else if (n.op == AIGNode::Op::XOR2) {
                for (int w = 0; w < WORDS; ++w)
                    sim[u][w] = get_sim(n.in[0], w) ^ get_sim(n.in[1], w);
            } else if (n.op == AIGNode::Op::XOR3) {
                for (int w = 0; w < WORDS; ++w)
                    sim[u][w] = get_sim(n.in[0], w) ^ get_sim(n.in[1], w) ^ get_sim(n.in[2], w);
            } else if (n.op == AIGNode::Op::MAJ3) {
                for (int w = 0; w < WORDS; ++w) {
                    uint64_t a = get_sim(n.in[0], w);
                    uint64_t b = get_sim(n.in[1], w);
                    uint64_t c = get_sim(n.in[2], w);
                    sim[u][w] = (a & b) | (a & c) | (b & c);
                }
            } else if (n.op == AIGNode::Op::MUX3) {
                for (int w = 0; w < WORDS; ++w) {
                    uint64_t s = get_sim(n.in[0], w);
                    uint64_t t = get_sim(n.in[1], w);
                    uint64_t f = get_sim(n.in[2], w);
                    sim[u][w] = (s & t) | (~s & f);
                }
            } else if (neg_and2_first_[u] != LIT_UNDEF) {
                for (int w = 0; w < WORDS; ++w)
                    sim[u][w] = ~(get_sim(neg_and2_first_[u], w) & get_sim(neg_and2_second_[u], w));
            }
        }

        std::unordered_map<uint64_t, Lit> sig_table;
        sig_table.reserve(topo.size() * 2);

        auto hash_sig = [&](const std::array<uint64_t, WORDS>& arr, bool invert) -> uint64_t {
            uint64_t h = 0xcbf29ce484222325ULL;
            for (int w = 0; w < WORDS; ++w) {
                uint64_t x = invert ? ~arr[w] : arr[w];
                h ^= mix64(x);
                h *= 0x100000001b3ULL;
            }
            return h;
        };

        for (int u : topo) {
            if (find(u) != u) continue;
            uint64_t h_pos = hash_sig(sim[u], false);
            auto it = sig_table.find(h_pos);
            if (it != sig_table.end() && find(it->second) != u) {
                candidates.push_back({it->second, u});
                if (candidates.size() >= max_pairs) break;
                continue;
            }
            uint64_t h_neg = hash_sig(sim[u], true);
            auto itn = sig_table.find(h_neg);
            if (itn != sig_table.end() && find(itn->second) != -u) {
                candidates.push_back({itn->second, -u});
                if (candidates.size() >= max_pairs) break;
                continue;
            }
            sig_table.emplace(h_pos, u);
        }
        return candidates;
    }

    void export_equivalences(std::vector<std::vector<Lit>>& out_clauses) {
        if (parent_.empty()) return;
        for (int v = 1; v <= num_vars_; ++v) {
            Lit r = find(v);
            if (r == v) continue;
            if (r == const_true_) {
                out_clauses.push_back({v});
            } else if (r == const_false_) {
                out_clauses.push_back({-v});
            } else {
                out_clauses.push_back({-v, r});
                out_clauses.push_back({v, -r});
            }
        }
    }

private:
    int num_vars_;
    SweeperConfig cfg_;
    Lit const_true_, const_false_;
    bool aborted_by_budget_;
    std::chrono::steady_clock::time_point start_time_;
    std::vector<AIGNode> nodes_;
    std::vector<Lit> parent_, neg_and2_first_, neg_and2_second_;
    std::vector<std::vector<Lit>> candidate_long_clauses_, miter_clauses_;

    inline int idx(Lit l) const noexcept { return l + num_vars_ + 1; }

    bool check_timeout() noexcept {
        if (aborted_by_budget_) return true;
        auto now = std::chrono::steady_clock::now();
        if (std::chrono::duration<double, std::milli>(now - start_time_).count() >= cfg_.max_time_ms) {
            aborted_by_budget_ = true;
            return true;
        }
        return false;
    }

    static uint64_t mix64(uint64_t x) noexcept {
        x += 0x9e3779b97f4a7c15ULL;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }

    static uint64_t hash_gate(AIGNode::Op op, Lit a, Lit b, Lit c) noexcept {
        uint64_t h = static_cast<uint64_t>(op) * 0x100000001b3ULL;
        h ^= mix64(static_cast<uint64_t>(static_cast<int64_t>(a) + 0x100000000LL));
        h ^= mix64(static_cast<uint64_t>(static_cast<int64_t>(b) + 0x200000000LL)) << 1;
        if (c != 0) {
            h ^= mix64(static_cast<uint64_t>(static_cast<int64_t>(c) + 0x300000000LL)) << 2;
        }
        return h;
    }

    std::vector<int> get_topological_order() const {
        std::vector<int> topo;
        topo.reserve(num_vars_);
        std::vector<uint8_t> state(num_vars_ + 1, 0);
        std::vector<std::pair<int, int>> stk;

        for (int start = 1; start <= num_vars_; ++start) {
            if (state[start] != 0) continue;
            const auto& sn = nodes_[start];
            if (sn.op == AIGNode::Op::INPUT && neg_and2_first_[start] == LIT_UNDEF) {
                state[start] = 2;
                continue;
            }
            stk.push_back({start, 0});
            state[start] = 1;

            while (!stk.empty()) {
                auto& [u, child_idx] = stk.back();
                const auto& n = nodes_[u];
                int n_children = 0;
                Lit ch[3] = {0, 0, 0};
                if (n.op != AIGNode::Op::INPUT) {
                    ch[0] = n.in[0];
                    ch[1] = n.in[1];
                    n_children = 2;
                    if (n.op == AIGNode::Op::XOR3 ||
                        n.op == AIGNode::Op::MAJ3 ||
                        n.op == AIGNode::Op::MUX3) {
                        ch[2] = n.in[2];
                        n_children = 3;
                    }
                } else if (neg_and2_first_[u] != LIT_UNDEF) {
                    ch[0] = neg_and2_first_[u];
                    ch[1] = neg_and2_second_[u];
                    n_children = 2;
                }

                if (child_idx < n_children) {
                    int cv = var_of(ch[child_idx++]);
                    if (cv >= 1 && cv <= num_vars_ && state[cv] == 0) {
                        state[cv] = 1;
                        stk.push_back({cv, 0});
                    }
                } else {
                    state[u] = 2;
                    topo.push_back(u);
                    stk.pop_back();
                }
            }
        }
        return topo;
    }

    void register_and2(Lit y, Lit a, Lit b) noexcept {
        int v = var_of(y);
        if (nodes_[v].op != AIGNode::Op::INPUT) return;
        if (y > 0) {
            nodes_[v].op = AIGNode::Op::AND2;
            nodes_[v].in[0] = a;
            nodes_[v].in[1] = b;
        } else if (neg_and2_first_[v] == LIT_UNDEF) {
            neg_and2_first_[v] = a;
            neg_and2_second_[v] = b;
        }
    }

    void register_xor2(Lit y, Lit a, Lit b) noexcept {
        int v = var_of(y);
        if (nodes_[v].op != AIGNode::Op::INPUT || neg_and2_first_[v] != LIT_UNDEF) return;
        nodes_[v].op = AIGNode::Op::XOR2;
        nodes_[v].in[0] = (y > 0) ? -a : a;
        nodes_[v].in[1] = b;
    }

    void extract_maj3_bounded(const std::vector<std::array<Lit, 3>>& ternaries) {
        auto has_tern = [&](Lit a, Lit b, Lit c) -> bool {
            std::array<Lit, 3> q = {a, b, c};
            std::sort(q.begin(), q.end());
            return std::binary_search(ternaries.begin(), ternaries.end(), q);
        };

        std::vector<std::vector<std::pair<Lit, Lit>>> pos_pairs(num_vars_ + 1);
        for (const auto& t : ternaries) {
            for (int i = 0; i < 3; ++i) {
                Lit m = t[i];
                if (m <= 0) continue;
                Lit a = -t[(i + 1) % 3], b = -t[(i + 2) % 3];
                if (var_of(a) != m && var_of(b) != m &&
                    pos_pairs[m].size() < cfg_.max_gate_fanout) {
                    pos_pairs[m].push_back({a, b});
                }
            }
        }

        for (int v = 1; v <= num_vars_; ++v) {
            if (nodes_[v].op != AIGNode::Op::INPUT) continue;
            const auto& pairs = pos_pairs[v];
            if (pairs.size() < 3) continue;

            for (size_t i = 0; i < pairs.size(); ++i) {
                for (size_t j = i + 1; j < pairs.size(); ++j) {
                    Lit a = pairs[i].first, b = pairs[i].second;
                    Lit x = pairs[j].first, y = pairs[j].second, c = 0;
                    if (x == a && y != b) c = y;
                    else if (y == a && x != b) c = x;
                    else if (x == b && y != a) c = y;
                    else if (y == b && x != a) c = x;

                    if (c != 0 &&
                        has_tern(v, -b, -c) &&
                        has_tern(-v, a, b) &&
                        has_tern(-v, a, c) &&
                        has_tern(-v, b, c)) {
                        nodes_[v].op = AIGNode::Op::MAJ3;
                        nodes_[v].in[0] = a;
                        nodes_[v].in[1] = b;
                        nodes_[v].in[2] = c;
                        goto next_v;
                    }
                }
            }
        next_v:;
        }
    }

    void extract_xor3_bounded(const std::vector<std::array<Lit, 4>>& quats) {
        std::vector<std::array<Lit, 4>> sq = quats;
        std::sort(sq.begin(), sq.end());

        auto has_q = [&](Lit a, Lit b, Lit c, Lit d) -> bool {
            std::array<Lit, 4> q = {a, b, c, d};
            std::sort(q.begin(), q.end());
            return std::binary_search(sq.begin(), sq.end(), q);
        };

        for (size_t qi = 0; qi < sq.size(); ++qi) {
            if ((qi & 0x3FFF) == 0 && check_timeout()) return;
            const auto& q = sq[qi];
            for (int i = 0; i < 4; ++i) {
                Lit s = q[i];
                if (s <= 0) continue;
                Lit a = q[(i + 1) % 4], b = q[(i + 2) % 4], c = q[(i + 3) % 4];
                if (s > var_of(a) && s > var_of(b) && s > var_of(c) &&
                    var_of(a) < var_of(b) && var_of(b) < var_of(c) &&
                    nodes_[s].op == AIGNode::Op::INPUT) {
                    if (has_q(-s, -a, -b, -c) && has_q(-s, -a, b, c) &&
                        has_q(-s, a, -b, c) && has_q(-s, a, b, -c) &&
                        has_q(s, -a, -b, c) && has_q(s, -a, b, -c) &&
                        has_q(s, a, -b, -c) && has_q(s, a, b, c)) {
                        nodes_[s].op = AIGNode::Op::XOR3;
                        nodes_[s].in[0] = a;
                        nodes_[s].in[1] = b;
                        nodes_[s].in[2] = c;
                    }
                }
            }
        }
    }

    static void sym_diff_sorted(const std::vector<int>& a,
                                const std::vector<int>& b,
                                std::vector<int>& out) {
        out.clear();
        out.reserve(a.size() + b.size());
        size_t i = 0, j = 0;
        while (i < a.size() && j < b.size()) {
            if (a[i] < b[j]) {
                out.push_back(a[i++]);
            } else if (b[j] < a[i]) {
                out.push_back(b[j++]);
            } else {
                ++i;
                ++j;
            }
        }
        while (i < a.size()) out.push_back(a[i++]);
        while (j < b.size()) out.push_back(b[j++]);
    }

    bool sweep_fast_xor_cones(bool& changed) {
        std::vector<int> topo = get_topological_order();
        std::unordered_map<uint64_t, Lit> cone_map;
        cone_map.reserve(topo.size());

        struct XorConeCache {
            std::vector<int> leaves;
            uint64_t hash = 0;
            uint8_t parity = 0;
            bool valid = false;
        };
        std::vector<XorConeCache> cache(num_vars_ + 1);
        std::vector<int> tmp_merge, tmp_acc;

        auto collect_input = [&](Lit l, std::vector<int>& acc, uint8_t& par) {
            if (l < 0) { par ^= 1; l = -l; }
            l = find(l);
            if (l == const_true_) { par ^= 1; return; }
            if (l == const_false_) return;
            if (l < 0) { par ^= 1; l = -l; }

            if (cache[l].valid) {
                par ^= cache[l].parity;
                if (acc.empty()) {
                    acc = cache[l].leaves;
                } else {
                    sym_diff_sorted(acc, cache[l].leaves, tmp_merge);
                    acc.swap(tmp_merge);
                }
            } else {
                auto it = std::lower_bound(acc.begin(), acc.end(), l);
                if (it != acc.end() && *it == l) {
                    acc.erase(it);
                } else {
                    acc.insert(it, l);
                }
            }
        };

        for (int v : topo) {
            const auto& node = nodes_[v];
            if (node.op != AIGNode::Op::XOR2 && node.op != AIGNode::Op::XOR3) continue;

            tmp_acc.clear();
            uint8_t parity = 0;
            collect_input(node.in[0], tmp_acc, parity);
            collect_input(node.in[1], tmp_acc, parity);
            if (node.op == AIGNode::Op::XOR3) {
                collect_input(node.in[2], tmp_acc, parity);
            }

            uint64_t h = 0xcbf29ce484222325ULL;
            for (int lv : tmp_acc) {
                h ^= mix64(static_cast<uint64_t>(lv));
                h *= 0x100000001b3ULL;
            }

            if (tmp_acc.size() <= cfg_.max_xor_cone_leaves) {
                cache[v].leaves = tmp_acc;
                cache[v].hash = h;
                cache[v].parity = parity;
                cache[v].valid = true;
            }

            Lit rv = find(v);
            if (var_of(rv) == const_true_) {
                uint8_t rhs = ((rv == const_true_) ? 1 : 0) ^ parity;
                if (tmp_acc.empty()) {
                    if (rhs != 0) return false;
                    continue;
                }
                if (tmp_acc.size() == 1) {
                    Lit target = rhs ? const_true_ : const_false_;
                    bool diff = (find(tmp_acc[0]) != target);
                    if (!unite(tmp_acc[0], target)) return false;
                    if (diff) changed = true;
                    continue;
                }
                if (tmp_acc.size() == 2) {
                    Lit target = rhs ? -tmp_acc[1] : tmp_acc[1];
                    bool diff = (find(tmp_acc[0]) != find(target));
                    if (!unite(tmp_acc[0], target)) return false;
                    if (diff) changed = true;
                    continue;
                }
                continue;
            }

            Lit target = parity ? -rv : rv;
            if (tmp_acc.empty()) {
                bool diff = (find(target) != const_false_);
                if (!unite(target, const_false_)) return false;
                if (diff) changed = true;
                continue;
            }
            if (tmp_acc.size() == 1) {
                bool diff = (find(target) != find(tmp_acc[0]));
                if (!unite(target, tmp_acc[0])) return false;
                if (diff) changed = true;
                continue;
            }

            auto [it, ins] = cone_map.emplace(h, target);
            if (!ins && find(target) != find(it->second)) {
                if (!unite(target, it->second)) return false;
                changed = true;
            }
        }
        return true;
    }

    bool solve_gf2_gauss_sparse(bool& changed) {
        std::vector<int> stack, leaves;
        struct XorEq {
            std::vector<int> vars;
            uint8_t rhs;
        };
        std::vector<XorEq> eqs;

        for (int v = 1; v <= num_vars_; ++v) {
            const auto& node = nodes_[v];
            if (node.op != AIGNode::Op::XOR2 && node.op != AIGNode::Op::XOR3) continue;

            Lit rv = find(v);
            stack.clear();
            leaves.clear();
            bool parity = false;

            if (node.op == AIGNode::Op::XOR2) {
                stack.push_back(node.in[0]);
                stack.push_back(node.in[1]);
            } else {
                stack.push_back(node.in[0]);
                stack.push_back(node.in[1]);
                stack.push_back(node.in[2]);
            }

            while (!stack.empty()) {
                Lit cur = stack.back();
                stack.pop_back();
                if (cur < 0) { parity = !parity; cur = -cur; }
                cur = find(cur);
                if (cur == const_true_) { parity = !parity; continue; }
                if (cur == const_false_) continue;
                if (cur < 0) { parity = !parity; cur = -cur; }

                const auto& cn = nodes_[cur];
                if (cn.op == AIGNode::Op::XOR2) {
                    stack.push_back(cn.in[0]);
                    stack.push_back(cn.in[1]);
                } else if (cn.op == AIGNode::Op::XOR3) {
                    stack.push_back(cn.in[0]);
                    stack.push_back(cn.in[1]);
                    stack.push_back(cn.in[2]);
                } else {
                    leaves.push_back(cur);
                }
            }

            if (var_of(rv) == const_true_) {
                if (rv == const_true_) parity = !parity;
            } else {
                if (rv < 0) parity = !parity;
                leaves.push_back(var_of(rv));
            }

            std::sort(leaves.begin(), leaves.end());
            size_t write = 0;
            for (size_t i = 0; i < leaves.size();) {
                size_t j = i + 1;
                while (j < leaves.size() && leaves[j] == leaves[i]) ++j;
                if (((j - i) & 1) == 1) leaves[write++] = leaves[i];
                i = j;
            }
            leaves.resize(write);

            uint8_t rhs_bit = parity ? 1 : 0;
            if (leaves.empty()) {
                if (rhs_bit != 0) return false;
            } else if (eqs.size() < cfg_.max_gauss_rows) {
                eqs.push_back({std::move(leaves), rhs_bit});
            }
        }

        if (eqs.size() < 2) return true;

        std::vector<int> active_vars;
        for (const auto& eq : eqs) {
            active_vars.insert(active_vars.end(), eq.vars.begin(), eq.vars.end());
        }
        std::sort(active_vars.begin(), active_vars.end());
        active_vars.erase(std::unique(active_vars.begin(), active_vars.end()), active_vars.end());

        if (active_vars.size() > cfg_.max_gauss_vars) return true;

        size_t ncols = active_vars.size();
        size_t nwords = (ncols + 63) / 64;
        std::vector<std::vector<uint64_t>> mat(eqs.size(), std::vector<uint64_t>(nwords, 0ULL));
        std::vector<uint8_t> rhs(eqs.size(), 0);

        for (size_t r = 0; r < eqs.size(); ++r) {
            rhs[r] = eqs[r].rhs;
            for (int v : eqs[r].vars) {
                size_t c = std::lower_bound(active_vars.begin(), active_vars.end(), v) - active_vars.begin();
                mat[r][c >> 6] |= (1ULL << (c & 63));
            }
        }

        size_t pivot_row = 0;
        for (size_t col = 0; col < ncols && pivot_row < eqs.size(); ++col) {
            size_t w = col >> 6;
            uint64_t mask = 1ULL << (col & 63);
            size_t sel = eqs.size();
            for (size_t r = pivot_row; r < eqs.size(); ++r) {
                if (mat[r][w] & mask) { sel = r; break; }
            }
            if (sel == eqs.size()) continue;
            std::swap(mat[pivot_row], mat[sel]);
            std::swap(rhs[pivot_row], rhs[sel]);
            for (size_t r = 0; r < eqs.size(); ++r) {
                if (r != pivot_row && (mat[r][w] & mask)) {
                    for (size_t k = 0; k < nwords; ++k) {
                        mat[r][k] ^= mat[pivot_row][k];
                    }
                    rhs[r] ^= rhs[pivot_row];
                }
            }
            pivot_row++;
        }

        for (size_t r = 0; r < eqs.size(); ++r) {
            int weight = 0, c0 = -1, c1 = -1;
            for (size_t w = 0; w < nwords && weight <= 2; ++w) {
                uint64_t bits = mat[r][w];
                while (bits && weight <= 2) {
                    int bit = std::countr_zero(bits);
                    int col = static_cast<int>((w << 6) + bit);
                    if (weight == 0) c0 = col;
                    else if (weight == 1) c1 = col;
                    weight++;
                    bits &= (bits - 1);
                }
            }
            if (weight == 0) {
                if (rhs[r] != 0) return false;
            } else if (weight == 1) {
                int v0 = active_vars[c0];
                Lit target = rhs[r] ? const_true_ : const_false_;
                if (find(v0) != target) {
                    if (!unite(v0, target)) return false;
                    changed = true;
                }
            } else if (weight == 2) {
                int v0 = active_vars[c0], v1 = active_vars[c1];
                Lit target = rhs[r] ? -v1 : v1;
                if (find(v0) != find(target)) {
                    if (!unite(v0, target)) return false;
                    changed = true;
                }
            }
        }
        return true;
    }

    bool try_upgrade_nand_pair(int v, Lit u, Lit w, bool invert_out) {
        if (u <= 0 || w <= 0) return false;
        if (nodes_[u].op != AIGNode::Op::AND2 || nodes_[w].op != AIGNode::Op::AND2) return false;
        Lit u0 = find(nodes_[u].in[0]), u1 = find(nodes_[u].in[1]);
        Lit w0 = find(nodes_[w].in[0]), w1 = find(nodes_[w].in[1]);
        Lit m_s = 0, m_t = 0, m_f = 0;

        if (u0 == -w0)      { m_s = u0; m_t = u1; m_f = w1; }
        else if (u0 == -w1) { m_s = u0; m_t = u1; m_f = w0; }
        else if (u1 == -w0) { m_s = u1; m_t = u0; m_f = w1; }
        else if (u1 == -w1) { m_s = u1; m_t = u0; m_f = w0; }

        if (m_s != 0) {
            nodes_[v].op = AIGNode::Op::MUX3;
            nodes_[v].in[0] = m_s;
            nodes_[v].in[1] = invert_out ? -m_t : m_t;
            nodes_[v].in[2] = invert_out ? -m_f : m_f;
            return true;
        }

        auto try_fa = [&](Lit g0, Lit g1, Lit x_cand, Lit c_cand) -> bool {
            if (x_cand <= 0 || nodes_[x_cand].op != AIGNode::Op::XOR2) return false;
            Lit xa = find(nodes_[x_cand].in[0]);
            Lit xb = find(nodes_[x_cand].in[1]);
            if ((xa == g0 && xb == g1) || (xa == g1 && xb == g0)) {
                nodes_[v].op = AIGNode::Op::MAJ3;
                nodes_[v].in[0] = invert_out ? -g0 : g0;
                nodes_[v].in[1] = invert_out ? -g1 : g1;
                nodes_[v].in[2] = invert_out ? -c_cand : c_cand;
                return true;
            }
            return false;
        };

        return try_fa(u0, u1, w0, w1) ||
               try_fa(w0, w1, u0, u1) ||
               try_fa(u0, u1, w1, w0) ||
               try_fa(w0, w1, u1, u0);
    }

    bool dynamic_recanonicalize() {
        bool any_upgrade = false;
        std::vector<int> topo = get_topological_order();
        for (int v : topo) {
            if (var_of(find(v)) == const_true_) continue;
            if (nodes_[v].op == AIGNode::Op::INPUT && neg_and2_first_[v] != LIT_UNDEF) {
                Lit u = find(-neg_and2_first_[v]);
                Lit w = find(-neg_and2_second_[v]);
                if (try_upgrade_nand_pair(v, u, w, false)) any_upgrade = true;
            } else if (nodes_[v].op == AIGNode::Op::AND2) {
                Lit u = find(-nodes_[v].in[0]);
                Lit w = find(-nodes_[v].in[1]);
                if (try_upgrade_nand_pair(v, u, w, true)) any_upgrade = true;
            }
        }
        return any_upgrade;
    }

    void canonicalize_structures() {
        std::vector<int> topo = get_topological_order();
        for (int v : topo) {
            if (nodes_[v].op == AIGNode::Op::INPUT && neg_and2_first_[v] != LIT_UNDEF) {
                try_upgrade_nand_pair(v, neg_and2_first_[v], neg_and2_second_[v], false);
            } else if (nodes_[v].op == AIGNode::Op::AND2 &&
                       nodes_[v].in[0] < 0 && nodes_[v].in[1] < 0) {
                try_upgrade_nand_pair(v, -nodes_[v].in[0], -nodes_[v].in[1], true);
            }
        }
    }
};

} // namespace nonfyrae
