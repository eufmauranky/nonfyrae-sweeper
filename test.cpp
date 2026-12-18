#include "NonfyraeSweeper.h"
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace nonfyrae;

int main() {
    int passed = 0;
    const int total = 4;

    // Two identical 5,000-stage XOR chains are constrained to differ.
    {
        int nvars = 250000;
        std::vector<std::vector<Lit>> cls;
        cls.reserve(40005);

        auto add_xor = [&](Lit a, Lit b) {
            int y = ++nvars;
            cls.push_back({-y, -a, -b});
            cls.push_back({-y, a, b});
            cls.push_back({y, -a, b});
            cls.push_back({y, a, -b});
            return y;
        };

        Lit c1 = 1, c2 = 1;
        for (int i = 0; i < 5000; ++i) {
            Lit inp = (i % 500) + 2;
            c1 = add_xor(c1, inp);
            c2 = add_xor(c2, inp);
        }
        Lit diff = add_xor(c1, c2);
        cls.push_back({diff});

        auto t0 = std::chrono::steady_clock::now();
        AnyWidthGuardedSweeper sw(nvars);
        bool b_ok = sw.build_from_cnf(cls);
        auto t1 = std::chrono::steady_clock::now();
        bool s_ok = b_ok ? sw.sweep() : false;
        auto t2 = std::chrono::steady_clock::now();

        double b_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        double s_ms = std::chrono::duration<double, std::milli>(t2 - t1).count();
        bool ok = !s_ok;
        if (ok) passed++;

        std::cout << "[1/4] MegaScale-260k-XOR-Miter : vars=" << nvars
                  << " | build=" << std::fixed << std::setprecision(2) << b_ms << "ms"
                  << " | sweep=" << s_ms << "ms"
                  << " | " << (ok ? "PASS (UNSAT)" : "FAIL") << "\n";
    }

    // The sum and carry of A+B and B+A are constrained to differ.
    {
        int nvars = 0;
        std::vector<std::vector<Lit>> cls;
        auto new_var = [&]() { return ++nvars; };
        auto mk_and = [&](Lit a, Lit b) {
            int y = new_var();
            cls.push_back({-y, a});
            cls.push_back({-y, b});
            cls.push_back({y, -a, -b});
            return y;
        };
        auto mk_or = [&](Lit a, Lit b) { return -mk_and(-a, -b); };
        auto mk_xor2 = [&](Lit a, Lit b) {
            int y = new_var();
            cls.push_back({-y, -a, -b});
            cls.push_back({-y, a, b});
            cls.push_back({y, -a, b});
            cls.push_back({y, a, -b});
            return y;
        };
        auto mk_xor3 = [&](Lit a, Lit b, Lit c) {
            int s = new_var();
            Lit arr[3] = {a, b, c};
            std::sort(arr, arr + 3, [](Lit l1, Lit l2) { return var_of(l1) < var_of(l2); });
            Lit x = arr[0], y = arr[1], z = arr[2];
            cls.push_back({-s, -x, -y, -z});
            cls.push_back({-s, -x, y, z});
            cls.push_back({-s, x, -y, z});
            cls.push_back({-s, x, y, -z});
            cls.push_back({s, -x, -y, z});
            cls.push_back({s, -x, y, -z});
            cls.push_back({s, x, -y, -z});
            cls.push_back({s, x, y, z});
            return s;
        };

        const int W = 128;
        std::vector<Lit> A(W), B(W);
        for (int i = 0; i < W; ++i) {
            A[i] = new_var();
            B[i] = new_var();
        }

        auto build_adder = [&](const std::vector<Lit>& X, const std::vector<Lit>& Y, std::vector<Lit>& S) {
            Lit cin = 0;
            for (int i = 0; i < W; ++i) {
                if (i == 0) {
                    S[i] = mk_xor2(X[i], Y[i]);
                    cin = mk_and(X[i], Y[i]);
                } else {
                    S[i] = mk_xor3(X[i], Y[i], cin);
                    Lit x_xor_y = mk_xor2(X[i], Y[i]);
                    cin = mk_or(mk_and(X[i], Y[i]), mk_and(x_xor_y, cin));
                }
            }
            return cin;
        };

        std::vector<Lit> S1(W), S2(W);
        Lit c1 = build_adder(A, B, S1);
        Lit c2 = build_adder(B, A, S2);
        std::vector<Lit> miter;
        for (int i = 0; i < W; ++i) miter.push_back(mk_xor2(S1[i], S2[i]));
        miter.push_back(mk_xor2(c1, c2));
        cls.push_back(miter);

        auto t0 = std::chrono::steady_clock::now();
        AnyWidthGuardedSweeper sw(nvars);
        bool b_ok = sw.build_from_cnf(cls);
        auto t1 = std::chrono::steady_clock::now();
        bool s_ok = b_ok ? sw.sweep() : false;
        auto t2 = std::chrono::steady_clock::now();

        double b_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        double s_ms = std::chrono::duration<double, std::milli>(t2 - t1).count();
        bool ok = !s_ok;
        if (ok) passed++;

        std::cout << "[2/4] RCA-128bit-Miter         : vars=" << nvars
                  << " | build=" << b_ms << "ms"
                  << " | sweep=" << s_ms << "ms"
                  << " | " << (ok ? "PASS (UNSAT)" : "FAIL") << "\n";
    }

    // 256 sparse parity equations plus a dependent equation with the wrong RHS.
    {
        int N = 256, nvars = N;
        std::vector<std::vector<Lit>> cls;
        auto mk_xor2 = [&](Lit a, Lit b) {
            int s = ++nvars;
            cls.push_back({-s, -a, -b});
            cls.push_back({-s, a, b});
            cls.push_back({s, -a, b});
            cls.push_back({s, a, -b});
            return s;
        };
        auto mk_xor3 = [&](Lit a, Lit b, Lit c) {
            int s = ++nvars;
            Lit arr[3] = {a, b, c};
            std::sort(arr, arr + 3, [](Lit l1, Lit l2) { return var_of(l1) < var_of(l2); });
            Lit x = arr[0], y = arr[1], z = arr[2];
            cls.push_back({-s, -x, -y, -z});
            cls.push_back({-s, -x, y, z});
            cls.push_back({-s, x, -y, z});
            cls.push_back({-s, x, y, -z});
            cls.push_back({s, -x, -y, z});
            cls.push_back({s, -x, y, -z});
            cls.push_back({s, x, -y, -z});
            cls.push_back({s, x, y, z});
            return s;
        };

        auto xor_all = [&](const std::vector<int>& support) {
            Lit acc = support[0] + 1;
            size_t j = 1;
            for (; j + 1 < support.size(); j += 2) {
                acc = mk_xor3(acc, support[j] + 1, support[j + 1] + 1);
            }
            if (j < support.size()) acc = mk_xor2(acc, support[j] + 1);
            return acc;
        };

        std::mt19937 rng(42);
        std::vector<uint8_t> secret(N);
        for (int i = 0; i < N; ++i) secret[i] = rng() & 1;

        std::vector<std::vector<int>> supports(N);
        std::vector<uint8_t> rhs(N, 0);
        for (int eq = 0; eq < N; ++eq) {
            if (eq == 0) {
                for (int i = 0; i < 15; ++i) supports[eq].push_back(i);
            } else if (eq == 1) {
                for (int i = 15; i < 30; ++i) supports[eq].push_back(i);
            } else {
                std::vector<int> idxs(N);
                std::iota(idxs.begin(), idxs.end(), 0);
                std::shuffle(idxs.begin(), idxs.end(), rng);
                supports[eq].assign(idxs.begin(), idxs.begin() + 15);
            }

            for (int v : supports[eq]) rhs[eq] ^= secret[v];
            Lit acc = xor_all(supports[eq]);
            cls.push_back({rhs[eq] ? acc : -acc});
        }

        std::vector<int> dependent_support = supports[0];
        dependent_support.insert(dependent_support.end(), supports[1].begin(), supports[1].end());
        uint8_t dependent_rhs = rhs[0] ^ rhs[1] ^ 1;
        Lit dependent_acc = xor_all(dependent_support);
        cls.push_back({dependent_rhs ? dependent_acc : -dependent_acc});

        auto t0 = std::chrono::steady_clock::now();
        AnyWidthGuardedSweeper sw(nvars);
        bool b_ok = sw.build_from_cnf(cls);
        auto t1 = std::chrono::steady_clock::now();
        bool s_ok = b_ok ? sw.sweep() : false;
        auto t2 = std::chrono::steady_clock::now();

        double b_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        double s_ms = std::chrono::duration<double, std::milli>(t2 - t1).count();
        bool ok = !s_ok;
        if (ok) passed++;

        std::cout << "[3/4] GF2-256x257-Sparse-UNSAT : vars=" << nvars
                  << " | build=" << b_ms << "ms"
                  << " | sweep=" << s_ms << "ms"
                  << " | " << (ok ? "PASS (UNSAT)" : "FAIL") << "\n";
    }

    // Equivalent muxes are built with their product terms in opposite orders.
    {
        int nvars = 5;
        std::vector<std::vector<Lit>> cls;
        auto mk_and = [&](Lit a, Lit b) {
            int y = ++nvars;
            cls.push_back({-y, a});
            cls.push_back({-y, b});
            cls.push_back({y, -a, -b});
            return y;
        };
        auto mk_or = [&](Lit a, Lit b) { return -mk_and(-a, -b); };

        Lit m1 = mk_or(mk_and(1, 2), mk_and(-1, 3));
        Lit m2 = mk_or(mk_and(-1, 3), mk_and(1, 2));

        AnyWidthGuardedSweeper sw(nvars);
        bool built = sw.build_from_cnf(cls);
        bool swept = built && sw.sweep();
        bool ok = swept && (sw.find(m1) == sw.find(m2));
        if (ok) passed++;

        std::cout << "[4/4] MUX3-Polarity-Strash     : vars=" << nvars
                  << " | eq=(" << sw.find(m1) << " == " << sw.find(m2) << ")"
                  << " | " << (ok ? "PASS" : "FAIL") << "\n";
    }

    std::cout << "\nSummary: " << passed << "/" << total << " tests passed.\n";
    return (passed == total) ? 0 : 1;
}
