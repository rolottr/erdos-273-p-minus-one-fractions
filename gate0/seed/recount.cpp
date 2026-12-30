#include <algorithm>
#include <iostream>
#include <string>

// Enumerate all translations after normalizing 4,6,16,18. Include redundant classes.
struct Bounds {
    int total = 720;
    int worst = 360;
};

Bounds test(int a6) {
    Bounds best;
    const int d[] = {2, 6, 8, 12, 36, 48};
    for (int a16 = 0; a16 < 4; ++a16)
    for (int a18 = 0; a18 < 6; ++a18)
    for (int a12 = 0; a12 < 12; ++a12)
    for (int a36 = 0; a36 < 36; ++a36) {
        int base[144], n = 0;
        for (int x = 0; x < 144; ++x)
            if (x%4 && x%6 != a6 && x%12 != a12 && x%16 != a16 && x%18 != a18 && x%36 != a36)
                base[n++] = x;
        for (int a72 = 0; a72 < 72; ++a72) {
            int freq[6][48] = {}, gain[6][2] = {}, left[2] = {};
            for (int i = 0; i < n; ++i) {
                int x = base[i];
                if (x%72 == a72) continue;
                left[x%2] += 5;
                for (int j = 0; j < 6; ++j) {
                    int &g = gain[j][x%2];
                    g = std::max(g, ++freq[j][x%d[j]]);
                }
            }
            int gaps = left[0] + left[1];
            for (auto &g : gain) gaps -= std::max(g[0], g[1]);
            best.total = std::min(best.total, gaps);
            if (gaps >= 2 * best.worst) continue;
            for (int mask = 0; mask < 64; ++mask) {
                int rem[] = {left[0], left[1]};
                for (int j = 0; j < 6; ++j) {
                    int target = (mask >> j) & 1;
                    rem[target] -= gain[j][target];
                }
                best.worst = std::min(best.worst, std::max(rem[0], rem[1]));
            }
        }
    }
    return best;
}

int main(int argc, char **argv) {
    Bounds a = test(0), b = test(1);
    if (argc > 1 && std::string(argv[1]) == "--self-test") {
        int cap = argc > 2 && std::string(argv[2]) == "fault" ? 167 : 168;
        if (b.total > cap) {
            std::cerr << "VIOLATION: lower bound exceeds cap " << cap << '\n';
            return 10;
        }
        std::cout << "CONTROL_OK\n";
        return 0;
    }
    std::cout << "bounds " << a.total << " " << a.worst << " " << b.total << " " << b.worst << '\n';
}
