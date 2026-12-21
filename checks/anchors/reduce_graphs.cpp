// Expand rank-four identities for Hermitian Gram matrices of 16 SIC vectors.
// All vertex assignments are summed independently, including coincidences.
// For d directed edges the variable is 5^floor(d/2) times the real part
// of the homomorphism sum for one SIC minus that for a second SIC.
//
// This program reads a dictionary and either determinants or queries from
// stdin. It reconstructs the integer coefficients before rational elimination.
// Build with a C++17 compiler. The Python front end handles compilation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>

namespace {
constexpr int limit = 7;
constexpr int columns = 12395;
constexpr int equations = 11158;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

using Five = std::array<int, 5>;
Five indices(const std::string& word, int n) {
    require(word.size() == 5, "invalid minor size");
    Five out{};
    for (int i = 0; i < 5; ++i) {
        out[i] = word[i] - '0';
        require(out[i] >= 0 && out[i] < n && (i == 0 || out[i - 1] < out[i]),
                "minor indices must be strictly increasing and in range");
    }
    return out;
}

struct Graph {
    int n;
    unsigned char a[limit][limit]{};

    explicit Graph(int size) : n(size) {}

    explicit Graph(const std::string& word) : n(1) {
        require(!word.empty() && word.size() <= limit * limit, "invalid graph size");
        while (n * n < int(word.size())) ++n;
        require(n * n == int(word.size()), "graph must be square");
        for (int i = 0; i < n * n; ++i) {
            require(word[i] >= '0' && word[i] <= '9', "invalid multiplicity");
            a[i / n][i % n] = static_cast<unsigned char>(word[i] - '0');
        }
    }

    int check() const {
        int d = 0;
        for (int i = 0; i < n; ++i) {
            int net = 0;
            for (int j = 0; j < n; ++j) {
                d += a[i][j];
                net += a[i][j] - a[j][i];
            }
            require(net == 0, "unbalanced graph");
        }
        require(d <= 24, "degree exceeds 24");
        return d;
    }

    // Delete v and its incident edges, or contract v onto u.
    Graph remove(int v, int u = -1) const {
        Graph h(n - 1);
        auto index = [=](int i) {
            if (i == v) i = u;
            return i - (i > v);
        };
        for (int i = 0; i < n; ++i) {
            if (index(i) < 0) continue;
            for (int j = 0; j < n; ++j) {
                if (index(j) >= 0) h.a[index(i)][index(j)] += a[i][j];
            }
        }
        return h;
    }

    // Sort vertices by degree, sorted outgoing row and sorted incoming column.
    // Test every ordering within equal classes. Retain the entire matrix as key.
    std::string canonical(bool transpose) const {
        using Signature = std::array<int, 1 + 2 * limit>;
        std::array<Signature, limit> sig{};
        std::array<int, limit> p{};
        auto entry = [&](int i, int j) { return transpose ? a[j][i] : a[i][j]; };
        for (int i = 0; i < n; ++i) {
            p[i] = i;
            for (int j = 0; j < n; ++j) {
                sig[i][0] += entry(i, j);
                sig[i][1 + j] = entry(i, j);
                sig[i][1 + n + j] = entry(j, i);
            }
            auto outgoing = sig[i].begin() + 1;
            std::sort(outgoing, outgoing + n);
            std::sort(outgoing + n, outgoing + 2 * n);
        }
        std::sort(p.begin(), p.begin() + n, [&](int i, int j) {
            return sig[i] == sig[j] ? i < j : sig[i] < sig[j];
        });
        std::string best(n * n, 127);
        for (;;) {
            std::string key;
            key.reserve(n * n);
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) key += char(entry(p[i], p[j]));
            if (key < best) best = key;
            int first = 0;
            while (first < n) {
                int last = first + 1;
                while (last < n && sig[p[first]] == sig[p[last]]) ++last;
                if (std::next_permutation(p.begin() + first, p.begin() + last)) break;
                first = last;
            }
            if (first == n) return best;
        }
    }

    std::string key() const {
        // Transposition conjugates the product, preserving the real part.
        return std::min(canonical(false), canonical(true));
    }
};

using Dictionary = std::unordered_map<std::string, int>;
using Integer = std::int64_t;
using Row = std::map<int, Integer>;

Integer power5(int d) {
    Integer x = 1;
    for (int i = 0; i < d; ++i) x *= 5;
    return x;
}

// Without the degree scaling, a digon split has total coefficient 1.
// Deleting a vertex costs at most 16 in absolute coefficient sum, counting
// both matchings. Nonconstant leaves have at least three vertices.
// Even the loose bound 120 * 16^4 * 5^12 fits in signed 64 bits.
// Every multiplicity stays at most 24 once the input degree is checked.
void reduce(const Dictionary& ids, Graph g, Integer factor, Row& row) {
    int d = g.check();
    // With no loops or opposite edges and minimum outdegree 3, a balanced
    // nonempty graph has at least three vertices and nine edges. All other
    // terminal terms are independent of the SIC and cancel in the difference.
    if (g.n < 3 || d < 9) return;
    int loops = 0;
    for (int i = 0; i < g.n; ++i) {
        loops += g.a[i][i];
        g.a[i][i] = 0;
    }
    factor *= power5(d / 2 - (d - loops) / 2);
    d -= loops;
    if (d < 9) return;

    // |G_ab|^(2q) = 5^(-q) (1 + (5^q - 1) [a = b]).
    for (int i = g.n - 1; i >= 1; --i) {
        for (int j = i - 1; j >= 0; --j) {
            auto q = std::min(g.a[i][j], g.a[j][i]);
            if (q == 0) continue;
            g.a[i][j] -= q;
            g.a[j][i] -= q;
            reduce(ids, g, factor, row);
            reduce(ids, g.remove(i, j), factor * (power5(q) - 1), row);
            return;
        }
    }

    int v = -1, m = 3;
    for (int i = 0; i < g.n; ++i) {
        int out = std::accumulate(g.a[i], g.a[i] + g.n, 0);
        if (out < m) {
            v = i;
            m = out;
        }
    }
    if (m == 3) {
        auto it = ids.find(g.key());
        require(it != ids.end(), "irreducible graph outside the dictionary");
        row[it->second] += factor;
        return;
    }
    if (m == 0) {
        reduce(ids, g.remove(v), 16 * factor, row);
        return;
    }
    // A one-path sum gives 4 G_ab. For two paths the two-design identity
    // gives 4/5 times the sum over both matchings, including repeats.
    int src[2]{}, dst[2]{}, ns = 0, nt = 0;
    for (int i = 0; i < g.n; ++i) {
        for (int k = 0; k < g.a[i][v]; ++k) src[ns++] = i;
        for (int k = 0; k < g.a[v][i]; ++k) dst[nt++] = i;
    }
    require(ns == m && nt == m, "incorrect path count");
    Integer next = (m == 1 && d % 2 == 0 ? 20 : 4) * factor;
    for (int k = 0; k < m; ++k) {
        Graph h = g;
        for (int j = 0; j < m; ++j) ++h.a[src[j]][dst[j]];
        reduce(ids, h.remove(v), next, row);
        std::swap(dst[0], dst[1]);
    }
}

void write_row(const Row& row) {
    for (auto [i, x] : row)
        if (x != 0) std::cout << i << ' ' << x << ' ';
    std::cout << '\n';
}

void rank_rows(const Dictionary& ids) {
    std::string rows, cols, graph;
    for (int i = 0; i < equations; ++i) {
        require(bool(std::cin >> rows >> cols >> graph), "truncated determinant input");
        Graph base(graph);
        Five r = indices(rows, base.n), c = indices(cols, base.n);
        Row row;
        int terms = 0;
        // The determinant vanishes for each assignment of labels because
        // the Gram matrix has rank four. Multiply by a fixed monomial.
        do {
            Graph g = base;
            int sign = 1;
            for (int j = 0; j < 5; ++j) {
                ++g.a[r[j]][c[j]];
                for (int k = 0; k < j; ++k)
                    if (c[k] > c[j]) sign = -sign;
            }
            reduce(ids, g, sign, row);
            ++terms;
        } while (std::next_permutation(c.begin(), c.end()));
        require(terms == 120, "incomplete determinant expansion");
        write_row(row);
    }
    require(!(std::cin >> graph), "trailing determinant data");
}

void run(const std::string& mode) {
    Dictionary ids;
    std::string word;
    for (int id = 1; id <= columns; ++id) {
        require(bool(std::cin >> word), "truncated graph dictionary");
        Graph g(word);
        g.check();
        auto key = g.key();
        require(ids.emplace(key, id).second, "repeated graph orbit");
        for (int i = 0; i < g.n; ++i) {
            require(std::accumulate(g.a[i], g.a[i] + g.n, 0) >= 3, "reducible graph");
            for (int j = 0; j < g.n; ++j)
                require(!g.a[i][j] || !g.a[j][i], "loop or digon in dictionary");
        }
        for (int i = 0; i < g.n * g.n; ++i)
            require(key[i] == word[i] - '0', "noncanonical graph label");
    }
    if (mode == "rank") {
        rank_rows(ids);
    } else {
        require(mode == "query", "unknown mode");
        while (std::cin >> word) {
            Row row;
            reduce(ids, Graph(word), 1, row);
            write_row(row);
        }
    }
    require(std::cin.eof() && !std::cin.bad(), "input failed");
    std::cout.flush();
    require(bool(std::cout), "output failed");
}
}  // namespace

int main(int argc, char** argv) {
    try {
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        require(argc == 2, "expected rank or query");
        run(argv[1]);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "reduce_graphs: " << e.what() << '\n';
        return 1;
    }
}
