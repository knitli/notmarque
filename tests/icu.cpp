#include <iostream>
#include <unicode/edits.h>

static_assert(U_ICU_VERSION_MAJOR_NUM == 79 && U_ICU_VERSION_MINOR_NUM == 1);

int main() {
    // Each digit describes one keep or change. Emit the input widths too,
    // so the consumer needs no copy of this alphabet.
    constexpr int source[] = {1, 3, 1, 2, 3, 0, 2, 2};
    constexpr int target[] = {1, 3, 1, 2, 1, 2, 0, 3};
    for (int count = 0, cases = 1; count <= 4; ++count, cases *= 8) {
        for (int id = 0; id < cases; ++id) {
            icu::Edits edits;
            int m = 0, n = 0, digits = id;
            std::cout << count;
            for (int k = 0; k < count; ++k, digits /= 8) {
                int op = digits % 8;
                int x = source[op], y = target[op];
                if (op < 2) {
                    edits.addUnchanged(x);
                } else {
                    edits.addReplace(x, y);
                }
                std::cout << ' ' << (op >= 2) << ' ' << x << ' ' << y;
                m += x;
                n += y;
            }
            UErrorCode status = U_ZERO_ERROR;
            auto fine = edits.getFineIterator();
            for (int i = 0; i <= m; ++i) {
                std::cout << ' ' << fine.destinationIndexFromSourceIndex(i, status);
            }
            for (int j = n; j >= 0; --j) {
                std::cout << ' ' << fine.sourceIndexFromDestinationIndex(j, status);
            }
            auto coarse = edits.getCoarseIterator();
            while (coarse.next(status)) {
                std::cout << ' ' << coarse.sourceIndex() << ' ' << coarse.oldLength()
                          << ' ' << coarse.destinationIndex() << ' ' << coarse.newLength()
                          << ' ' << coarse.replacementIndex() << ' ' << int(coarse.hasChange());
            }
            if (U_FAILURE(status)) return 1;
            std::cout << '\n';
        }
    }
}
