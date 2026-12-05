#!/usr/bin/env python3
"""Exhaustively compare three boundary computations for the encodeNat code.

This is finite testing, not a proof.  For every bit string through the chosen
length, it compares every prefix endpoint.  An invalid later suffix must not
erase an earlier valid boundary, while an invalid prefix must not regain a
boundary after a spurious state reset.
"""

from itertools import product


def direct_boundaries(word: str) -> list[bool]:
    """Greedily parse canonical codewords and mark the reached endpoints."""
    result = [False] * (len(word) + 1)
    result[0] = True
    p = 0
    while p < len(word):
        if word[p] == "0":
            p += 1
            result[p] = True
            continue

        z = word.find("0", p)
        if z < 0:
            break
        k = z - p
        q = p + 2 * k + 1
        if q > len(word) or word[q - 1] != "1":
            break
        p = q
        result[p] = True
    return result


def signed_state_boundaries(word: str) -> list[bool]:
    """Use the per-bit signed decoder, retaining a sticky invalidity flag."""
    result = [False] * (len(word) + 1)
    result[0] = True
    state = 0
    valid = True
    for endpoint, bit in enumerate(word, start=1):
        if bit == "1":
            state += 1
        elif state >= 0:
            state = -state
        else:
            if state == -1:
                valid = False
            state += 1
        result[endpoint] = valid and state == 0
    return result


def run_fold_boundaries(word: str) -> list[bool]:
    """Use run lengths and the absolute-difference fold, not per-bit state."""
    result = [False] * (len(word) + 1)
    result[0] = True

    # At the start of each ones-run, t is the remaining payload length.
    t = 0
    valid = True
    run_start = 0
    while run_start < len(word):
        zero = word.find("0", run_start)
        run_end = len(word) if zero < 0 else zero
        run_length = run_end - run_start

        # During the run, state = ell - t, so at most one endpoint is zero.
        if valid and t <= run_length:
            result[run_start + t] = True

        if zero < 0:
            break

        # At the zero, state before the transition is run_length - t.
        if t == run_length + 1:
            valid = False
        even_weight = 2 * (run_length + 1)
        odd_state = abs((2 * t + 1) - even_weight)
        assert odd_state > 0 and odd_state % 2 == 1
        t = (odd_state - 1) // 2

        endpoint = zero + 1
        result[endpoint] = valid and t == 0
        run_start = endpoint

    return result


def fold(start: int, weights: tuple[int, ...]) -> int:
    value = start
    for weight in weights:
        value = abs(value - weight)
    return value


def check(max_length: int = 14) -> tuple[int, int]:
    strings_checked = 0
    endpoints_checked = 0
    for length in range(max_length + 1):
        for bits in product("01", repeat=length):
            word = "".join(bits)
            direct = direct_boundaries(word)
            signed = signed_state_boundaries(word)
            folded = run_fold_boundaries(word)
            assert signed == direct, ("signed", word, direct, signed)
            assert folded == direct, ("folded", word, direct, folded)
            strings_checked += 1
            endpoints_checked += length + 1

    # Ordered folds cannot be replaced by a commutative aggregate.
    assert fold(1, (2, 100)) == 99
    assert fold(1, (100, 2)) == 97
    return strings_checked, endpoints_checked


if __name__ == "__main__":
    strings, endpoints = check()
    print(f"checked {strings} strings and {endpoints} prefix endpoints")
    print("order regression: fold(1; 2,100)=99, fold(1; 100,2)=97")
