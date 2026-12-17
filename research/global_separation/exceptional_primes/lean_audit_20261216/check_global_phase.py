"""Check simultaneous phase matches at binary jumps, with exact modular arithmetic."""
import sys


def multiply(x, y, mask):
    a, b = x
    c, d = y
    return (a*c - b*d) & mask, (a*d + b*c) & mask


def power(x, n, mask):
    result = (1, 0)
    while n:
        if n & 1:
            result = multiply(result, x, mask)
        x = multiply(x, x, mask)
        n //= 2
    return result


def direct(k, n):
    mask = (8 << k) - 1
    x = power((8, 1), n, mask)
    y = power((-4, 7), n, mask)
    return (n + 68*x[0] + 8*y[0] - 2*y[1]) & mask


def scan(limit):
    mask = (4 << limit) - 1
    a = power((8, 1), 4, mask)
    b = power((-4, 7), 4, mask)
    x = y = (1, 0)
    n = 0
    arrival = None
    for k in range(limit):
        step = 4 << k
        if (n + 68*x[0] + 8*y[0] - 2*y[1]) & step:
            if arrival is not None:
                assert direct(k, n) == step
                print("arrival", arrival, "exit", k+1, "index bits", n.bit_length())
                arrival = None
            n += step
            x = multiply(x, a, mask)
            y = multiply(y, b, mask)
            if (n % 240, n % 7, n % 107) == (4, 2, 73):
                arrival = k+1
                assert direct(k, n) == 0
        a = multiply(a, a, mask)
        b = multiply(b, b, mask)
    if arrival is not None:
        print("arrival", arrival, "exit beyond scan")


if __name__ == "__main__":
    scan(int(sys.argv[1]) if len(sys.argv) > 1 else 15000)
