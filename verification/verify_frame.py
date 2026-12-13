"""Verify the order-32 frame using only integer arithmetic and Python 3.

Discovery. Start with the symmetric order-32 Walsh matrix. Conjugate by
reflections I - ww^T/2 for signed four-coordinate vectors w, retaining
symmetric Hadamard matrices. In one such matrix greedily pack disjoint
rectangles I x J and their transposes, where I and J are disjoint,
|I||J| = 32 and the entries on I x J have rank one. Put the entries on
I x J in D and the unused entries in P. The search used a Boolean solver
to screen candidates. The certificate below needs neither the search nor
the solver.

Each character records one matrix entry. '+' and '-' give P = +1 or -1,
'A' and 'a' give D = +1 or -1, and '.' means both are zero.
"""

FRAME = """
+++A.+-..A+.Aa+++..-++A+aA++A..+
++-...+-+-...+--+-.--..+-..++.+-
+--a..+aA+..a+--AA.aAa.aa.aaA.aA
.a.+A..AAa.A+aa.+aa+A--+A--AAaa+
AAA.-.aaAA.+.aaaA++A-..aA..+a--a
+aAaa+aAAa+aaAa++aAaa+aAAa+aaAa+
-++a..-aA-..a-++AA.aAa.aa.aaA.aA
A-.....-+a...a+aa-.--..-a..+a.+A
A+.....+-a...a-aa+.++..+a..-a.-A
.-+...-..+...++.-..-+.+-++.+-..+
+AaaA+Aaaa+AaAA++AaAA+aaAa+AaaA+
AaA.+.aAaa.-.AAaA--A+..aa..-A++a
.A.+a..aaA.a+AA.+AA+a--+a--aaAA+
.++...-..+...+-.-..++.-+--.++..+
+--...++-+...-+-++.-+..++..--.--
+--A.++..A+.Aa-++..+-+A-aA+-A..+
++.+.+...-+.+-++-..-----+---+..-
A-..+..-+a.-.a+aa+-+-..+a..+a+-A
AAA.+.aaAA.-.aaaA--A+..aA..-a++a
--.+...-+-..++-+-+.+++.--.+--.--
+-..-..-++.+.++---+++..++..-+-++
+a.-a+.aaa+a-aa+-AA+A-++A+-AAAA-
.Aa-a.AAA+.a--A.-aAAA+-a--+A+Aa-
++.+...-+-..+++--+.-++.++.+-+.--
.-.......+...-+.+..-+.-+--.+-..-
.aA-A.aaa+.A--a.-Aaaa+-A--+a+aA-
+A.-A+.AAA+A-AA+-aa+a-++a+-aaaa-
++..+..+-+.-.+---+---..-+..+++-+
.+.......-...+-.+..-+.++-+.+-..-
AaA.-.aAaa.+.AAaA++A-..aa..+A--a
A+..-..+-a.+.a-aa-+-+..-a..-a-+A
+-.+.+...++.++-+-..-+------+-..-
""".split()


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def multiply(left, right):
    cols = list(zip(*right))
    return [[sum(a*b for a, b in zip(row, col)) for col in cols]
            for row in left]


def signed_sums(weights):
    partial = {0}
    for w in weights:
        partial = {s + t for s in partial for t in (w, -w)}
    return partial


def construct():
    """Rebuild the sign arrays from the short formula in the paper."""
    indices = range(32)
    matrix = [[(-1)**((i & j).bit_count()) for j in indices] for i in indices]
    for support, signs in [
        ((1, 14, 18, 29), (1, -1, -1, 1)),
        ((2, 9, 23, 28), (1, -1, -1, 1)),
        ((16, 21, 26, 31), (1, 1, -1, -1)),
        ((6, 13, 19, 24), (1, 1, 1, 1)),
    ]:
        w = [0]*32
        for i, sign in zip(support, signs):
            w[i] = sign
        twice = [[2*(i == j) - w[i]*w[j] for j in indices] for i in indices]
        scaled = multiply(multiply(twice, matrix), twice)
        check(all(abs(v) == 4 for row in scaled for v in row), 'invalid reflection')
        matrix = [[v//4 for v in row] for row in scaled]

    D = [[0]*32 for _ in indices]
    for rows, reference in [
        ((2, 6), 3), ((11, 29), 0), ((21, 26), 1),
        ((0, 5, 10, 15), 3), ((22, 25), 1), ((3, 12), 1),
        ((7, 8, 17, 30), 0), ((4, 18), 0), ((5, 10), 1),
    ]:
        cols = [j for j in indices if len({matrix[i][j]*matrix[i][reference]
                                           for i in rows}) == 1]
        check(len(cols)*len(rows) == 32 and set(rows).isdisjoint(cols),
              'invalid rectangle')
        for i in rows:
            for j in cols:
                check(D[i][j] == D[j][i] == 0, 'overlap')
                D[i][j] = matrix[i][j]
    P = [[matrix[i][j]-D[i][j]-D[j][i] for j in indices] for i in indices]
    return P, D


def verify_column(x):
    a = x[0]-x[5]
    check(2*x[5] == x[0]+x[15], 'row relation 1')
    check(x[14] == 2*a-x[1]+2*x[2]-x[9]-x[13], 'row relation 2')
    check(2*x[22] == 2*a-2*x[1]+2*x[2]-2*x[3]+2*x[7]-3*x[9]+x[13], 'row relation 3')
    check(x[27]+x[31] == 2*x[2]+x[9]+x[13]+x[16]-x[20], 'row relation 4')
    check(3*x[27] == -4*a+2*x[1]-2*x[3]-4*x[7]+4*x[9]+2*x[13]+2*x[16]
          +2*x[17]-2*x[19]-x[20]-2*x[21], 'row relation 5')


def verify_lean_table():
    """Compare all 1,024 entries with the table in the companion Lean file."""
    from pathlib import Path
    source = Path(__file__).with_name('Frame.lean').read_text(encoding='utf-8')
    table = source.split('def rows : List Nat := [', 1)[1].split(']', 1)[0]
    actual = [int(v, 16) for v in table.split(',')]
    expected = [sum('.+-Aa'.index(v) << (3*j) for j, v in enumerate(row))
                for row in FRAME]
    check(actual == expected, 'Lean and Python tables differ')
    print('Lean table matches the paper and the Python certificate.')


def verify():
    k = 32
    indices = range(k)
    check(len(FRAME) == k and all(len(row) == k and set(row) <= set('+-Aa.')
                                 for row in FRAME), 'invalid frame')
    P = [[(c == '+') - (c == '-') for c in row] for row in FRAME]
    D = [[(c == 'A') - (c == 'a') for c in row] for row in FRAME]
    check(construct() == (P, D), 'paper recipe differs from certificate')
    for col in zip(*P):
        verify_column(col)
    print('Frame reconstruction and five column relations verified.')
    DT = list(zip(*D))
    for i in indices:
        for j in indices:
            check(P[i][j] == P[j][i], 'P is not symmetric')
            check(abs(P[i][j]) + abs(D[i][j]) + abs(DT[i][j]) == 1,
                  'support partition failed')
    zero = [[0]*k for _ in indices]
    for left, right in [(D, D), (P, D), (D, P)]:
        check(multiply(left, right) == zero, 'nonzero product')
    PP = multiply(P, P)
    L, R = multiply(D, DT), multiply(DT, D)
    for i in indices:
        for j in indices:
            check(L[i][j] + R[i][j] + PP[i][j] == k*(i == j),
                  'frame identity failed')
    print('Order 32, support and matrix identities verified.')

    # P^3 = k P by the preceding identities. Thus every x in im P
    # satisfies (P^2 - k I)x = 0. Apply the integer row functional
    # with coefficients 1024^i. A sign solution would make the two
    # halves of the resulting signed sum cancel. Each half's set of
    # possible sums is invariant under negation. Only the implication
    # from the matrix equation to this scalar equation is needed.
    weights = [sum((PP[i][j] - k*(i == j)) * 1024**i for i in indices)
               for j in indices]
    first = signed_sums(weights[:16])
    second = signed_sums(weights[16:])
    check(first.isdisjoint(second), 'sign exclusion failed')
    print('No sign vector lies in im P.')
    print(f'The two signed sum sets have {len(first)} and {len(second)} elements.')


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compare-lean', action='store_true',
                        help='also compare the table in the adjacent Frame.lean')
    args = parser.parse_args()
    verify()
    if args.compare_lean:
        verify_lean_table()
