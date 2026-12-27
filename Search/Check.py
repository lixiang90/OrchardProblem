"""Verify the matched words from Enumerate.cpp by exact incidence and sign tests.

SciPy is only used to suggest coefficients. The final test uses Python integers.
"""
from collections import Counter
from itertools import combinations, permutations, combinations_with_replacement
from pathlib import Path
import argparse
from hashlib import sha256
import subprocess


def require(test, message):
    if not test:
        raise ValueError(message)


def sector(word, sign):
    a = [i ^ sign for i in range(18)]
    blocks = []
    for c in word:
        i = ord(c.lower()) - ord("a")
        w = 3 if c.isupper() else 2
        b = a[i:i+w]
        require(0 <= i <= 18-w and all(x//2 < y//2 for x, y in zip(b, b[1:])), "invalid step")
        blocks.append(tuple(b))
        a[i:i+w] = reversed(b)
    return a, blocks


def reconstruct(line, singles):
    key, first, second = line.split()
    a, la = sector(first, 0)
    b, lb = sector(second, 1)
    gap, left = divmod(int(key) % 32, 9)
    require((singles and gap <= 2 and left+gap <= 8) or
            (not singles and int(key) % 32 == 0), "invalid row indices")
    single = {2*left, 2*(left + gap)+1} if singles else set()
    lines = la + lb + [(i, i+1, 18) for i in range(0, 18, 2)] + [(18, 19)]
    y = [0]*18
    rows = []
    i = 0
    while i < 18:
        row = a[i:i+(1 if i in single else 2)]
        for x in row:
            y[x] = len(rows)
        lines.append((*row, 19))
        rows.append(row)
        i += len(row)
    require(b == sum(reversed(rows), []), "incompatible endpoint orders")
    require(all(len(r) == 1 or r[0]//2 < r[1]//2 for r in rows), "invalid row")
    pairs = [tuple(sorted(t)) for l in lines for t in combinations(l, 2)]
    require(len(set(pairs)) == len(pairs) == 190, "incomplete pair partition")
    ordinary = [l for l in lines if len(l) == 2]
    triples = [l for l in lines if len(l) == 3]
    coords = [(i//2, y[i]) for i in range(18)]
    return ordinary, triples, coords


def pappus(lines):
    # Two disjoint triples with all three cross-intersections present.
    third = {(a, b): c for l in lines for a, b, c in permutations(l)}
    for (a, b, c), other in combinations(lines, 2):
        if a in other or b in other or c in other:
            continue
        for x, y, z in permutations(other):
            p = third.get((a, y))
            if p is None or third.get((b, x)) != p:
                continue
            q = third.get((a, z))
            if q is None or third.get((c, x)) != q:
                continue
            r = third.get((b, z))
            if r is None or third.get((c, y)) != r:
                continue
            if len({a,b,c,x,y,z,p,q,r}) == 9 and third.get((p, q)) != r:
                return True
    return False


def equations(lines, coords):
    # Sparse rows. Each monomial (i,j) represents delta X_i times delta Y_j.
    rows = []
    for l in lines:
        if max(l) >= 18:
            continue
        (a, b), (c, d), (e, f) = sorted(coords[i] for i in l)
        require(a < c < e and (b < d < f or b > d > f), "invalid triple")
        row = {(i,j): 1 for i in range(a,c) for j in range(min(d,f), max(d,f))}
        row.update({(i,j): -1 for i in range(c,e) for j in range(min(b,d), max(b,d))})
        rows.append(row)
    return rows


def products(rows, h, kind):
    if kind == "xy":
        return rows
    if kind == "xxy":
        return [{(min(i,k), max(i,k), j): v for (i,j), v in row.items()}
                for k in range(8) for row in rows]
    require(kind == "xyy", "unknown monomial")
    return [{(i, min(j,k), max(j,k)): v for (i,j), v in row.items()}
            for k in range(h) for row in rows]


def positive(rows, weights):
    require(len(weights) == len(rows), "wrong length")
    sums = Counter()
    for w, row in zip(weights, rows):
        if w:
            for monomial, coefficient in row.items():
                sums[monomial] += w * coefficient
    return bool(sums) and min(sums.values()) >= 0 and max(sums.values()) > 0


def find_weights(rows):
    # Optional witness discovery. This function is never used in replay mode.
    import numpy as np
    from scipy.optimize import linprog

    cols = {p: i for i, p in enumerate(sorted(set().union(*rows)))}
    n, d = len(rows), len(cols)
    m = np.zeros((n,d), dtype=np.int64)
    for i, row in enumerate(rows):
        for p, v in row.items():
            m[i,cols[p]] = v
    # Split signed weights into positive and negative parts. Minimising
    # their sum generally yields smaller integer witnesses.
    col = np.hstack((m.T, -m.T))
    r = linprog(np.ones(2*n), A_ub=-col, b_ub=np.zeros(d),
                A_eq=col.sum(axis=0)[None,:], b_eq=[1], method="highs-ds")
    if not r.success:
        return None
    signed = r.x[:n] - r.x[n:]
    v = signed / min(abs(x) for x in signed if abs(x)>1e-8)
    for k in range(1, 1001):
        c = [int(round(x)) for x in v*k]
        if max(map(abs,c))*n < 2**62:
            quick = np.array(c, dtype=np.int64) @ m
            if quick.min()<0 or quick.max()==0:
                continue
        if positive(rows, c):
            return c
    return None


CASES = ("quad","59a","59b","58a","58b","58c","s3","s4","s5","s6")
HERE = Path(__file__).resolve().parent


def check(case, data, discover):
    lines = data.splitlines()
    require(lines == sorted(lines), "unrecognised search order")
    digest = sha256("".join(s+"\n" for s in lines).encode("ascii")).hexdigest()
    header = f"{case} {len(lines)} {digest}"
    path = HERE / "certificates" / (case+".txt")
    proofs = [header]
    if not discover:
        entries = iter(path.read_text(encoding="ascii").splitlines())
        require(next(entries) == header, "search output differs from recorded run")
    stat = Counter()
    for i, line in enumerate(lines):
        singles = case.startswith("s")
        edges, triples, coords = reconstruct(line, singles)
        require(len(triples) == (59 if case.startswith("59") else 58), "wrong line count")
        if singles:
            degree = Counter(p for edge in edges for p in edge)
            if any(degree[x] == degree[y] == 1 for x, y in edges):
                stat["clean"] += 1
                continue
        if not case.startswith("59") and pappus(triples):
            stat["Pappus"] += 1
            continue
        rows = equations(triples, coords)
        h = max(y for _,y in coords)
        if discover:
            for kind in ("xy","xxy","xyy"):
                weights = find_weights(products(rows, h, kind))
                if weights is not None:
                    break
            else:
                raise ValueError(f"unresolved {case} row {i}: {line}")
            proofs.append(f"{i} {kind} " + " ".join(map(str,weights)))
        else:
            number, kind, *values = next(entries).split()
            require(int(number) == i, "wrong certificate index")
            weights = list(map(int,values))
        require(positive(products(rows, h, kind),weights), "invalid sign certificate")
        stat[kind] += 1
    if discover:
        path.parent.mkdir(exist_ok=True)
        path.write_text("\n".join(proofs)+"\n",encoding="ascii",newline="\n")
    else:
        require(next(entries,None) is None, "unused certificate")
    print(header, dict(sorted(stat.items())), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--exe", type=Path, help="path to the compiled enumerator")
    group.add_argument("--dir", type=Path, help="use stored <case>.txt enumerator outputs")
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--discover", action="store_true", help="regenerate sign certificates")
    parser.add_argument("cases", nargs="*", help="default: all ten cases")
    args = parser.parse_args()
    for case in args.cases or CASES:
        require(case in CASES, "unknown case")
        if args.exe:
            data = subprocess.check_output([str(args.exe.resolve()), case, str(args.threads)],
                                           text=True, encoding="ascii")
        else:
            data = (args.dir / (case+".txt")).read_text(encoding="ascii")
        check(case, data, args.discover)


if __name__ == "__main__":
    main()
