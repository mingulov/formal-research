"""Direct unordered enumeration of the thin-layer host for K3."""
from fractions import Fraction
from itertools import combinations, product


def main():
    for n in (0, 1, 3, 7, 15, 31):
        # There are 3 vertices of F and one padding option.
        V = list(product(range(2), range(4), range(n+1)))
        edges = {frozenset((a,b)) for a,b in combinations(V,2)
                 if a[0] != b[0] or a[2] == b[2] == 0}
        density = Fraction(2*len(edges), len(V)**2)
        triangles = 0
        for a,b,c in combinations(V,3):
            if all(frozenset(e) in edges for e in ((a,b), (b,c), (a,c))):
                assert min(a[2], b[2], c[2]) == 0
                triangles += 1
        hom = Fraction(6*triangles, len(V)**3)
        assert Fraction(1,4) <= density < 1 and 0 < hom <= Fraction(3,n+1)
        assert triangles == 8 + 48*(n+1)
        print(n, len(V), "vertices; edge", density, "triangle", hom)


if __name__ == "__main__":
    main()
