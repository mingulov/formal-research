"""Direct HGT order-six checks in the newly covered straddling domain.

Finite NumPy controls. No optimization, no use of Lean proof machinery.
The random inputs are strictly positive. The Petz picture is evaluated
independently on the full CNOT, not inferred from the XOR result.
"""

import numpy as np

from check_petz import cq, cnot, down, up, untilt
from check_petz_region import L, diagonal_down, doubled, endpoints, qubit, recover
from check_renyi_four import xor


def draw(rng, petz, fair, low):
    for _ in range(5000):
        prior = .5 if fair else rng.uniform(.11, .89)
        u = rng.uniform(.02, 1.53)
        c, s = np.cos(u), np.sin(u) * np.exp(1j*rng.uniform(0., 2*np.pi))
        U = np.array([[c, -s.conjugate()], [s, c]])
        if petz:
            a, b = 10.**rng.uniform(-5.1, -3.4, 2) if low else rng.uniform(.0015, .005, 2)
            u = rng.uniform(.04, .31)
            s = np.sin(u)*np.exp(1j*rng.uniform(0., 2*np.pi))
            U = np.array([[np.cos(u), -s.conjugate()], [s, np.cos(u)]])
            b = 1-b
        else:
            a, b = rng.uniform(.018, .982, 2)
        pair = prior*np.diag([a, 1-a]), (1-prior)*U@np.diag([b, 1-b])@U.conj().T
        entropy = up(cq(*pair), 6) if petz else down(pair, 6)
        if (entropy < L/2) != low:
            continue
        direct = untilt(pair, 6) if petz else pair
        p, q = direct
        if min(np.linalg.norm(p@q-q@p), doubled(p, q)) < 1e-8:
            continue
        return pair, entropy
    raise AssertionError('missing domain')


def targets(rng, petz, fair):
    count = [0, 0]
    gaps, errors = [], []
    for i in range(100):
        p, H = draw(rng, petz, fair, i % 2 == 0)
        q, G = draw(rng, petz, fair, i % 2 == 1)
        assert min(np.linalg.eigvalsh(A)[0] for A in (*p, *q)) > 1e-7
        assert min(H,G)<L/2<max(H,G)
        phase = H+G>L
        count[int(phase)] += 1
        _, _, lower, upper = endpoints(H, G, 6, phase)
        if petz:
            joint = cnot(p, q)
            assert np.linalg.eigvalsh(joint)[0] > 1e-11
            J = up(joint, 6)
            a, b = untilt(p, 6), untilt(q, 6)
            assert abs(H+G-J-down(xor(a,b), 6)) < 1e-9
        else:
            J = H+G-down(xor(p,q), 6)
        assert lower < J < upper
        gaps.append(upper-J)
        errors.append(recover(H, G, J, 6, phase))
    assert min(count) > 0
    print('Petz' if petz else 'XOR', 'fair' if fair else 'biased',
          'branches', count, 'min slack', min(gaps), 'max recovery error', max(errors))


def seam():
    penalties = []
    for r in [.17, .24, .33, .45, .55, .67, .76, .83]:
        H, G = r*L, (1-r)*L
        pairs = []
        for phase in (False, True):
            a, b, _, J = endpoints(H, G, 6, phase)
            p, q = qubit(a, 6, phase, False), qubit(b, 6, phase, False)
            assert abs(diagonal_down(xor(p,q), 6) - (L-J)) < 1e-12
            pairs.append((p,q,J))
        assert abs(pairs[0][2]-pairs[1][2]) < 1e-13
        p, q, J = pairs[0][0], pairs[1][1], pairs[0][2]
        penalties.append(diagonal_down(xor(p,q),6)-(L-J))
    assert min(penalties)>1e-6
    print('8 noncentral seam tests, min cost of mixing minimizing types:', min(penalties))


if __name__ == '__main__':
    rng = np.random.default_rng(2026121511)
    for petz in (False, True):
        for fair in (False, True):
            targets(rng, petz, fair)
    seam()
