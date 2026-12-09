"""Exact checks accompanying the compression theorem and its channel example."""

import sympy as sp


IDENTITY = sp.eye(2)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
UNITS = (IDENTITY, *(sp.I * matrix for matrix in PAULI))


def check_pauli_average():
    for row in range(2):
        for column in range(2):
            matrix_unit = sp.zeros(2)
            matrix_unit[row, column] = 1
            total = sum((u * matrix_unit * u.H for u in UNITS), sp.zeros(2))
            assert total == 2 * matrix_unit.trace() * IDENTITY


def check_four_level_channel():
    zero, one = IDENTITY[:, 0], IDENTITY[:, 1]
    records = (zero, one, (zero + one) / sp.sqrt(2), (zero + sp.I * one) / sp.sqrt(2))
    kraus = [sp.diag(*(record[b] for record in records)) for b in range(2)]
    assert sum((op.H * op for op in kraus), sp.zeros(4)) == sp.eye(4)

    products = [a.H * b for a in kraus for b in kraus]
    diagonals = [product.diagonal().T for product in products]
    assert sp.Matrix.hstack(*diagonals).rank() == 4


def real_coordinates(matrix):
    return sp.Matrix([sp.re(x) for x in matrix] + [sp.im(x) for x in matrix])


def check_stationary_curvature():
    # The third off-diagonal block enforces the stationarity equation.
    first = sp.Matrix([[1, sp.I], [2, 0], [1 - sp.I, 1]])
    second = sp.Matrix([[0, 1], [sp.I, 1 - sp.I], [1, 2]])
    third = -(first * PAULI[0] + second * PAULI[1]) * PAULI[2]
    blocks = (first, second, third)
    assert sum((r * k for r, k in zip(blocks, PAULI)), sp.zeros(3, 2)) == sp.zeros(3, 2)
    lower_blocks = (sp.diag(1, 2, -1), sp.diag(2, -1, 0), sp.diag(-2, 1, 3))

    columns = [real_coordinates(-sp.I * block * u) for block in blocks for u in UNITS]
    vector = sp.Matrix.hstack(*columns).T.nullspace()[0]
    w = sp.Matrix(3, 2, [vector[j] + sp.I * vector[j + 6] for j in range(6)])
    norm_squared = sp.trace(w.H * w)
    loss_at_zero = sum(sp.trace(k * k) for k in PAULI)
    t = sp.symbols("t", real=True)
    total_curvature = 0

    for unit in UNITS:
        direction = w * unit
        gram = IDENTITY + t**2 * direction.H * direction
        loss = 0
        for k, r, d in zip(PAULI, blocks, lower_blocks):
            linear = direction.H * r + r.H * direction
            assert (linear - linear.trace() * IDENTITY / 2).applyfunc(sp.simplify) == sp.zeros(2)
            # This matrix is similar to the normalized compression, so their
            # traces and squared traces agree without a symbolic square root.
            compression = gram.inv() * (k + t * linear + t**2 * direction.H * d * direction)
            loss += sp.trace(compression**2) - compression.trace()**2 / 2
        total_curvature += sp.diff(loss, t, 2).subs(t, 0).simplify()

    assert sp.simplify(total_curvature + 8 * loss_at_zero * norm_squared) == 0


if __name__ == "__main__":
    check_pauli_average()
    check_four_level_channel()
    check_stationary_curvature()
    print("Pauli average, four-level channel, and stationary curvature checks passed.")
