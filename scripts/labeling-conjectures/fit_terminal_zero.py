#!/usr/bin/env -S uv run --no-project --with pysr==2.7.3
"""Reproduce the optional small symbolic fit in graceful-terminal-zero.md.

This uses PySR's Julia backend. The proof and all checks run without PySR.
"""

import numpy as np
from pysr import PySRRegressor


# Small examples, with the largest observed q for t = 0, 1, ... leaves.
# e is 1 for even p, and D is the requested final outside rank.
DATA = [
    (1, 1, [2, 3, 6, 15]),
    (1, 2, [3, 6, 15]),
    (1, 3, [4, 9]),
    (0, 1, [1, 2, 5, 14]),
    (0, 2, [2, 5, 14]),
    (0, 3, [3, 8, 23]),
]


def fit():
    training = []
    held_out = []
    for e, _, boundary in DATA:
        for t in range(1, len(boundary)):
            rows = held_out if t == 3 else training
            rows.append([boundary[t-1], e, boundary[t]])

    train = np.asarray(training, dtype=np.float64)
    test = np.asarray(held_out, dtype=np.float64)
    model = PySRRegressor(
        niterations=20, ncycles_per_iteration=80, populations=5,
        population_size=35, maxsize=11, binary_operators=["+", "-", "*"],
        precision=64, model_selection="accuracy", random_state=53,
        parallelism="serial", deterministic=True, verbosity=0, progress=False,
        temp_equation_file=True, early_stop_condition=1e-15,
        timeout_in_seconds=20,
    )
    model.fit(train[:, :2], train[:, 2], variable_names=["prev", "even"])
    print(model.equations_[["equation", "loss", "complexity"]].to_string(
        index=False))
    print("Predicted", model.predict(test[:, :2]), "observed", test[:, 2])


if __name__ == "__main__":
    fit()
