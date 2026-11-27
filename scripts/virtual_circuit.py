"""Recompute textbook figures 7.21–7.27 from the finite BIPP vacation queue.

Run with Python 3 and NumPy. The CSV goes to standard output. Durations are
in milliseconds. K counts the customer in service. Output rates are per second.
"""
import csv
from functools import lru_cache
import math
import sys

import numpy as np


SERVICE, SETUP, VACATION = 1.1042, 100.0, 20.0


def fixed_period(generator, duration):
    """Return the transition matrix and its time integral by scaling and doubling."""
    norm = duration * np.linalg.norm(generator, ord=np.inf)
    halves = max(0, math.ceil(math.log2(max(1, 2 * norm))))
    step = duration / (2**halves)
    term = np.eye(len(generator))
    transition = term.copy()
    occupation = step * term
    for j in range(1, 40):
        term = (term @ generator) * (step / j)
        transition += term
        occupation += term * (step / (j + 1))
        if np.linalg.norm(term, ord=np.inf) < 1e-18:
            break
    for _ in range(halves):
        occupation += transition @ occupation
        transition = transition @ transition
    return transition, occupation


def batch_law(capacity, mean, family):
    sizes = np.arange(1, capacity + 2)
    if family == "fixed":
        return sizes, (sizes == mean).astype(float)
    q = 1 - 1 / mean
    probabilities = q ** (sizes - 1) / mean
    probabilities[-1] = q**capacity
    return sizes, probabilities


@lru_cache(maxsize=8)
def periods(capacity, mean, family, policy):
    rate = 1 / (mean * SERVICE)
    switch = rate / 8
    sizes, probs = batch_law(capacity, mean, family)
    states = 2 * (capacity + 1)
    generator = np.zeros((states, states))
    lost_group = np.zeros(capacity + 1)
    accepted = np.zeros(capacity + 1)
    for n in range(capacity + 1):
        room = capacity - n
        admits = np.minimum(room, sizes) if policy == "PBAS" else np.where(sizes <= room, sizes, 0)
        lost_group[n] = probs[admits == 0].sum()
        accepted[n] = probs @ admits
        active = 2 * n
        generator[active, active + 1] = generator[active + 1, active] = switch
        np.add.at(generator[active], 2 * (n + admits), rate * probs)
    generator -= np.diag(generator.sum(axis=1))
    unit = np.eye(states)
    busy_end, busy_occ = fixed_period(generator, SERVICE)
    vacation_end = np.linalg.solve(unit - VACATION * generator, unit)[:2]
    setup_end = np.linalg.solve(unit - SETUP * generator, unit)[2:]
    idle_occ = np.linalg.solve(-generator[:2, :2], unit[:2, :2])
    idle_exit = idle_occ @ generator[:2, 2:]
    return (rate, lost_group, accepted, generator, busy_end[2:], busy_occ[2:],
            vacation_end, setup_end, idle_occ, idle_exit)


def solve(capacity, mean, family, policy, timeout):
    (rate, lost_group, accepted, generator, busy_end, busy_occ, vac_end,
     setup_end, idle_occ, idle_exit) = periods(capacity, mean, family, policy)
    close_end, close_occ = fixed_period(generator[:2, :2], timeout)
    close_arrival = close_occ @ generator[:2, 2:]
    # At an empty vacation endpoint, wait in standby for the first admitted batch.
    setup_entry = close_end @ (vac_end[:, 2:] + vac_end[:, :2] @ idle_exit)
    # Embed at a closing or a service start. A service completion removes one.
    kernel = np.zeros_like(generator)
    kernel[:2, 2:] = close_arrival + setup_entry @ setup_end[:, 2:]
    kernel[2:, :-2] = busy_end[:, 2:]
    np.testing.assert_allclose(kernel.sum(axis=1), 1, atol=2e-12, rtol=0)
    system = (np.eye(len(kernel)) - kernel).T.copy()
    system[-1] = 1
    rhs = np.zeros(len(kernel))
    rhs[-1] = 1
    starts = np.linalg.solve(system, rhs)
    np.testing.assert_allclose(starts @ kernel, starts, atol=2e-13, rtol=0)
    if starts.min() < -2e-13:
        raise ArithmeticError("negative embedded probability")
    close, busy = starts[:2], starts[2:]
    vacation = close @ close_end
    setup = close @ setup_entry
    calendar = np.zeros((5, len(kernel)))
    calendar[0, :2] = close @ close_occ
    calendar[1] = VACATION * (vacation @ vac_end)
    calendar[2, :2] = (vacation @ vac_end[:, :2]) @ idle_occ
    calendar[3] = SETUP * (setup @ setup_end)
    calendar[4] = busy @ busy_occ
    clock = calendar.sum()
    calendar /= clock
    active = calendar[:, ::2].sum(axis=0)
    mass = calendar.sum(axis=1)
    served = busy.sum() / clock
    setup_rate = setup.sum() / clock
    np.testing.assert_allclose([active.sum(), rate * (active @ accepted),
                                mass[4] / SERVICE, mass[3] / SETUP],
                               [.5, served, served, setup_rate], atol=3e-12, rtol=1e-11)
    n = np.repeat(np.arange(capacity + 1), 2)
    waiting = (calendar[1] + calendar[3]) @ n + calendar[4] @ np.maximum(n - 1, 0)
    return dict(group_loss=2 * (active @ lost_group),
                customer_loss=2 * (active @ (1 - accepted / mean)),
                mean_wait_ms=waiting / served, setups_per_second=1000 * setup_rate,
                utilization_printed=mass[4] / (mass[0] + mass[1] + mass[4]),
                utilization_with_setup=mass[4] / (mass[0] + mass[1] + mass[3] + mass[4]))


def cases():
    for mean in [1, 3, 5]:
        for policy in ["PBAS", "WBAS"]:
            for timeout in [0, 5, 10, 20, 50, 100, 200, 300, 400, 500]:
                yield "timeout", 50, mean, "geometric", policy, timeout
    for mean in range(1, 11):
        for family in ["fixed", "geometric"]:
            for policy in ["PBAS", "WBAS"]:
                yield "size", 10 * mean, mean, family, policy, 100


def main():
    writer = None
    for sweep, capacity, mean, family, policy, timeout in cases():
        row = dict(sweep=sweep, capacity=capacity, mean_batch=mean, family=family,
                   policy=policy, timeout_ms=timeout)
        metrics = solve(capacity, mean, family, policy, timeout)
        row.update({key: format(value, ".12g") for key, value in metrics.items()})
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)


if __name__ == "__main__":
    main()
