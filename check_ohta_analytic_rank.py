#!/usr/bin/env python3
"""Exact recursive power-series 2D-jet rank verification for Ohta's (arXiv:2612.40437v1)
term G_0(tau, s) = exp(-u * D_0(tau)), u = 1 / |s - p_0|^2,
D_0(tau) = 1 - 2 * eps * tau / (tau^2 + x_0^2).
"""
import numpy as np


def main():
    x0, eps, u0 = 0.7, 0.35, 1.0
    taus = np.linspace(0.25, 3.0, 25)
    for m in [2, 3, 4, 5]:
        pairs = [(a, b) for deg in range(m + 1) for a in range(deg + 1) for b in [deg - a]]
        J = np.zeros((len(taus), len(pairs)))
        for row, tau in enumerate(taus):
            d = np.zeros(m + 1)
            d[0] = 1.0 - 2.0 * eps * tau / (tau * tau + x0 * x0)
            z1 = tau - 1j * x0
            z2 = tau + 1j * x0
            for k in range(1, m + 1):
                d[k] = -eps * (((-1) ** k) * (z1 ** (-(k + 1)) + z2 ** (-(k + 1)))).real
            E = np.zeros((m + 1, m + 1))
            for k in range(1, m + 1):
                E[0, k] = -u0 * d[k]
            for k in range(0, m):
                E[1, k] = -d[k]
            poly = np.zeros((m + 1, m + 1))
            poly[0, 0] = 1.0
            term = np.zeros((m + 1, m + 1))
            term[0, 0] = 1.0
            for n in range(1, m + 1):
                nxt = np.zeros((m + 1, m + 1))
                for a1 in range(m + 1):
                    for b1 in range(m + 1 - a1):
                        if term[a1, b1] == 0.0:
                            continue
                        for a2 in range(2):
                            for b2 in range(m + 1 - a1 - b1 - a2):
                                if E[a2, b2] != 0.0:
                                    nxt[a1 + a2, b1 + b2] += term[a1, b1] * E[a2, b2]
                term = nxt / n
                poly += term
            for col, (a, b) in enumerate(pairs):
                J[row, col] = poly[a, b]
        cn = np.linalg.norm(J, axis=0)
        Jn = J / np.where(cn > 0, cn, 1.0)
        sv = np.linalg.svd(Jn, compute_uv=False)
        bound = m + 5
        rk = int(np.sum(sv > 1e-10 * sv[0]))
        print(f"m={m}: cols={len(pairs):2d} OPE_bound(m+5)={bound} rank(1e-10)={rk:2d} sv_min/sv_max={sv[-1]/sv[0]:.3e}")


if __name__ == "__main__":
    main()
