#!/usr/bin/env python3
"""
Constructive D^-2 V^T V rational rounding for Cycle 11:
Full-Q_4 Opposite-Face Pigeonhole Edge Flag Algebra certificate for pi_e(C_6)
(breaking Chung 1992 / Balogh-Hu-Lidicky-Liu 2014 / Baber 2012 record 0.36577).
"""
import hashlib
import itertools
import json
import os
import time
from fractions import Fraction
import numpy as np


def build_q3_and_q2():
    edges3 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    e2i3 = {e: i for i, e in enumerate(edges3)}
    vautos3 = []
    for mask in range(8):
        for perm in itertools.permutations(range(3)):
            vmp = tuple(sum((1 << i) for i in range(3) if (v >> perm[i]) & 1) ^ mask for v in range(8))
            emp = tuple(e2i3[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges3)
            vautos3.append((vmp, emp))

    c6_masks = set()
    for cyc in itertools.permutations(range(8), 6):
        if cyc[0] != min(cyc) or cyc[1] > cyc[-1]:
            continue
        ok = True
        m = 0
        for i in range(6):
            u, v = cyc[i], cyc[(i + 1) % 6]
            if (u ^ v).bit_count() != 1:
                ok = False
                break
            m |= 1 << e2i3[(min(u, v), max(u, v))]
        if ok:
            c6_masks.add(m)
    c6_masks = sorted(c6_masks)
    valid3_mask = [all((c & fm) != fm for fm in c6_masks) for c in range(4096)]
    valid3 = [c for c in range(4096) if valid3_mask[c]]
    canon3 = [-1] * 4096
    reps3 = []
    for c in valid3:
        if canon3[c] != -1:
            continue
        cid = len(reps3)
        reps3.append(c)
        for _, emp in vautos3:
            nc = 0
            for i in range(12):
                if (c >> i) & 1:
                    nc |= 1 << emp[i]
            canon3[nc] = cid

    edges2 = [(u, v) for u in range(4) for v in range(u + 1, 4) if (u ^ v).bit_count() == 1]
    e2i2 = {e: i for i, e in enumerate(edges2)}
    base_e3 = [e2i3[e] for e in edges2]
    wing_e3 = [e2i3[(u + 4, v + 4)] for u, v in edges2] + [e2i3[(v, v + 4)] for v in range(4)]

    vautos2 = []
    for mask in range(4):
        for perm in itertools.permutations(range(2)):
            vmp = tuple(sum((1 << i) for i in range(2) if (v >> perm[i]) & 1) ^ mask for v in range(4))
            emp2 = tuple(e2i2[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges2)
            wmp = tuple(emp2[i] for i in range(4)) + tuple(4 + vmp[v] for v in range(4))
            vautos2.append((vmp, emp2, wmp))

    q2_reps = []
    q2_seen = set()
    for c in range(16):
        if c in q2_seen:
            continue
        q2_reps.append(c)
        for _, emp2, _ in vautos2:
            nc = sum((1 << emp2[i]) for i in range(4) if (c >> i) & 1)
            q2_seen.add(nc)

    def make_q3_mask(m2, w8):
        c = 0
        for i in range(4):
            if (m2 >> i) & 1:
                c |= 1 << base_e3[i]
        for i in range(8):
            if (w8 >> i) & 1:
                c |= 1 << wing_e3[i]
        return c

    return edges3, e2i3, canon3, reps3, q2_reps, make_q3_mask


def factor_psd_int(Q, D, tol=1e-11):
    Qsym = 0.5 * (Q + Q.T)
    vals, vecs = np.linalg.eigh(Qsym)
    rows = []
    for mu, vec in zip(vals, vecs.T):
        if mu > tol:
            row = [int(round(D * np.sqrt(mu) * float(x))) for x in vec]
            if any(x != 0 for x in row):
                rows.append(row)
    return rows


def main():
    t0 = time.time()
    npz_path = r"C:\Users\lluis\.gemini\antigravity\brain\213144a0-ca09-438a-be25-23a465e6733d\scratch\best_c6_edge_q4.npz"
    data = np.load(npz_path)
    S_flag = [int(x) for x in data["S_flag"].tolist()]
    S_enum = [int(x) for x in data["S_enum"].tolist()]
    u_F_float = data["u_F"]
    S_flag_set = set(S_flag)
    q3_to_sf = {cid: pos for pos, cid in enumerate(S_flag)}

    edges3, e2i3, canon3, reps3, q2_reps, make_q3_mask = build_q3_and_q2()
    D = 10**6
    D2 = D * D

    # Q_3 blocks: (0,1,t=0,nf=2), (1,2,t=0,nf=8), (1,2,t=1,nf=8)
    q3_specs = [(0, 1, 0, 2), (1, 2, 0, 8), (1, 2, 1, 8)]
    q3_blocks = []
    for idx, (s, m, t, nf) in enumerate(q3_specs):
        Q = data[f"Q3_{idx}"]
        assert Q.shape == (nf, nf)
        V = factor_psd_int(Q, D)
        q3_blocks.append({"s": s, "m": m, "type_mask": t, "n_flags": nf, "V": V})

    # Q_2 -> Q_3 full-irrep blocks + exact integer envelope u_F_num!
    q2_blocks = []
    # Initialize u_F_num from float u_F * D^2, then raise greedily to satisfy 2 * G[a,b] <= u[fa] + u[fb] identically!
    u_num = [max(0, int(np.ceil(float(x) * D2))) for x in u_F_float]
    for tid, rep in enumerate(q2_reps):
        key = f"Q2_{tid}"
        if key not in data:
            continue
        Q = data[key]
        wlist = [w for w in range(256) if canon3[make_q3_mask(rep, w)] in S_flag_set]
        nf = len(wlist)
        assert Q.shape == (nf, nf)
        fpos = [q3_to_sf[canon3[make_q3_mask(rep, w)]] for w in wlist]
        V = factor_psd_int(Q, D)
        q2_blocks.append({"tid": tid, "rep_mask": rep, "mode": "full", "n_flags": nf, "V": V})

        # Compute exact G = V^T V and enforce 2 * G[a][b] <= u_num[fa] + u_num[fb]
        V_arr = np.array(V, dtype=object)
        if len(V) > 0:
            # First enforce diagonals: G[a][a] <= u_num[fa]
            for a in range(nf):
                gaa = sum(int(V[k][a]) * int(V[k][a]) for k in range(len(V)))
                if gaa > u_num[fpos[a]]:
                    u_num[fpos[a]] = gaa
            # Next enforce off-diagonals: 2 * G[a][b] <= u_num[fa] + u_num[fb]
            for a in range(nf):
                fa = fpos[a]
                for b in range(a + 1, nf):
                    fb = fpos[b]
                    gab = sum(int(V[k][a]) * int(V[k][b]) for k in range(len(V)))
                    need = 2 * gab - (u_num[fa] + u_num[fb])
                    if need > 0:
                        if fa == fb:
                            u_num[fa] += (need + 1) // 2
                        else:
                            # Split evenly
                            add_a = (need + 1) // 2
                            add_b = need - add_a
                            u_num[fa] += add_a
                            u_num[fb] += add_b

    cert = {
        "name": "pi_e(C_6) Full-Q_4 Opposite-Face Pigeonhole Certificate",
        "forbidden_subgraph": "C_6 (edge-colored Q_n)",
        "D": D,
        "u_F_den": D2,
        "target_bound": [36045, 100000],
        "S_flag": S_flag,
        "S_enum": S_enum,
        "u_F_num": u_num,
        "Q3_blocks": q3_blocks,
        "Q2_blocks": q2_blocks,
    }
    out_path = r"C:\Trabajo\hypercube-edge-c6-q4\certs\cert_pi_e_c6_q4.json"
    raw = (json.dumps(cert, separators=(",", ":")) + "\n").encode("utf-8")
    with open(out_path, "wb") as f:
        f.write(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(f"Saved {out_path} ({len(raw):,} bytes, SHA-256={sha}) in {time.time()-t0:.2f}s")
    print(f"  S_flag={len(S_flag)}, S_enum={len(S_enum)}, Q3_blocks={len(q3_blocks)}, Q2_blocks={len(q2_blocks)}")
    print(f"  u_F range: {min(u_num)/D2:.6f} .. {max(u_num)/D2:.6f}")


if __name__ == "__main__":
    main()
