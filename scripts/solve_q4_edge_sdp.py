import itertools, time
import numpy as np
import cvxpy as cp

t0 = time.time()
edges3 = [(u, v) for u in range(8) for v in range(u+1, 8) if (u^v).bit_count() == 1]
e2i3 = {e: i for i, e in enumerate(edges3)}
vautos3 = []
for mask in range(8):
    for perm in itertools.permutations(range(3)):
        vmp = tuple(sum((1<<i) for i in range(3) if (v>>perm[i])&1) ^ mask for v in range(8))
        emp = tuple(e2i3[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges3)
        vautos3.append((vmp, emp))

c6_masks = set()
for cyc in itertools.permutations(range(8), 6):
    if cyc[0] != min(cyc) or cyc[1] > cyc[-1]: continue
    ok = True; m = 0
    for i in range(6):
        u, v = cyc[i], cyc[(i+1)%6]
        if (u^v).bit_count() != 1: ok = False; break
        m |= 1 << e2i3[(min(u,v), max(u,v))]
    if ok: c6_masks.add(m)
c6_masks = sorted(c6_masks)
valid3_mask = np.array([all((c & fm) != fm for fm in c6_masks) for c in range(4096)], dtype=bool)
valid3 = [c for c in range(4096) if valid3_mask[c]]
canon3 = np.full(4096, -1, dtype=np.int32)
reps3 = []; stabs3_ve = []
for c in valid3:
    if canon3[c] != -1: continue
    cid = len(reps3); reps3.append(c); st = []
    for vmp, emp in vautos3:
        nc = 0
        for i in range(12):
            if (c >> i) & 1: nc |= 1 << emp[i]
        canon3[nc] = cid
        if nc == c: st.append((vmp, emp))
    stabs3_ve.append(st)
n_q3 = len(reps3)
dens3 = np.array([c.bit_count()/12.0 for c in reps3])

# Build Q_3 blocks (0,1), (1,2)
q3_blocks = []
for s, m in [(0, 1), (1, 2)]:
    es = [(u, v) for u in range(1<<s) for v in range(u+1, 1<<s) if (u^v).bit_count()==1]
    em = [(u, v) for u in range(1<<m) for v in range(u+1, 1<<m) if (u^v).bit_count()==1]
    type_reps = list(range(1 << len(es)))
    theta_list = []
    for v0 in range(8):
        for sc in itertools.permutations(range(3), s):
            rem = [c for c in range(3) if c not in sc]; ab = []
            for Ac in itertools.combinations(rem, m-s):
                rem2 = [c for c in rem if c not in Ac]
                for Bc in itertools.combinations(rem2, m-s):
                    cA, cB = list(sc)+list(Ac), list(sc)+list(Bc)
                    vA = [v0 ^ sum((1<<cA[j]) for j in range(m) if (b>>j)&1) for b in range(1<<m)]
                    vB = [v0 ^ sum((1<<cB[j]) for j in range(m) if (b>>j)&1) for b in range(1<<m)]
                    eA = tuple(e2i3[(min(vA[u],vA[v]), max(vA[u],vA[v]))] for u,v in em)
                    eB = tuple(e2i3[(min(vB[u],vB[v]), max(vB[u],vB[v]))] for u,v in em)
                    ab.append((eA, eB))
            vs = [v0 ^ sum((1<<sc[j]) for j in range(s) if (b>>j)&1) for b in range(1<<s)]
            es_emb = tuple(e2i3[(min(vs[u],vs[v]), max(vs[u],vs[v]))] for u,v in es)
            theta_list.append((es_emb, ab))
    denom = float(len(theta_list)*len(theta_list[0][1]))
    es_in_em = [em.index(e) for e in es]
    for t in type_reps:
        flags = [c for c in range(1<<len(em)) if sum((1<<j) for j,ei in enumerate(es_in_em) if (c>>ei)&1) == t]
        f2i = {c: i for i, c in enumerate(flags)}; nf = len(flags)
        M = np.zeros((n_q3, nf, nf))
        for hid, Hc in enumerate(reps3):
            for es_emb, ab in theta_list:
                sv = sum((1<<j) for j,ei in enumerate(es_emb) if (Hc>>ei)&1)
                if sv != t: continue
                for eA, eB in ab:
                    ca = sum((1<<j) for j,ei in enumerate(eA) if (Hc>>ei)&1)
                    cb = sum((1<<j) for j,ei in enumerate(eB) if (Hc>>ei)&1)
                    M[hid, f2i[ca], f2i[cb]] += 1.0
        q3_blocks.append((s, m, t, nf, (0.5*(M+np.transpose(M,(0,2,1)))/denom).reshape(n_q3, nf*nf)))

# Solve Q_3 baseline
lam3 = cp.Variable()
Q3_v = [cp.Variable((nf, nf), PSD=True) for _,_,_,nf,_ in q3_blocks]
e3 = dens3.copy()
for (_,_,_,nf,Mf), Q in zip(q3_blocks, Q3_v): e3 = e3 + Mf @ cp.vec(Q, order="C")
cp.Problem(cp.Minimize(lam3), [e3 <= lam3]).solve(solver=cp.CLARABEL, verbose=False)
v3 = dens3.copy()
for (_,_,_,nf,Mf), Q in zip(q3_blocks, Q3_v): v3 += Mf @ Q.value.reshape(-1)
order3 = np.argsort(lam3.value - v3)

edges2 = [(u, v) for u in range(4) for v in range(u+1, 4) if (u^v).bit_count() == 1]
e2i2 = {e: i for i, e in enumerate(edges2)}
base_e3 = [e2i3[e] for e in edges2]
wing_e3 = [e2i3[(u+4, v+4)] for u, v in edges2] + [e2i3[(v, v+4)] for v in range(4)]

vautos2 = []
for mask in range(4):
    for perm in itertools.permutations(range(2)):
        vmp = tuple(sum((1<<i) for i in range(2) if (v>>perm[i])&1) ^ mask for v in range(4))
        emp2 = tuple(e2i2[(min(vmp[u], vmp[v]), max(vmp[u], vmp[v]))] for u, v in edges2)
        wmp = tuple(emp2[i] for i in range(4)) + tuple(4 + vmp[v] for v in range(4))
        vautos2.append((vmp, emp2, wmp))

q2_reps = []; q2_to_rep = [None]*16; q2_stabs = []
for c in range(16):
    if q2_to_rep[c] is not None: continue
    tid = len(q2_reps); q2_reps.append(c); st = []
    for vmp, emp2, wmp in vautos2:
        nc = sum((1 << emp2[i]) for i in range(4) if (c >> i) & 1)
        if nc == c: st.append(wmp)
        if q2_to_rep[nc] is None:
            inv_w = [0]*8
            for i in range(8): inv_w[wmp[i]] = i
            q2_to_rep[nc] = (tid, tuple(inv_w))
    q2_stabs.append(st)

def make_q3_mask(m2, w8):
    c = 0
    for i in range(4):
        if (m2 >> i) & 1: c |= 1 << base_e3[i]
    for i in range(8):
        if (w8 >> i) & 1: c |= 1 << wing_e3[i]
    return c

cross_q3_maps = []
for c_fix in range(3):
    rem = [c for c in range(3) if c != c_fix] + [3]
    for b_fix in (0, 1):
        base = b_fix << c_fix
        verts = [base | sum((1<<rem[j]) for j in range(3) if (x>>j)&1) for x in range(8)]
        em = []
        for idx3, (u, v) in enumerate(edges3):
            vu, vv = verts[u], verts[v]
            if vu > vv: vu, vv = vv, vu
            if vv < 8: em.append((idx3, 0, e2i3[(vu, vv)]))
            elif vu >= 8: em.append((idx3, 1, e2i3[(vu-8, vv-8)]))
            else: em.append((idx3, 2, vu))
        cross_q3_maps.append(em)

cf_bot = [[0]*4096 for _ in range(6)]
cf_top = [[0]*4096 for _ in range(6)]
cf_mat = [[0]*256 for _ in range(6)]
for fi, em in enumerate(cross_q3_maps):
    for c in range(4096):
        mb = 0; mt = 0
        for idx3, st, sb in em:
            if st == 0 and (c >> sb) & 1: mb |= 1 << idx3
            elif st == 1 and (c >> sb) & 1: mt |= 1 << idx3
        cf_bot[fi][c] = mb; cf_top[fi][c] = mt
    for m in range(256):
        mm = 0
        for idx3, st, sb in em:
            if st == 2 and (m >> sb) & 1: mm |= 1 << idx3
        cf_mat[fi][m] = mm
cf_mat_np = [np.array(cf_mat[fi], dtype=np.int32) for fi in range(6)]

def q4_edge_bit(u, v):
    if u > v: u, v = v, u
    if v < 8: return e2i3[(u, v)]
    elif u >= 8: return 12 + e2i3[(u-8, v-8)]
    else: return 24 + u

q4_triples = []
for cs in itertools.combinations(range(4), 2):
    rem = [c for c in range(4) if c not in cs]
    cA, cB = rem[0], rem[1]
    for fA in (0, 1):
        for fB in (0, 1):
            base = (fA << cA) | (fB << cB)
            vC = [base | sum((1<<cs[j]) for j in range(2) if (b>>j)&1) for b in range(4)]
            vA = [v ^ (1 << cA) for v in vC]
            vB = [v ^ (1 << cB) for v in vC]
            eC = tuple(q4_edge_bit(vC[u], vC[v]) for u, v in edges2)
            eWA = tuple(q4_edge_bit(vA[u], vA[v]) for u, v in edges2) + tuple(q4_edge_bit(vC[v], vA[v]) for v in range(4))
            eWB = tuple(q4_edge_bit(vB[u], vB[v]) for u, v in edges2) + tuple(q4_edge_bit(vC[v], vB[v]) for v in range(4))
            q4_triples.append((eC, eWA, eWB))

inv_w_luts = {}
for tid, inv_w in q2_to_rep:
    if inv_w not in inv_w_luts:
        arr = np.zeros(256, dtype=np.int16)
        for x in range(256):
            nx = 0
            for i in range(8):
                if (x >> i) & 1: nx |= 1 << inv_w[i]
            arr[x] = nx
        inv_w_luts[inv_w] = arr

def extract_bits(arr, bit_list):
    res = np.zeros(len(arr), dtype=np.int32)
    for j, b in enumerate(bit_list):
        res |= (((arr >> np.uint32(b)) & np.uint32(1)).astype(np.int32) << j)
    return res

def solve_config(S_flag, S_enum, save_path=None):
    S_flag = sorted(S_flag); S_enum = sorted(S_enum)
    S_flag_set, S_enum_set = set(S_flag), set(S_enum)
    q3_to_sf = {cid: pos for pos, cid in enumerate(S_flag)}
    q2_blocks = []
    for tid, rep in enumerate(q2_reps):
        wlist = [w for w in range(256) if canon3[make_q3_mask(rep, w)] in S_flag_set]
        if not wlist: continue
        fpos = [q3_to_sf[canon3[make_q3_mask(rep, w)]] for w in wlist]
        q2_blocks.append((tid, rep, wlist, fpos, q2_stabs[tid]))

    vl = [c for c in valid3 if canon3[c] in S_enum_set]
    q4_list = []; q4_faces = []
    for cid0 in S_enum:
        c0 = reps3[cid0]; st0 = stabs3_ve[cid0]; seen_c1 = set()
        b0 = [cf_bot[fi][c0] for fi in range(6)]
        for c1 in vl:
            cid1 = int(canon3[c1])
            if cid1 < cid0 or c1 in seen_c1: continue
            st01 = []
            for vmp, emp in st0:
                nc1 = 0
                for i in range(12):
                    if (c1 >> i) & 1: nc1 |= 1 << emp[i]
                seen_c1.add(nc1)
                if nc1 == c1: st01.append(vmp)
            ok = np.ones(256, dtype=bool)
            for fi in range(6): ok &= valid3_mask[b0[fi] | cf_top[fi][c1] | cf_mat_np[fi]]
            valid_m = np.flatnonzero(ok)
            if len(st01) == 1:
                ms = valid_m.tolist()
            else:
                seen_m = set(); ms = []
                for m in valid_m.tolist():
                    if m in seen_m: continue
                    ms.append(m)
                    for vmp in st01:
                        nm = 0
                        for v in range(8):
                            if (m >> v) & 1: nm |= 1 << vmp[v]
                        seen_m.add(nm)
            for m in ms:
                q4_list.append(c0 | (c1 << 12) | (m << 24))
                q4_faces.append([cid0, cid1] + [int(canon3[b0[fi] | cf_top[fi][c1] | cf_mat[fi][m]]) for fi in range(6)])
    q4_arr = np.array(q4_list, dtype=np.uint32)
    q4_farr = np.array(q4_faces, dtype=np.int16)
    N_q4 = len(q4_arr)

    blk_maps = {}
    for bi, (tid, rep, wlist, fpos, st) in enumerate(q2_blocks):
        r2c = np.full(256, -1, dtype=np.int16)
        for idx, w in enumerate(wlist): r2c[w] = idx
        blk_maps[tid] = (bi, r2c)
    m2_comp_lut = []; m2_bi = []
    for m2 in range(16):
        tid, inv_w = q2_to_rep[m2]
        if tid in blk_maps:
            bi, r2c = blk_maps[tid]
            m2_comp_lut.append(r2c[inv_w_luts[inv_w]])
            m2_bi.append(bi)
        else:
            m2_comp_lut.append(np.full(256, -1, dtype=np.int16)); m2_bi.append(-1)
    m2_comp_lut = np.array(m2_comp_lut, dtype=np.int16); m2_bi = np.array(m2_bi, dtype=np.int8)

    triple_bi = np.empty((24, N_q4), dtype=np.int8)
    triple_ca = np.empty((24, N_q4), dtype=np.int16)
    triple_cb = np.empty((24, N_q4), dtype=np.int16)
    for ti, (eC, eWA, eWB) in enumerate(q4_triples):
        mC = extract_bits(q4_arr, eC); mA = extract_bits(q4_arr, eWA); mB = extract_bits(q4_arr, eWB)
        triple_bi[ti] = m2_bi[mC]; triple_ca[ti] = m2_comp_lut[mC, mA]; triple_cb[ti] = m2_comp_lut[mC, mB]

    blk_st_idx = []
    for bi, (tid, rep, wlist, fpos, st) in enumerate(q2_blocks):
        w2i = {w: i for i, w in enumerate(wlist)}
        blk_st_idx.append(np.array([[w2i[sum((1<<wmp[i]) for i in range(8) if (w>>i)&1)] for w in wlist] for wmp in st], dtype=np.int32))

    b4_init = v3[q4_farr].mean(axis=1)
    active = set(np.argsort(-b4_init)[:1500].tolist())
    dens4_all = np.array([int(x).bit_count()/32.0 for x in q4_list])
    active.update(np.argsort(-dens4_all)[:500].tolist())
    mid_idx = [i for i in S_enum if i not in S_flag_set]
    out_idx = [i for i in range(n_q3) if i not in S_enum_set]

    for rnd in range(1, 10):
        act_list = sorted(active); n_act = len(act_list)
        F_cnt = np.zeros((n_act, n_q3))
        for k_i, idx in enumerate(act_list):
            for fid in q4_farr[idx]: F_cnt[k_i, fid] += 0.125
        Q2_mats = []
        for bi, (tid, rep, wlist, fpos, st) in enumerate(q2_blocks):
            nf = len(wlist); nst = len(st); M = np.zeros((n_act, nf, nf)); s_idx = blk_st_idx[bi]
            sub_bi = triple_bi[:, act_list]; sub_ca = triple_ca[:, act_list]; sub_cb = triple_cb[:, act_list]
            mask = (sub_bi == bi) & (sub_ca >= 0) & (sub_cb >= 0)
            ts, ks = np.nonzero(mask); cas = sub_ca[ts, ks]; cbs = sub_cb[ts, ks]
            w_sc = 1.0 / (24.0 * nst)
            for s_row in s_idx: np.add.at(M, (ks, s_row[cas], s_row[cbs]), w_sc)
            Q2_mats.append((0.5*(M + np.transpose(M, (0, 2, 1)))).reshape(n_act, nf*nf))

        lam = cp.Variable()
        Q3_vars = [cp.Variable((nf, nf), PSD=True) for _,_,_,nf,_ in q3_blocks]
        Q2_vars = [cp.Variable((len(b[2]), len(b[2])), PSD=True) for b in q2_blocks]
        u_F = cp.Variable(len(S_flag), nonneg=True)
        M_out = cp.Variable(); M_mid = cp.Variable(); M_flag = cp.Variable(4)

        B3 = dens3.copy()
        for (_,_,_,nf,Mf), Q in zip(q3_blocks, Q3_vars): B3 = B3 + Mf @ cp.vec(Q, order="C")
        B4_act = F_cnt @ B3
        for M2, Q2 in zip(Q2_mats, Q2_vars): B4_act = B4_act + M2 @ cp.vec(Q2, order="C")

        cons = [B4_act <= lam]
        for bi, (tid, rep, wlist, fpos, st) in enumerate(q2_blocks):
            nf = len(wlist); fp = np.array(fpos); U_vec = u_F[fp]
            cons.append(Q2_vars[bi] <= 0.5 * (cp.reshape(U_vec, (nf, 1), order="C") @ np.ones((1, nf)) + np.ones((nf, 1)) @ cp.reshape(U_vec, (1, nf), order="C")))
        cons.append(B3[out_idx] <= M_out)
        if mid_idx: cons.append(B3[mid_idx] <= M_mid)
        else: cons.append(M_mid == M_out)
        for mf in range(1, 5):
            cons.append(B3[S_flag] + ((mf - 1) / 6.0) * u_F <= M_flag[mf - 1])
        for mf in range(5):
            for me in range(5 - mf):
                k = 8 - mf - me
                expr = (me / 8.0) * M_mid + (k / 8.0) * M_out
                if mf > 0: expr = expr + (mf / 8.0) * M_flag[mf - 1]
                cons.append(expr <= lam)

        cp.Problem(cp.Minimize(lam), cons).solve(solver=cp.CLARABEL, verbose=False)
        b3_val = dens3.copy()
        for (_,_,_,nf,Mf), Q in zip(q3_blocks, Q3_vars): b3_val += Mf @ Q.value.reshape(-1)
        scores = b3_val[q4_farr].mean(axis=1)
        for bi, (tid, rep, wlist, fpos, st) in enumerate(q2_blocks):
            Qv = Q2_vars[bi].value; s_idx = blk_st_idx[bi]; tab = np.zeros_like(Qv)
            for s_row in s_idx: tab += Qv[np.ix_(s_row, s_row)]
            tab /= (24.0 * len(st))
            for ti in range(24):
                m = (triple_bi[ti] == bi) & (triple_ca[ti] >= 0) & (triple_cb[ti] >= 0)
                if np.any(m): scores[m] += tab[triple_ca[ti, m], triple_cb[ti, m]]
        max_sc = float(scores.max())
        viol = np.flatnonzero(scores > lam.value + 1e-6)
        print(f"  [Sf={len(S_flag)}, Se={len(S_enum)}, N={N_q4:,} | Rnd {rnd}] n_act={n_act}, lam={lam.value:.7f}, max={max_sc:.7f}, viol={len(viol)}, M_out={M_out.value:.5f}", flush=True)
        if len(viol) == 0 or max_sc - lam.value < 5e-6:
            # Find tightest out_idx
            worst_out = sorted(out_idx, key=lambda i: -b3_val[i])[:5]
            print(f"  -> DONE: max={max_sc:.7f}, worst out_idx={[(i, round(float(b3_val[i]),5)) for i in worst_out]}", flush=True)
            if save_path:
                np.savez(save_path, S_flag=np.array(S_flag), S_enum=np.array(S_enum), u_F=u_F.value,
                         **{f"Q3_{i}": Q.value for i, Q in enumerate(Q3_vars)},
                         **{f"Q2_{b[0]}": Q.value for b, Q in zip(q2_blocks, Q2_vars)})
            return max_sc, worst_out
        active.update(viol[np.argsort(-scores[viol])[:800]].tolist())

# Adaptive test starting at K_flag=26, S_enum=top 28 -> add worst 4 out_idx -> add worst 4!
S_flag = [int(x) for x in order3[:26]]
S_enum = [int(x) for x in order3[:28]]
for step in range(3):
    sc, worst_out = solve_config(S_flag, S_enum, save_path=r"C:\Users\lluis\.gemini\antigravity\brain\213144a0-ca09-438a-be25-23a465e6733d\scratch\best_c6_edge_q4.npz")
    S_enum = sorted(set(S_enum) | set(worst_out[:4]))
