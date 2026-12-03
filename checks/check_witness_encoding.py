# Cross-check of the Lean encodings choiW and haKyeA/haKyeW against the formulas of the paper.
import numpy as np
rng = np.random.default_rng(0)

# --- Ha-Kye: Lean coefficient matrices A[j][j'] (0-indexed), W[(i,j),(i',j')] = A[j][j'][i,i']
A = {(0,0): np.array([[4,-2,0,0],[-2,2,0,0],[0,0,0,0],[0,0,0,4]], dtype=complex),
     (1,1): np.array([[3,0,0,0],[0,0,0,0],[0,0,2,-1],[0,0,-1,2]], dtype=complex),
     (0,1): np.array([[-2,2,0,0],[0,0,1,0],[0,0,0,-2],[0,0,0,0]], dtype=complex),
     (1,0): np.array([[-2,0,0,0],[2,0,0,0],[0,1,0,0],[0,0,-2,0]], dtype=complex)}
W = np.zeros((8,8), dtype=complex)
for i in range(4):
    for j in range(2):
        for i2 in range(4):
            for j2 in range(2):
                W[2*i+j, 2*i2+j2] = A[(j,j2)][i,i2]
assert np.allclose(W, W.conj().T), "W42 not Hermitian"

def M_paper(v):
    al, be, ga = abs(v[0])**2, abs(v[1])**2, v[0]*np.conj(v[1])
    M = np.zeros((4,4), dtype=complex)
    M[0,0] = 4*al + 3*be - 4*ga.real; M[0,1] = 2*np.conj(ga) - 2*al
    M[1,1] = 2*al;                    M[1,2] = np.conj(ga)
    M[2,2] = 2*be;                    M[2,3] = -be - 2*np.conj(ga)
    M[3,3] = 4*al + 2*be
    M[1,0] = np.conj(M[0,1]); M[2,1] = np.conj(M[1,2]); M[3,2] = np.conj(M[2,3])
    return M

mx = 0.0; mn = 1e9
for _ in range(20000):
    u = rng.normal(size=4) + 1j*rng.normal(size=4)
    v = rng.normal(size=2) + 1j*rng.normal(size=2)
    w = np.kron(u, v)
    pW = np.vdot(w, W @ w)
    pM = np.vdot(u, M_paper(v) @ u)
    mx = max(mx, abs(pW - pM)); mn = min(mn, pW.real / (np.vdot(u,u).real*np.vdot(v,v).real))
print("Ha-Kye: max |p_W - u^dag M(v) u| =", mx, "; min normalized p_W over samples =", mn)
e = np.eye(4); f = np.eye(2)
print("Ha-Kye: p_W(e3,e1) =", np.vdot(np.kron(e[2],f[0]), W @ np.kron(e[2],f[0])).real, " opnorm =", np.linalg.norm(W, 2))

# --- Choi: Lean definition on Fin 3 x Fin 3 (0-indexed, j+1 mod 3)
C = np.zeros((9,9), dtype=complex)
for i in range(3):
    for j in range(3):
        for i2 in range(3):
            for j2 in range(3):
                val = 0
                if (i,j) == (i2,j2) and (j == i or j == (i+1) % 3): val += 2
                if i == j and i2 == j2: val -= 1
                C[3*i+j, 3*i2+j2] = val
# paper: W3 = 2 sum_j (|jj><jj| + |j,j+1><j,j+1|) - |Omega><Omega|
P = np.zeros((9,9), dtype=complex); Om = np.zeros(9, dtype=complex)
for j in range(3):
    P[3*j+j, 3*j+j] += 2; P[3*j+(j+1)%3, 3*j+(j+1)%3] += 2; Om[3*j+j] = 1
P -= np.outer(Om, Om.conj())
print("Choi: Lean matrix equals paper formula:", np.allclose(C, P), " opnorm =", np.linalg.norm(C, 2))
mn = 1e9
for _ in range(20000):
    u = rng.normal(size=3) + 1j*rng.normal(size=3); v = rng.normal(size=3) + 1j*rng.normal(size=3)
    w = np.kron(u, v); mn = min(mn, np.vdot(w, C @ w).real/(np.vdot(u,u).real*np.vdot(v,v).real))
print("Choi: min normalized p_W over samples =", mn)
# cyclic-shift invariance (basis relabelling j -> j+1 on both factors)
S = np.zeros((3,3))
for j in range(3): S[(j+1)%3, j] = 1
SS = np.kron(S, S)
print("Choi: invariant under simultaneous cyclic shift:", np.allclose(SS @ C @ SS.T, C))
# c_bip
c0 = 8/np.sqrt(3) - 4
print("c0 =", c0, " c_bip =", c0**2/(64*(1 + c0/8 + c0**2/128)))
