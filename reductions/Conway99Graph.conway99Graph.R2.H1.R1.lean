import OMAReductions.R_Conway99Graph_conway99Graph_R2
import Mathlib

/-
# A scaled idempotent separating the two factors of 99

On the sum-zero lattice A₉₈ with basis eᵢ−e₀, the Gram matrix is
I+J. Seek an integral self-adjoint B with B²=tB at **any** positive
integer scale below ten. No entry, degree, trace or rank bound is
assumed. Require that B acts on the discriminant group ℤ/99 by
neither 0 nor t. Explicitly its scalar is −s, where s is the sum
of B: the row sums are all congruent to −s modulo 99.

H3 is the scale gap: the integer costs z(z+1) in a lifted row rule
out all scales except 7 and 9. At 9 the forced trace of B is not
divisible by 9. At 7, the two possible scalars −11 and 18 give
the same quadratic defect. H2 recovers a simple regular graph from
this signed equation. For necessity a Conway adjacency A gives B by
restricting 3I−A to the sum-zero lattice, with t=7 and s=308.

The cutoff is motivated by Paley's symmetric Hadamard matrix of
order 100. Normalize its first row and column to +1. For its core
C, X=(J+C)/2 satisfies X²=25I+24J and has row sum 49. Restricting
5I−X to the difference basis gives scale 10 and s ≡ 44 (mod 99).
This comparison is not used as a proof input. The difference basis
also occurs in the separate quartic route (PR #385899).
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R1

open Matrix

/-- Find a separating scaled idempotent below the Hadamard scale. -/
def H1 : Prop :=
  ∃ (t : ℤ) (B : Matrix (Fin 98) (Fin 98) ℤ), 0 < t ∧ t < 10 ∧
    (∀ i j, B i j + (∑ l, B l j) = B j i + (∑ l, B l i)) ∧
    B * B = t • B ∧
    let s := ∑ j, ∑ i, B i j
    ¬ (99 : ℤ) ∣ s ∧ ¬ (99 : ℤ) ∣ (s + t)

/-- Signed recognition for the walk equation, in all degrees.
Here W is just symmetry and the quadratic matrix identity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (k : ℤ), k ^ 2 = 2 * (n : ℤ) →
  let W := fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ =>
    (∀ i j, M i j = M j i) ∧ M * M + M = (k - 2) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ))
  ∀ M, W M → ∃ A, (A = M ∨ A = -1 - M) ∧ W A ∧
    (∀ i, ∑ j, A i j = k) ∧ (∀ i, A i i = 0) ∧
    (∀ i j, A i j = 0 ∨ A i j = 1)

/-- A small scale forces both the scale and the trace, without fixing the rank. -/
def H3 : Prop :=
  ∀ (t : ℤ) (B : Matrix (Fin 98) (Fin 98) ℤ), 0 < t → t < 10 →
    (∀ i j, B i j + (∑ l, B l j) = B j i + (∑ l, B l i)) →
    B * B = t • B →
    let s := ∑ j, ∑ i, B i j
    ¬ (99 : ℤ) ∣ s → ¬ (99 : ℤ) ∣ (s + t) →
    t = 7 ∧ B.trace = s ∧ (s = 308 ∨ s = 378)

lemma column_identity {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hs : ∀ i j, B i j + (∑ l, B l j) = B j i + (∑ l, B l i))
    {t : ℤ} (hq : B * B = t • B) :
    let s := ∑ j, ∑ i, B i j
    ((n : ℤ) + 1) ∣ s * (s + t) := by
  intro s
  let c (j) := ∑ i, B i j
  have rows (i) : ∑ j, B i j = ((n : ℤ) + 1) * c i - s := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hs i j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    dsimp [c, s]
    linarith
  have col (j) : ∑ i, (B * B) i j = ∑ l, c l * B l j := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [c, Finset.sum_mul]
  have total : t * s = ((n : ℤ) + 1) * (∑ i, c i * c i) - s * s := by
    calc
      _ = ∑ j, ∑ i, (B * B) i j := by
        simp only [hq, s, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      _ = ∑ l, c l * (∑ j, B l j) := by
        simp only [col, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ l, (((n : ℤ) + 1) * (c l * c l) - c l * s) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [rows]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact ⟨∑ i, c i * c i, by linarith⟩

/-- Integral lift with prescribed constant eigenvalue r and defect mJ. -/
lemma extend {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hs : ∀ i j, B i j + (∑ l, B l j) = B j i + (∑ l, B l i))
    {t : ℤ} (hq : B * B = t • B) (r m : ℤ)
    (hdiv : (n + 1 : ℤ) ∣ (r + ∑ j, ∑ i, B i j))
    (hr : r * r - t * r = m * (n + 1 : ℤ)) :
    ∃ T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, T i j = T j i) ∧ (∀ i, ∑ j, T i j = r) ∧
      T * T - t • T = Matrix.of (fun _ _ => m) ∧
      T.trace = B.trace + r ∧ ((n : ℤ) + 1) * T 0 0 = r + ∑ j, ∑ i, B i j := by
  obtain ⟨d, hd⟩ := hdiv
  let c (j) := ∑ i, B i j
  let T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of (Fin.cases (Fin.cases d (fun j => d - c j))
      (fun i => Fin.cases (d - c i) (fun j => B i j + (d - c i))))
  have sym (i j) : T i j = T j i := by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [T]
    | succ i => cases j using Fin.cases with
      | zero => simp [T]
      | succ j => simp [T, c]; linarith [hs i j]
  have rows (i) : ∑ j, T i j = r := by
    simp only [sym i _]
    rw [Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero => simp [T, c, Finset.sum_sub_distrib]; linarith
    | succ i => simp [T, c, Finset.sum_add_distrib, Finset.sum_sub_distrib]; linarith
  let D := T * T - t • T
  have diff (i : Fin (n+1)) (j : Fin n) : D i j.succ = D i 0 := by
    have step : (T * T) i j.succ - (T * T) i 0 =
        ∑ l : Fin n, (T i l.succ - T i 0) * B l j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      have h (l : Fin n) : T i l.succ * T l.succ j.succ - T i l.succ * T l.succ 0 =
          T i l.succ * B l j := by rw [← mul_sub]; simp [T]
      simp only [h, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : T 0 j.succ = T 0 0 - c j := by simp [T]
      rw [h0]; dsimp [c]; ring
    have calcB : ∑ l : Fin n, (T i l.succ - T i 0) * B l j =
        t * (T i j.succ - T i 0) := by
      cases i using Fin.cases with
      | zero =>
        have col : ∑ l, c l * B l j = t * c j := by
          have h := congrArg (fun N => ∑ i, N i j) hq
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
          rw [Finset.sum_comm] at h
          simpa only [c, Finset.sum_mul, Finset.mul_sum] using h
        simp [T, neg_mul, Finset.sum_neg_distrib, col]
      | succ i =>
        have h := congrArg (fun N => N i j) hq
        simpa [T, Matrix.mul_apply] using h
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  have defect : D = Matrix.of (fun _ _ => m) := by
    ext i j
    have fixed (l) : D i l = D i 0 := by cases l using Fin.cases with
      | zero => rfl
      | succ l => exact diff i l
    have tot : ∑ l, D i l = r * r - t * r := by
      simp only [D, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, rows]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, rows, ← Finset.sum_mul]
    simp only [fixed, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at tot
    rw [fixed, Matrix.of_apply]
    exact (mul_eq_zero.mp (show ((n : ℤ) + 1) * (D i 0 - m) = 0 by
      linarith)).resolve_left (by omega) |> sub_eq_zero.mp
  refine ⟨T, sym, rows, defect, ?_, ?_⟩
  · change (∑ i, T i i) = (∑ i, B i i) + r
    rw [Fin.sum_univ_succ]
    simp [T, c, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · simpa [T] using hd.symm

lemma graph_of_walk (A : Matrix (Fin 99) (Fin 99) ℤ)
    (h : ((∀ i j, A i j = A j i) ∧
      A * A + A = (14 - 2 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) +
        Matrix.of (fun _ _ => (2 : ℤ)))) (reg : ∀ i, ∑ j, A i j = 14) (hd : ∀ i, A i i = 0)
    (bit : ∀ i j, A i j = 0 ∨ A i j = 1) :
    OMA.R_Conway99Graph_conway99Graph_R2.H1 := by
  classical
  obtain ⟨sym, eq⟩ := h
  let G := SimpleGraph.fromRel fun i j => A i j = 1
  have adj (i j) : G.Adj i j ↔ A i j = 1 := by
    rw [SimpleGraph.fromRel_adj, sym j i, or_self]
    exact and_iff_right_of_imp (fun e h => by subst j; simp [hd] at e)
  have card (S : Set (Fin 99)) (f : Fin 99 → ℤ)
      (hf : ∀ l, f l = if l ∈ S then 1 else 0) : (S.ncard : ℤ) = ∑ l, f l := by
    have filt : Finset.univ.filter (fun l => l ∈ S) = S.toFinset := by ext; simp
    simp only [hf, Set.ncard_eq_toFinset_card', ← Finset.sum_filter, filt,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have common (i j : Fin 99) (ne : i ≠ j) :
      ((G.neighborSet i ∩ G.neighborSet j).ncard : ℤ) + A i j = 2 := by
    have p := congrArg (fun N => N i j) eq
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      if_neg ne, smul_zero, zero_add, Matrix.of_apply] at p
    rw [card _ (fun l => A i l * A l j)]
    · exact p
    · intro l
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, adj, sym l j]
      rcases bit i l with e | e <;> rcases bit j l with f | f <;> simp [e, f]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    have e : ((G.neighborSet i).ncard : ℤ) = 14 := by
      rw [card _ (A i), reg]
      intro j
      simp only [SimpleGraph.mem_neighborSet, adj]
      rcases bit i j with e | e <;> simp [e]
    omega
  · intro i j e
    have p := common i j e.ne
    rw [(adj i j).mp e] at p
    omega
  · intro i j ne e
    have p := common i j ne
    rw [(bit i j).resolve_right (mt (adj i j).mpr e)] at p
    omega

theorem main : H1 → H2 → H3 → OMA.R_Conway99Graph_conway99Graph_R2.H1 := by
  rintro ⟨t, B, ht, hlt, hs, hq, h₀, h₁⟩ recognize gap
  obtain ⟨rfl, _, h⟩ := gap t B ht hlt hs hq h₀ h₁
  obtain ⟨r, hdiv, hr⟩ :
      ∃ r : ℤ, (99 : ℤ) ∣ (r + ∑ j, ∑ i, B i j) ∧ r * r - 7 * r = 2 * 99 := by
    rcases h with h | h
    · exact ⟨-11, by rw [h]; norm_num, by norm_num⟩
    · exact ⟨18, by rw [h]; norm_num, by norm_num⟩
  obtain ⟨T, sym, _, defect, _, _⟩ :=
    extend B hs hq r 2 (by simpa using hdiv) (by simpa using hr)
  have eq : (let M := (3 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - T
             (∀ i j, M i j = M j i) ∧
             M * M + M = (14 - 2 : ℤ) • 1 + Matrix.of (fun _ _ => (2 : ℤ))) := by
    dsimp only
    constructor
    · intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, sym i j, eq_comm (a := i)]
    · rw [← defect]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module
  obtain ⟨A, _, ha, reg, hd, bits⟩ := recognize 98 14 (by norm_num) _ eq
  exact graph_of_walk A ha reg hd bits

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R1
