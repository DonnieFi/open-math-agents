import OMAReductions.R_Conway99Graph_conway99Graph_R2_H1_R1
import Mathlib

/-
# Recognition for both signs of the integral walk equation

The matrix commutes with the all-ones matrix, so its row sums are
constant. If the sum is −k−1, replace M by −I−M. For the resulting
row sum k, the diagonal equation is an exact zero budget: diagonal
entries pay their squares, and each off-diagonal entry t pays t(t−1).
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R1

open Matrix

private theorem regular_or_negative {n : ℕ} {k : ℤ}
    (hk : k ^ 2 = 2 * (n : ℤ))
    {M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (h : ((∀ i j, M i j = M j i) ∧
      M * M + M = (k - 2 : ℤ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) +
        Matrix.of (fun _ _ => (2 : ℤ)))) :
    (∀ i, ∑ j, M i j = k) ∨ (∀ i, ∑ j, M i j = -1 - k) := by
  obtain ⟨sym, eq⟩ := h
  have comm : M * (M * M + M) = (M * M + M) * M := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [eq] at comm
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, add_right_inj] at comm
  let r := ∑ j, M 0 j
  have rows (i) : ∑ j, M i j = r := by
    have a := congrArg (fun N => N i 0) comm
    have col : ∑ j, M j 0 = r := by simp only [r, sym _ 0]
    simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, ← Finset.mul_sum, col] at a
    linarith
  have qr := congrArg (fun N => ∑ j, N 0 j) eq
  have sq : ∑ j, (M * M) 0 j = r * r := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rows, ← Finset.sum_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.of_apply, Finset.sum_add_distrib, sq, rows, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at qr
  have split : (r - k) * (r - (-1 - k)) = 0 := by nlinarith
  rcases mul_eq_zero.mp split with e | e
  · exact Or.inl fun i => (rows i).trans (sub_eq_zero.mp e)
  · exact Or.inr fun i => (rows i).trans (sub_eq_zero.mp e)

private theorem entries {n : ℕ} {k : ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ} (h : ((∀ i j, A i j = A j i) ∧
      A * A + A = (k - 2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) +
        Matrix.of (fun _ _ => (2 : ℤ))))
    (hr : ∀ i, ∑ j, A i j = k) :
    (∀ i, A i i = 0) ∧ (∀ i j, A i j = 0 ∨ A i j = 1) := by
  obtain ⟨sym, eq⟩ := h
  let cost (i j) := A i j * A j i - A i j + (if i = j then A i i else 0)
  have z (i j) : cost i j = 0 := by
    have nn (l) (_ : l ∈ Finset.univ) : 0 ≤ cost i l := by
      dsimp [cost]
      rw [sym l i]
      split
      · subst l; nlinarith [sq_nonneg (A i i)]
      · by_cases h0 : A i l ≤ 0
        · nlinarith [sq_nonneg (A i l)]
        · have : A i l ≥ 1 := by omega
          nlinarith
    have q := congrArg (fun M => M i i) eq
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, Matrix.of_apply] at q
    have tot : ∑ l, cost i l = 0 := by
      simp only [cost, Finset.sum_add_distrib, Finset.sum_sub_distrib, hr,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg nn).mp tot j (Finset.mem_univ _)
  have diag (i) : A i i = 0 := by
    have t := z i i
    simp only [cost, if_true] at t
    nlinarith
  refine ⟨diag, fun i j => ?_⟩
  have eqn : A i j * (A i j - 1) = 0 := by
    have t := z i j
    dsimp [cost] at t
    rw [sym j i, diag, ite_self] at t
    linarith
  exact (mul_eq_zero.mp eqn).imp_right sub_eq_zero.mp

theorem recognize : H2 := by
  intro n k hk W M h
  rcases regular_or_negative (M := M) hk h with e | e
  · exact ⟨M, Or.inl rfl, h, e, entries (A := M) h e⟩
  · let A := -1 - M
    have eqA : W A := by
      obtain ⟨sym, eq⟩ := h
      constructor
      · intro i j
        simp only [A, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, sym i j,
          eq_comm (a := i)]
      · rw [← eq]
        dsimp [A]
        noncomm_ring
    have rows (i) : ∑ j, A i j = k := by
      simp only [A, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, e]
      ring
    exact ⟨A, Or.inr rfl, eqA, rows, entries (A := A) eqA rows⟩

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R1

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R2_H1_R1.H2 :=
  OMA.R_Conway99Graph_conway99Graph_R2_H1_R1.recognize
