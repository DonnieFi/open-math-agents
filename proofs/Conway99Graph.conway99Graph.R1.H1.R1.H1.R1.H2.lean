import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R1
import Mathlib

/-!
# Recognition of low-trace integral operators on Aₙ

Lift by the column sums, separate the constant line, then use the
nonnegative integer costs t(t−1) off the diagonal and t² on it.
This proves the recognition step, not existence of the operator.
-/

open Matrix

namespace IntegralRecognition

lemma build {n : ℕ} (r : ℤ) (B : Matrix (Fin n) (Fin n) ℤ)
    (hs : ∀ i j, B i j + (∑ k, B k j) = B j i + (∑ k, B k i))
    (hc : ((n : ℤ) + 1) ∣ (r + ∑ i, ∑ j, B i j)) :
    ∃ T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, T i j = T j i) ∧ (∀ i, ∑ j, T i j = r) ∧
      (∀ i j : Fin n, T i.succ j.succ - T i.succ 0 = B i j) := by
  obtain ⟨d, hd⟩ := hc
  let c (i : Fin n) := ∑ j, B j i
  have hsum : r + ∑ j, c j = (n + 1 : ℤ) * d := by
    unfold c
    rw [Finset.sum_comm]
    exact hd
  let T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of (Fin.cases (Fin.cases d (fun j => d - c j))
      (fun i => Fin.cases (d - c i) (fun j => B i j + (d - c i))))
  have sym (i j) : T i j = T j i := by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [T]
    | succ i => cases j using Fin.cases with
      | zero => simp [T]
      | succ j =>
        simp [T, c]
        linarith [hs i j]
  refine ⟨T, sym, ?_, ?_⟩
  · intro i
    have hcol : ∑ j, T j i = r := by
      rw [Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        simp [T, Finset.sum_sub_distrib]
        linarith
      | succ i =>
        simp [T, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        change d - c i + (c i + _) = r
        linarith
    simpa only [sym _ i] using hcol
  · intro i j
    simp [T]

lemma trace_part {n : ℕ} {T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} {r : ℤ}
    (h : ∀ i j : Fin n, T i.succ j.succ - T i.succ 0 = B i j)
    (hc : ∀ j, ∑ i, T i j = r) : T.trace = B.trace + r := by
  have h0 := hc 0
  rw [Fin.sum_univ_succ] at h0
  simp only [Matrix.trace, Matrix.diag_apply, ← h, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ]
  linarith

lemma square_part {n : ℕ} {T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} {r : ℤ}
    (h : ∀ i j : Fin n, T i.succ j.succ - T i.succ 0 = B i j)
    (hc : ∀ j, ∑ i, T i j = r) :
    (T * T).trace = (B * B).trace + r * r := by
  apply trace_part
  · intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
      Fin.sum_univ_succ]
    have h0 := congrArg₂ (· - ·) (hc j.succ) (hc 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
    have hz : T 0 j.succ - T 0 0 = -∑ k, B k j := by
      simp only [← h, Finset.sum_sub_distrib]
      linarith
    rw [← mul_sub, hz, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h, ← h i k]
    ring
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, ← Finset.mul_sum]

lemma rounding {m : ℕ} (T : Matrix (Fin m) (Fin m) ℤ) (r : ℤ)
    (hs : ∀ i j, T i j = T j i) (hr : ∀ i, ∑ j, T i j = r)
    (ht : (T * T).trace + T.trace ≤ m * r) :
    (∀ i, T i i = 0) ∧ (∀ i j, T i j = 0 ∨ T i j = 1) := by
  let f (i j : Fin m) := T i j * T i j - T i j + if i = j then T i j else 0
  have nn (i j) : 0 ≤ f i j := by
    unfold f
    split
    · nlinarith [sq_nonneg (T i j)]
    · rcases le_or_gt (T i j) 0 with h | h
      · nlinarith [sq_nonneg (T i j)]
      · have : 1 ≤ T i j := by omega
        nlinarith
  have row (i) : ∑ j, f i j = (T * T) i i - r + T i i := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, hr, Matrix.mul_apply]
    simp [hs _ i]
  have tot : ∑ i, ∑ j, f i j = 0 := by
    apply le_antisymm
    · simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Matrix.trace, Matrix.diag_apply] at ht
      linarith
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j
  have eq (i j) : f i j = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).mp tot i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp h j (Finset.mem_univ _)
  have diag (i) : T i i = 0 := by simpa [f] using eq i i
  refine ⟨diag, fun i j => ?_⟩
  by_cases hij : i = j
  · exact Or.inl (hij ▸ diag j)
  · have h : T i j * (T i j - 1) = 0 := by simpa [f, hij, mul_sub] using eq i j
    exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp

end IntegralRecognition

open IntegralRecognition

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R1.H2 := by
  intro n r B hs hc ht
  obtain ⟨T, hT, hr, hB⟩ := build r B hs hc
  have col (j) : ∑ i, T i j = r := by simpa only [hT _ j] using hr j
  have bound : (T * T).trace + T.trace ≤ ((n+1 : ℕ) : ℤ) * r := by
    rw [square_part hB col, trace_part hB col]
    push_cast
    nlinarith
  obtain ⟨hd, hb⟩ := rounding T r hT hr bound
  exact ⟨T, hT, hd, hb, hr, hB⟩
