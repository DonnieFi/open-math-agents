import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1
import Mathlib

/-!
# An inverse problem on the root lattice A₈₃

In the difference basis eᵢ − e₀ the metric is I + J. Search for an
integral self-adjoint operator, not an adjacency matrix. There are no
binary, diagonal, or regularity constraints in H1. The quartic has
zero right hand side, removing the constant eigenspace. The single
congruence permits a lift with eigenvalue 12 on the constant line.

H2 is a dimension-independent recognition problem, with no prescribed
polynomial. A route: if c is the column-sum vector, the lift has first
column (d,d-c₁,…,d-cₙ), where (n+1)d = r + ∑ cᵢ. Its trace of T²+T
is at most (n+1)r, exactly the sum of its entries. Each off-diagonal
entry costs t(t−1) ≥ 0 in the difference, and each diagonal costs t².

Conversely a graph in the parent step restricts to the indicated lattice:
the entries are Tᵢⱼ−Tᵢ₀ away from index 0. The two trace contributions
removed on the constant line are 144 and 12. Thus 852 = 84·12−144−12.
This is a reduction, not a construction of such an operator.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R1

open Matrix

/-- The integral operator problem in dimension 83 (no adjacency data required). -/
def H1 : Prop :=
  ∃ B : Matrix (Fin 83) (Fin 83) ℤ,
    (∀ i j, B i j + (∑ k, B k j) = B j i + (∑ k, B k i)) ∧
    (84 : ℤ) ∣ (12 + ∑ i, ∑ j, B i j) ∧
    (B * B).trace + B.trace ≤ 852 ∧
    (B * B + (2 : ℤ) • B) * ((12 : ℤ) • 1 - B * B - B) = 0

/-- Recognize the low-trace operators of the Aₙ lattice, in every dimension. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r : ℤ) (B : Matrix (Fin n) (Fin n) ℤ),
    (∀ i j, B i j + (∑ k, B k j) = B j i + (∑ k, B k i)) →
    ((n : ℤ) + 1) ∣ (r + ∑ i, ∑ j, B i j) →
    (B * B).trace + B.trace ≤ r * (n - r : ℤ) →
    ∃ T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, T i j = T j i) ∧ (∀ i, T i i = 0) ∧
      (∀ i j, T i j = 0 ∨ T i j = 1) ∧ (∀ i, ∑ j, T i j = r) ∧
      (∀ i j : Fin n, T i.succ j.succ - T i.succ 0 = B i j)

lemma difference_basis {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) (r : ℤ) (hs : ∀ i j, T i j = T j i)
    (hr : ∀ i, ∑ j, T i j = r)
    (hb : ∀ i j : Fin n, T i.succ j.succ - T i.succ 0 = B i j) :
    ∃ E : Matrix (Fin (n+1)) (Fin n) ℤ, T * E = E * B ∧
      Matrix.of (fun _ _ : Fin (n+1) => (2 : ℤ)) * E = 0 ∧
      ∀ X : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, X * E = 0 →
        X * Matrix.of (fun (_ : Fin (n+1)) (_ : Unit) => (1 : ℤ)) = 0 → X = 0 := by
  let E : Matrix (Fin (n+1)) (Fin n) ℤ :=
    Matrix.of (Fin.cases (fun _ => -1) (fun i j => if i = j then 1 else 0))
  have act (X : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) (j : Fin n) :
      (X * E) i j = X i j.succ - X i 0 := by
    simp [Matrix.mul_apply, E, Fin.sum_univ_succ, sub_eq_neg_add, mul_ite]
  refine ⟨E, ?_, ?_, ?_⟩
  · ext i j
    rw [act]
    cases i using Fin.cases with
    | zero =>
      have hc (k : Fin (n+1)) : ∑ a, T a k = r := by
        simpa only [hs _ k] using hr k
      have diff := congrArg₂ (· - ·) (hc j.succ) (hc 0)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at diff
      have h : ∑ i, B i j = (∑ i : Fin n, T i.succ j.succ) - ∑ i : Fin n, T i.succ 0 := by
        simp only [← hb, Finset.sum_sub_distrib]
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Fin.cases_zero, neg_one_mul,
        Finset.sum_neg_distrib]
      linarith
    | succ i => simp [hb, Matrix.mul_apply, E, ite_mul]
  · ext i j
    rw [act]
    simp
  · intro X he hu
    ext i j
    have h (k : Fin (n+1)) : X i k = X i 0 := by
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        apply sub_eq_zero.mp
        rw [← act, he, Matrix.zero_apply]
    have hx := congrArg (fun M => M i ()) hu
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.zero_apply] at hx
    have hz : ((n : ℤ) + 1) * X i 0 = 0 := by
      calc
        _ = ∑ _ : Fin (n+1), X i 0 := by simp
        _ = ∑ k, X i k := Finset.sum_congr rfl fun k _ => (h k).symm
        _ = 0 := hx
    rw [h, Matrix.zero_apply]
    exact (mul_eq_zero.mp hz).resolve_left (by omega)

lemma lift_quartic {n m : ℕ} (hn : (n : ℤ) = 84)
    (T : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (E : Matrix (Fin n) (Fin m) ℤ) (he : T * E = E * B)
    (hz : ∀ X : Matrix (Fin n) (Fin n) ℤ, X * E = 0 →
      X * Matrix.of (fun (_ : Fin n) (_ : Unit) => (1 : ℤ)) = 0 → X = 0)
    (hr : ∀ i, ∑ j, T i j = 12)
    (hq : (B * B + (2 : ℤ) • B) * ((12 : ℤ) • 1 - B * B - B) = 0)
    (hj : Matrix.of (fun _ _ : Fin n => (2 : ℤ)) * E = 0) :
    let D := (12 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T
    T * D = D * D - (12 : ℤ) • D := by
  intro D
  let U : Matrix (Fin n) Unit ℤ := Matrix.of fun _ _ => 1
  let V := (12 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) - B * B - B
  have hd : D * E = E * V := by
    simp only [D, V, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      hj, add_zero, Matrix.mul_assoc, he, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [← Matrix.mul_assoc T E, he, Matrix.mul_assoc]
  have ht : T * U = (12 : ℤ) • U := by
    ext i j
    simp [Matrix.mul_apply, U, hr]
  have hju : Matrix.of (fun _ _ : Fin n => (2 : ℤ)) * U = (168 : ℤ) • U := by
    ext i j
    simp [Matrix.mul_apply, U, hn]
  have du : D * U = (24 : ℤ) • U := by
    simp only [D, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      hju, Matrix.mul_assoc, ht, Matrix.mul_smul, smul_smul]
    module
  apply sub_eq_zero.mp
  apply hz
  · have h : B * V - (V * V - (12 : ℤ) • V) = 0 := by
      change (B * B + (2 : ℤ) • B) * V = 0 at hq
      have t : B - (V - (12 : ℤ) • 1) = B * B + (2 : ℤ) • B := by
        dsimp [V]
        module
      rw [← t, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hq
      exact hq
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hd, ← Matrix.mul_assoc, he, Matrix.mul_assoc,
      ← Matrix.mul_assoc D, hd, Matrix.mul_assoc, ← Matrix.mul_smul,
      ← Matrix.mul_sub, ← Matrix.mul_sub, h, Matrix.mul_zero]
  · change _ * U = 0
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, du, Matrix.mul_smul,
      ht, smul_smul]
    module

theorem main : H1 → H2 → OMA.R_Conway99Graph_conway99Graph_R1_H1_R1.H1 := by
  rintro ⟨B, hs, hc, ht, hq⟩ h
  obtain ⟨T, hT, hd, hb, hr, hB⟩ := h 83 12 B hs (by norm_num; exact hc) (by norm_num; exact ht)
  obtain ⟨E, he, hj, hz⟩ := difference_basis T B 12 hT hr hB
  exact ⟨T, hT, hd, hb, hr, lift_quartic (by norm_num) T B E he hz hr hq hj⟩

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R1
