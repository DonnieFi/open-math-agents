import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1
import Mathlib

/-
# Rigidity of the unlabelled exterior quartic under one-sided errors

The regular graph quartic is the one in the parent, in expanded form
f(t) = t(t+2)(t-3)(t+4). Here H1 is an integer optimization with
just symmetry and a positive-part budget, no prescribed entries or
row sums. Every solution actually has zero error.

H2: the signed error sum already controls all row sums via a coercive
quartic. H3: two integer moment inequalities on a single row give a
simple graph and a local bound on common neighbors. H4: a small error
commuting with adjacency would require too many cancellations at
vertices outside its support. This last obstruction is independent of
the order and of the polynomial.

Conversely a graph in the parent gives budget zero; see the identity
below. This does not construct a matrix meeting the budget.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

open Matrix

/-- Minimize the total positive error over symmetric integer matrices. -/
def H1 : Prop :=
  ∃ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T ∧
    let F := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1)
    (∑ i, ∑ j, max (F i j - 95 * (∑ k, T i k) + 852) 0) ≤ 15

/-- Recover regularity using only a bound on the signed total. -/
def H2 : Prop :=
  ∀ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T →
    let F := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1)
    (∑ i, ∑ j, (F i j - 95 * (∑ k, T i k) + 852)) ≤ 275 →
    ∀ i, ∑ j, T i j = 12

/-- Row-local stability for regular integral matrices. -/
def H3 : Prop :=
  ∀ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let E := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1) -
      Matrix.of (fun _ _ => (288 : ℤ))
    let r := fun i => ∑ j, max (E i j) 0
    (∀ i, r i ≤ 7) →
    (∀ i, T i i = 0) ∧ (∀ i j, T i j = 0 ∨ T i j = 1) ∧
    (∀ i j, i ≠ j → 0 < r i → (T*T) i j ≤ r i + if r i < 3 then 1 else 0)

/-- An order-independent obstruction to small commuting errors. -/
def H4 : Prop :=
  ∀ (n : ℕ) (T E : Matrix (Fin n) (Fin n) ℤ),
    Tᵀ = T → (∀ i, ∑ j, T i j = 12) → (∀ i j, T i j = 0 ∨ T i j = 1) →
    Eᵀ = E → (∀ i, ∑ j, E i j = 0) → T * E = E * T →
    let r := fun i => ∑ j, max (E i j) 0
    (∑ i, r i) ≤ 15 →
    (∀ i j, i ≠ j → 0 < r i → (T*T) i j ≤ r i + if r i < 3 then 1 else 0) →
    E = 0

lemma constantMul {X : Type} [Fintype X] (A B : Matrix X X ℤ) (a b : ℤ)
    (ha : ∀ i, ∑ j, A i j = a) (hb : ∀ i, ∑ j, B i j = b) (i : X) :
    ∑ j, (A * B) i j = a * b := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hb, ← Finset.sum_mul, ha]

lemma rightFlat {X : Type} [Fintype X] (A : Matrix X X ℤ) (a b : ℤ)
    (ha : ∀ i, ∑ j, A i j = a) :
    A * Matrix.of (fun _ _ => b) = Matrix.of (fun _ _ => a * b) := by
  ext i j
  simp only [Matrix.mul_apply, of_apply, ← Finset.sum_mul, ha]

lemma leftFlat {X : Type} [Fintype X] (A : Matrix X X ℤ) (a b : ℤ)
    (hs : Aᵀ = A) (ha : ∀ i, ∑ j, A i j = a) :
    Matrix.of (fun _ _ => b) * A = Matrix.of (fun _ _ => a * b) := by
  have eq := congrArg Matrix.transpose (rightFlat A a b ha)
  rw [transpose_mul, hs] at eq
  exact eq

lemma regularFacts (T : Matrix (Fin 84) (Fin 84) ℤ) (hs : Tᵀ = T)
    (hr : ∀ i, ∑ j, T i j = 12) :
    let E := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1) -
      Matrix.of (fun _ _ => (288 : ℤ))
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T
    Eᵀ = E ∧ (∀ i, ∑ j, E i j = 0) ∧ T * E = E * T ∧
    T * D + E = D * D - (12 : ℤ) • D := by
  let P := T*T + (2 : ℤ) • T
  let Q := T*T + T - (12 : ℤ) • 1
  let U : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => (2 : ℤ))
  have q : Qᵀ = Q := by
    simp only [Q, transpose_sub, transpose_add, transpose_mul, transpose_smul, transpose_one, hs]
  have p : Pᵀ = P := by
    simp only [P, transpose_add, transpose_mul, transpose_smul, hs]
  have pp : ∀ i, ∑ j, P i j = 168 := by
    intro i
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hr, constantMul T T 12 12 hr hr]
    norm_num
  have qq : ∀ i, ∑ j, Q i j = 144 := by
    intro i
    simp only [Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hr,
      constantMul T T 12 12 hr hr, Matrix.one_apply]
    simp
  have uu : ∀ i, ∑ j, U i j = 168 := by intro i; norm_num [U]
  have pq : Q * P = P * Q := by
    simp only [P, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    module
  have tp : T * (P * Q) = P * Q * T := by
    simp only [P, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
  let C : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => (288 : ℤ))
  change (P * Q - C)ᵀ = P * Q - C ∧ (∀ i, ∑ j, (P * Q - C) i j = 0) ∧
    T * (P * Q - C) = (P * Q - C) * T ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_mul, p, q, pq]; rfl
  · intro i
    rw [show ∑ j, (P*Q-C) i j = (∑ j, (P*Q) i j) - ∑ j, C i j by
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib], constantMul P Q 168 144 pp qq]
    norm_num [C]
  · rw [Matrix.mul_sub, Matrix.sub_mul, tp]
    rw [show T * C = C * T from (rightFlat T 12 288 hr).trans (leftFlat T 12 288 hs hr).symm]
  · have hD : (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) + U - T*T - T = U - Q := by
      unfold Q
      abel
    have h₁ : P * U = U * U := (rightFlat P 168 2 pp).trans (rightFlat U 168 2 uu).symm
    have h₂ : U * Q = C := by
      change Matrix.of (fun _ _ => (2 : ℤ)) * Q = Matrix.of (fun _ _ => (144 : ℤ) * 2)
      exact leftFlat Q 144 2 q qq
    have h₃ : T + (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) + Q = P := by
      unfold Q P
      module
    rw [hD]
    have h₄ : (P - U) * (U - Q) = C - P*Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub U U, h₁, h₂]
      abel
    rw [← h₃] at h₄
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h₄
    rw [h₃] at h₄
    change T * (U-Q) + (P*Q-C) = (U-Q)*(U-Q) - (12 : ℤ) • (U-Q)
    rw [Matrix.sub_mul U Q]
    linear_combination (norm := module) h₄

lemma halfBudget {X : Type} [Fintype X] [DecidableEq X] (E : Matrix X X ℤ)
    (hs : Eᵀ = E) (hr : ∀ i, ∑ j, E i j = 0)
    (low : (∑ i, ∑ j, max (E i j) 0) ≤ 15) (i : X) :
    (∑ j, max (E i j) 0) ≤ 7 := by
  have half (A : Matrix X X ℤ) (s : Aᵀ = A) (h : A i i ≤ 0)
      (b : (∑ j, ∑ k, max (A j k) 0) ≤ 15) :
      (∑ j, max (A i j) 0) ≤ 7 := by
    have z : (∑ j, ((if j = i then ∑ k, max (A i k) 0 else 0) + max (A i j) 0)) ≤
        ∑ j, ∑ k, max (A j k) 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases he : j = i
      · subst j; simp [max_eq_right h]
      · have s' : A i j = A j i := congrArg (fun B => B j i) s
        rw [if_neg he, zero_add, s']
        exact Finset.single_le_sum (f := fun k => max (A j k) 0)
          (fun k _ => le_max_right _ _) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)] at z
    omega
  by_cases he : E i i ≤ 0
  · exact half E hs he low
  · have neg (j : X) : ∑ k, max ((-E) j k) 0 = ∑ k, max (E j k) 0 := by
      calc
        _ = ∑ k, (max (E j k) 0 - E j k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Matrix.neg_apply]; omega
        _ = _ := by rw [Finset.sum_sub_distrib, hr, sub_zero]
    rw [← neg i]
    exact half (-E) (by rw [transpose_neg, hs]) (by rw [Matrix.neg_apply]; omega)
      (by simpa only [neg] using low)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Conway99Graph_conway99Graph_R1_H1_R1.H1 := by
  rintro ⟨T, hs, h⟩ deg entries gap
  dsimp only at h
  have hr := deg T hs (by
    apply le_trans _ (show (15 : ℤ) ≤ 275 by decide)
    apply le_trans _ h
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_max_left _ _)
  let E := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1) -
      Matrix.of (fun _ _ => (288 : ℤ))
  have low : (∑ i, ∑ j, max (E i j) 0) ≤ 15 := by
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simp only [E, Matrix.sub_apply, of_apply, hr]
    exact le_of_eq (congrArg (fun a : ℤ => max a 0) (by ring))
  obtain ⟨s, z, c, q⟩ := regularFacts T hs hr
  obtain ⟨diag, bin, bound⟩ := entries T hs hr (halfBudget E s z low)
  have clear := gap 84 T E hs hr bin s z c low bound
  refine ⟨T, fun i j => congrArg (fun B => B j i) hs, diag, bin, hr, ?_⟩
  change _ + E = _ at q
  rwa [clear, add_zero] at q

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2
