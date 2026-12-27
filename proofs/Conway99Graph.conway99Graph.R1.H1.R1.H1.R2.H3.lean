import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2
import Mathlib

/-
# A local row bound for the exterior quartic

D = 12I + 2J - T² - T, X = TD. The two integer costs in row i are
a = 2 - Dᵢᵢ and b = (D²)ᵢᵢ - 24. Using the identity for X² and
the gap between 3 and 4 yields 240a + 20b ≤ 48 + (23 + 4a + b)r,
where r is the one-sided error in that row. This forces a = 0 for
r ≤ 7, and b controls the common neighbors of an active vertex.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

open Matrix

private lemma identities (T : Matrix (Fin 84) (Fin 84) ℤ)
    (s : Tᵀ = T) (h : ∀ i, ∑ j, T i j = 12) :
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T * T - T
    let X := T * D
    let E := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1) -
      Matrix.of (fun _ _ => (288 : ℤ))
    Dᵀ = D ∧ Xᵀ = X ∧ (∀ i, ∑ j, D i j = 24) ∧ (∀ i, ∑ j, X i j = 288) ∧
    D * D = (12 : ℤ) • D + X + E ∧ X * X = Matrix.of (fun _ _ => (1056 : ℤ)) -
      (20 : ℤ) • X + ((2 : ℤ) • 1 - D - (2 : ℤ) • T) * E := by
  intro D X E
  let P := T*T + (2 : ℤ) • T
  let Q := T*T + T - (12 : ℤ) • 1
  let V : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => (48 : ℤ))
  let U : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => (2 : ℤ))
  have d : Dᵀ = D := by
    simp only [D, transpose_sub, transpose_add, transpose_smul, transpose_one, transpose_mul, s]
    rfl
  have dr (i) : ∑ j, D i j = 24 := by
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.one_apply, of_apply, h, constantMul T T 12 12 h h]
    norm_num
  have pr (i) : ∑ j, P i j = 168 := by
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, h, constantMul T T 12 12 h h]
    norm_num
  obtain ⟨es, _, _, e⟩ := regularFacts T s h
  change Eᵀ = E at es
  change X + E = D * D - (12 : ℤ) • D at e
  have dd : D * D = (12 : ℤ) • D + X + E := by
    linear_combination (norm := module) -e
  have xs : Xᵀ = X := by
    have r := congrArg Matrix.transpose dd
    rw [transpose_mul, transpose_add, transpose_add, transpose_smul, d, es, dd] at r
    exact (add_left_cancel (add_right_cancel r)).symm
  have dt : D * T = X := by
    change (T*D)ᵀ = X at xs
    rwa [transpose_mul, d, s] at xs
  have tx : T * X = V - (2 : ℤ) • X - E := by
    have du : D = U - Q := by
      change (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) + U - T*T - T = _
      unfold Q; abel
    have l : P * D = V - E := by
      rw [du, Matrix.mul_sub, show P * U = Matrix.of (fun _ _ => (336 : ℤ)) from
        rightFlat P 168 2 pr]
      change _ = V - (P * Q - Matrix.of (fun _ _ => (288 : ℤ)))
      ext i j
      simp only [Matrix.sub_apply, V, of_apply]
      ring
    unfold P at l
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc] at l
    change T * X + (2 : ℤ) • X = V - E at l
    linear_combination (norm := module) l
  have dx : D * X = (12 : ℤ) • X + T * X + T * E := by
    calc
      D * X = T * (D * D) := by
        change D * (T * D) = _
        rw [← Matrix.mul_assoc, dt, ← Matrix.mul_assoc]
      _ = _ := by rw [dd, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul]
  refine ⟨d, xs, dr, constantMul T D 12 24 h dr, dd, ?_⟩
  have dv : D * V = Matrix.of (fun _ _ => (1056 : ℤ)) + (2 : ℤ) • V := by
    rw [show D * V = Matrix.of (fun _ _ => (1152 : ℤ)) from rightFlat D 24 48 dr]
    ext i j
    norm_num [V]
  have dist (B : Matrix (Fin 84) (Fin 84) ℤ) :
      ((2 : ℤ) • 1 - B - (2 : ℤ) • T) * E = (2 : ℤ) • E - B * E - (2 : ℤ) • (T * E) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [show X * X = D * (T * X) from (by rw [← Matrix.mul_assoc D T X, dt]),
    tx, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, dv, dx, tx, dist D]
  module

private lemma positiveProduct (x : ℤ) : 0 ≤ x * (x - 1) := by
  by_cases h : x ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma squareDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (s : Aᵀ = A) (i) :
    (A * A) i i = ∑ k, A i k * A i k := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [show A k i = A i k from congrArg (fun B => B i k) s]

private lemma lowerX (X : Matrix (Fin 84) (Fin 84) ℤ)
    (s : Xᵀ = X) (i) (h : ∑ k, X i k = 288) : 1008 ≤ (X * X) i i := by
  have g : 0 ≤ ∑ k, (X i k * X i k - 7 * X i k + 12) := by
    apply Finset.sum_nonneg
    intro k _
    linarith only [positiveProduct (X i k - 3)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h] at g
  rw [squareDiag X s]
  norm_num at g
  omega

private lemma budgetStep {n : ℕ} (e w : Fin n → ℤ) (lo hi : ℤ)
    (s : ∑ k, e k = 0) (h : ∀ k, lo ≤ 2 * w k ∧ 2 * w k ≤ hi) :
    2 * (∑ k, w k * e k) ≤ (hi-lo) * (∑ k, max (e k) 0) := by
  have q : ∑ k, 2 * (w k * e k) ≤ ∑ k, ((hi-lo) * max (e k) 0 + lo * e k) := by
    apply Finset.sum_le_sum
    intro k _
    rcases le_total 0 (e k) with g|g
    · rw [max_eq_left g]
      linarith only [mul_le_mul_of_nonneg_right (h k).2 g]
    · rw [max_eq_right g]
      linarith only [mul_le_mul_of_nonpos_right (h k).1 g]
  rwa [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s,
    mul_zero, add_zero] at q

private lemma getBounds (a b r : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 7)
    (h : 240*a + 20*b ≤ 48 + (23+4*a+b)*r) :
    a = 0 ∧ (∀ (d c : ℤ), 2 + d*(d-1) ≤ b → c+d ≤ 2 → 0 < r →
      c ≤ r + if r < 3 then 1 else 0) := by
  have h₀ : 13*b + 212*a ≤ 209 := by
    linarith only [h, mul_le_mul_of_nonneg_left hr (show 0 ≤ 23+4*a+b by omega)]
  have a0 : a = 0 := by omega
  subst a
  refine ⟨rfl, ?_⟩
  intro d c k w p
  interval_cases r <;> norm_num at h ⊢ <;> by_contra! bad <;>
    nlinarith only [k, w, h, bad]

private lemma rowCharges (T D : Matrix (Fin 84) (Fin 84) ℤ)
    (s : Tᵀ = T) (d : Dᵀ = D)
    (i : Fin 84) (td : ∑ j, T i j = 12) (dd : ∑ j, D i j = 24)
    (link : D i i = 14 - (T*T) i i - T i i) :
    let a := 2 - D i i
    let b := (D*D) i i - 24
    let R := (2 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) - D - (2 : ℤ) • T
    0 ≤ a ∧ 0 ≤ b ∧
    (∀ k, -6 - 2*a - b ≤ 2 * R i k ∧ 2 * R i k ≤ 6*a + b) ∧
    (a = 0 → T i i = 0 ∧ (∀ k, T i k = 0 ∨ T i k = 1) ∧
      ∀ k, i ≠ k → 2 + D i k * (D i k - 1) ≤ b) := by
  intro a b R
  let p := fun k => T i k * (T i k - 1) + if i = k then T i k else 0
  let q := fun k => D i k * (D i k - 1)
  have pi : p i = T i i * T i i := by simp only [p, if_true]; ring
  have pos (k) : 0 ≤ p k := by
    by_cases h : i = k
    · subst k; rw [pi]; exact mul_self_nonneg _
    · simp only [p, if_neg h, add_zero]
      exact positiveProduct _
  have posq (k) : 0 ≤ q k := positiveProduct _
  have ap : (∑ k, p k) = a := by
    simp only [p, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), td, ← squareDiag T s, a, link]
    ring
  have bq : (∑ k, q k) = b := by
    simp only [q, mul_sub, mul_one, Finset.sum_sub_distrib, dd, ← squareDiag D d, b]
  have h (k) : p k ≤ a :=
    (Finset.single_le_sum (f := p) (fun l _ => pos l) (Finset.mem_univ k)).trans_eq ap
  have l (k) : q k ≤ b :=
    (Finset.single_le_sum (f := q) (fun j _ => posq j) (Finset.mem_univ k)).trans_eq bq
  have ha := (pos i).trans (h i)
  have hb := (posq i).trans (l i)
  refine ⟨ha, hb, ?_, ?_⟩
  · intro k
    by_cases e : i = k
    · subst k
      have t : T i i * T i i ≤ a := pi ▸ h i
      have f : R i i = a - 2 * T i i := by
        simp only [R, a, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, if_true]
        ring
      rw [f]
      constructor <;> linarith only [positiveProduct (T i i), positiveProduct (-T i i), t, ha, hb]
    · have t : T i k * (T i k - 1) ≤ a := by simpa only [p, if_neg e, add_zero] using h k
      have u : D i k * (D i k - 1) ≤ b := l k
      have f : R i k = -D i k - 2*T i k := by
        simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, if_neg e]
        ring
      rw [f]
      constructor
      · linarith only [t, u, positiveProduct (T i k - 1), positiveProduct (D i k - 1)]
      · linarith only [t, u, positiveProduct (-T i k), positiveProduct (-D i k), ha]
  · intro hz
    have z (k) : p k = 0 := le_antisymm ((h k).trans_eq hz) (pos k)
    have diag := mul_self_eq_zero.mp (pi.symm.trans (z i))
    refine ⟨diag, ?_, ?_⟩
    · intro k
      by_cases e : i = k
      · subst k; exact Or.inl diag
      · have g : T i k * (T i k - 1) = 0 := by simpa only [p, if_neg e, add_zero] using z k
        rcases mul_eq_zero.mp g with a₁|a₁
        · exact Or.inl a₁
        · exact Or.inr (sub_eq_zero.mp a₁)
    · intro k neq
      have qi : q i = 2 := by
        have qt : D i i = 2 := by unfold a at hz; omega
        simp [q, qt]
      have c : (∑ t, ((if t = i then q i else 0) + (if t = k then q k else 0))) ≤ ∑ t, q t := by
        apply Finset.sum_le_sum
        intro t _
        by_cases e : t = i
        · subst t; simp [neq]
        by_cases f : t = k
        · subst t; simp [e]
        simp only [if_neg e, if_neg f, add_zero]
        exact posq t
      rw [bq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ k), qi] at c
      exact c

private theorem graph : H3 := by
  intro T ts tr E r budget
  let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
    Matrix.of (fun _ _ => (2 : ℤ)) - T*T - T
  let X := T * D
  let R := (2 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) - D - (2 : ℤ) • T
  obtain ⟨ds, xs, dr, xr, dd, xx⟩ := identities T ts tr
  obtain ⟨es, ez, _, _⟩ := regularFacts T ts tr
  change Eᵀ = E at es
  change D * D = (12 : ℤ) • D + X + E at dd
  change X * X = Matrix.of (fun _ _ => (1056 : ℤ)) - (20 : ℤ) • X + R * E at xx
  have result (i) : T i i = 0 ∧ (∀ j, T i j = 0 ∨ T i j = 1) ∧
      (∀ j, i ≠ j → 0 < r i → (T*T) i j ≤ r i + if r i < 3 then 1 else 0) := by
    let a := 2 - D i i
    let b := (D*D) i i - 24
    have link : D i i = 14 - (T*T) i i - T i i := by
      simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, of_apply, if_true]
      ring
    obtain ⟨ha, hb, hR, finish⟩ := rowCharges T D ts ds i (tr i) (dr i) link
    have fee : (R*E) i i ≤ (3+4*a+b) * r i := by
      have g := budgetStep (E i) (R i) (-6-2*a-b) (6*a+b) (ez i) hR
      have g₁ : (R*E) i i = ∑ k, R i k * E i k := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [show E k i = E i k from congrArg (fun B => B i k) es]
      rw [g₁]
      change _ ≤ _ * (∑ k, max (E i k) 0)
      linarith only [g]
    have diagD : (D*D) i i = 12 * D i i + X i i + E i i := by
      rw [dd]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have diagX : (X*X) i i = 1056 - 20 * X i i + (R*E) i i := by
      rw [xx]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, of_apply]
    have e : E i i ≤ r i := (le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j => max (E i j) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i))
    have v : 240*a + 20*b ≤ 48 + (23+4*a+b)*r i := by
      have lo := lowerX X xs i (xr i)
      unfold a b at fee ⊢
      linarith only [diagD, diagX, lo, e, fee]
    obtain ⟨az, f⟩ := getBounds a b (r i) ha hb (budget i) v
    obtain ⟨diag, bits, bound⟩ := finish az
    refine ⟨diag, bits, ?_⟩
    intro j h active
    apply f (D i j) _ (bound j h) _ active
    have bit := bits j
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, of_apply, if_neg h]
    omega
  exact ⟨fun i => (result i).1, fun i => (result i).2.1, fun i => (result i).2.2⟩

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2.H3 :=
  OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2.graph
