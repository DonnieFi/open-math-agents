import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2
import Mathlib

/-
# Small commuting errors cannot hide in a degree-12 graph

At an active row z choose positions j,k of opposite signs. Every
vertex outside the active rows sees a balanced sum of z by commutation,
so if it sees j it also sees a negative position, and similarly for k.
An active vertex can cost one extra, not two: if it sees both j and k
then both contacts are already paid for by the common-neighbor counts.
This gives a lower bound of 24 on the bill. The codegree bounds first
force each active row to cost at least three, then cap the bill at 20.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

open Matrix

variable {n : ℕ}

private lemma zeroRow (z : Fin n → ℤ) (s : ∑ l, z l = 0)
    (r : ¬ 0 < ∑ l, max (z l) 0) (l : Fin n) : z l = 0 := by
  have h (k) : z k ≤ 0 := by
    have t := Finset.single_le_sum (f := fun u => max (z u) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ k)
    omega
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => h k)).mp s l (Finset.mem_univ _)

private lemma oppositeHit (b z : Fin n → ℤ) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (h : ∑ k, b k * z k = 0) (j : Fin n) (pos : 0 < z j) :
    b j ≤ ∑ k, if z k < 0 then b k else 0 := by
  have good (k : Fin n) : 0 ≤ if z k < 0 then b k else 0 := by
    split <;> have := hb k <;> omega
  by_contra! bad
  have one : b j = 1 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun k _ => good k)
    rcases hb j with e|e <;> omega
  have g (k) : 0 ≤ b k * z k := by
    by_cases hn : z k < 0
    · have u := Finset.single_le_sum (f := fun l => if z l < 0 then b l else 0)
        (fun l _ => good l) (Finset.mem_univ k)
      rw [if_pos hn] at u
      rw [show b k = 0 by have := hb k; omega, zero_mul]
    · exact mul_nonneg (by have := hb k; omega) (by omega)
  have v := Finset.single_le_sum (f := fun k => b k * z k)
    (fun k _ => g k) (Finset.mem_univ j)
  rw [one, one_mul, h] at v
  omega

private lemma countTwo (T : Matrix (Fin n) (Fin n) ℤ) (s : Tᵀ = T)
    (a : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (∑ x, T x a * (∑ l, if P l then T x l else 0)) =
      ∑ l, if P l then (T*T) l a else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : P l
  · simp only [if_pos h, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_comm, show T x l = T l x from congrArg (fun B => B l x) s]
  · simp [h]

private theorem cover (T E : Matrix (Fin n) (Fin n) ℤ)
    (ts : Tᵀ = T) (deg : ∀ a, ∑ x, T a x = 12)
    (bin : ∀ a b, T a b = 0 ∨ T a b = 1) (es : Eᵀ = E)
    (ez : ∀ x, ∑ y, E x y = 0) (comm : T * E = E * T)
    (i j k : Fin n) (pos : 0 < E i j) (neg : E i k < 0) :
    let r := fun l => ∑ v, max (E l v) 0
    24 ≤ ∑ l, ((if 0 < r l then (1 : ℤ) else 0) +
      (if E i l < 0 then (T*T) l j else 0) + (if 0 < E i l then (T*T) l k else 0)) := by
  intro r
  have point (x) : T x j + T x k ≤
      (if 0 < r x then (1 : ℤ) else 0) +
      T x j * (∑ l, if E i l < 0 then T x l else 0) +
      T x k * (∑ l, if 0 < E i l then T x l else 0) := by
    have u (l) : 0 ≤ if E i l < 0 then T x l else 0 := by
      split <;> have := bin x l <;> omega
    have v (l) : 0 ≤ if 0 < E i l then T x l else 0 := by
      split <;> have := bin x l <;> omega
    have a := Finset.sum_nonneg (s := Finset.univ) (fun l _ => u l)
    have b := Finset.sum_nonneg (s := Finset.univ) (fun l _ => v l)
    by_cases h : 0 < r x
    · have m := Finset.single_le_sum (f := fun l => if E i l < 0 then T x l else 0)
        (fun l _ => u l) (Finset.mem_univ k)
      rw [if_pos neg] at m
      rw [if_pos h]
      rcases bin x j with q|q <;> rcases bin x k with w|w <;>
        simp only [q, w, zero_mul, one_mul] at m ⊢ <;> omega
    · have t : ∑ l, T x l * E i l = 0 := by
        have f := congrArg (fun B => B x i) comm
        change (T * E) x i = (E * T) x i at f
        simp only [Matrix.mul_apply, zeroRow (E x) (ez x) h, zero_mul, Finset.sum_const_zero] at f
        rw [← f]
        exact Finset.sum_congr rfl (fun l _ => congrArg (fun z => T x l * z)
          (show E i l = E l i from congrArg (fun B => B l i) es))
      have m := oppositeHit (T x) (E i) (bin x) t j pos
      have p := oppositeHit (T x) (fun l => -E i l) (bin x)
        (by simp only [mul_neg, Finset.sum_neg_distrib, t, neg_zero]) k (by omega)
      simp only [neg_lt_zero] at p
      rw [if_neg h]
      rcases bin x j with q|q <;> rcases bin x k with w|w <;>
        simp only [q, w, zero_mul, one_mul] at m p ⊢ <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have col (l : Fin n) : ∑ x, T x l = 12 :=
    (Finset.sum_congr rfl (fun x _ => show T x l = T l x from
      congrArg (fun B => B l x) ts)).trans (deg l)
  simp only [Finset.sum_add_distrib, col, countTwo T ts j (fun l => E i l < 0),
    countTwo T ts k (fun l => 0 < E i l)] at h
  simp only [Finset.sum_add_distrib]
  exact h

private theorem noErrors : H4 := by
  intro n T E ts d bin es z c r budget pair
  have loc (i l) : ¬ 0 < r l → E i l = 0 := by
    intro h
    rw [show E i l = E l i from congrArg (fun B => B l i) es]
    exact zeroRow (E l) (z l) h i
  have pick (i) (h : 0 < r i) : ∃ j k, 0 < E i j ∧ E i k < 0 := by
    have p : ∃ j, 0 < E i j := by
      by_contra! no
      have w : r i ≤ 0 := Finset.sum_nonpos (fun j _ => max_le (no j) le_rfl)
      omega
    obtain ⟨j,jp⟩ := p
    have q : ∃ k, E i k < 0 := by
      by_contra! no
      have w := Finset.single_le_sum (f := E i) (fun k _ => no k) (Finset.mem_univ j)
      rw [z] at w
      omega
    obtain ⟨k,kp⟩ := q
    exact ⟨j,k,jp,kp⟩
  have big (i) (h : 0 < r i) : 3 ≤ r i := by
    obtain ⟨j,k,jp,kp⟩ := pick i h
    have u := cover T E ts d bin es z c i j k jp kp
    have v : (24 : ℤ) ≤ ∑ l, (r l + 2 * (2 * max (E i l) 0 - E i l)) := by
      apply u.trans
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : 0 < r l
      · rw [if_pos hl]
        rcases lt_trichotomy (E i l) 0 with a|a|a
        · have q := pair l j (by rintro rfl; omega) hl
          rw [if_pos a, if_neg (by omega : ¬ 0 < E i l)]
          split at q <;> omega
        · simp only [a, lt_self_iff_false, if_false]; omega
        · have q := pair l k (by rintro rfl; omega) hl
          rw [if_neg (by omega : ¬ E i l < 0), if_pos a]
          split at q <;> omega
      · have g : 0 ≤ r l := Finset.sum_nonneg fun _ _ => le_max_right _ _
        rw [if_neg hl, loc i l hl]
        simp; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, z] at v
    change (24 : ℤ) ≤ (∑ l, r l) + 2 * (2 * r i - 0) at v
    omega
  have done (i) : ¬ 0 < r i := by
    intro h
    obtain ⟨j,k,jp,kp⟩ := pick i h
    have u := cover T E ts d bin es z c i j k jp kp
    have v : 3 * (24 : ℤ) ≤ ∑ l, 4 * r l := by
      apply (mul_le_mul_of_nonneg_left u (show (0:ℤ) ≤ 3 by decide)).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : 0 < r l
      · have hs := big l hl
        rw [if_pos hl]
        rcases lt_trichotomy (E i l) 0 with a|a|a
        · have q := pair l j (by rintro rfl; omega) hl
          rw [if_neg (not_lt.mpr hs)] at q
          rw [if_pos a, if_neg (by omega : ¬ 0 < E i l)]
          omega
        · simp only [a, lt_self_iff_false, if_false]; omega
        · have q := pair l k (by rintro rfl; omega) hl
          rw [if_neg (not_lt.mpr hs)] at q
          rw [if_neg (by omega : ¬ E i l < 0), if_pos a]
          omega
      · have g : 0 ≤ r l := Finset.sum_nonneg fun _ _ => le_max_right _ _
        rw [if_neg hl, loc i l hl]
        simp; omega
    rw [← Finset.mul_sum] at v
    omega
  ext i l
  exact loc i l (done l)

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2.H4 :=
  OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2.noErrors
