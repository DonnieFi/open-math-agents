import OMAReductions.R_Conway99Graph_conway99Graph_R2_H1_R3
import Mathlib

/-
# From a small interval loss to approximate moment equations

For V with Gram matrix G, set T = VᵀV - 63I and s = Vᵀ1. Replacing
the positive part of the off-diagonal penalty by its signed value,
and charging h² - 63h on the diagonal (h = Gᵢᵢ - 28), gives exactly
the sum of squares of T plus seven times the sum of squares of s.
The remaining budget controls the errors of nearest-endpoint rounding.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R3

private theorem energy {n d : ℕ} (hn : (n : ℝ) = 99) (hd : (d : ℝ) = 44)
    (V : Fin n → Fin d → ℝ)
    (G : Fin n → Fin n → ℝ) (g : ∀ i j, G i j = ∑ a, V i a * V j a)
    (T : Fin d → Fin d → ℝ)
    (t : ∀ a b, T a b = (∑ i, V i a * V i b) - (if a = b then 63 else 0)) :
    (∑ i, ∑ j, (G i j ^ 2 + 7 * G i j - 8 +
      (if i = j then 2556 - 126 * G i j else 0))) =
      (∑ a, ∑ b, T a b ^ 2) + 7 * ∑ a, (∑ i, V i a)^2 := by
  let H := fun a b => ∑ i, V i a * V i b
  have tr : ∑ i, G i i = ∑ a, H a a := by simp only [g, H]; rw [Finset.sum_comm]
  have lin : (∑ i, ∑ j, G i j) = ∑ a, (∑ i, V i a)^2 := by
    simp only [g, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm (f := fun a i => ∑ j, V i a * V j a)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have sq : (∑ i, ∑ j, G i j ^ 2) = ∑ a, ∑ b, H a b ^ 2 := by
    have exchange := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (x : Fin n × Fin n) (y : Fin d × Fin d) =>
        (V x.1 y.1 * V x.2 y.1) * (V x.1 y.2 * V x.2 y.2))
    simp only [Fintype.sum_prod_type] at exchange
    simp only [g, H, pow_two, Finset.sum_mul_sum]
    rw [exchange]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have shift (a b) : T a b ^ 2 = H a b ^ 2 +
      (if a = b then 3969 - 126 * H a b else 0) := by
    rw [t]
    unfold H
    split <;> ring
  simp only [shift, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hn, hd, ← Finset.mul_sum, tr, lin, sq]
  ring

private theorem endpoints (x : ℝ) :
    9 * |x - (if 2 * x < -7 then (-8 : ℝ) else 1)| ≤
      2 * (2 * max 0 ((x + 8) * (x - 1)) - (x^2 + 7 * x - 8)) := by
  have id : 2 * max 0 ((x + 8) * (x - 1)) - (x^2 + 7 * x - 8) =
      |(x + 8) * (x - 1)| := by
    rcases le_total 0 ((x + 8) * (x - 1)) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  rw [id, abs_mul]
  split
  · rw [sub_neg_eq_add]
    have p : 9 ≤ 2 * |x - 1| := by linarith [neg_le_abs (x - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left p (abs_nonneg (x + 8))]
  · have p : 9 ≤ 2 * |x + 8| := by linarith [le_abs_self (x + 8)]
    nlinarith only [mul_le_mul_of_nonneg_right p (abs_nonneg (x - 1))]

private theorem charges {n : ℕ}
    (G B L P : Fin n → Fin n → ℝ) (sym : ∀ i j, G i j = G j i)
    (b : ∀ i j, B i j = if i = j then 28 else if 2 * G i j < -7 then -8 else 1)
    (loss : ∀ i j, L i j = if i = j then (G i j - 28)^2 + 63 * |G i j - 28|
      else max 0 ((G i j + 8) * (G i j - 1)))
    (p : ∀ i j, P i j = G i j ^ 2 + 7 * G i j - 8 +
      (if i = j then 2556 - 126 * G i j else 0))
    (ok : (∑ i, ∑ j, L i j) ≤ 4) (pos : 0 ≤ ∑ i, ∑ j, P i j) :
    (∑ i, ∑ j, P i j) ≤ 4 ∧ ∀ i, ∑ j, |G i j - B i j| ≤ 1 := by
  have cost (i j) : P i j ≤ L i j := by
    rw [p, loss]
    by_cases e : i = j
    · rw [if_pos e, if_pos e]
      linarith [neg_le_abs (G i j - 28)]
    · rw [if_neg e, if_neg e]
      linarith only [le_max_right (0 : ℝ) ((G i j + 8) * (G i j - 1))]
  refine ⟨(Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => cost i j))).trans ok, ?_⟩
  intro r
  -- Mark both orientations of a row. The diagonal can pay twice.
  let w := fun i j => if i = r then |G r j - B r j| else 0
  have a : (∑ i, ∑ j, w i j) = ∑ j, |G r j - B r j| := by
    rw [Finset.sum_comm]
    simp only [w, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have c : (∑ i, ∑ j, w j i) = ∑ j, |G r j - B r j| := Finset.sum_comm.trans a
  have charge (i j) : 9 * (w i j + w j i) ≤ 2 * (2 * L i j - P i j) := by
    by_cases u : i = r
    · subst i
      by_cases v : j = r
      · subst j
        simp only [w, b, loss, p, if_true]
        linarith only [sq_nonneg (G r r - 28), abs_nonneg (G r r - 28),
          neg_le_abs (G r r - 28)]
      · simpa only [w, b, loss, p, if_true, if_neg v, if_neg (Ne.symm v),
          add_zero] using endpoints (G r j)
    · by_cases v : j = r
      · subst j
        simp only [w, b, loss, p, if_true, if_neg u, if_neg (Ne.symm u),
          sym i r, zero_add, add_zero]
        exact endpoints (G r i)
      · have nonneg : 0 ≤ L i j := by rw [loss]; split <;> positivity
        simp only [w, if_neg u, if_neg v]
        linarith only [cost i j, nonneg]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => charge i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, a, c] at total
  linarith only [total, ok, pos]

private theorem moments {n d : ℕ}
    (V : Fin n → Fin d → ℝ)
    (G : Fin n → Fin n → ℝ) (g : ∀ i j, G i j = ∑ a, V i a * V j a)
    (T : Fin d → Fin d → ℝ)
    (t : ∀ a b, T a b = (∑ i, V i a * V i b) - (if a = b then 63 else 0))
    (budget : (∑ a, ∑ b, T a b ^ 2) + 7 * (∑ a, (∑ i, V i a)^2) ≤ 4)
    (norm : ∀ i, G i i ≤ 29) :
    (∀ i, |∑ j, G i j| ≤ 6) ∧
    (∀ i j, |(∑ l, G i l * G l j) - 63 * G i j| ≤ 58) := by
  have weight : 0 ≤ ∑ a, ∑ b, T a b ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have centered : 0 ≤ ∑ a, (∑ i, V i a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sq (i) : ∑ a, V i a ^ 2 = G i i := by simp only [g, pow_two]
  have diag (i) : 0 ≤ G i i := by
    rw [← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro i
    have row : (∑ j, G i j) = ∑ a, V i a * ∑ j, V j a := by
      simp only [g, Finset.mul_sum]
      rw [Finset.sum_comm]
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (V i) (fun a => ∑ j, V j a)
    rw [sq] at c
    have b : (∑ a, (∑ j, V j a)^2) ≤ 1 := by linarith only [weight, budget]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs, row]
    exact c.trans ((mul_le_mul (norm i) b centered (by norm_num)).trans (by norm_num))
  · intro i j
    let v := fun x : Fin d × Fin d => V i x.1 * V j x.2
    let w := fun x : Fin d × Fin d => T x.1 x.2
    have product : (∑ l, G i l * G l j) - 63 * G i j = ∑ x, v x * w x := by
      have mix : (∑ l, G i l * G l j) =
          ∑ a, ∑ b, (V i a * V j b) * (∑ l, V l a * V l b) := by
        have z := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (l : Fin n) (x : Fin d × Fin d) =>
            (V i x.1 * V l x.1) * (V l x.2 * V j x.2))
        simp only [Fintype.sum_prod_type] at z
        simp only [g, Finset.sum_mul_sum]
        rw [z]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [mix, Fintype.sum_prod_type]
      simp only [v, w, t, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul, g i j]
      rw [mul_comm (63 : ℝ)]
    have cv : ∑ x, v x ^ 2 = G i i * G j j := by
      simp only [Fintype.sum_prod_type, v, mul_pow, ← sq, Finset.sum_mul_sum]
    have cw : ∑ x, w x ^ 2 ≤ 4 := by
      simp only [Fintype.sum_prod_type, w]
      linarith only [budget, centered]
    have up := mul_le_mul (norm i) (norm j) (diag j) (by norm_num)
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    rw [cv] at c
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs, product]
    exact c.trans ((mul_le_mul up cw (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num)).trans (by norm_num))

theorem stable : H2 := by
  intro V G loss ok B
  let T := fun a b => (∑ i, V i a * V i b) - (if a = b then (63 : ℝ) else 0)
  let P := fun i j => G i j ^ 2 + 7 * G i j - 8 +
    (if i = j then 2556 - 126 * G i j else 0)
  have ident : (∑ i, ∑ j, P i j) =
      (∑ a, ∑ b, T a b ^ 2) + 7 * ∑ a, (∑ i, V i a)^2 :=
    energy (by norm_num) (by norm_num) V G (fun _ _ => rfl) T (fun _ _ => rfl)
  have pos : 0 ≤ ∑ i, ∑ j, P i j := by rw [ident]; positivity
  have sym (i j) : G i j = G j i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨bound, near⟩ := charges G B loss P sym (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) ok pos
  rw [ident] at bound
  refine ⟨near, moments V G (fun _ _ => rfl) T (fun _ _ => rfl) bound ?_⟩
  intro i
  have e := (Finset.single_le_sum (f := fun j => |G i j - B i j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (near i)
  have k : B i i = 28 := by simp only [B, if_true]
  rw [k, abs_le] at e
  linarith only [e]

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R3

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R2_H1_R3.H2 :=
  OMA.R_Conway99Graph_conway99Graph_R2_H1_R3.stable
