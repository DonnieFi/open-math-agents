import OMAReductions.R_Conway99Graph_conway99Graph_R2_H1_R3
import Mathlib

/-
# Recognize the discrete graph from approximate moment equations

Write B = 27I + J - 9A. Its row sums are multiples of 9, and once
they vanish the entries of B² - 63B are multiples of 81. To control
the perturbation in the latter, shift the two factors by 31I and 32I.
Their full entrywise bounds are then only 8 and 9.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R3

private theorem entry {n : ℕ} (f : Fin n → ℝ)
    (small : ∑ i, |f i| ≤ 1) (i) : |f i| ≤ 1 :=
  (Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans small

private theorem perturb {n : ℕ} (B G : Fin n → Fin n → ℝ)
    (syB : ∀ i j, B i j = B j i) (syG : ∀ i j, G i j = G j i)
    (small : ∀ i, ∑ j, |G i j - B i j| ≤ 1)
    (sh : ∀ i j, |B i j - (if i = j then 31 else 0)| ≤ 8)
    (sh' : ∀ i j, |B i j - (if i = j then 32 else 0)| ≤ 8)
    (i j) :
    |((∑ l, B i l * B l j) - 63 * B i j) -
      ((∑ l, G i l * G l j) - 63 * G i j)| ≤ 17 := by
  let p := fun l => (B i l - (if i = l then 31 else 0)) * (B l j - G l j)
  let q := fun l => (B i l - G i l) * (G l j - (if l = j then 32 else 0))
  have idp : (∑ l, p l) = (∑ l, B i l * B l j) - (∑ l, B i l * G l j) -
      31 * (B i j - G i j) := by
    simp only [p, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub]
    ring
  have idq : (∑ l, q l) = (∑ l, B i l * G l j) - (∑ l, G i l * G l j) -
      (B i j - G i j) * 32 := by
    simp only [q, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_mul]
  have bp : |∑ l, p l| ≤ 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l, 8 * |G j l - B j l| := by
        apply Finset.sum_le_sum
        intro l _
        unfold p
        rw [abs_mul, abs_sub_comm (B l j), syG l j, syB l j]
        exact mul_le_mul_of_nonneg_right (sh i l) (abs_nonneg _)
      _ ≤ 8 := by rw [← Finset.mul_sum]; linarith only [small j]
  have bq : |∑ l, q l| ≤ 9 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l, |G i l - B i l| * 9 := by
        apply Finset.sum_le_sum
        intro l _
        unfold q
        rw [abs_mul, abs_sub_comm (B i l)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (abs_sub_le (G l j) (B l j) _).trans ?_
        have r := entry (fun b => G l b - B l b) (small l) j
        linarith only [r, sh' l j]
      _ ≤ 9 := by rw [← Finset.sum_mul]; linarith only [small i]
  rw [abs_le] at bp bq ⊢
  constructor <;> linarith only [idp, idq, bp, bq]

private theorem rounded {n : ℕ} (hn : (n : ℝ) = 99)
    (G : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℤ)
    (sy : ∀ i j, G i j = G j i) (sym : ∀ i j, A i j = A j i)
    (diag : ∀ i, A i i = 0) (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (B : Fin n → Fin n → ℝ)
    (formula : ∀ i j, B i j = (if i = j then 27 else 0) + 1 - 9 * A i j)
    (small : ∀ i, ∑ j, |G i j - B i j| ≤ 1)
    (row : ∀ i, |∑ j, G i j| ≤ 7)
    (prod : ∀ i j, |(∑ l, G i l * G l j) - 63 * G i j| ≤ 63) :
    (∀ i, ∑ j, A i j = 14) ∧
    (∀ i j, A i j + (∑ l, A i l * A l j) = (if i = j then (14 : ℤ) - 2 else 0) + 2) := by
  have reg (i) : ∑ j, A i j = 14 := by
    have sum : (∑ j, B i j) = 126 - 9 * (∑ j, A i j : ℤ) := by
      simp only [formula, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hn, ← Finset.mul_sum, Int.cast_sum]
      ring
    have diff := (Finset.abs_sum_le_sum_abs (fun j => G i j - B i j)
      Finset.univ).trans (small i)
    rw [Finset.sum_sub_distrib, abs_le] at diff
    have near : |126 - 9 * ((∑ j, A i j : ℤ) : ℝ)| ≤ 8 := by
      rw [abs_le]
      constructor <;> linarith only [sum, diff, abs_le.mp (row i)]
    have z : |126 - 9 * (∑ j, A i j : ℤ)| ≤ 8 := by exact_mod_cast near
    rw [abs_le] at z
    omega
  refine ⟨reg, ?_⟩
  have syB (i j) : B i j = B j i := by
    simp only [formula, eq_comm (a := j), sym j i]
  have shift (k : ℝ) (lk : 31 ≤ k) (uk : k ≤ 32) (i j) :
      |B i j - (if i = j then k else 0)| ≤ 8 := by
    rw [formula]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, diag, Int.cast_zero, abs_le]
      constructor <;> linarith
    · rw [if_neg h, if_neg h]
      rcases bit i j with e | e <;> norm_num [e]
  intro i j
  have est := perturb B G syB sy small (shift 31 le_rfl (by norm_num))
    (shift 32 (by norm_num) le_rfl) i j
  let z := A i j + (∑ l, A i l * A l j) - ((if i = j then (14 : ℤ) - 2 else 0) + 2)
  have gap : (∑ l, B i l * B l j) - 63 * B i j = 81 * (z : ℝ) :=
    centered_walk hn A sym reg B formula i j
  have near : |81 * (z : ℝ)| ≤ 80 := by
    rw [abs_le]
    constructor <;> linarith only [gap, abs_le.mp est, abs_le.mp (prod i j)]
  have int : |81 * z| ≤ 80 := by exact_mod_cast near
  rw [abs_le] at int
  exact sub_eq_zero.mp (show z = 0 by omega)

theorem certifies : H3 := by
  intro G A B sy sym diag bit small row prod
  exact rounded (by norm_num : ((99 : ℕ) : ℝ) = 99) G A sy sym diag bit B
    (fun _ _ => rfl) small row prod

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R3

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R2_H1_R3.H3 :=
  OMA.R_Conway99Graph_conway99Graph_R2_H1_R3.certifies
