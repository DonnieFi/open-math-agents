import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2
import Mathlib

/-
# Signed loss forces regularity

After multiplication by four the signed total splits as the sum of
squares of the row sums of W = (2T+27I)(T-12I), plus the sum of
1247 a² - 144 a over the integral row defects a. Any nonzero one
costs at least 1103, above four times the allowed signed total.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

open Matrix

private lemma gramSum {X : Type} [Fintype X] (A : Matrix X X ℤ) :
    (∑ i, ∑ j, (Aᵀ * A) i j) = ∑ k, (∑ j, A k j)^2 := by
  calc
    _ = ∑ i, ∑ k, A k i * ∑ j, A k j := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, pow_two]

private lemma completion {X : Type} [Fintype X] [DecidableEq X] (T : Matrix X X ℤ)
    (hs : Tᵀ = T) :
    let F := (T*T + (2 : ℤ) • T) * (T*T + T - (12 : ℤ) • 1)
    let Y := T - (12 : ℤ) • (1 : Matrix X X ℤ)
    let W := ((2 : ℤ) • T + (27 : ℤ) • (1 : Matrix X X ℤ)) * Y
    (4 : ℤ) • (F - (7980 : ℤ) • T + (71568 : ℤ) • (1 : Matrix X X ℤ)) =
      Wᵀ * W + (1247 : ℤ) • (Yᵀ * Y) - (144 : ℤ) • Y := by
  dsimp only
  simp only [transpose_mul, transpose_sub, transpose_add, transpose_smul, transpose_one, hs,
    Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

private lemma charge (v : ℤ) :
    0 ≤ 1247 * v^2 - 144*v ∧ (1247 * v^2 - 144*v ≤ 1100 → v = 0) := by
  have a : 0 ≤ v * (v - 1) := by
    rcases le_or_gt v 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  have h : 1103*v^2 ≤ 1247*v^2 - 144*v := by linarith only [a]
  have sq := sq_nonneg v
  refine ⟨by linarith only [sq, h], fun b => ?_⟩
  have u : v^2 = 0 := by omega
  exact sq_eq_zero_iff.mp u

private theorem regular : H2 := by
  intro T hs F limit
  let Y := T - (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ)
  let W := ((2 : ℤ) • T + (27 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ)) * Y
  let a := fun i => ∑ j, Y i j
  have ar (i) : a i = (∑ j, T i j) - 12 := by
    simp only [a, Y, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.one_apply]
    simp
  let M := (4 : ℤ) • (F - (7980 : ℤ) • T + (71568 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ))
  have mn (i) : ∑ j, M i j = 4 * ∑ j, (F i j - 95 * (∑ k, T i k) + 852) := by
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.one_apply]
    simp
    ring
  have hM : (∑ i, ∑ j, M i j) ≤ 1100 := by
    simp only [mn, ← Finset.mul_sum]
    linarith only [limit]
  have eq : M = Wᵀ * W + (1247 : ℤ) • (Yᵀ * Y) - (144 : ℤ) • Y := completion T hs
  have h : (∑ i, (1247 * (a i)^2 - 144 * a i)) ≤ 1100 := by
    rw [eq] at hM
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, gramSum] at hM
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, a]
    have hw : 0 ≤ ∑ i, (∑ j, W i j)^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith only [hM, hw]
  intro i
  have h₀ := (charge (a i)).2 ((Finset.single_le_sum
    (f := fun k => 1247 * (a k)^2 - 144*a k)
    (fun k _ => (charge (a k)).1) (Finset.mem_univ i)).trans h)
  exact sub_eq_zero.mp ((ar i).symm.trans h₀)

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2.H2 :=
  OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R2.regular
