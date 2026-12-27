import OMAReductions.R_Conway99Graph_conway99Graph_R2_H1_R1
import Mathlib

/-
# The gap below scale ten

Take a to be the least residue of the sum of all entries of B.
The symmetric lift T with row sums −a has defect a(a+t)/99.
Each off-diagonal integer z pays z(z+1) ≥ 0. Completing the square
in the diagonal entry gives an inequality in t and a alone.
Its four borderline cases have constant diagonal. Two are then
impossible by the integrality of the trace of a rational projection.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R1

open Matrix

private theorem nine_dvd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hq : B * B = (9 : ℤ) • B) : (9 : ℤ) ∣ B.trace := by
  let C := B.map (Int.castRingHom ℚ)
  have cc : C * C = (9 : ℚ) • C := by
    dsimp only [C]
    rw [← Matrix.map_mul, hq]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  let E := (1/9 : ℚ) • C
  have ee : E * E = E := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_smul, cc, smul_smul, smul_smul]
    norm_num
  have proj : LinearMap.IsProj (LinearMap.range E.toLin') E.toLin' := by
    constructor
    · intro x
      exact LinearMap.mem_range_self _ _
    · rintro _ ⟨y, rfl⟩
      have e : E.toLin'.comp E.toLin' = E.toLin' := by rw [← Matrix.toLin'_mul, ee]
      exact LinearMap.congr_fun e y
  have tr : C.trace = (B.trace : ℚ) := by simp [C, Matrix.trace]
  have r := proj.trace
  rw [Matrix.trace_toLin'_eq, show E = (1/9 : ℚ) • C from rfl,
    Matrix.trace_smul, smul_eq_mul, tr] at r
  refine ⟨(Module.finrank ℚ (LinearMap.range E.toLin') : ℤ), ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

private theorem row_bound {n : ℕ} {t a m : ℤ}
    (T : Matrix (Fin n) (Fin n) ℤ)
    (sym : ∀ i j, T i j = T j i)
    (rows : ∀ i, ∑ j, T i j = -a)
    (eq : T * T - t • T = Matrix.of (fun _ _ => m))
    (hm : a * (a + t) = 99 * m) (i : Fin n) :
    99 * (2 * T i i - (t-1))^2 ≤ 99 * (t-1)^2 + 4*a*(a+t-99) := by
  have nn : 0 ≤ ∑ j, (T i j * T j i + T i j -
      (if i = j then T i i * T i i + T i i else 0)) := by
    apply Finset.sum_nonneg
    intro j _
    split
    · subst j; simp
    · rw [sym j i, sub_zero]
      by_cases h : 0 ≤ T i j
      · nlinarith [sq_nonneg (T i j)]
      · have : T i j ≤ -1 := by omega
        nlinarith
  have d := congrArg (fun N => N i i) eq
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply] at d
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, rows,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at nn
  linarith

private theorem scales : ∀ b : Fin 10, ∀ c : Fin 99,
    let t := (b.val : ℤ)
    let a := (c.val : ℤ)
    0 < t → 0 < a → (a + t) % 99 ≠ 0 → a * (a + t) % 99 = 0 →
    0 ≤ 99 * (t-1)^2 + 4*a*(a+t-99) →
    99 * (t-1)^2 + 4*a*(a+t-99) = 0 ∧
    ((t = 7 ∧ (a = 11 ∨ a = 81)) ∨ (t = 9 ∧ (a = 24 ∨ a = 66))) := by decide

theorem gap : H3 := by
  intro t B ht hlt hs hq s h₀ h₁
  let a := s % 99
  have ha : 0 < a ∧ a < 99 := by
    rw [Int.dvd_iff_emod_eq_zero] at h₀
    dsimp only [a]
    omega
  have hat : (a + t) % 99 ≠ 0 := by
    rw [Int.dvd_iff_emod_eq_zero] at h₁
    dsimp only [a]
    omega
  have hd : (99 : ℤ) ∣ s * (s + t) := by simpa [s] using column_identity B hs hq
  have modE : a ≡ s [ZMOD 99] := by
    change a % 99 = s % 99
    dsimp only [a]
    omega
  have hp : a * (a + t) % 99 = 0 :=
    Eq.trans (show a * (a + t) % 99 = s * (s + t) % 99 from
      modE.mul (modE.add (Int.ModEq.refl t))) (Int.dvd_iff_emod_eq_zero.mp hd)
  obtain ⟨m, hm⟩ := Int.dvd_iff_emod_eq_zero.mpr hp
  have hdiv : (99 : ℤ) ∣ -a + s := by dsimp only [a]; omega
  obtain ⟨T, sym, rows, eq, tr, corner⟩ :=
    extend B hs hq (-a) m (by simpa [s] using hdiv) (by norm_num; linarith)
  have bound := row_bound T sym rows eq hm
  have lo : 0 ≤ 99 * (t-1)^2 + 4*a*(a+t-99) :=
    le_trans (by positivity) (bound 0)
  have h := scales ⟨t.toNat, by omega⟩ ⟨a.toNat, by omega⟩
  dsimp only at h
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ t), Int.toNat_of_nonneg (by omega : 0 ≤ a)] at h
  obtain ⟨zero, cases⟩ := h ht ha.1 hat hp lo
  have diag (i) : 2 * T i i = t - 1 := by
    have r := bound i
    rw [zero] at r
    nlinarith [sq_nonneg (2 * T i i - (t-1))]
  have diags : 2 * T.trace = 99 * (t - 1) := by
    change 2 * (∑ i, T i i) = _
    simp only [Finset.mul_sum, diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  change (↑(98 : ℕ) + 1 : ℤ) * T 0 0 = -a + s at corner
  norm_num at corner
  have e := diag 0
  rcases cases with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · omega
  · have d := nine_dvd B hq
    omega

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R1

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R2_H1_R1.H3 :=
  OMA.R_Conway99Graph_conway99Graph_R2_H1_R1.gap
