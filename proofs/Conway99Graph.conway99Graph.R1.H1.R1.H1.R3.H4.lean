import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3
import Mathlib

/-
The columns of P attain equality in the clique bound. Hence
Z = 2J − P − TP is binary, disjoint from P, and has row sums 2.
Write M = PᵀP and C = PᵀZ. By commutation, PC = ZM.
If Fⱼₐ = 0, testing PC on a site meeting both j and a gives Cⱼₐ ≤ 2.
So 11Z ≤ PC ≤ 4J + 12PF, forcing Z ≤ PF entrywise. Equal row sums
then give Z = PF. No diagonalization or rank calculation is needed.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

open Matrix

namespace MixedBlock
abbrev Site := Fin 84
abbrev Op := Matrix Site Site ℤ

def flat : Op := Matrix.of (fun _ _ => 2)
def defect (T : Op) : Op := (12 : ℤ) • (1 : Op) + flat - T*T - T
private lemma facts (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    (defect T)ᵀ = defect T ∧ (∀ i, ∑ j, defect T i j = 24) ∧
      T*defect T = defect T*T :=
  defectFacts T s r

private abbrev Label := Fin 14
private abbrev Rect := Matrix Site Label ℤ
private abbrev Small := Matrix Label Label ℤ

private lemma rectangleSum {n m l : Type} [Fintype m] [Fintype l]
    (A : Matrix n m ℤ) (B : Matrix m l ℤ)
    (a b : ℤ) (ha : ∀ i, ∑ j, A i j = a) (hb : ∀ i, ∑ j, B i j = b) (i) :
    ∑ j, (A*B) i j = a * b := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hb, ← Finset.sum_mul, ha]

/-- The 12 sites of each column attain equality in the clique inequality. -/
private lemma columnData (P : Rect) (F : Small)
    (pb : ∀ i j, P i j = 0 ∨ P i j = 1) (pr : ∀ i, ∑ j, P i j = 2)
    (pc : ∀ j, ∑ i, P i j = 12) (fb : ∀ i j, F i j = 0 ∨ F i j = 1)
    (gram : Pᵀ*P = (11 : ℤ) • (1 : Small) + Matrix.of (fun _ _ => (1 : ℤ)) - F) :
    (∀ a, ∑ j, (Pᵀ*P) a j = 24) ∧ (∀ a, (Pᵀ*P*(Pᵀ*P)) a a = 156) ∧
    (∀ j a, F j a = 0 → ∃ i, P i j = 1 ∧ P i a = 1) := by
  have row := rectangleSum Pᵀ P 12 2 pc pr
  have diag (a) : (Pᵀ*P) a a = 12 := by
    refine Eq.trans ?_ (pc a)
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.transpose_apply]
    rcases pb i a with h|h <;> rw [h] <;> decide
  have form (j a) : (Pᵀ*P) j a = 11*(if j = a then 1 else 0) + 1 - F j a := by
    rw [gram]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply]
  have sym : (Pᵀ*P)ᵀ = Pᵀ*P := by rw [transpose_mul, transpose_transpose]
  refine ⟨row, ?_, ?_⟩
  · intro a
    have q (j) :
        (Pᵀ*P) a j * (Pᵀ*P) j a = (Pᵀ*P) a j + (if a = j then 132 else 0) := by
      rw [show (Pᵀ*P) j a = (Pᵀ*P) a j from congrArg (fun U => U a j) sym]
      by_cases h : a = j
      · subst j; rw [diag, if_pos rfl]; decide
      · rw [form, if_neg h, if_neg h]
        rcases fb a j with u|u <;> rw [u] <;> decide
    rw [Matrix.mul_apply]
    simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), row]
    norm_num
  · intro j a f
    by_contra! h
    have e : (Pᵀ*P) j a = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.transpose_apply]
      rcases pb i j with w|w
      · rw [w, zero_mul]
      · rw [(pb i a).resolve_right (h i w), mul_zero]
    rw [form, f] at e
    split at e <;> omega

private lemma support (P Z : Rect) (F : Small)
    (pb : ∀ i j, P i j = 0 ∨ P i j = 1) (pr : ∀ i, ∑ j, P i j = 2)
    (pc : ∀ j, ∑ i, P i j = 12) (fb : ∀ i j, F i j = 0 ∨ F i j = 1)
    (fr : ∀ i, ∑ j, F i j = 1)
    (gram : Pᵀ*P = (11 : ℤ) • (1 : Small) + Matrix.of (fun _ _ => (1 : ℤ)) - F)
    (meet : ∀ j a, F j a = 0 → ∃ i, P i j = 1 ∧ P i a = 1)
    (zb : ∀ i j, Z i j = 0 ∨ Z i j = 1)
    (miss : ∀ i j, P i j = 1 → Z i j = 0) (zr : ∀ i, ∑ j, Z i j = 2)
    (balance : P*(Pᵀ*Z) = Z*(Pᵀ*P)) : Z = P*F := by
  let C := Pᵀ*Z
  have c (j a) : 0 ≤ C j a ∧ C j a ≤ 12 := by
    rw [show C = Pᵀ*Z from rfl, Matrix.mul_apply]
    constructor
    · apply Finset.sum_nonneg
      intro i _
      rw [Matrix.transpose_apply]
      rcases pb i j with u|u <;> rcases zb i a with v|v <;> rw [u,v] <;> decide
    · refine le_trans ?_ (pc j).le
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.transpose_apply]
      rcases pb i j with u|u <;> rcases zb i a with v|v <;> rw [u,v] <;> decide
  have form (i a) : 11*Z i a ≤ (P*C) i a ∧ (P*C) i a ≤ 11*Z i a+2 := by
    have e : Z * (Matrix.of (fun _ _ => (1 : ℤ)) : Small) =
        (Matrix.of (fun _ _ => (2 : ℤ)) : Rect) := by
      ext k j
      simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, zr]
    have t : 0 ≤ (Z*F) i a ∧ (Z*F) i a ≤ 2 := by
      rw [Matrix.mul_apply]
      constructor
      · apply Finset.sum_nonneg
        intro j _
        rcases zb i j with u|u <;> rcases fb j a with v|v <;> rw [u,v] <;> decide
      · refine le_trans ?_ (zr i).le
        apply Finset.sum_le_sum
        intro j _
        rcases zb i j with u|u <;> rcases fb j a with v|v <;> rw [u,v] <;> decide
    unfold C
    rw [balance, gram, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, e]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  have small (j a) : C j a ≤ 2 + 12*F j a := by
    rcases fb j a with v|v
    · obtain ⟨i,p,q⟩ := meet j a v
      have w := (form i a).2
      rw [miss i a q, Matrix.mul_apply] at w
      have l := Finset.single_le_sum (f := fun k => P i k*C k a)
        (fun k _ => mul_nonneg (by have := pb i k; omega) (c k a).1) (Finset.mem_univ j)
      rw [p,one_mul] at l
      omega
    · have := (c j a).2
      omega
  have comp (i a) : Z i a ≤ (P*F) i a := by
    have l := (form i a).1
    have u : (P*C) i a ≤ 4 + 12*(P*F) i a := by
      calc
        _ ≤ ∑ j, (2 * P i j + 12 * (P i j * F j a)) := by
          rw [Matrix.mul_apply]
          apply Finset.sum_le_sum
          intro j _
          have := small j a
          rcases pb i j with t|t <;> simp only [t,zero_mul,one_mul] <;> omega
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pr, Matrix.mul_apply]
          norm_num
    have := zb i a
    omega
  ext i a
  have sum : ∑ j, ((P*F) i j - Z i j) = 0 := by
    rw [Finset.sum_sub_distrib, zr, rectangleSum P F 2 1 pr fr]
    norm_num
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (comp i j))).mp
    sum a (Finset.mem_univ _)
  exact (sub_eq_zero.mp h).symm

theorem transport :
  ∀ T : Op, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let D := defect T
    ∀ (P : Matrix Site (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      ((∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i j, F i j = F j i) ∧
      (∀ i, ∑ j, F i j = 1) ∧ F*F = 1 ∧ P*Pᵀ = D ∧
      Pᵀ*P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F) →
    T*P = Matrix.of (fun _ _ => (2 : ℤ)) - P - P*F := by
  intro T s r D P F h
  obtain ⟨pb,pr,pc,fb,_,fr,_,pp,gram⟩ := h
  obtain ⟨row,norm,meet⟩ := columnData P F pb pr pc fb gram
  let E : Rect := Matrix.of fun _ _ => 2
  let Z := E - P - T*P
  have pmp : Pᵀ*D*P = Pᵀ*P*(Pᵀ*P) := by rw [← pp]; simp only [Matrix.mul_assoc]
  have both (i a) : (Z i a = 0 ∨ Z i a = 1) ∧ (P i a = 1 → Z i a = 0) := by
    have q : (fun j => P j a) ⬝ᵥ (D *ᵥ fun j => P j a) = 12*(12+1) := by
      rw [colForm, pmp, norm]
      norm_num
    have w := (saturated T s r (fun j => P j a) (fun j => pb j a) 12 (pc a) q).2 rfl i
    let u := (T *ᵥ fun j => P j a) i
    change (P i a = 0 ∧ (u = 1 ∨ u = 2)) ∨ (P i a = 1 ∧ u = 1) at w
    have e : Z i a = 2 - P i a - u := rfl
    rw [e]
    rcases w with ⟨c, d | d⟩ | ⟨c, d⟩ <;> omega
  have zs (i) : ∑ j, Z i j = 2 := by
    simp only [Z, Matrix.sub_apply, Finset.sum_sub_distrib, E, Matrix.of_apply, pr,
      rectangleSum T P 12 2 r pr]
    norm_num [Label]
  obtain ⟨_,dr,td⟩ := facts T s r
  change ∀ i, ∑ j, D i j = 24 at dr
  change T*D = D*T at td
  have em : D*E = E*(Pᵀ*P) := by
    have mc (j) : ∑ a, (Pᵀ*P) a j = 24 := by
      have ms : (Pᵀ*P)ᵀ = Pᵀ*P := by rw [transpose_mul, transpose_transpose]
      change ∑ a, (Pᵀ*P)ᵀ j a = 24
      rw [ms, row]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [E, Matrix.of_apply, ← Finset.sum_mul, ← Finset.mul_sum, dr, mc]
    norm_num
  have dp : D*P = P*(Pᵀ*P) := by rw [← pp, Matrix.mul_assoc]
  have eq : P*(Pᵀ*Z) = Z*(Pᵀ*P) := by
    rw [← Matrix.mul_assoc P Pᵀ Z, pp]
    unfold Z
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, em, dp,
      ← Matrix.mul_assoc D T P, ← td, Matrix.mul_assoc T D P, dp, Matrix.mul_assoc T P]
  have mate := support P Z F pb pr pc fb fr gram meet (fun i j => (both i j).1)
    (fun i j => (both i j).2) zs eq
  change E - P - T*P = P*F at mate
  change T*P = E - P - P*F
  linear_combination (norm := module) -mate

end MixedBlock

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3.H4 :=
  OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3.MixedBlock.transport
