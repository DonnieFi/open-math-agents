import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3
import Mathlib

/-
The input supplies neither a factorization nor a cubic identity.
The centered probe 6(2T+I)−2J controls the three vectors
eᵢ−eⱼ, (T+I)(eᵢ+eⱼ), (T+I)eᵢ−eⱼ. Integer rounding and the clique
cost yield the local rules. The last part adapts the clique extraction
from our earlier proof of Conway99Graph.conway99Graph.R1.H1.R1.H2
(blob 5ef7650702b276e996d868f41fc7c1874f39a5b5). For background see
Harrison Pedrero, section 1, in
https://github.com/harrisonpedrero/conway-99-graph/blob/d867fb0bc52dbcdeaf23a57020d141ae83391b4f/proofs/01_equivalences_84_83_82.md
and https://requirebuzz.github.io/results/conway-99-graph/ .
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

open Matrix

namespace Pairs
abbrev Site := Fin 84
abbrev Op := Matrix Site Site ℤ

def flat : Op := Matrix.of (fun _ _ => 2)
def defect (T : Op) : Op := (12 : ℤ) • (1 : Op) + flat - T*T - T
def band (D : Op) : Op := (7 : ℤ) • D - flat
def test (D : Op) : Op := (7 : ℤ) • band D + 1
def errorTerm (T D : Op) : Op := (12 : ℤ) • D + T*D - D*D

private lemma products (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    T*flat = (12 : ℤ) • flat ∧ flat*T = (12 : ℤ) • flat ∧
    flat*flat = (168 : ℤ) • flat ∧
    ∀ H : Op, flat*(T*H) = (12 : ℤ) • (flat*H) :=
  constProducts T s r

private lemma facts (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    (defect T)ᵀ = defect T ∧ (∀ i, ∑ j, defect T i j = 24) ∧
      T*defect T = defect T*T :=
  defectFacts T s r

lemma pairProbe (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    let A := (2 : ℤ) • T + 1
    A*band (defect T)*A = (343 : ℤ) • defect T + (47 : ℤ) • flat -
      (28 : ℤ) • (defect T*defect T) := by
  intro A
  unfold A
  obtain ⟨u, v, z, p⟩ := products T s r
  simp only [defect, band, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, u, v, z, p]
  module

lemma pairNorm (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    let A := (2 : ℤ) • T + 1
    let B := T+1
    B*(A*A)*B = (576 : ℤ) • flat - (4 : ℤ) • errorTerm T (defect T) +
      (53 : ℤ) • (T*T) + (102 : ℤ) • T + 1 := by
  intro A B
  unfold A B
  obtain ⟨u, v, z, p⟩ := products T s r
  simp only [defect, errorTerm, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, u, v, z, p]
  module

private lemma testRow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (p : (A.map (Int.castRingHom ℝ)).PosSemidef) (v : Fin n → ℤ) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  have e := p.dotProduct_mulVec_nonneg (fun k => (v k : ℝ))
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.map_apply,
    Int.coe_castRingHom] at e ⊢
  exact_mod_cast e

private lemma pairBound {D A : Op}
    (s : Dᵀ = D) (r : ∀ i, ∑ j, D i j = 24)
    (ps : (((36 : ℤ) • ((7 : ℤ) • ((343 : ℤ) • D + (47 : ℤ) • flat -
      (28 : ℤ) • (D*D)) + A*A) - (132 : ℤ) • flat).map (Int.castRingHom ℝ)).PosSemidef)
    (v : Site → ℤ) (m : ℤ) (h : ∑ i, v i = m) :
    21*(28*(v ⬝ᵥ ((D*D) *ᵥ v)) - 343*(v ⬝ᵥ (D *ᵥ v)) - 94*m^2) + 22*m^2 ≤
      3*(v ⬝ᵥ ((A*A) *ᵥ v)) ∧
    ∀ k : ℤ, (2*k+1)*24*m - 84*(k*(k+1)) ≤ v ⬝ᵥ ((D*D) *ᵥ v) := by
  have p := testRow ps v
  have flatForm : v ⬝ᵥ (flat *ᵥ v) = 2 * m^2 :=
    (formFlat v).trans (by rw [h])
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, flatForm] at p
  refine ⟨by linarith only [p], ?_⟩
  intro k
  have e : (∑ i, (D *ᵥ v) i) = 24*m := (colSum D s 24 r v).trans (by rw [h])
  have q : 0 ≤ (∑ i, ((D *ᵥ v) i * (D *ᵥ v) i - (2*k+1)*(D *ᵥ v) i + k*(k+1))) := by
    refine Finset.sum_nonneg ?_
    intro i _
    linarith only [positiveProduct ((D *ᵥ v) i - k)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e, Finset.sum_const] at q
  rw [formSquare D s, dotProduct]
  simp only [Site, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at q
  change 0 ≤ (∑ i, (D *ᵥ v) i * (D *ᵥ v) i) - (2*k+1)*(24*m) + 84*(k*(k+1)) at q
  linarith only [q]

private def column (U : Op) (i : Site) : Site → ℤ := fun k => U k i

private lemma columnSum (U : Op) (s : Uᵀ = U) (m : ℤ) (r : ∀ i, ∑ j, U i j = m) (i) :
    ∑ j, column U i j = m := by
  change ∑ j, Uᵀ i j = m
  rw [s, r]

private lemma cross (D U V : Op) (s : Uᵀ = U) (i j : Site) :
    (column U i) ⬝ᵥ (D *ᵥ column V j) = (U*D*V) i j := by
  have aux : (column U i) ⬝ᵥ (D *ᵥ column V j) = (Uᵀ*D*V) i j := by
    rw [Matrix.mul_assoc]
    rfl
  rwa [s] at aux

private lemma pairPlus (D U : Op) (d : Dᵀ = D) (s : Uᵀ = U) (i j : Site) :
    (column U i + column U j) ⬝ᵥ (D *ᵥ (column U i + column U j)) =
      (U*D*U) i i + (U*D*U) j j + 2*(U*D*U) i j := by
  have t : (U*D*U)ᵀ = U*D*U := by rw [transpose_mul, transpose_mul, d, s, Matrix.mul_assoc]
  have c : (U*D*U) j i = (U*D*U) i j := congrArg (fun M => M i j) t
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, cross D U U s, c]
  ring

private lemma pairMinus (D U : Op) (d : Dᵀ = D) (s : Uᵀ = U) (i j : Site) :
    (column U i - column 1 j) ⬝ᵥ (D *ᵥ (column U i - column 1 j)) =
      (U*D*U) i i + D j j - 2*(U*D) i j := by
  have t : (D*U)ᵀ = U*D := by rw [transpose_mul, d, s]
  have c : (D*U) j i = (U*D) i j := congrArg (fun M => M i j) t
  have o : (1 : Op)ᵀ = 1 := transpose_one
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, cross D U _ s,
    cross D 1 _ o, Matrix.one_mul, Matrix.mul_one, c]
  ring

private lemma prices (A : Op) (s : Aᵀ = A) (u v : Site → ℤ) :
    (u+v) ⬝ᵥ ((A*A) *ᵥ (u+v)) + (u-v) ⬝ᵥ ((A*A) *ᵥ (u-v)) =
      2*(u ⬝ᵥ ((A*A) *ᵥ u)) + 2*(v ⬝ᵥ ((A*A) *ᵥ v)) ∧
    2*((u-v) ⬝ᵥ ((A*A) *ᵥ (u-v))) ≤ 3*(u ⬝ᵥ ((A*A) *ᵥ u)) + 6*(v ⬝ᵥ ((A*A) *ᵥ v)) ∧
    0 ≤ (u+v) ⬝ᵥ ((A*A) *ᵥ (u+v)) := by
  have q (x : Site → ℤ) : 0 ≤ x ⬝ᵥ ((A*A) *ᵥ x) := by
    rw [formSquare A s, dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine ⟨?_, ?_, q _⟩
  · simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    ring
  · have p := q (u+v+v)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub] at p ⊢
    linarith only [p]

private lemma shifted (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12)
    (ps : ((test (defect T)).map (Int.castRingHom ℝ)).PosSemidef) :
    let D := defect T
    let A := (2 : ℤ) • T + 1
    (((36 : ℤ) • ((7 : ℤ) • ((343 : ℤ) • D + (47 : ℤ) • flat -
      (28 : ℤ) • (D*D)) + A*A) - (132 : ℤ) • flat).map (Int.castRingHom ℝ)).PosSemidef := by
  intro D A
  obtain ⟨u,v,z,_⟩ := products T s r
  have af : A*flat = (25 : ℤ) • flat := by
    unfold A; rw [Matrix.add_mul, Matrix.smul_mul, u, Matrix.one_mul]; module
  have fa : flat*A = (25 : ℤ) • flat := by
    unfold A; rw [Matrix.mul_add, Matrix.mul_smul, v, Matrix.mul_one]; module
  have l : flat * test D = flat := by
    unfold test band D defect
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc flat T, v, Matrix.smul_mul, v, z]
    module
  have f : test D * flat = flat := by
    have sym : (test D)ᵀ = test D := by
      simp only [test, band, transpose_add, transpose_sub, transpose_smul, transpose_one,
        show Dᵀ = D from (facts T s r).1, show flatᵀ = flat from rfl]
    have e := congrArg Matrix.transpose l
    rwa [transpose_mul, sym, show flatᵀ = flat from rfl] at e
  let Y := (6 : ℤ) • A - flat
  have ys : Yᵀ = Y := by
    simp only [Y, A, transpose_add, transpose_sub, transpose_smul, transpose_one, s,
      show flatᵀ = flat from rfl]
  have p := ps.mul_mul_conjTranspose_same (Y.map (Int.castRingHom ℝ))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, ys,
    ← Matrix.map_mul, ← Matrix.map_mul] at p
  have e : Y * test D * Y = (36 : ℤ) • (A*test D*A) - (132 : ℤ) • flat := by
    unfold Y
    rw [Matrix.sub_mul, Matrix.smul_mul, l, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_assoc A (test D) flat, f, af, fa, z]
    module
  have q := pairProbe T s r
  change A*band D*A = (343 : ℤ) • D + (47 : ℤ) • flat - (28 : ℤ) • (D*D) at q
  have expand (U : Op) : U*test D*U = (7 : ℤ) • (U*band D*U) + U*U := by
    rw [test, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul]
  rwa [e, expand A, q] at p

private lemma separate (T : Op) (s : Tᵀ = T)
    (z : ∀ i, T i i = 0) (bits : ∀ i j, T i j = 0 ∨ T i j = 1)
    (d : ∀ i, defect T i i = 2)
    (bin : ∀ i j, i ≠ j → defect T i j = 0 ∨ defect T i j = 1)
    (i j : Site) (ne : i ≠ j) :
    let A := (2 : ℤ) • T + 1
    let B := T+1
    let v := column B i - column B j
    400 ≤ v ⬝ᵥ ((A*A) *ᵥ v) := by
  intro A B v
  have sa : Aᵀ = A := by simp only [A, transpose_add, transpose_smul, s, transpose_one]
  have ab : A*B = (25 : ℤ) • (1 : Op) + (2 : ℤ) • flat + T - (2 : ℤ) • defect T := by
    simp only [A, B, defect, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one]
    module
  have h : (A *ᵥ v) i = (A*B) i i - (A*B) i j := by
    unfold v
    rw [Matrix.mulVec_sub]
    rfl
  rw [ab] at h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, flat,
    Matrix.of_apply, Matrix.one_apply, if_true, if_neg ne, d, z] at h
  have lo : 20 ≤ (A *ᵥ v) i := by
    have t := bits i j
    have u := bin i j ne
    omega
  rw [formSquare A sa, dotProduct]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => (A *ᵥ v) k * (A *ᵥ v) k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i))
  exact mul_le_mul lo lo (by decide) (by omega)

private lemma pairCosts (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12)
    (ps : ((test (defect T)).map (Int.castRingHom ℝ)).PosSemidef)
    (z : ∀ i, T i i = 0) (bits : ∀ i j, T i j = 0 ∨ T i j = 1)
    (d : ∀ i, defect T i i = 2)
    (bin : ∀ i j, i ≠ j → defect T i j = 0 ∨ defect T i j = 1)
    (norm : ∀ i, (defect T * defect T) i i = 26)
    (zero : ∀ i, errorTerm T (defect T) i i = 0)
    (i j : Site) (ne : i ≠ j) :
    let D := defect T
    (D i j = 1 → 14 ≤ (D*D) i j) ∧ (D*D) i j ≤ 12 * D i j + 4 := by
  intro D
  let A := (2 : ℤ) • T + 1
  let B := T+1
  let G := errorTerm T D
  have sa : Aᵀ = A := by simp only [A, transpose_add, transpose_smul, s, transpose_one]
  have sb : Bᵀ = B := by rw [show B = T+1 from rfl, transpose_add, s, transpose_one]
  have so : (1 : Op)ᵀ = 1 := transpose_one
  have rb (k) : ∑ l, B k l = 13 := by
    simp only [B, Matrix.add_apply, Matrix.one_apply, Finset.sum_add_distrib, r]
    norm_num
  have ro (k) : ∑ l, (1 : Op) k l = 1 := by simp [Matrix.one_apply]
  have t2 (k) : (T*T) k k = 12 := by
    have h := d k
    simp only [defect, flat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, if_true, Matrix.of_apply, z] at h
    omega
  obtain ⟨ds, dr, comm⟩ := facts T s r
  change Dᵀ = D at ds
  change ∀ k, ∑ l, D k l = 24 at dr
  change T*D = D*T at comm
  change ∀ k, D k k = 2 at d
  change ∀ k, (D*D) k k = 26 at norm
  change ∀ k, G k k = 0 at zero
  have f := shifted T s r ps
  have testAll := pairBound (A := A) ds dr f
  have ac (k) : column 1 k ⬝ᵥ ((A*A) *ᵥ column 1 k) = 49 := by
    rw [cross (A*A) 1 1 so, Matrix.one_mul, Matrix.mul_one]
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      if_true, t2, z]
    norm_num
  have bc (k) : column B k ⬝ᵥ ((A*A) *ᵥ column B k) = 1789 := by
    have q := pairNorm T s r
    change B*(A*A)*B = (576 : ℤ) • flat - (4 : ℤ) • G + (53 : ℤ) • (T*T) +
      (102 : ℤ) • T + 1 at q
    rw [cross (A*A) B B sb, q]
    norm_num only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, flat, t2, zero, z,
      smul_eq_mul, Matrix.of_apply, Matrix.one_apply, if_true]
  have bdb : B*D*B = D + G + (24 : ℤ) • flat := by
    obtain ⟨u, v, zz, p⟩ := products T s r
    simp only [G, B, D, defect, errorTerm, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, u, v, zz, p]
    module
  have bd : B*D = D*T+D := by unfold B; rw [Matrix.add_mul, Matrix.one_mul, comm]
  constructor
  · intro edge
    have h := (testAll (column 1 i - column 1 j) 0 (by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, columnSum 1 so 1 ro]; norm_num)).1
    have q := prices A sa (column 1 i) (column 1 j)
    have ss : (D*D)ᵀ = D*D := by rw [transpose_mul, ds]
    rw [pairMinus (D*D) 1 ss so, pairMinus D 1 ds so, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, d, d, norm, norm, edge] at h
    rw [ac, ac] at q
    norm_num only at h
    omega
  · have v : 0 ≤ D i j + G i j := by
      obtain ⟨h,u⟩ := testAll (column B i + column B j) 26 (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, columnSum B sb 13 rb]; norm_num)
      have l := u 7
      have p := (prices A sa (column B i) (column B j)).1
      have sep := separate T s z bits d bin i j ne
      change 400 ≤ (column B i - column B j) ⬝ᵥ ((A*A) *ᵥ (column B i - column B j)) at sep
      rw [bc,bc] at p
      rw [pairPlus D B ds sb, bdb] at h
      norm_num only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, flat,
        Matrix.of_apply, d, zero] at h
      norm_num only at l
      omega
    have w : 0 ≤ 4 - (T*D) i j - D i j := by
      obtain ⟨h,u⟩ := testAll (column B i - column 1 j) 12 (by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, columnSum B sb 13 rb, columnSum 1 so 1 ro]
        norm_num)
      have l := u 3
      have p := (prices A sa (column B i) (column 1 j)).2.1
      rw [ac,bc] at p
      rw [pairMinus D B ds sb, bdb, bd, ← comm] at h
      norm_num only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, flat,
        Matrix.of_apply, d, zero] at h
      norm_num only at l
      omega
    simp only [G, errorTerm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at v
    omega

/- The combinatorial clique construction, from Rules onwards, adapts
our earlier proof of Conway99Graph.conway99Graph.R1.H1.R1.H2.
Here the hypotheses are obtained without its cubic identity. -/
namespace LabelExtraction
abbrev V := Fin 84
abbrev M := Matrix V V ℤ

lemma squareSum (D : M) (symm : ∀ i j, D i j = D j i) (i j : V) :
    (D * D) i j = ∑ k, D i k * D j k := by
  rw [mul_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [symm k j])

def line (D : M) (S : Finset V) : Prop :=
  S.card = 12 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1

def A (D : M) (i j : V) : ℤ := if D i j = 1 then 1 else 0
def B (D : M) (i j : V) : ℤ := if D i j = 0 then 1 else 0
def N (D : M) (i : V) := Finset.univ.filter fun j => D i j = 1

@[simp] lemma memN (D : M) (i j : V) : j ∈ N D i ↔ D i j = 1 := by simp [N]
@[simp] lemma Aone (D : M) (i j : V) : A D i j = 1 ↔ D i j = 1 := by simp [A]
@[simp] lemma Bone (D : M) (i j : V) : B D i j = 1 ↔ D i j = 0 := by simp [B]

structure Rules (D : M) : Prop where
  sym : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 2
  bin : ∀ i j, i ≠ j → D i j = 0 ∨ D i j = 1
  size : ∀ i, (N D i).card = 22
  lower : ∀ i j, j ∈ N D i → 10 ≤ ∑ k ∈ N D i, A D j k
  upper : ∀ i j, j ∈ N D i → (∑ k ∈ N D i, A D j k) ≤ 12
  few : ∀ j k, D j k = 0 → (∑ x, A D j x * A D k x) ≤ 4
  cl : ∀ S : Finset V, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1) → S.card ≤ 12

private lemma offDiag (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (norm : ∀ i, (D*D) i i = 26) (i j : V) (ne : i ≠ j) :
    D i j = 0 ∨ D i j = 1 := by
  let cost (k : V) := D i k * D i k - D i k - (if i = k then 2 else 0)
  have pos (k : V) : 0 ≤ cost k := by
    by_cases e : i = k
    · subst k; norm_num [cost, diag]
    · simpa only [cost, if_neg e, sub_zero, mul_sub, mul_one] using positiveProduct (D i k)
  have total : (∑ k, cost k) = 0 := by
    simp only [cost, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, row, ← squareSum D symm, norm]
    norm_num
  have w := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => pos k)).mp total j (Finset.mem_univ _)
  simp only [cost, if_neg ne, sub_zero] at w
  have m : D i j * (D i j - 1) = 0 := by rw [mul_sub, mul_one, w]
  exact Or.imp id sub_eq_zero.mp (mul_eq_zero.mp m)

private lemma cap (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12)
    (d : ∀ i, defect T i i = 2) (S : Finset V)
    (cl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → defect T i j = 1) : S.card ≤ 12 := by
  by_contra h
  obtain ⟨X, sub, x⟩ := Finset.exists_subset_card_eq (show 13 ≤ S.card by omega)
  let u := fun i => if i ∈ X then (1 : ℤ) else 0
  have b (i) : u i = 0 ∨ u i = 1 := by unfold u; split <;> simp
  have a : (∑ i, u i) = 13 := by simp [u, x]
  have sum (i : Site) (hi : i ∈ X) : (defect T *ᵥ u) i = 14 := by
    have w (j : Site) : defect T i j * u j = u j + (if i = j then 1 else 0) := by
      by_cases e : i = j
      · subst j; norm_num [u, hi, d]
      by_cases hj : j ∈ X
      · simp [u, hj, e, cl i (sub hi) j (sub hj) e]
      · simp [u, hj, e]
    simp only [mulVec, dotProduct, w, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, a]
    norm_num
  have point (i : Site) : u i * (defect T *ᵥ u) i = u i * 14 := by
    by_cases hi : i ∈ X
    · rw [sum i hi]
    · simp only [show u i = 0 from if_neg hi, zero_mul]
  have f : u ⬝ᵥ (defect T *ᵥ u) = 13 * (13+1) := by
    simp only [dotProduct, point, ← Finset.sum_mul, a]
    norm_num
  have bad := (saturated T s r u b 13 a f).1
  norm_num at bad

private lemma localRules (D : M) (symm : ∀ i j, D i j = D j i)
    (diag : ∀ i, D i i = 2) (row : ∀ i, ∑ j, D i j = 24)
    (bin : ∀ i j, i ≠ j → D i j = 0 ∨ D i j = 1)
    (bds : ∀ i j, i ≠ j → (D i j = 1 → 14 ≤ (D*D) i j) ∧
      (D*D) i j ≤ 12 * D i j + 4)
    (bound : ∀ S : Finset V, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1) → S.card ≤ 12) :
    Rules D := by
  have ad (i j : V) : A D i j = D i j - (if i = j then 2 else 0) := by
    by_cases ne : i = j
    · subst j
      norm_num [A,diag]
    · rcases bin i j ne with h|h <;> norm_num [A,h,ne]
  have size (i : V) : (N D i).card = 22 := by
    have h : (∑ j, A D i j) = 22 := by
      simp only [ad, Finset.sum_sub_distrib, row, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      norm_num
    unfold A at h
    rw [Finset.sum_boole] at h
    unfold N
    omega
  have count (i j : V) (ne : i ≠ j) :
      (∑ k, A D i k * A D j k) = (D * D) i j - 4 * D i j := by
    have pt (k : V) :
        A D i k * A D j k = D i k * D j k -
          (if i = k then 2 * D i j else 0) - (if j = k then 2 * D i j else 0) := by
      rw [ad,ad]
      by_cases h : i = k
      · subst k
        rw [symm j i]
        simp [Ne.symm ne]
        ring
      by_cases g : j = k
      · subst k
        simp [ne]
        ring
      simp [h,g]
    simp only [pt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, squareSum D symm]
    ring
  have edge (i j : V) (hj : j ∈ N D i) :
      10 ≤ ∑ k ∈ N D i, A D j k ∧ (∑ k ∈ N D i, A D j k) ≤ 12 := by
    have h := (memN D i j).mp hj
    have ne : i ≠ j := by rintro rfl; rw [diag] at h; contradiction
    have e := count i j ne
    have g : (∑ k ∈ N D i, A D j k) = ∑ k, A D i k * A D j k := by
      unfold N
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      unfold A
      split_ifs <;> norm_num
    have b := bds i j ne
    omega
  refine ⟨symm,diag,bin,size,fun i j hj => (edge i j hj).1,fun i j hj => (edge i j hj).2,
    ?_,fun S clique => ?_⟩
  · intro j k h
    have ne : j ≠ k := by rintro rfl; rw [diag] at h; contradiction
    have c := count j k ne
    have b := bds j k ne
    omega
  · exact bound S clique

variable {D : M}
lemma fewLocal (r : Rules D) {i j k : V} (hj : j ∈ N D i) (hk : k ∈ N D i)
    (h : D j k = 0) : (∑ x ∈ N D i, A D j x * A D k x) ≤ 3 := by
  have pos (x : V) : 0 ≤ A D j x * A D k x := by
    simp only [A]
    split_ifs <;> norm_num
  have t : (∑ x ∈ insert i (N D i), A D j x * A D k x) ≤
      ∑ x, A D j x * A D k x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => pos x)
  have notin : i ∉ N D i := by simp [r.diag]
  rw [Finset.sum_insert notin, (Aone D j i).mpr ((r.sym j i).trans ((memN D i j).mp hj)),
    (Aone D k i).mpr ((r.sym k i).trans ((memN D i k).mp hk))] at t
  have u := r.few j k h
  omega

lemma dense (r : Rules D) {i j : V} (hj : j ∈ N D i) : 9 ≤ ∑ k ∈ N D i, B D j k := by
  have h (k : V) : B D j k = 1 - A D j k - (if j = k then 1 else 0) := by
    by_cases ne : j = k
    · subst k
      norm_num [A,B,r.diag]
    · rcases r.bin j k ne with w|w <;> norm_num [A,B,w,ne]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq, hj,
    if_true, nsmul_eq_mul, r.size]
  have z := r.upper i j hj
  omega

lemma noTriangle (r : Rules D) {i j k l : V} (hj : j ∈ N D i) (hk : k ∈ N D i)
    (hl : l ∈ N D i) (jk : D j k = 0) (jl : D j l = 0) (kl : D k l = 0) : False := by
  have jk' : j ≠ k := by rintro rfl; rw [r.diag] at jk; contradiction
  have jl' : j ≠ l := by rintro rfl; rw [r.diag] at jl; contradiction
  have kl' : k ≠ l := by rintro rfl; rw [r.diag] at kl; contradiction
  have pt (m : V) :
      A D j m + A D k m + A D l m - A D j m * A D k m -
        A D j m * A D l m - A D k m * A D l m ≤
      1 - (if j = m then 1 else 0) - (if k = m then 1 else 0) - (if l = m then 1 else 0) := by
    by_cases a : j = m
    · subst m
      norm_num [A, r.diag, r.sym k j, r.sym l j, jk, jl, Ne.symm jk', Ne.symm jl']
    by_cases b : k = m
    · subst m
      norm_num [A, r.diag, r.sym l k, jk, kl, jk', Ne.symm kl']
    by_cases c : l = m
    · subst m
      norm_num [A, r.diag, jl, kl, jl', kl']
    simp only [A, a, b, c, if_false]
    split_ifs <;> norm_num
  have ub := Finset.sum_le_sum (s := N D i) (fun x _ => pt x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_ite_eq, hj, hk, hl, if_true, r.size] at ub
  have bj := r.lower i j hj
  have bk := r.lower i k hk
  have bl := r.lower i l hl
  have sjk := fewLocal r hj hk jk
  have sjl := fewLocal r hj hl jl
  have skl := fewLocal r hk hl kl
  omega

lemma noFive (r : Rules D) {i a b c d e : V} (ha : a ∈ N D i) (hb : b ∈ N D i)
    (hc : c ∈ N D i) (hd : d ∈ N D i) (he : e ∈ N D i)
    (ab : D a b = 0) (bc : D b c = 0) (cd : D c d = 0) (de : D d e = 0)
    (ea : D e a = 0) : False := by
  have pt (x : V) (hx : x ∈ N D i) :
      B D a x + B D b x + B D c x + B D d x + B D e x ≤ 2 := by
    have pair {u v : V} (hu : u ∈ N D i) (hv : v ∈ N D i) (uv : D u v = 0) :
        B D u x + B D v x ≤ 1 := by
      unfold B
      split_ifs with ux vx
      · exact (noTriangle r hu hv hx uv ux vx).elim
      all_goals norm_num
    have h₁ := pair ha hb ab
    have h₂ := pair hb hc bc
    have h₃ := pair hc hd cd
    have h₄ := pair hd he de
    have h₅ := pair he ha ea
    omega
  have ub := Finset.sum_le_sum (s := N D i) pt
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, r.size] at ub
  have h₁ := dense r ha
  have h₂ := dense r hb
  have h₃ := dense r hc
  have h₄ := dense r hd
  have h₅ := dense r he
  omega

def complete (D : M) (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D i j = 1

lemma insertComplete (r : Rules D) {i : V} {S : Finset V} (sub : S ⊆ N D i)
    (h : complete D S) : complete D (insert i S) := by
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with rfl | hx₁
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · contradiction
    · exact (memN _ _ _).mp (sub hy)
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (r.sym _ _).trans ((memN _ _ _).mp (sub hx₁))
    · exact h x hx₁ y hy ne

lemma parts (r : Rules D) (i : V) :
    ∃ S T : Finset V, S ∪ T = N D i ∧ Disjoint S T ∧
      line D (insert i S) ∧ line D (insert i T) := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (N D i).card by rw [r.size]; norm_num)
  let S := (N D i).filter (fun u => ∃ b ∈ N D i, D a b = 0 ∧ D u b = 0)
  let T := N D i \ S
  have ss : S ⊆ N D i := Finset.filter_subset _ _
  have st : T ⊆ N D i := Finset.sdiff_subset
  have dis : Disjoint S T := Finset.disjoint_sdiff
  have cov : S ∪ T = N D i := Finset.union_sdiff_of_subset ss
  have cs : complete D S := by
    intro u hu v hv ne
    obtain ⟨h₁,b,hb,ab,ub⟩ := Finset.mem_filter.mp hu
    obtain ⟨h₂,c,hc,ac,vc⟩ := Finset.mem_filter.mp hv
    rcases r.bin u v ne with uv|uv
    · exact (noFive r ha hb h₁ h₂ hc ab ((r.sym b u).trans ub) uv vc
        ((r.sym c a).trans ac)).elim
    · exact uv
  have ct : complete D T := by
    intro u hu v hv ne
    rcases r.bin u v ne with uv|uv
    · have pt (x : V) (hx : x ∈ N D i) : B D a x + B D u x + B D v x ≤ 1 := by
        have au (ax : D a x = 0) (ux : D u x = 0) : False :=
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨st hu,x,hx,ax,ux⟩)
        have av (ax : D a x = 0) (vx : D v x = 0) : False :=
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨st hv,x,hx,ax,vx⟩)
        have no := noTriangle r (st hu) (st hv) hx uv
        unfold B
        split_ifs <;> first | norm_num1; done | solve_by_elim
      have bd := Finset.sum_le_sum (s := N D i) pt
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, r.size] at bd
      have h₁ := dense r ha
      have h₂ := dense r (st hu)
      have h₃ := dense r (st hv)
      omega
    · exact uv
  have ns : i ∉ S := fun h => (show i ∉ N D i by simp [r.diag]) (ss h)
  have nt : i ∉ T := fun h => (show i ∉ N D i by simp [r.diag]) (st h)
  have es := insertComplete r ss cs
  have et := insertComplete r st ct
  have both := Finset.card_union_of_disjoint dis
  rw [cov, r.size] at both
  have l := r.cl _ es
  have u := r.cl _ et
  rw [Finset.card_insert_of_notMem ns] at l
  rw [Finset.card_insert_of_notMem nt] at u
  exact ⟨S,T,cov,dis,⟨by rw [Finset.card_insert_of_notMem ns]; omega,es⟩,
    ⟨by rw [Finset.card_insert_of_notMem nt]; omega,et⟩⟩

lemma overlap (r : Rules D) {S T : Finset V} (s : line D S) (t : line D T) (ne : S ≠ T) :
    (S ∩ T).card ≤ 4 := by
  have fail : ¬ complete D (S ∪ T) := by
    intro h
    have c := r.cl _ h
    have u := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := S) (s₂ := T))
      (c.trans_eq s.1.symm)
    have v := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := S) (s₂ := T))
      (c.trans_eq t.1.symm)
    exact ne (u.trans v.symm)
  unfold complete at fail
  push Not at fail
  obtain ⟨x,hx,y,hy,xy,z⟩ := fail
  have non := (r.bin x y xy).resolve_right z
  have all (u : V) (hu : u ∈ S ∪ T) (w : V) (hw : w ∈ S ∩ T) (h : u ≠ w) :
      D u w = 1 := by
    rcases Finset.mem_union.mp hu with h₁ | h₂
    · exact s.2 u h₁ w (Finset.mem_inter.mp hw).1 h
    · exact t.2 u h₂ w (Finset.mem_inter.mp hw).2 h
  have common (w : V) (hw : w ∈ S ∩ T) : (1 : ℤ) = A D x w * A D y w := by
    have wx : x ≠ w := by
      intro e
      subst w
      exact z ((r.sym x y).trans (all y hy x hw (Ne.symm xy)))
    have wy : y ≠ w := by
      intro e
      subst w
      exact z (all x hx y hw xy)
    rw [(Aone D x w).mpr (all x hx w hw wx), (Aone D y w).mpr (all y hy w hw wy)]
    norm_num
  have h : (∑ _w ∈ S ∩ T, (1:ℤ)) ≤ 4 := by
    rw [Finset.sum_congr rfl common]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => ?_)) (r.few x y non)
    unfold A
    split_ifs <;> norm_num
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  omega

theorem localLines (r : Rules D) (i : V) :
    ∃ S T : Finset V, S ≠ T ∧ (∀ U, line D U ∧ i ∈ U ↔ U = S ∨ U = T) ∧
      (∀ j, D i j = 1 → ∃! U, line D U ∧ i ∈ U ∧ j ∈ U) := by
  obtain ⟨X,Y,cov,dis,s,t⟩ := parts r i
  let S := insert i X
  let T := insert i Y
  have si : i ∈ S := Finset.mem_insert_self _ _
  have ti : i ∈ T := Finset.mem_insert_self _ _
  have one (j : V) (hj : D i j = 1) :
      (j ∈ S ∧ j ∉ T) ∨ (j ∈ T ∧ j ∉ S) := by
    have ne : j ≠ i := by rintro rfl; rw [r.diag] at hj; contradiction
    have u : j ∈ X ∪ Y := by rw [cov]; exact (memN _ _ _).mpr hj
    simp only [S,T,Finset.mem_insert,ne,false_or]
    rcases Finset.mem_union.mp u with h|h
    · exact Or.inl ⟨h,Finset.disjoint_left.mp dis h⟩
    · exact Or.inr ⟨h,Finset.disjoint_right.mp dis h⟩
  have distinct : S ≠ T := by
    intro h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (N D i).card by rw [r.size]; norm_num)
    have z := one j ((memN _ _ _).mp hj)
    rw [h] at z
    tauto
  have all (U : Finset V) : line D U ∧ i ∈ U ↔ U = S ∨ U = T := by
    constructor
    · rintro ⟨u,iu⟩
      by_contra! bad
      have us := overlap r u s bad.1
      have ut := overlap r u t bad.2
      have sub : U ⊆ U ∩ S ∪ U ∩ T := by
        intro j hj
        by_cases h : i = j
        · subst j; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨iu,si⟩)
        rcases one j (u.2 i iu j hj h) with e|e
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hj,e.1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj,e.1⟩)
      have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      change (U ∩ S).card ≤ 4 at us
      change (U ∩ T).card ≤ 4 at ut
      rw [u.1] at c
      omega
    · rintro (rfl|rfl)
      · exact ⟨s,si⟩
      · exact ⟨t,ti⟩
  refine ⟨S,T,distinct,all,?_⟩
  intro j hj
  rcases one j hj with e|e
  · refine ⟨S,⟨s,si,e.1⟩,?_⟩
    intro U h
    exact ((all U).mp ⟨h.1,h.2.1⟩).resolve_right (fun he => e.2 (he ▸ h.2.2))
  · refine ⟨T,⟨t,ti,e.1⟩,?_⟩
    intro U h
    exact ((all U).mp ⟨h.1,h.2.1⟩).resolve_left (fun he => e.2 (he ▸ h.2.2))

open scoped Classical
lemma match_square {Y : Type} [Fintype Y] [DecidableEq Y] (F : Matrix Y Y ℤ)
    (symm : ∀ i j, F i j = F j i) (bin : ∀ i j, F i j = 0 ∨ F i j = 1)
    (row : ∀ i, ∑ j, F i j = 1) : F * F = 1 := by
  have single (i : Y) : ∃ a, ∀ j, F i j = if a = j then 1 else 0 := by
    have e (j) : F i j = if F i j = 1 then 1 else 0 := by
      rcases bin i j with h|h <;> simp [h]
    have s : (∑ j, if F i j = 1 then (1 : ℤ) else 0) = 1 :=
      (Finset.sum_congr rfl fun j _ => (e j).symm).trans (row i)
    rw [Finset.sum_boole] at s
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show
      (Finset.univ.filter (fun j => F i j = 1)).card = 1 by exact_mod_cast s)
    refine ⟨a, fun j => ?_⟩
    have p : F i j = 1 ↔ a = j := by
      simpa [eq_comm] using (show j ∈ Finset.univ.filter (fun k => F i k = 1) ↔
        j ∈ ({a} : Finset Y) by rw [ha])
    exact (e j).trans (if_congr p rfl rfl)
  ext i j
  obtain ⟨a, ha⟩ := single i
  obtain ⟨b, hb⟩ := single a
  have e : b = i := by
    have h := symm a i
    rw [ha, hb, if_pos rfl] at h
    split at h <;> simp_all
  subst b
  simp [mul_apply, ha, hb, one_apply]

private theorem recover (D : M) (r : Rules D) :
    ∃ (P : Matrix Site (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i j, F i j = F j i) ∧
      (∀ i, ∑ j, F i j = 1) ∧ F*F = 1 ∧ P*Pᵀ = D ∧
      Pᵀ*P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F := by
  have diag := r.diag
  classical
  let L := Finset.univ.filter (line D)
  have mem (U : Finset V) : U ∈ L ↔ line D U := by simp [L]
  have two (i : V) : (L.filter (fun S => i ∈ S)).card = 2 := by
    obtain ⟨S,T,ne,h,_⟩ := localLines r i
    have z : L.filter (fun U => i ∈ U) = {S,T} := by
      ext U; simp only [Finset.mem_filter, mem, h, Finset.mem_insert, Finset.mem_singleton]
    rw [z]; simp [ne]
  have cnt : L.card = 14 := by
    have u : ∑ i : V, ∑ S ∈ L, (if i ∈ S then 1 else 0 : ℕ) = 168 := by
      simp [Finset.sum_boole, two, V]
    rw [Finset.sum_comm] at u
    have w : ∑ S ∈ L, ∑ i : V, (if i ∈ S then 1 else 0 : ℕ) = L.card * 12 := by
      calc
        _ = ∑ _S ∈ L, 12 := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          simpa using ((mem S).mp hS).1
        _ = _ := by simp
    omega
  let e : Fin 14 ≃ ↥L := Fintype.equivOfCardEq (by simp [cnt])
  let C (j) := (e j).val
  have prop (j) : line D (C j) := (mem _).mp (e j).property
  have inj : Function.Injective C := fun _ _ h => e.injective (Subtype.ext h)
  let P : Matrix V (Fin 14) ℤ := of fun i j => if i ∈ C j then 1 else 0
  have pb (i j) : P i j = 0 ∨ P i j = 1 := by by_cases a : i ∈ C j <;> simp [P,a]
  have pr (i) : ∑ j, P i j = 2 := by
    change (∑ j, if i ∈ (e j).val then (1 : ℤ) else 0) = 2
    rw [e.sum_comp (fun S : ↥L => if i ∈ S.val then (1 : ℤ) else 0)]
    rw [Finset.sum_coe_sort L (fun S => if i ∈ S then (1 : ℤ) else 0)]
    simp [two]
  have pc (j) : ∑ i, P i j = 12 := by simp [P, (prop j).1]
  have uniq (i j) (h : D i j = 1) : ∃! k, i ∈ C k ∧ j ∈ C k := by
    obtain ⟨_,_,_,_,allj⟩ := localLines r i
    obtain ⟨U,⟨a,b,c⟩,un⟩ := allj j h
    obtain ⟨k,ek⟩ := e.surjective ⟨U,(mem U).mpr a⟩
    have ck : C k = U := congrArg Subtype.val ek
    refine ⟨k, by simpa only [ck] using (show i ∈ U ∧ j ∈ U from ⟨b,c⟩), fun l hl => inj ?_⟩
    exact (un (C l) ⟨prop l,hl⟩).trans ck.symm
  have xx : P * Pᵀ = D := by
    ext i j
    simp only [mul_apply, transpose_apply]
    by_cases eq : i = j
    · subst j
      rw [diag, ← pr i]
      exact Finset.sum_congr rfl fun k _ => by rcases pb i k with a|a <;> simp [a]
    rcases r.bin i j eq with h|h
    · rw [h]
      refine Finset.sum_eq_zero ?_
      intro k _
      by_cases a : i ∈ C k
      · have b : j ∉ C k := fun b => by have := (prop k).2 i a j b eq; omega
        simp [P,b]
      · simp [P,a]
    obtain ⟨k,⟨a,b⟩,un⟩ := uniq i j h
    rw [Finset.sum_eq_single k]
    · simp [P,a,b,h]
    · intro l _ ne
      by_cases w : i ∈ C l
      · have v : j ∉ C l := fun v => ne (un l ⟨w,v⟩)
        simp [P,v]
      · simp [P,w]
    · simp
  have yy (i j) : (Pᵀ * P) i j = ((C i ∩ C j).card : ℤ) := by
    have u (k) : P k i * P k j = if k ∈ C i ∩ C j then 1 else 0 := by
      by_cases a : k ∈ C i <;> by_cases b : k ∈ C j <;> simp [P,a,b]
    simp only [mul_apply, transpose_apply, u]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have small (i j) (ne : i ≠ j) : (C i ∩ C j).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    obtain ⟨c,d⟩ := Finset.mem_inter.mp hy
    by_contra h
    have t := uniq x y ((prop i).2 x a y c h)
    exact ne (t.unique ⟨a,c⟩ ⟨b,d⟩)
  let F : Matrix (Fin 14) (Fin 14) ℤ := (11 : ℤ) • 1 +
    Matrix.of (fun _ _ => (1 : ℤ)) - Pᵀ * P
  have formula (i j) : F i j = 11 * (if i = j then 1 else 0) + 1 -
      ((C i ∩ C j).card : ℤ) := by
    simp only [F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply, smul_eq_mul, of_apply, yy]
  have fs (i j) : F i j = F j i := by
    rw [formula, formula, Finset.inter_comm]
    by_cases e : i = j
    · subst j; rfl
    · simp [e, Ne.symm e]
  have fd (i) : F i i = 0 := by simp [formula, (prop i).1]
  have fb (i j) : F i j = 0 ∨ F i j = 1 := by
    by_cases ne : i = j
    · exact Or.inl (ne ▸ fd i)
    rw [formula, if_neg ne]
    have := small i j ne
    omega
  have fr (i) : ∑ j, F i j = 1 := by
    have w : ∑ j, (Pᵀ * P) i j = 24 := by
      simp only [mul_apply, transpose_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, pr]
      rw [← Finset.sum_mul, pc]; norm_num
    simp only [F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, of_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, w]
    norm_num
  exact ⟨P,F,pb,pr,pc,fb,fs,fr,match_square F fs fb fr,xx,by unfold F; abel⟩

theorem label :
  ∀ T : Op, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let D := defect T
    ((test D).map (Int.castRingHom ℝ)).PosSemidef →
    (∀ i, T i i = 0) → (∀ i j, T i j = 0 ∨ T i j = 1) → (∀ i, D i i = 2) → (∀ i, (D*D) i i = 26) →
    (∀ i, errorTerm T D i i = 0) →
    ∃ (P : Matrix Site (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i j, F i j = F j i) ∧
      (∀ i, ∑ j, F i j = 1) ∧ F*F = 1 ∧ P*Pᵀ = D ∧
      Pᵀ*P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F := by
  intro T s r D ps z bits d n e
  obtain ⟨ds,dr,_⟩ := facts T s r
  have symm (i j) : D i j = D j i := congrArg (fun U => U j i) ds
  have bin := offDiag D symm d dr n
  have bds := pairCosts T s r ps z bits d bin n e
  exact recover D (localRules D symm d dr bin bds (cap T s r d))

end LabelExtraction

end Pairs

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3.H3 :=
  OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3.Pairs.LabelExtraction.label
