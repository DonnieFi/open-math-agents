import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3
import Mathlib

/-
Two probes of the band force all the diagonal costs to vanish
or attain their minima. The shorthand is D = defect T,
X = TD, G = errorTerm T D and R = D + 2T − 2I.
The fourth-order probe identity controls RG from above. Rounding
each row of X between 3 and 4 bounds RG from below.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

open Matrix

namespace RowBounds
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

lemma probe {D : Op} (ps : ((test D).map (Int.castRingHom ℝ)).PosSemidef)
    (B : Op) (s : Bᵀ = B) :
    (((7 : ℤ) • (B*band D*B) + B*B).map (Int.castRingHom ℝ)).PosSemidef := by
  have t := ps.mul_mul_conjTranspose_same (B.map (Int.castRingHom ℝ))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, s] at t
  have p : B*test D*B = (7 : ℤ) • (B*band D*B) + B*B := by
    rw [test, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul]
  rw [← p, Matrix.map_mul, Matrix.map_mul]
  exact t

lemma momentX (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    (T*defect T)*(T*defect T) = (528 : ℤ) • flat - (20 : ℤ) • (T*defect T) +
      (defect T + (2 : ℤ) • T - (2 : ℤ) • (1 : Op))*errorTerm T (defect T) := by
  obtain ⟨u, v, z, p⟩ := products T s r
  simp only [defect, errorTerm, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, u, v, z, p]
  module

lemma firstProbe (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    (T+1)*band (defect T)*(T+1) = (7 : ℤ) • errorTerm T (defect T) + band (defect T) := by
  obtain ⟨u, v, z, p⟩ := products T s r
  simp only [defect, errorTerm, band, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, u, v, z, p]
  module

lemma secondProbe (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    let Q := (2 : ℤ) • (T*T) + T - (3 : ℤ) • (1 : Op)
    let G := errorTerm T (defect T)
    let R := defect T + (2 : ℤ) • T - (2 : ℤ) • (1 : Op)
    Q*band (defect T)*Q = (7 : ℤ) • ((37 : ℤ) • G - (4 : ℤ) • (R*G)) +
      (9 : ℤ) • band (defect T) := by
  intro Q G R
  unfold Q G R
  obtain ⟨u, v, z, p⟩ := products T s r
  simp only [defect, errorTerm, band, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, u, v, z, p]
  module

lemma probeNorm (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    let Q := (2 : ℤ) • (T*T) + T - (3 : ℤ) • (1 : Op)
    Q*Q = (37 : ℤ) • (T*T) + (480 : ℤ) • flat - (4 : ℤ) • errorTerm T (defect T) +
      (8 : ℤ) • (T*defect T) - (6 : ℤ) • T + (9 : ℤ) • (1 : Op) := by
  intro Q
  unfold Q
  obtain ⟨u, v, z, p⟩ := products T s r
  simp only [defect, errorTerm, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, u, v, z, p]
  module

private lemma diagonalCost {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (p : (A.map (Int.castRingHom ℝ)).PosSemidef) (i : Fin n) :
    0 ≤ A i i := by
  have h := p.diag_nonneg (i := i)
  simp only [Matrix.map_apply, Int.coe_castRingHom] at h
  exact_mod_cast h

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

private lemma rowCharges (T D : Matrix (Fin 84) (Fin 84) ℤ)
    (s : Tᵀ = T) (d : Dᵀ = D)
    (i : Fin 84) (td : ∑ j, T i j = 12) (dd : ∑ j, D i j = 24)
    (link : D i i = 14 - (T*T) i i - T i i) :
    let a := 2 - D i i
    let b := (D*D) i i - 24
    0 ≤ a ∧ 0 ≤ b ∧ -T i i ≤ a ∧ T i i ≤ a ∧
      (a = 0 → T i i = 0 ∧ (∀ k, T i k = 0 ∨ T i k = 1) ∧ 2 ≤ b) := by
  intro a b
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
  have sq : T i i * T i i ≤ a := pi ▸ h i
  have low : -T i i ≤ a := by linarith only [sq, positiveProduct (-T i i)]
  have high : T i i ≤ a := by linarith only [sq, positiveProduct (T i i)]
  refine ⟨ha, hb, low, high, ?_⟩
  intro hz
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
  · have qt : D i i = 2 := by unfold a at hz; omega
    simpa [q, qt] using l i

private lemma reversal (T : Op) (s : Tᵀ = T) (d : ∀ i, T i i = 0) (i) :
    ∃ u, (T*(T*T)) i i = 2*u := by
  let f := fun j k => T i j * (T j k * T k i)
  let b := fun j k => if j < k then f j k else 0
  have sym (j k) : T j k = T k j := congrArg (fun M => M k j) s
  have pair (j k) : f j k = b j k + b k j := by
    rcases lt_trichotomy j k with h|h|h
    · simp [b, h, not_lt_of_ge h.le]
    · subst k; simp [b, f, d]
    · simp only [b, h, not_lt_of_ge h.le, if_true, if_false, zero_add]
      unfold f
      rw [sym j i, sym k i, sym k j]
      ring
  refine ⟨∑ j, ∑ k, b j k, ?_⟩
  simp only [Matrix.mul_apply, Finset.mul_sum]
  change (∑ j, ∑ k, f j k) = _
  simp only [pair, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => b k j), two_mul]

private lemma parity (D : Op) (s : Dᵀ = D) (r : ∀ i, ∑ j, D i j = 24) (i) :
    ∃ u, (D*D) i i - 24 = 2*u := by
  have unit (j) : ∃ t, D i j * (D i j - 1) = t+t := Int.even_mul_pred_self _
  choose g h using unit
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, r,
    ← squareDiag D s] at e
  exact ⟨∑ j, g j, by rw [e, two_mul]⟩

private lemma inequalities (T : Op) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12)
    (ps : ((test (defect T)).map (Int.castRingHom ℝ)).PosSemidef) (i : Site) :
    let D := defect T
    let G := errorTerm T D
    let R := D + (2 : ℤ) • T - (2 : ℤ) • (1 : Op)
    0 ≤ 7*(7*G i i + (7*D i i - 2)) + (T*T) i i + 2*T i i + 1 ∧
    0 ≤ 7*(7*(37*G i i - 4*(R*G) i i) + 9*(7*D i i - 2)) +
      37*(T*T) i i + 960 - 4*G i i + 8*(T*D) i i - 6*T i i + 9 := by
  intro D G R
  let Q := (2 : ℤ) • (T*T) + T - (3 : ℤ) • (1 : Op)
  have p := diagonalCost (probe ps (T+1) (by rw [transpose_add, s, transpose_one])) i
  have q := diagonalCost (probe ps Q (by
    simp only [Q, transpose_sub, transpose_add, transpose_smul, transpose_mul, s, transpose_one])) i
  rw [firstProbe T s r, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one] at p
  unfold Q at q
  have sec := secondProbe T s r
  have nm := probeNorm T s r
  dsimp only at sec nm
  rw [sec, nm] at q
  simp only [band, flat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply, if_true] at p q
  unfold R G D
  constructor <;> omega

theorem localMoments :
  ∀ T : Op, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let D := defect T
    ((test D).map (Int.castRingHom ℝ)).PosSemidef →
    (∀ i, T i i = 0) ∧ (∀ i j, T i j = 0 ∨ T i j = 1) ∧
    (∀ i, D i i = 2) ∧ (∀ i, (D*D) i i = 26) ∧ (∀ i, errorTerm T D i i = 0) := by
  intro T s r D ps
  obtain ⟨ds, dr, td⟩ := facts T s r
  change Dᵀ = D at ds
  change ∀ i, ∑ j, D i j = 24 at dr
  change T*D = D*T at td
  have xs : (T*D)ᵀ = T*D := by rw [transpose_mul, s, ds, td]
  have xr := constantRows T D 12 24 r dr
  have link (i) : D i i = 14 - (T*T) i i - T i i := by
    simp only [D, defect, flat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, if_true, Matrix.of_apply]
    ring
  have out (i) :
      T i i = 0 ∧ (∀ k, T i k = 0 ∨ T i k = 1) ∧ D i i = 2 ∧
      26 ≤ (D*D) i i ∧ (D*D) i i ≤ 27 ∧
      -1 ≤ errorTerm T D i i ∧ errorTerm T D i i ≤ 1 := by
    let R := D + (2 : ℤ) • T - (2 : ℤ) • (1 : Op)
    obtain ⟨ha,hb,low,high,e⟩ := rowCharges T D s ds i (r i) (dr i) (link i)
    obtain ⟨p,q⟩ := inequalities T s r ps i
    have g : errorTerm T D i i = 12*D i i + (T*D) i i - (D*D) i i := by
      simp only [errorTerm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have b := lowerX (T*D) xs i (xr i)
    have xx := momentX T s r
    change (T*D)*(T*D) = (528 : ℤ) • flat - (20 : ℤ) • (T*D) + R*errorTerm T D at xx
    rw [xx] at b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      flat, Matrix.of_apply] at b
    have l := link i
    unfold R at b
    unfold D at ha hb low high g b l e ⊢
    have z : 2 - defect T i i = 0 := by omega
    obtain ⟨d, binary, two⟩ := e z
    exact ⟨d, binary, by omega, by omega, by omega, by omega, by omega⟩
  have zero (i) := (out i).1
  have two (i) := (out i).2.2.1
  have finish (i) : (D*D) i i = 26 ∧ errorTerm T D i i = 0 := by
    obtain ⟨l,h,a,b⟩ := (out i).2.2.2
    obtain ⟨u,hu⟩ := parity D ds dr i
    obtain ⟨v,hv⟩ := reversal T s zero i
    have x : T*D = (12 : ℤ) • T + (12 : ℤ) • flat - T*(T*T) - T*T := by
      unfold D defect
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        (products T s r).1]
    have e := link i
    simp only [errorTerm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, x, flat, zero, two, hv] at a b e ⊢
    omega
  exact ⟨zero, fun i => (out i).2.1, two, fun i => (finish i).1, fun i => (finish i).2⟩

end RowBounds

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3.H2 :=
  OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3.RowBounds.localMoments
