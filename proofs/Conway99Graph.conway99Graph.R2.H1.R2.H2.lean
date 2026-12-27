import OMAReductions.R_Conway99Graph_conway99Graph_R2_H1_R2
import Mathlib

/-
# Constructive bordering for an integral cubic equation

Write b for the row deficits, P for the two-walk residual and h for
the number of missing sites. No entry bounds are assumed. The cubic
and row identities imply P² = (k-2)P + 2bbᵀ and
  ∑ bᵢ(bᵢ-2) = h(2h-k-2).
When h is positive the latter forces bᵢ = 1 somewhere. An integer
square budget makes row i of P binary; bordering by that row
subtracts its outer product from P. At h = 0 both b and P vanish
and the same kind of budget proves the required entry conditions.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R2

private theorem defect_nonneg (x : ℤ) : 0 ≤ x * x - x := by
  rcases le_or_gt x 0 with h | h
  · nlinarith [sq_nonneg x]
  · have : 1 ≤ x := by omega
    nlinarith

private theorem moments {n h : ℕ} {k : ℤ}
    (hk : 2 ≤ k) (size : k * k + 2 = 2 * ((n : ℤ) + h))
    {A P : Fin n → Fin n → ℤ} {b : Fin n → ℤ}
    (defb : ∀ i, b i = k - ∑ j, A i j)
    (sym : ∀ i j, A i j = A j i)
    (eq : ∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j)
    (row : ∀ i, ∑ j, P i j = k * b i) (tot : (∑ i, b i) = k * h) :
    (∑ i, b i ^ 2) = h * (k - 2 + 2 * h) := by
  have cb (i) : b i + (∑ j, A i j * b j) = 2 * h := by
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq i j)
    rw [Finset.sum_add_distrib, row, Finset.sum_comm (f := fun j l => A i l * P l j),
      ← Finset.mul_sum, tot] at s
    have e : (∑ l, ∑ j, A i l * P l j) = k * ∑ j, A i j * b j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.mul_sum, row]
      ring
    apply mul_left_cancel₀ (by omega : k ≠ 0)
    rw [e] at s
    linarith only [s]
  have dot : (∑ i, ∑ j, A i j * b j) = k * (∑ j, b j) - ∑ j, b j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [sym _ j, ← Finset.sum_mul]
    rw [defb j]
    ring
  have val := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => cb i)
  rw [Finset.sum_add_distrib, dot, tot, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at val
  linear_combination -val + (h : ℤ) * size

private theorem square {n : ℕ} {k : ℤ}
    {A P : Fin n → Fin n → ℤ} {b : Fin n → ℤ}
    (defb : ∀ i, b i = k - ∑ j, A i j)
    (defP : ∀ i j, P i j = (if i = j then k - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j)
    (sy : ∀ i j, P i j = P j i)
    (eq : ∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j)
    (row : ∀ i, ∑ j, P i j = k * b i) (i j : Fin n) :
    (∑ l, P i l * P l j) = (k - 2) * P i j + 2 * b i * b j := by
  have d : (∑ l, (∑ m, A i m * A m l) * P l j) =
      (∑ m, A i m) * (2 * b j) - ∑ m, A i m * P m j := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    simp only [mul_assoc, ← Finset.mul_sum]
    linear_combination A i m * eq m j
  have col : (∑ l, P l j) = k * b j := by simp only [sy _ j, row]
  have exp : (∑ l, P i l * P l j) =
      ∑ l, ((if i = l then k - 2 else 0) + 2 - A i l -
        ∑ m, A i m * A m l) * P l j := by
    exact Finset.sum_congr rfl fun l _ => by rw [defP i l]
  rw [exp]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, d,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, col, defb i]
  ring

private theorem budget {n : ℕ} {k : ℤ}
    {A P : Fin n → Fin n → ℤ} {b : Fin n → ℤ}
    (defb : ∀ i, b i = k - ∑ j, A i j)
    (defP : ∀ i j, P i j = (if i = j then k - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j)
    (sym : ∀ i j, A i j = A j i) (i : Fin n) :
    P i i ≤ b i ∧ (P i i = b i → A i i = 0 ∧ ∀ j, A i j = 0 ∨ A i j = 1) := by
  let cost (j) := A i j * A j i - A i j + if i = j then A i i else 0
  have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ cost j := by
    dsimp [cost]
    rw [sym j i]
    split
    · subst j; nlinarith [sq_nonneg (A i i)]
    · simpa using defect_nonneg (A i j)
  have pay : (∑ j, cost j) = b i - P i i := by
    simp only [cost, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, defb i, defP i i]
    ring
  have nonneg := Finset.sum_nonneg nn
  rw [pay] at nonneg
  refine ⟨sub_nonneg.mp nonneg, fun e => ?_⟩
  have z (j) := (Finset.sum_eq_zero_iff_of_nonneg nn).mp
    (pay.trans (sub_eq_zero.mpr e.symm)) j (Finset.mem_univ j)
  have diag : A i i = 0 := by
    have t := z i
    simp only [cost, if_true] at t
    nlinarith
  refine ⟨diag, fun j => ?_⟩
  have t := z j
  simp only [cost, diag, ite_self, add_zero, sym j i] at t
  have u : A i j * (A i j - 1) = 0 := by linarith
  exact (mul_eq_zero.mp u).imp_right sub_eq_zero.mp

private theorem bits {n : ℕ} {k : ℤ}
    (hk : 2 ≤ k) {P : Fin n → Fin n → ℤ} {b : Fin n → ℤ}
    (sy : ∀ i j, P i j = P j i)
    (sq : ∀ i j, (∑ l, P i l * P l j) = (k - 2) * P i j + 2 * b i * b j)
    (row : ∀ i, ∑ j, P i j = k * b i)
    (i : Fin n) (bound : P i i ≤ b i) (one : b i = 1) :
    ∀ j, P i j = 0 ∨ P i j = 1 := by
  have nn (l) (_ : l ∈ Finset.univ) := defect_nonneg (P i l)
  have q := sq i i
  simp only [sy _ i, one] at q
  have z : (∑ l, (P i l * P i l - P i l)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg nn)
    rw [Finset.sum_sub_distrib, q, row, one]
    nlinarith
  intro j
  have w := (Finset.sum_eq_zero_iff_of_nonneg nn).mp z j (Finset.mem_univ _)
  have u : P i j * (P i j - 1) = 0 := by linarith
  exact (mul_eq_zero.mp u).imp_right sub_eq_zero.mp

private theorem residual_symm {n : ℕ} {k : ℤ}
    {A P : Fin n → Fin n → ℤ}
    (defP : ∀ i j, P i j = (if i = j then k - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j)
    (sym : ∀ i j, A i j = A j i) (i j : Fin n) : P i j = P j i := by
  rw [defP, defP, sym i j]
  simp only [eq_comm (a := i) (b := j)]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [sym i l, sym l j, mul_comm]

private theorem finish {n : ℕ} {k : ℤ} (hk : 2 ≤ k)
    {A P : Fin n → Fin n → ℤ} {b : Fin n → ℤ}
    (defb : ∀ i, b i = k - ∑ j, A i j)
    (defP : ∀ i j, P i j = (if i = j then k - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j)
    (sym : ∀ i j, A i j = A j i)
    (eq : ∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j)
    (row : ∀ i, ∑ j, P i j = k * b i) (zero : (∑ i, b i ^ 2) = 0) :
    (∀ i, ∑ j, A i j = k) ∧ (∀ i, A i i = 0) ∧
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i j, A i j + (∑ l, A i l * A l j) = (if i = j then k - 2 else 0) + 2) := by
  have z (i) : b i = 0 := by
    have w := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j))).mp
      zero i (Finset.mem_univ _)
    nlinarith
  have sy := residual_symm defP sym
  have empty (i j) : P i j = 0 := by
    have nn (l) (_ : l ∈ Finset.univ) := mul_self_nonneg (P i l)
    have q := square defb defP sy eq row i i
    simp only [sy _ i, z, mul_zero, add_zero] at q
    have le : P i i ≤ 0 := (budget defb defP sym i).1.trans_eq (z i)
    have s : (∑ l, P i l * P i l) = 0 :=
      le_antisymm (q.le.trans (mul_nonpos_of_nonneg_of_nonpos (by omega) le))
        (Finset.sum_nonneg nn)
    have w := (Finset.sum_eq_zero_iff_of_nonneg nn).mp s j (Finset.mem_univ _)
    exact mul_self_eq_zero.mp w
  have ok (i) := (budget defb defP sym i).2 ((empty i i).trans (z i).symm)
  exact ⟨fun i => by linarith only [defb i, z i], fun i => (ok i).1, fun i => (ok i).2,
    fun i j => by linarith only [defP i j, empty i j]⟩

private theorem pivot {n h : ℕ} {k : ℤ} {b : Fin n → ℤ}
    (small : 2 * (h : ℤ) ≤ k) (pos : 0 < h)
    (tot : (∑ i, b i) = k * h) (sq : (∑ i, b i ^ 2) = h * (k - 2 + 2 * h)) :
    ∃ i, b i = 1 := by
  by_contra! bad
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ b i ^ 2 - 2 * b i := by
    have e : b i ≤ 0 ∨ 2 ≤ b i := by specialize bad i; omega
    rcases e with lo | hi <;> nlinarith [sq_nonneg (b i)]
  have w := Finset.sum_nonneg nn
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, tot, sq] at w
  have : (0 : ℤ) < h := by omega
  nlinarith

private theorem restore (N : ℕ) (k : ℤ) (hk : 2 ≤ k) (h n : ℕ) (add : n + h = N)
    (small : 2 * (h : ℤ) ≤ k) (size : k * k + 2 = 2 * ((n : ℤ) + h))
    (A P : Fin n → Fin n → ℤ) (b : Fin n → ℤ)
    (defb : ∀ i, b i = k - ∑ j, A i j)
    (defP : ∀ i j, P i j = (if i = j then k - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j)
    (sym : ∀ i j, A i j = A j i)
    (eq : ∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j)
    (row : ∀ i, ∑ j, P i j = k * b i) (tot : (∑ i, b i) = k * h) :
    ∃ (f : Fin n → Fin N) (G : Fin N → Fin N → ℤ),
      Function.Injective f ∧ (∀ i j, G (f i) (f j) = A i j) ∧
      (∀ i j, G i j = G j i) ∧ (∀ i, ∑ j, G i j = k) ∧
      (∀ i, G i i = 0) ∧ (∀ i j, G i j = 0 ∨ G i j = 1) ∧
      (∀ i j, G i j + (∑ l, G i l * G l j) = (if i = j then k - 2 else 0) + 2) := by
  induction h generalizing n with
  | zero =>
    subst N
    have z := moments hk size defb sym eq row tot
    simp only [Nat.cast_zero, zero_mul] at z
    exact ⟨id, A, Function.injective_id, fun _ _ => rfl, sym,
      finish hk defb defP sym eq row z⟩
  | succ h ih =>
    obtain ⟨i, one⟩ := pivot small (Nat.succ_pos _) tot (moments hk size defb sym eq row tot)
    have sy := residual_symm defP sym
    have sq := square defb defP sy eq row
    let x := P i
    have bin := bits hk sy sq row i (budget defb defP sym i).1 one
    have xs : ∑ l, x l = k := by rw [show x = P i from rfl, row, one, mul_one]
    have xx : ∑ l, x l * x l = k := by
      refine Eq.trans (Finset.sum_congr rfl ?_) xs
      intro l _
      rcases bin l with e | e <;> simp [x, e]
    have ax (j) : x j + (∑ l, A j l * x l) = 2 := by
      simpa only [x, sy _ i, one, mul_one] using eq j i
    have xa (j) : x j + (∑ l, x l * A l j) = 2 := by
      simpa only [sym _ j, mul_comm] using ax j
    have xp (j) : (∑ l, x l * P l j) = (k - 2) * x j + 2 * b j := by
      simpa only [x, one, mul_one] using sq i j
    let push (a : ℤ) (v : Fin n → ℤ) : Fin (n+1) → ℤ := Fin.cons a v
    let T : Fin (n+1) → Fin (n+1) → ℤ :=
      Fin.cons (push 0 x) fun j => push (x j) (A j)
    let Q : Fin (n+1) → Fin (n+1) → ℤ :=
      Fin.cons (fun _ => 0) fun j => push 0 fun l => P j l - x j * x l
    let c := push 0 fun j => b j - x j
    have dt (j) : c j = k - ∑ l, T j l := by
      cases j using Fin.cases with
      | zero => simp [c, T, push, Fin.sum_univ_succ, xs]
      | succ j => simp [c, T, push, Fin.sum_univ_succ, defb j]; ring
    have dq (j l) : Q j l = (if j = l then k - 2 else 0) + 2 - T j l -
        ∑ m, T j m * T m l := by
      cases j using Fin.cases with
      | zero =>
        cases l using Fin.cases with
        | zero => simp [Q, T, push, Fin.sum_univ_succ, xx]
        | succ l =>
          rw [if_neg (Ne.symm (Fin.succ_ne_zero l))]
          simp [Q, T, push, Fin.sum_univ_succ]
          linarith only [xa l]
      | succ j =>
        cases l using Fin.cases with
        | zero =>
          rw [if_neg (Fin.succ_ne_zero j)]
          simp [Q, T, push, Fin.sum_univ_succ]
          linarith only [ax j]
        | succ l =>
          simp [Q, T, push, Fin.sum_univ_succ, defP j l]
          ring
    have st (j l) : T j l = T l j := by
      cases j using Fin.cases <;> cases l using Fin.cases <;> simp [T, push, sym]
    have et (j l) : Q j l + (∑ m, T j m * Q m l) = 2 * c l := by
      cases l using Fin.cases with
      | zero => cases j using Fin.cases <;> simp [c, Q, push, Fin.sum_univ_succ]
      | succ l =>
        cases j using Fin.cases with
        | zero =>
          simp [c, T, Q, push, Fin.sum_univ_succ, mul_sub, ← mul_assoc,
            Finset.sum_sub_distrib, ← Finset.sum_mul, xx, xp]
          ring
        | succ j =>
          simp [c, T, Q, push, Fin.sum_univ_succ, mul_sub, ← mul_assoc,
            Finset.sum_sub_distrib, ← Finset.sum_mul]
          linear_combination eq j l - x l * ax j
    have rt (j) : ∑ l, Q j l = k * c j := by
      cases j using Fin.cases with
      | zero => simp [Q, c, push]
      | succ j =>
        simp [Q, c, push, Fin.sum_univ_succ, Finset.sum_sub_distrib, ← Finset.mul_sum,
          row, xs]
        ring
    have tt : (∑ j, c j) = k * h := by
      simp [c, push, Fin.sum_univ_succ, Finset.sum_sub_distrib, tot, xs]
      ring
    obtain ⟨f, G, inj, ext, ok⟩ :=
      ih (n+1) (by omega) (by omega) (by push_cast at size ⊢; linarith)
        T Q c dt dq st et rt tt
    refine ⟨fun j => f j.succ, G, inj.comp (Fin.succ_injective _), ?_, ok⟩
    intro j l
    simpa only [T, push, Fin.cons_succ] using ext j.succ l.succ

theorem bordering : H2 := by
  intro n h k hk small size A b P sym eq row tot
  exact restore (n+h) k hk h n rfl small size A P b
    (fun _ => rfl) (fun _ _ => rfl) sym eq row tot

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R2

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R2_H1_R2.H2 :=
  OMA.R_Conway99Graph_conway99Graph_R2_H1_R2.bordering
