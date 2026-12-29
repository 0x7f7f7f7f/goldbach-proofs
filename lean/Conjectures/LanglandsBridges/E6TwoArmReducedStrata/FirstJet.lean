import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Trunc

noncomputable section
open scoped Classical
namespace ETS

namespace FirstJet

open Polynomial

def A : D := ![2,1,1,0,1,0]
def B : D := ![1,1,1,0,1,1]
def C₀ : D := ![1,1,1,1,1,0]
def negSimple (r : D) : Prop := ∃ i : Fin 6, r = (fun j => if j = i then -1 else 0)
def hit (s r : D) : Prop := negSimple (s - r) ∧ rt (s - r)
/-- A root step changes either none or two of the three linear coefficients. -/
theorem paired : ∀ r ∈ roots,
    hit A r ↔ ¬(hit B r ↔ hit C₀ r) := by
  unfold hit negSimple rt
  decide +kernel

theorem initial_rows : ¬negSimple A ∧ ¬negSimple B ∧ ¬negSimple C₀ ∧ A ≠ B ∧ A ≠ C₀ := by
  unfold negSimple
  decide +kernel

theorem row_mem : A ∈ roots ∧ B ∈ roots ∧ C₀ ∈ roots := by decide +kernel

variable {k : Type} [Field k]

theorem mul_linear (p q : Pol k) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} by decide +kernel]
  simp

/-- The constant rows are unchanged, and the three linear terms sum to one. -/
def Good (f : Rws k) : Prop :=
  (∀ r, (f.1 r).coeff 0 = if negSimple r then 1 else 0) ∧
  (∀ i, (f.2 i).coeff 0 = 0) ∧
  (f.1 A).coeff 1 + (f.1 B).coeff 1 + (f.1 C₀).coeff 1 = 1

theorem start (k : Type) [Field k] : Good (init k) := by
  refine ⟨?_, by simp [init], ?_⟩
  · intro r
    simp only [init, negSimple]
    split_ifs with hs <;> simp [hs]
  · obtain ⟨ha, hb, hc, hab, hac⟩ := initial_rows
    simp only [negSimple, A, B, C₀] at ha hb hc hab hac
    simp [init, A, B, C₀, ha, hb, hc, Ne.symm hab, Ne.symm hac]

theorem linear_step {z : Pol k} {f : Rws k} (hz : z.coeff 0 = 0)
    (hf : Good f) (r s : D) :
    ((applyOne z f r).1 s).coeff 1 =
      (f.1 s).coeff 1 + if hit s r then z.coeff 1 else 0 := by
  have hextra :
      (if s = r then z * (∑ i, (pair r i : Pol k) * f.2 i) +
        z ^ 2 * f.1 (-r) else 0).coeff 1 = 0 := by
    split <;> simp [pow_two, mul_linear, hz, hf.2.1]
  simp only [applyOne, coeff_add, hextra, add_zero]
  by_cases hr : rt (s - r) <;> by_cases hn : negSimple (s - r) <;>
    simp [hit, hr, hn, mul_linear, hz, hf.1]

theorem even_sum [CharP k 2] (t : k) {P Q R : Prop}
    (h : P ↔ ¬(Q ↔ R)) :
    (if P then t else 0) + (if Q then t else 0) + (if R then t else 0) = 0 := by
  by_cases hq : Q <;> by_cases hr : R <;>
    simp [h, hq, hr, CharTwo.add_self_eq_zero]

theorem apply_good [CharP k 2] {z : Pol k} {f : Rws k} (hz : z.coeff 0 = 0)
    (hf : Good f) {r : D} (hr : r ∈ roots) : Good (applyOne z f r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [← hf.1]
    simp only [applyOne]
    split_ifs <;> simp [pow_two, hz]
  · intro i
    simp [applyOne, hf.2.1, hz]
  · rw [linear_step hz hf, linear_step hz hf, linear_step hz hf]
    have h := even_sum (z.coeff 1) (paired r hr)
    linear_combination hf.2.2 + h

theorem fold_good [CharP k 2] {len : D → ℕ} {x : Coord k} (hx : supp len x)
    (l : List D) (hl : ∀ r ∈ l, r ∈ roots) (f : Rws k) (hf : Good f) :
    Good (l.foldl (act len x) f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons r l ih =>
    have h0 : x (r,0) = 0 := by
      by_contra hn
      exact (Nat.lt_irrefl 0) (hx _ _ hn).2.1
    have hz : (jet len x r).coeff 0 = 0 := by simp [jet, coeff_pack, h0]
    apply ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    exact apply_good hz hf (hl r List.mem_cons_self)

theorem enough_length {a b : ℕ} {τ : Fin 6 → ℕ}
    (h3 : τ 3 = 0) (h5 : τ 5 = 0)
    (r : D) (hp : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 → 0 < (r i).toNat) :
    ∑ i, τ i ≤ full a b τ r := by
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 3
  · simp [hi, h3]
  by_cases hj : i = 5
  · simp [hj, h5]
  exact Nat.le_mul_of_pos_right _ (hp i hi hj)

end FirstJet

open FirstJet in
theorem first_jet {k : Type} [Field k] [CharP k 2] {a b : ℕ} {τ : Fin 6 → ℕ}
    (h3 : τ 3 = 0) (h5 : τ 5 = 0)
    (hn : (locus (k := k) (full a b τ)).Nonempty) : (∑ i, τ i) ≤ 1 := by
  obtain ⟨x, hx, hd⟩ := hn
  have hg := (fold_good hx roots (fun _ h => h) _ (start k)).2.2
  by_contra! h
  have hzero (r : D) (hr : r ∈ roots)
      (hp : ∀ i : Fin 6, i ≠ 3 → i ≠ 5 → 0 < (r i).toNat) :=
    Polynomial.X_pow_dvd_iff.mp (hd r hr) 1 (lt_of_lt_of_le h (enough_length h3 h5 r hp))
  obtain ⟨ha, hb, hc⟩ := row_mem
  rw [hzero A ha (by decide +kernel), hzero B hb (by decide +kernel),
      hzero C₀ hc (by decide +kernel), zero_add, zero_add] at hg
  exact zero_ne_one hg

end ETS
