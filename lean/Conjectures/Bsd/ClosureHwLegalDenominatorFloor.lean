import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging

theorem Conjectures.Bsd.ClosureHwLegalDenominatorFloor : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (θ : Nat.Primes → ℝ), Nonempty I → ∃ δ : ℝ, 0 < δ ∧ δ = ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2 ≤ δ ∧ δ ≤ L.cost ∧ 0 ≤ L.cover ∧ 0 ≤ L.ret.error L.d θ ∧ L.ret.error L.d θ ≤ Real.sqrt 2 + L.d.η ∧ δ ≤ L.cost + L.ret.error L.d θ * L.cover ∧ (L.d.rank = false → 2 ≤ L.cost + L.ret.error L.d θ * L.cover) ∧ (L.d.rank = true → δ = ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2) ∧ 0 < L.cost) := by
  intro I E _ _ L θ hi
  obtain ⟨δ,C,R,-,-,-,-,-,-,-,-,hc,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hv,hf,hg,-⟩ := Conjectures.Bsd.ClosureHwLayoutCanonicalRatioCharging L
  rw [hc] at hf
  have hp := L.d.jitter
  have hn : (2:ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
    have hx : 1 ≤ Fintype.card I := Fintype.card_pos
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    exact_mod_cast (show 2 ≤ Fintype.card I * 2 by omega)
  have hd := mul_pos (show (0:ℝ) < ((Finset.univ : Finset (I × Bool)).card : ℝ) by linarith) (lt_of_lt_of_le (pow_pos hp 2) hg)
  have he : 0 ≤ L.ret.error L.d θ ∧ L.ret.error L.d θ ≤ Real.sqrt 2 + L.d.η := by
    let t := 2 * (L.ret.k:ℝ) * θ L.ret.p
    have h1 := Real.cos_le_one t
    have h2 := Real.neg_one_le_cos t
    have hz : 1 + L.ret.ζ * Real.cos t ≤ 2 := by
      rcases L.ret.sign with h|h <;> rw [h] <;> linarith
    have hu := Real.sqrt_le_sqrt hz
    have hl := Real.sqrt_nonneg (1 + L.ret.ζ * Real.cos t)
    unfold OAI.NumberTheory.RankCircuits.Assembly.Return.error
    dsimp [t] at hu hl
    rcases L.ret.sign with h|h <;> rw [h] at hu hl ⊢ <;> constructor <;> linarith
  have hw := hf.trans (le_add_of_nonneg_right (mul_nonneg he.1 hv))
  refine ⟨_,hd,rfl,mul_le_mul_of_nonneg_left hg (by positivity),hf,hv,he.1,he.2,hw,?_,?_,hd.trans_le hf⟩
  · intro h
    apply le_trans _ hw
    simp only [OAI.NumberTheory.RankCircuits.Assembly.Recipe.fee,h, Bool.false_eq_true, if_false, mul_one]
    exact hn
  · intro h
    simp [OAI.NumberTheory.RankCircuits.Assembly.Recipe.fee,h]
