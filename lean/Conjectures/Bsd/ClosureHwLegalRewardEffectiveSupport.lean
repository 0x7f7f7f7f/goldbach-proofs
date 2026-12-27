import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

theorem Conjectures.Bsd.ClosureHwLegalRewardEffectiveSupport : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ a : E, Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1 / 10 ≤ Conjectures.Bsd.SeedTests.Window.shift (L.step a).q → (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q = 0) ∧ L.reward R χ = ∑ a ∈ Finset.univ.filter (fun a : E => Conjectures.Bsd.SeedTests.Window.shift (L.step a).q < Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1 / 10), (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q ∧ (∀ a : E, (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q ≠ 0 → Conjectures.Bsd.SeedTests.Window.shift (L.step a).q < Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1 / 10 ∧ (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p ∧ ((L.step a).q.1.val : ℝ) < (L.ret.p.val : ℝ) * Real.exp (L.ret.gap + 1 / 10) ∧ (L.step a).q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1 / 10)).toFinset))) := by
  classical
  intro I E _ _ S L h θ R χ
  have hg : 0 ≤ L.ret.gap := by
    unfold OAI.NumberTheory.RankCircuits.Assembly.Return.gap
    exact mul_nonneg (by positivity) (Conjectures.Bsd.SeedTests.Window.logp_pos _).le
  have hl (i : I × Bool) : (L.slot (i.1,false)).x - L.ret.gap ≤ (L.slot i).x ∧
      (L.slot i).x ≤ (L.slot (i.1,false)).x := by
    rcases i with ⟨i,b⟩
    cases b
    · exact ⟨sub_le_self _ hg, le_rfl⟩
    · exact ⟨(h.pairs i).x.ge, (h.pairs i).x.le.trans (sub_le_self _ hg)⟩
  have hz (a : E) (ha : Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1 / 10 ≤ Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) :
      (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q = 0 := by
    have hm : (L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have h1 : (L.slot (L.step a).low).x < x := hx.1.1
      have h2 : x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q ≤
          (L.slot (L.step a).high).x + (L.slot (L.step a).high).ℓ := hx.2.2
      linarith only [h1,h2,ha,(hl (L.step a).low).1,(hl (L.step a).high).2,
        h.span (L.step a).high.1 (L.step a).low.1,
        (L.slot ((L.step a).high.1,false)).pos, (L.slot (L.step a).high).short]
    simp [OAI.NumberTheory.RankCircuits.Assembly.Strip.reward, hm,
      Conjectures.Bsd.SeedTests.Window.Tracks.strip, (h.edges a).1,
      Conjectures.Bsd.SeedTests.Window.Rail.strip]
  refine ⟨hz, ?_, ?_⟩
  · unfold OAI.NumberTheory.RankCircuits.Assembly.Layout.reward
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    exact hz a (le_of_not_gt fun hh => hn (Finset.mem_filter.mpr ⟨ha,hh⟩))
  · intro a hn
    have ht := lt_of_not_ge (fun hge => hn (hz a hge))
    refine ⟨ht, (h.edges a).1, (h.edges a).2, ?_, ?_⟩
    have hx := (Conjectures.Bsd.SeedTests.Window.logp_le_shift _).trans_lt ht
    unfold Conjectures.Bsd.SeedTests.Window.logp at hx
    rw [add_assoc] at hx
    have he := Real.exp_lt_exp.mpr hx
    rw [Real.exp_log (by exact_mod_cast (L.step a).q.1.property.pos),
      Real.exp_add,Real.exp_log (by exact_mod_cast L.ret.p.property.pos)] at he
    exact he
    exact ((Conjectures.Bsd.SeedTests.Window.finite_shift_le _).mem_toFinset).mpr ht.le
