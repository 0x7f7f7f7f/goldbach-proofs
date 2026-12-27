import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

theorem Conjectures.Bsd.ClosureHwLegalSpanWindow : (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → Nonempty I → 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ L.ret.gap = 2 * (L.ret.k : ℝ) * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ 0 < L.ret.gap ∧ Conjectures.Bsd.SeedTests.Window.logp L.ret.p ≤ L.ret.gap ∧ (∀ i j : I, |(L.slot (i, false)).x - (L.slot (j, false)).x| < Conjectures.Bsd.SeedTests.Window.logp L.ret.p) ∧ (∀ i : I, (L.slot (i, true)).x = (L.slot (i, false)).x - L.ret.gap ∧ (L.slot (i, true)).ℓ = (L.slot (i, false)).ℓ ∧ (L.slot (i, true)).m = (L.slot (i, false)).m * Real.exp (-L.ret.gap / 2) ∧ (L.slot (i, true)).C = (L.slot (i, false)).C ∧ (L.slot (i, true)).b = (L.slot (i, false)).b) ∧ (∀ j : I × Bool, 0 < (L.slot j).ℓ ∧ (L.slot j).ℓ ≤ 1 / 10) ∧ ∃ D : ℝ, D = L.ret.gap + 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ∀ (i j : I) (b : Bool), (L.slot (j, false)).x - L.ret.gap - Conjectures.Bsd.SeedTests.Window.logp L.ret.p < (L.slot (i, b)).x ∧ (L.slot (i, b)).x + (L.slot (i, b)).ℓ < (L.slot (j, false)).x + Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (L.slot (i, b)).x + (L.slot (i, b)).ℓ - ((L.slot (j, false)).x - L.ret.gap - Conjectures.Bsd.SeedTests.Window.logp L.ret.p) < D) := by
  intro I E _ _ S L h hi
  obtain ⟨a⟩ := hi
  have hp : 0 < Conjectures.Bsd.SeedTests.Window.logp L.ret.p := by
    linarith only [h.span a a, (L.slot (a,false)).pos]
  have hk : (1:ℝ) ≤ L.ret.k := by exact_mod_cast (show 1 ≤ L.ret.k from L.ret.hk)
  have hg : Conjectures.Bsd.SeedTests.Window.logp L.ret.p ≤ L.ret.gap := by
    exact le_mul_of_one_le_left hp.le (show (1:ℝ) ≤ 2 * L.ret.k by linarith)
  have gp := hp.trans_le hg
  refine ⟨hp,rfl,gp,hg,?_,?_,fun j => ⟨(L.slot j).pos,(L.slot j).short⟩,_,rfl,?_⟩
  · intro i j
    apply abs_lt.mpr
    constructor <;> linarith only [h.span i j,h.span j i,(L.slot (i,false)).pos,(L.slot (j,false)).pos]
  · intro i
    exact ⟨(h.pairs i).x,(h.pairs i).ℓ,(h.pairs i).m,(h.pairs i).C,(h.pairs i).b⟩
  · intro i j b
    cases b
    · refine ⟨?_,h.span i j,?_⟩ <;> linarith only [gp,h.span j i,(L.slot (j,false)).pos,h.span i j]
    · rw [(h.pairs i).x,(h.pairs i).ℓ]
      refine ⟨?_,?_,?_⟩ <;> linarith only [gp,h.span j i,(L.slot (j,false)).pos,h.span i j]
