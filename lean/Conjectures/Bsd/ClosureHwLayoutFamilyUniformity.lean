import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout


open Filter Topology

theorem Conjectures.Bsd.ClosureHwLayoutFamilyUniformity : ((∀ {I E : Type} [Fintype I] [Fintype E] (F : Finset (OAI.NumberTheory.RankCircuits.Assembly.Layout I E)), ∃ K δ : ℝ, 0 < δ ∧ ∀ L ∈ F, ((∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K ∧ (L.slot j).b ≤ K ∧ (L.slot j).m ≤ K ∧ |(L.slot j).ℓ| ≤ K ∧ (L.slot j).taxLog L.d ≤ K) ∧ L.cover ≤ K ∧ L.cost ≤ K ∧ (L.ret.p.val : ℝ) ≤ K ∧ (∀ a : E, ((L.step a).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (∀ j1 j2 : I × Bool, (L.slot j1).ℓ ≠ (L.slot j2).ℓ → δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ|) ∧ (∀ j : I × Bool, (L.slot j).ℓ ≠ 0 → δ ≤ |(L.slot j).ℓ|) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≠ 0 → δ ≤ |(L.slot j).b * (L.slot j).m|) ∧ (∀ j : I × Bool, (L.slot j).b ≠ 0 → δ ≤ |(L.slot j).b|) ∧ (∀ j : I × Bool, (L.slot j).m ≠ 0 → δ ≤ |(L.slot j).m|)))) := by
  intro I E _ _ F
  classical
  have up {A : Type} [Finite A] (f : A → ℝ) :
      ∀ᶠ K in atTop, ∀ a, f a ≤ K := eventually_all.mpr fun a => eventually_ge_atTop _
  have lo {A : Type} [Finite A] (f : A → ℝ) :
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ a, f a ≠ 0 → d ≤ |f a| := by
    apply eventually_all.mpr
    intro a
    by_cases ha : f a = 0
    · exact Eventually.of_forall fun _ h => False.elim (h ha)
    · have h : ∀ᶠ d in 𝓝 (0 : ℝ), d < |f a| := Iio_mem_nhds (abs_pos.mpr ha)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hd _ => hd.le
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨K, hbm, hb, hm, hl, ht, hv, hc, hp, hq⟩ :=
    ((up fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).b * (z.1.val.slot z.2).m).and <|
     (up fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).b).and <|
     (up fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).m).and <|
     (up fun z : (↥F) × (I × Bool) => |(z.1.val.slot z.2).ℓ|).and <|
     (up fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).taxLog z.1.val.d).and <|
     (up fun z : ↥F => z.val.cover).and <|
     (up fun z : ↥F => z.val.cost).and <|
     (up fun z : ↥F => (z.val.ret.p.val : ℝ)).and <|
     up fun z : (↥F) × E => ((z.1.val.step z.2).q.1.val : ℝ)).exists
  obtain ⟨δ, hd, hs, dl, dbm, db, dm⟩ :=
    (hpos.and <|
     (lo fun z : (↥F) × (I × Bool) × (I × Bool) => (z.1.val.slot z.2.1).ℓ - (z.1.val.slot z.2.2).ℓ).and <|
     (lo fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).ℓ).and <|
     (lo fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).b * (z.1.val.slot z.2).m).and <|
     (lo fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).b).and <|
     lo fun z : (↥F) × (I × Bool) => (z.1.val.slot z.2).m).exists
  refine ⟨K, δ, hd, ?_⟩
  intro L hL
  let l : ↥F := ⟨L,hL⟩
  refine ⟨fun j => ⟨hbm (l,j), hb (l,j), hm (l,j), hl (l,j), ht (l,j)⟩,
    hv l, hc l, hp l, fun a => hq (l,a), ?_,
    fun i j h => hs (l,i,j) (sub_ne_zero.mpr h), fun j => dl (l,j),
    fun j => dbm (l,j), fun j => db (l,j), fun j => dm (l,j)⟩
  exact Nat.cast_le.mpr Finset.card_image_le
