import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

theorem Conjectures.Bsd.ClosureHwLayoutFiniteUniformity : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∃ K δ : ℝ, 0 < δ ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K ∧ (L.slot j).b ≤ K ∧ (L.slot j).m ≤ K ∧ |(L.slot j).ℓ| ≤ K ∧ (L.slot j).taxLog L.d ≤ K) ∧ L.cover ≤ K ∧ L.cost ≤ K ∧ (L.ret.p.val : ℝ) ≤ K ∧ (∀ a : E, ((L.step a).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (∀ j1 j2 : I × Bool, (L.slot j1).ℓ ≠ (L.slot j2).ℓ → δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ|) ∧ (∀ j : I × Bool, (L.slot j).ℓ ≠ 0 → δ ≤ |(L.slot j).ℓ|) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≠ 0 → δ ≤ |(L.slot j).b * (L.slot j).m|) ∧ (∀ j : I × Bool, (L.slot j).b ≠ 0 → δ ≤ |(L.slot j).b|) ∧ (∀ j : I × Bool, (L.slot j).m ≠ 0 → δ ≤ |(L.slot j).m|))) := by
  intro I E _ _ L
  have big (f : I × Bool → ℝ) : ∀ᶠ K in Filter.atTop, ∀ j, f j ≤ K :=
    Filter.eventually_all.mpr fun j => Filter.eventually_ge_atTop _
  have sm {α : Type} [Finite α] (f : α → ℝ) :
      ∀ᶠ d in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ j, f j ≠ 0 → d ≤ |f j| := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : f j = 0
    · simp [h]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr h))] with d hd
      exact fun _ => le_of_lt hd
  have top : ∀ᶠ K : ℝ in Filter.atTop, ∀ a, ((L.step a).q.1.val : ℝ) ≤ K :=
    Filter.eventually_all.mpr fun _ => Filter.eventually_ge_atTop _
  obtain ⟨K,bm,hb,hm,hl,ht,hc,hd,hp,hq⟩ := ((big fun j => (L.slot j).b * (L.slot j).m).and
    ((big fun j => (L.slot j).b).and ((big fun j => (L.slot j).m).and
    ((big fun j => |(L.slot j).ℓ|).and ((big fun j => (L.slot j).taxLog L.d).and
    ((Filter.eventually_ge_atTop L.cover).and ((Filter.eventually_ge_atTop L.cost).and
    ((Filter.eventually_ge_atTop (L.ret.p.val : ℝ)).and top)))))))).exists
  have pos : ∀ᶠ d in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,p,e,f,g,h,i⟩ := (pos.and
    ((sm fun j : (I × Bool) × (I × Bool) => (L.slot j.1).ℓ - (L.slot j.2).ℓ).and
    ((sm fun j => (L.slot j).ℓ).and ((sm fun j => (L.slot j).b * (L.slot j).m).and
    ((sm fun j => (L.slot j).b).and (sm fun j => (L.slot j).m)))))).exists
  exact ⟨K,d,p,fun j => ⟨bm j,hb j,hm j,hl j,ht j⟩,hc,hd,hp,hq,
    Nat.cast_le.mpr Finset.card_image_le,fun u v huv => e (u,v) (sub_ne_zero.mpr huv),
    f,g,h,i⟩
