import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout


open Filter Topology

theorem Conjectures.Bsd.ClosureHwLayoutMixedFamilyExtendedUniformity : ((∀ {α : Type} (F : Finset α) {I E : α → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (E a)] (L : ∀ a, OAI.NumberTheory.RankCircuits.Assembly.Layout (I a) (E a)), ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ F, ((∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≤ K ∧ ((L a).slot j).b ≤ K ∧ ((L a).slot j).m ≤ K ∧ |((L a).slot j).ℓ| ≤ K ∧ ((L a).slot j).taxLog (L a).d ≤ K) ∧ (L a).cover ≤ K ∧ (L a).cost ≤ K ∧ ((L a).ret.p.val : ℝ) ≤ K ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I a × Bool => ((L a).slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I a × Bool)).card : ℝ) ∧ (∀ j1 j2 : I a × Bool, ((L a).slot j1).ℓ ≠ ((L a).slot j2).ℓ → δ ≤ |((L a).slot j1).ℓ - ((L a).slot j2).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).ℓ ≠ 0 → δ ≤ |((L a).slot j).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).b * ((L a).slot j).m|) ∧ (∀ j : I a × Bool, ((L a).slot j).b ≠ 0 → δ ≤ |((L a).slot j).b|) ∧ (∀ j : I a × Bool, ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).m|) ∧ |(L a).cover| ≤ K ∧ |(L a).cost| ≤ K ∧ ((L a).d.N : ℝ) ≤ K ∧ |(L a).d.η| ≤ K ∧ ((L a).cover ≠ 0 → δ ≤ |(L a).cover|) ∧ ((L a).cost ≠ 0 → δ ≤ |(L a).cost|) ∧ (∀ j : I a × Bool, ((L a).slot j).taxLog (L a).d ≠ 0 → δ ≤ |((L a).slot j).taxLog (L a).d|) ∧ ((L a).d.η ≠ 0 → δ ≤ |(L a).d.η|) ∧ δ ≤ ((L a).ret.p.val : ℝ) ∧ (∀ x : E a, δ ≤ (((L a).step x).q.1.val : ℝ)) ∧ (L a).cover ≤ K * (|(L a).cost| + 1) ∧ (L a).cost ≤ K * (|(L a).cover| + 1)))) := by
  intro α F I E _ _ L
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
  obtain ⟨K, hK, hbm, hb, hm, hl, ht, hv, hc, hp, hav, hac, hn, he, hq⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and <|
     (up fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).b * ((L z.1.val).slot z.2).m).and <|
     (up fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).b).and <|
     (up fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).m).and <|
     (up fun z : (Σ a : ↥F, I a.val × Bool) => |((L z.1.val).slot z.2).ℓ|).and <|
     (up fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).taxLog (L z.1.val).d).and <|
     (up fun z : ↥F => (L z.val).cover).and <|
     (up fun z : ↥F => (L z.val).cost).and <|
     (up fun z : ↥F => ((L z.val).ret.p.val : ℝ)).and <|
     (up fun z : ↥F => |(L z.val).cover|).and <|
     (up fun z : ↥F => |(L z.val).cost|).and <|
     (up fun z : ↥F => ((L z.val).d.N : ℝ)).and <|
     (up fun z : ↥F => |(L z.val).d.η|).and <|
     up fun z : (Σ a : ↥F, E a.val) => (((L z.1.val).step z.2).q.1.val : ℝ)).exists
  obtain ⟨δ, hd, hd1, hs, dl, dbm, db, dv, dc, dt, de, dm⟩ :=
    (hpos.and <|
     (lo fun _ : Unit => (1 : ℝ)).and <|
     (lo fun z : (Σ a : ↥F, (I a.val × Bool) × (I a.val × Bool)) => ((L z.1.val).slot z.2.1).ℓ - ((L z.1.val).slot z.2.2).ℓ).and <|
     (lo fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).ℓ).and <|
     (lo fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).b * ((L z.1.val).slot z.2).m).and <|
     (lo fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).b).and <|
     (lo fun z : ↥F => (L z.val).cover).and <|
     (lo fun z : ↥F => (L z.val).cost).and <|
     (lo fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).taxLog (L z.1.val).d).and <|
     (lo fun z : ↥F => (L z.val).d.η).and <|
     lo fun z : (Σ a : ↥F, I a.val × Bool) => ((L z.1.val).slot z.2).m).exists
  have hpr (p : Nat.Primes) : δ ≤ (p.val : ℝ) := by
    have h : δ ≤ 1 := by simpa using hd1 () one_ne_zero
    exact h.trans (by exact_mod_cast (show 1 ≤ p.val from p.property.pos))
  refine ⟨K, δ, hK, hd, by simpa using hd1 () one_ne_zero, ?_⟩
  intro a ha
  let l : ↥F := ⟨a,ha⟩
  refine ⟨fun j => ⟨hbm ⟨l,j⟩, hb ⟨l,j⟩, hm ⟨l,j⟩, hl ⟨l,j⟩, ht ⟨l,j⟩⟩,
    hv l, hc l, hp l, fun a => hq ⟨l,a⟩, ?_,
    fun i j h => hs ⟨l,i,j⟩ (sub_ne_zero.mpr h), fun j => dl ⟨l,j⟩,
    fun j => dbm ⟨l,j⟩, fun j => db ⟨l,j⟩, fun j => dm ⟨l,j⟩,
    hav l, hac l, hn l, he l, dv l, dc l, fun j => dt ⟨l,j⟩, de l,
    hpr (L a).ret.p, fun x => hpr ((L a).step x).q.1, ?_, ?_⟩
  · exact Nat.cast_le.mpr Finset.card_image_le
  · exact (hv l).trans (le_mul_of_one_le_right (zero_le_one.trans hK)
      (le_add_of_nonneg_left (abs_nonneg _)))
  · exact (hc l).trans (le_mul_of_one_le_right (zero_le_one.trans hK)
      (le_add_of_nonneg_left (abs_nonneg _)))
