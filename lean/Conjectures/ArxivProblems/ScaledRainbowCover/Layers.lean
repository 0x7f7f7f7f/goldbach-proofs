import Conjectures.ArxivProblems.ScaledRainbowCover.Splice
import Mathlib.Combinatorics.SetFamily.LYM

/- Fix the coloring outside C and the two cost intervals. If more than one
   column occurs, the inside traces form an antichain, even for two cuts
   from the same column. In the other case only packets inside C can move. -/
open Finset
open scoped Classical
namespace PartitionCuts.Cover.Scaled

variable {I V : Type} [LinearOrder V] {F : I → Finset (Finset V)}
    {d z : ℕ} {C : Finset V} {J : Finset I} {r : I}

abbrev Cuts (X : ∀ i : ↥J, Plan F d C i.val) := Σ i, (X i).x.Cut

variable (X : ∀ i : ↥J, Plan F d C i.val)

def trace (t : Cuts X) : Finset ↥C :=
  univ.filter fun v => v.val ∈ (X t.1).inside t.2

lemma trace_sub {t u : Cuts X} (ht : trace X t ⊆ trace X u) :
    (X t.1).inside t.2 ⊆ (X u.1).inside u.2 := by
  intro v hv
  let a : ↥C := ⟨v,(mem_inter.mp hv).2⟩
  have h : a ∈ trace X t := mem_filter.mpr ⟨mem_univ _,hv⟩
  exact (mem_filter.mp (ht h)).2

lemma antichain_size (H : Finset (Cuts X))
    (h : ∀ t ∈ H, ∀ u ∈ H, trace X t ⊆ trace X u → t = u) :
    H.card ≤ C.card.choose (C.card/2) := by
  have hi : Set.InjOn (trace X) ↑H := fun t ht u hu he => h t ht u hu he.le
  have ha : IsAntichain (· ⊆ ·) ((H.image (trace X)) : Set (Finset ↥C)) := by
    intro A hA B hB hne hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hA
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hB
    exact hne (congrArg _ (h t ht u hu hs))
  have hb := ha.sperner
  rwa [Fintype.card_coe,card_image_of_injOn hi] at hb

variable [Fintype V]

def event (t : Cuts X) : Finset (V → Bool) := (X t.1).shade t.2

def label (t : Cuts X) : ℕ × ℕ := (X t.1).tag t.2

lemma one_column (w : V → Bool) (i : ↥J) (H : Finset (Cuts X))
    (hs : ∀ t ∈ H, w ∈ event X t) (h : ∀ t ∈ H, t.1 = i) :
    H.card ≤ 2^(C.card/2) := by
  let p := X i
  let S := univ.filter fun t => w ∈ p.shade t
  let f (t : p.x.Cut) := t.val ∩ p.free
  have hg : H ⊆ S.image (fun t => (⟨i,t⟩ : Cuts X)) := by
    rintro ⟨j,t⟩ ht
    have e : j = i := h _ ht
    subst j
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hs ⟨i,t⟩ ht⟩,rfl⟩
  have hf : Set.InjOn f ↑S := fun _ ht _ hu he =>
    Plan.free_inj (p:=p) (w:=w) (mem_filter.mp ht).2 (mem_filter.mp hu).2 he
  have him : S.image f ⊆ p.free.powerset := by
    intro E he
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact mem_powerset.mpr inter_subset_right
  refine (card_le_card hg).trans (card_image_le.trans ?_)
  rw [← card_image_of_injOn hf]
  refine (card_le_card him).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) p.free_count

lemma layer (hd : 224 ≤ d) (hn : ¬ Gain F d) (hc : ∃ B ∈ F r, C ⊆ B)
    (hr : r ∉ J) (hz : z^2 ≤ 16*C.card)
    (w : V → Bool) (a : ℕ × ℕ) (H : Finset (Cuts X))
    (hs : ∀ t ∈ H, w ∈ event X t) (ha : ∀ t ∈ H, label X t = a) :
    z * H.card ≤ 4 * 2^C.card := by
  refine scaled_layer _ _ _ hz ?_
  by_cases h : ∀ t ∈ H, ∃ u ∈ H, t.1 ≠ u.1
  · left
    apply antichain_size X
    have hne (i : ↥J) : i.val ≠ r := fun e => hr (e ▸ i.property)
    have both (t : Cuts X) (ht : t ∈ H) (u : Cuts X) (hu : u ∈ H) (h : t.1 ≠ u.1) :=
      Plan.splice (p:=X t.1) (q:=X u.1) (t:=t.2) (u:=u.2) (w:=w) hd hn hc (hne t.1) (hne u.1) (mt Subtype.ext h)
        (show w ∈ (X t.1).shade t.2 from hs t ht)
        (show w ∈ (X u.1).shade u.2 from hs u hu) ((ha t ht).trans (ha u hu).symm)
    rintro ⟨i,t⟩ ht ⟨j,u⟩ hu htrace
    have hsub := trace_sub X (t:=⟨i,t⟩) (u:=⟨j,u⟩) htrace
    by_cases e : i = j
    · subst j
      obtain ⟨v,hv,hv'⟩ := h _ ht
      have h₁ := (both _ ht v hv hv').1
      have h₂ := (both _ hu v hv hv').1
      have ht' : w ∈ (X i).shade t := hs ⟨i,t⟩ ht
      have hu' : w ∈ (X i).shade u := hs ⟨i,u⟩ hu
      have he := Plan.outside_fixed (p:=X i) (t:=t) (s:=u) ht' hu'
      dsimp only at h₁ h₂
      rw [he] at h₁
      have hu := Plan.same_order (p:=X i) (t:=t) (s:=u) ht' hu' (by omega) hsub
      exact congrArg (fun t => (⟨i,t⟩ : Cuts X)) hu
    · exact ((both _ ht _ hu e).2 hsub).elim
  right
  push Not at h
  obtain ⟨t,ht,h⟩ := h
  exact one_column X w t.1 H hs (fun u hu => (h u hu).symm)

theorem overlap (hd : 224 ≤ d) (hn : ¬ Gain F d) (hc : ∃ B ∈ F r, C ⊆ B)
    (hr : r ∉ J) (hz : z^2 ≤ 16*C.card) (w : V → Bool) :
    z * #{t | w ∈ event X t} ≤ 676 * 2^C.card := by
  let S := univ.filter fun t => w ∈ event X t
  let K := (range 13) ×ˢ (range 13)
  have h : ∀ t ∈ S, label X t ∈ K := fun t _ => (X t.1).tag_range hd t.2
  have he : ∑ a ∈ K, (S.filter fun t => label X t = a).card = S.card := by
    simpa using sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  change z * S.card ≤ _
  rw [← he, mul_sum]
  refine le_trans (b:=∑ _a ∈ K, 4*2^C.card) (sum_le_sum fun a _ => ?_) ?_
  · apply layer X hd hn hc hr hz w a
    · exact fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).2
    · exact fun _ ht => (mem_filter.mp ht).2
  · simp only [K,sum_const,smul_eq_mul,card_product,card_range]
    exact le_of_eq (by ring)

end PartitionCuts.Cover.Scaled
