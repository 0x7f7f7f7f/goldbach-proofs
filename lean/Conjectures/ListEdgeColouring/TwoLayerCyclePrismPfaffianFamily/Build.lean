import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Turn
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Count
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Fan

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

/- The orbit construction for Sonntag's prism. Translation of a matching
   adapted from dts0, StarterOrbitReverseFamily. -/
omit [Fact p.Prime] in
private theorem translated (a : ZMod p) {M : Finset (Edge p)} (hM : perfect M) :
    perfect (matchImage (diagonal a) M) := by
  let t := diagonal a
  have inc (e : Edge p) (v : Vert p) :
      StarterTwoLayer.translate t v ∈ (edgeTranslate t e).val ↔ v ∈ e.val := by
    change StarterTwoLayer.translate t v ∈ e.val.map (StarterTwoLayer.translate t) ↔ _
    rw [Sym2.mem_map]
    exact ⟨fun ⟨u,hu,h⟩ => (StarterTwoLayer.translate t).injective h ▸ hu, fun h => ⟨v,h,rfl⟩⟩
  intro x
  obtain ⟨y,rfl⟩ := (StarterTwoLayer.translate t).surjective x
  obtain ⟨e,⟨he,hye⟩,hUniq⟩ := hM y
  refine ⟨edgeTranslate t e,⟨mem_map.mpr ⟨e,he,rfl⟩,(inc e y).mpr hye⟩,?_⟩
  rintro f ⟨hf,hxf⟩
  obtain ⟨g,hg,rfl⟩ := mem_map.mp hf
  exact congrArg (edgeTranslate t) (hUniq g ⟨hg,(inc g y).mp hxf⟩)

private theorem top (ho : Odd p) (σ : Perm p) (t a b : ZMod p) :
    rim false b ∈ matchImage (diagonal a) (fan σ t) ↔ b=a := by
  simp [in_turn, rim_eq ho, rim_ne_cross]

private theorem nofixed (σ : Perm p) (t a d : ZMod p) :
    diagonalMatching d ≠ matchImage (diagonal a) (fan σ t) := by
  intro h
  have he := (in_turn σ t a _).mpr (Or.inl rfl)
  rw [← h] at he
  obtain ⟨x,_,hx⟩ := mem_image.mp he
  exact rim_ne_cross _ _ _ _ hx.symm

private theorem lonely {σ : Perm p} {t d : ZMod p} (h : Fit σ t d) (a : ZMod p) :
    Disjoint (diagonalMatching d) (matchImage (diagonal a) (fan σ t)) := by
  apply disjoint_left.mpr
  intro e h1 h2
  obtain ⟨x,_,rfl⟩ := mem_image.mp h1
  rcases (in_turn ..).mp h2 with ht|ht|⟨i,ht⟩
  · exact rim_ne_cross _ _ _ _ ht.symm
  · exact rim_ne_cross _ _ _ _ ht.symm
  · exact (h.2.2 i).2 (ce_eq.mp ht).2.symm

private theorem unique_turn (ho : Odd p) {σ : Perm p} {t d a b : ZMod p}
    (h : Fit σ t d) {e : Edge p}
    (ha : e ∈ matchImage (diagonal a) (fan σ t))
    (hb : e ∈ matchImage (diagonal b) (fan σ t)) : a=b := by
  rcases (in_turn ..).mp ha with rfl|rfl|⟨i,rfl⟩
  · exact (top ho ..).mp hb
  · simpa [in_turn,rim_eq ho,rim_ne_cross] using hb
  rcases (in_turn ..).mp hb with ht|ht|⟨j,ht⟩
  · exact (rim_ne_cross _ _ _ _ ht.symm).elim
  · exact (rim_ne_cross _ _ _ _ ht.symm).elim
  obtain ⟨hx,hd⟩ := ce_eq.mp ht
  have : i = j := h.2.1 (add_right_cancel hd)
  subst j
  exact add_left_cancel hx

private theorem member (σ : Perm p) (t d : ZMod p) (M : Finset (Edge p)) :
    M ∈ train σ t d ↔ M = diagonalMatching d ∨ ∃ a, matchImage (diagonal a) (fan σ t) = M := by
  simp [train,orbit]

theorem train_inj_aux (ho : Odd p) {σ τ : Perm p} {t v d f : ZMod p}
    (e : train σ t d = train τ v f) : d = f ∧ fan σ t = fan τ v := by
  have hm := (member σ t d _).mpr (Or.inl rfl)
  rw [e,member] at hm
  constructor
  · rcases hm with eq|⟨a,eq⟩
    · exact diagonalMatching_injective eq
    · exact (nofixed _ _ _ _ eq.symm).elim
  have hn := (member σ t d _).mpr (Or.inr ⟨0,rfl⟩)
  rw [e,member] at hn
  rcases hn with hn|⟨a,ha⟩
  · exact (nofixed _ _ _ _ hn.symm).elim
  have hu := (top ho σ t 0 0).mpr rfl
  rw [← ha,top ho] at hu
  subst a
  exact (matchImage (diagonal 0)).injective ha.symm

private theorem turn_subset {σ : Perm p} {t d : ZMod p} (h : Fit σ t d)
    {M : Finset (Edge p)} (hm : M ∈ train σ t d) : M ⊆ graph p := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (member ..).mp hm with rfl|⟨a,rfl⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact .inr ⟨_,_,h.1,rfl⟩
  rcases (in_turn ..).mp he with rfl|rfl|⟨i,rfl⟩
  · exact .inl ⟨_,_,rfl⟩
  · exact .inl ⟨_,_,rfl⟩
  · exact .inr ⟨_,_,(h.2.2 i).1,rfl⟩

private theorem cover {σ : Perm p} {t d : ZMod p} (h : Fit σ t d) :
    (train σ t d).biUnion id = graph p := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨M,hm,he⟩ := mem_biUnion.mp he
    exact turn_subset h hm he
  intro e he
  have hm (a) := (member σ t d _).mpr (Or.inr ⟨a,rfl⟩)
  apply mem_biUnion.mpr
  rcases (mem_filter.mp he).2 with ⟨b,x,rfl⟩|⟨x,f,hf,rfl⟩
  · cases b
    · exact ⟨_,hm x,(in_turn ..).mpr (.inl rfl)⟩
    · exact ⟨_,hm (x-t),(in_turn ..).mpr (.inr (.inl (by rw [add_sub_cancel])) )⟩
  by_cases hh : f = d
  · subst f
    exact ⟨_, (member σ t d _).mpr (Or.inl rfl), mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  obtain ⟨i,rfl⟩ := fit_range h f hf hh
  exact ⟨_,hm (x-z i),(in_turn ..).mpr (.inr (.inr ⟨i,by rw [add_sub_cancel]⟩))⟩

private theorem rotation (σ : Perm p) (t d a : ZMod p) :
    familyImage (diagonal a) (train σ t d) = train σ t d := by
  apply eq_of_subset_of_card_le
  · intro M h
    obtain ⟨N,hn,rfl⟩ := mem_map.mp h
    rw [member] at hn ⊢
    change matchImage (diagonal a) N = _ ∨ _
    rcases hn with rfl|⟨b,rfl⟩
    · exact .inl (diagonalMatching_fixed d a)
    exact .inr ⟨a+b,matchImage_add (diagonal a) (diagonal b) _⟩
  · exact (card_map _).ge

private theorem facts_intro {V E : Type} [Fintype E] [i : DecidableEq E]
    (g : E → Sym2 V) (S : Finset E) (k : ℕ) (F : Finset (Finset E))
    (hc : F.card = k) (he : F.biUnion id = S) (hp : ∀ M ∈ F, LecCross.PM g S M)
    (hd : ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N) : F ∈ LecCross.Facts g S k := by
  have h : i = Classical.typeDecidableEq E := Subsingleton.elim _ _
  subst i
  exact mem_filter.mpr ⟨mem_univ _,hc,he,hp,hd⟩

theorem build (ho : Odd p) {σ : Perm p} {t d : ZMod p} (h : Fit σ t d) :
    train σ t d ∈ stationary p := by
  refine mem_filter.mpr ⟨?_,rotation σ t d⟩
  refine facts_intro (en p) (graph p) _ _ ?_ (cover h) ?_ ?_
  · have hn : diagonalMatching d ∉ orbit (fan σ t) := by
      intro he
      obtain ⟨a,_,ha⟩ := mem_image.mp he
      exact nofixed _ _ _ _ ha.symm
    rw [train,card_insert_of_notMem hn,orbit,card_image_of_injective _ (orbit_inj ho σ t),
      card_univ, ZMod.card]
  · intro M hm
    have hp : perfect M := by
      rcases (member ..).mp hm with rfl|⟨a,rfl⟩
      · exact diagonalMatching_perfect d
      exact translated a (fan_perfect ho σ t)
    refine ⟨turn_subset h hm,?_,?_⟩
    · rintro e he f hf ⟨hef,v,hv,hw⟩
      exact hef (perfect_edge_unique hp he hf hv hw)
    · intro v _
      exact (hp v).exists
  · intro M hm N hn hne
    rcases (member ..).mp hm with rfl|⟨a,rfl⟩ <;> rcases (member ..).mp hn with rfl|⟨b,rfl⟩
    · exact (hne rfl).elim
    · exact lonely h b
    · exact (lonely h a).symm
    exact disjoint_left.mpr fun _ ha hb => hne (congrArg
      (fun a => matchImage (diagonal a) (fan σ t)) (unique_turn ho h ha hb))

end Prism
