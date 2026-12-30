import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

/- Sebastian Sonntag's prism reduction. We use dts0's two-layer action and
   adapt the orbit argument from StarterOrbitShape to chan1h's LecCross facts. -/
private theorem sh_graph (b : Bool) (x : ZMod p) : rim b x ∈ graph p :=
  mem_filter.mpr ⟨mem_univ _, Or.inl ⟨b, x, rfl⟩⟩

private theorem sh_pm {M : Finset (Edge p)} (hm : LecCross.PM (en p) (graph p) M) :
    perfect M := by
  rintro ⟨b,x⟩
  have hv : (b,x) ∈ LecCross.Act (en p) (graph p) :=
    LecCross.vertex.mpr ⟨rim b x, sh_graph b x, Sym2.mem_mk_left _ _⟩
  obtain ⟨e,he,hv⟩ := hm.2.2 _ hv
  exact ⟨e, ⟨he,hv⟩, fun _ h => LecCross.pm_one hm h.1 he h.2 hv⟩

private theorem sh_rim (b : Bool) (a x : ZMod p) :
    edgeTranslate (diagonal a) (rim b x) = rim b (x+a) := by
  apply Subtype.ext
  change (s((b,x),(b,x+1)) : Sym2 (Vert p)).map (StarterTwoLayer.translate (diagonal a)) = _
  rw [Sym2.map_mk, diagonal_translate, diagonal_translate]
  change s((b,x+a),(b,x+1+a)) = s((b,x+a),(b,x+a+1))
  rw [add_right_comm x 1 a]

private theorem sh_nocross (b : Bool) (x y d : ZMod p) :
    rim b x ≠ crossEdge y d := by
  intro h
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  cases b <;> simp at he

private theorem sh_nodiag (b : Bool) (x d : ZMod p) :
    rim b x ∉ diagonalMatching d := by
  intro h
  obtain ⟨y,_,he⟩ := mem_image.mp h
  exact sh_nocross b x y d he.symm

private theorem sh_nonzero {x d : ZMod p} (h : crossEdge x d ∈ graph p) : d ≠ 0 := by
  rcases (mem_filter.mp h).2 with ⟨b,y,he⟩ | ⟨y,c,hc,he⟩
  · exact (sh_nocross b y x d he.symm).elim
  rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with he | he
  · have hxy : x = y := congrArg Prod.snd he.1
    have hs : x + d = y + c := congrArg Prod.snd he.2
    rw [hxy] at hs
    rwa [add_left_cancel hs]
  · exact (Bool.false_ne_true (congrArg Prod.fst he.1)).elim

private theorem sh_back {p : ℕ} {M N : Finset (Edge p)} (a b : ZMod p)
    (h : matchImage (diagonal a) M = matchImage (diagonal b) N) :
    matchImage (diagonal (a-b)) M = N := by
  have hi := congrArg (matchImage (diagonal (-b))) h
  rw [← matchImage_add, ← matchImage_add] at hi
  have e : diagonal (-b) + diagonal a = diagonal (a-b) := by
    simp [diagonal,sub_eq_add_neg,add_comm]
  have z' : diagonal (-b) + diagonal b = 0 := by
    simp [diagonal]
  rwa [e,z',matchImage_zero] at hi

private theorem sh_anchored (ho : Odd p) {M : Finset (Edge p)} (hm : perfect M)
    (h0 : rim false 0 ∈ M) :
    Function.Injective (fun a : ZMod p => matchImage (diagonal a) M) := by
  intro a b h
  by_contra hab
  have hf := match_diag_generate M (a-b) (sub_ne_zero.mpr hab) (sh_back a b h)
  obtain ⟨d,hd,-⟩ := diagonal_fixed_classification ho hm hf
  exact sh_nodiag false 0 d (hd ▸ h0)

private theorem sh_rest (ho : Odd p) {F : Finset (Finset (Edge p))} {M : Finset (Edge p)}
    (hc : F.card = p+1) (hp : ∀ N ∈ F, LecCross.PM (en p) (graph p) N)
    (hst : ∀ a, familyImage (diagonal a) F = F) (hsub : orbit M ⊆ F)
    (hi : Function.Injective (fun a : ZMod p => matchImage (diagonal a) M)) :
    ∃ d : ZMod p, d ≠ 0 ∧ diagonalMatching d ∈ F ∧ diagonalMatching d ∉ orbit M ∧
      F = insert (diagonalMatching d) (orbit M) := by
  have hcard : (orbit M).card = p := by
    rw [orbit, card_image_of_injective _ hi, card_univ, ZMod.card]
  have hr : (F \ orbit M).card = 1 := by
    rw [card_sdiff_of_subset hsub, hc, hcard, Nat.add_sub_cancel_left]
  obtain ⟨N, hN⟩ := card_eq_one.mp hr
  have hn : N ∈ F ∧ N ∉ orbit M := mem_sdiff.mp (by rw [hN]; exact mem_singleton_self _)
  have hfix (a : ZMod p) : matchImage (diagonal a) N = N := by
    rw [← mem_singleton, ← hN, mem_sdiff]
    refine ⟨hst a ▸ mem_map.mpr ⟨N,hn.1,rfl⟩, ?_⟩
    intro h
    obtain ⟨b,_,he⟩ := mem_image.mp h
    exact hn.2 (mem_image.mpr ⟨b-a,mem_univ _,sh_back b a he⟩)
  obtain ⟨d, rfl, -⟩ := diagonal_fixed_classification ho (sh_pm (hp N hn.1)) hfix
  have he : crossEdge 0 d ∈ diagonalMatching d := mem_image.mpr ⟨0,mem_univ _,rfl⟩
  refine ⟨d, sh_nonzero ((hp _ hn.1).1 he), hn.1, hn.2, ?_⟩
  rw [← singleton_union, ← hN, sdiff_union_of_subset hsub]

private theorem sh_unique {M : Finset (Edge p)}
    (hsep : ∀ a : ZMod p, a ≠ 0 → Disjoint (matchImage (diagonal a) M) M)
    (e : ZMod p → Edge p) (he : ∀ a x, edgeTranslate (diagonal a) (e x) = e (x+a))
    {x y : ZMod p} (hx : e x ∈ M) (hy : e y ∈ M) : x = y := by
  by_contra hne
  refine disjoint_left.mp (hsep (y-x) (sub_ne_zero.mpr (Ne.symm hne))) ?_ hy
  refine mem_map.mpr ⟨e x,hx,?_⟩
  change edgeTranslate (diagonal (y-x)) (e x) = e y
  rw [he, add_sub_cancel]

theorem shape (ho : Odd p) (F : Finset (Finset (Edge p))) (hF : F ∈ stationary p) :
    ∃ (M : Finset (Edge p)) (t d : ZMod p), d ≠ 0 ∧ perfect M ∧ rim false 0 ∈ M ∧ rim true t ∈ M ∧
      (∀ e ∈ M, e = rim false 0 ∨ e = rim true t ∨ ∃ x f, f ≠ 0 ∧ f ≠ d ∧ e = crossEdge x f) ∧
      (∀ x y f, crossEdge x f ∈ M → crossEdge y f ∈ M → x = y) ∧
      F = insert (diagonalMatching d) (orbit M) := by
  obtain ⟨hf,hst⟩ := mem_filter.mp hF
  obtain ⟨hc,hu,hp,hdis⟩ := LecCross.facts_iff.mp hf
  have cov (b : Bool) : ∃ M ∈ F, rim b 0 ∈ M := by
    let : DecidableEq (Edge p) := fun x y => Classical.propDecidable (x = y)
    have h : rim b 0 ∈ graph p := sh_graph b 0
    rw [← hu] at h
    exact mem_biUnion.mp h
  obtain ⟨M,hM,h0⟩ := cov false
  have hm := sh_pm (hp M hM)
  have hi := sh_anchored ho hm h0
  have hsub : orbit M ⊆ F := by
    intro N hN
    obtain ⟨a,_,rfl⟩ := mem_image.mp hN
    exact hst a ▸ mem_map.mpr ⟨M,hM,rfl⟩
  have hsep (a : ZMod p) (ha : a ≠ 0) : Disjoint (matchImage (diagonal a) M) M := by
    refine hdis _ (hsub (mem_image.mpr ⟨a,mem_univ _,rfl⟩)) _ hM ?_
    exact fun he => ha (hi (he.trans (matchImage_zero M).symm))
  obtain ⟨d,hd,hdf,hdo,hEq⟩ := sh_rest ho hc hp hst hsub hi
  have hmd : Disjoint M (diagonalMatching d) := by
    refine hdis _ hM _ hdf ?_
    exact fun he => hdo (mem_image.mpr ⟨0,mem_univ _,(matchImage_zero M).trans he⟩)
  obtain ⟨N,hN,h1⟩ := cov true
  rw [hEq, mem_insert] at hN
  have hn := hN.resolve_left (fun he => sh_nodiag true 0 d (he ▸ h1))
  obtain ⟨a,_,rfl⟩ := mem_image.mp hn
  have ht : rim true (-a) ∈ M := by
    obtain ⟨e,he,heq⟩ := mem_map.mp h1
    have he' : e = rim true (-a) := by
      apply (edgeTranslate (diagonal a)).injective
      rw [sh_rim,neg_add_cancel]
      exact heq
    exact he' ▸ he
  refine ⟨M,-a,d,hd,hm,h0,ht,?_,?_,hEq⟩
  · intro e he
    rcases (mem_filter.mp ((hp M hM).1 he)).2 with ⟨b,x,rfl⟩ | ⟨x,f,hf,rfl⟩
    · cases b
      · exact Or.inl (congrArg (rim false) (sh_unique hsep (rim false) (sh_rim false) he h0))
      · exact Or.inr (Or.inl (congrArg (rim true) (sh_unique hsep (rim true) (sh_rim true) he ht)))
    · refine Or.inr (Or.inr ⟨x,f,hf,?_,rfl⟩)
      rintro rfl
      exact disjoint_left.mp hmd he (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  · intro x y f hx hy
    exact sh_unique hsep (fun z => crossEdge z f)
      (fun a z => edgeTranslate_diagonal_cross a z f) hx hy

end Prism
