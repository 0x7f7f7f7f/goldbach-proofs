import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Defs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism

/- The prism of Sebastian Sonntag, using the two-layer coordinates and star count
   of dts0 and the crossing framework of chan1h. -/
variable {p : ℕ}

private def nearP (a b : Vert p) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨ (a.1 ≠ b.1 ∧ a.2 ≠ b.2)

private lemma flipP {a b : Vert p} (h : nearP a b) : nearP b a := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨Ne.symm h, Ne.symm h'⟩

variable [Fact p.Prime]

private def nbr (a : Vert p) : Finset (Vert p) :=
  insert (a.1, a.2+1) (insert (a.1, a.2-1)
    (((univ : Finset (ZMod p)).erase a.2).image fun x => (!a.1, x)))

private lemma mem_nbr (a b : Vert p) : b ∈ nbr a ↔ nearP a b := by
  obtain ⟨c, x⟩ := a
  obtain ⟨d, y⟩ := b
  cases c <;> cases d <;> simp [nbr, nearP, eq_sub_iff_add_eq, eq_comm]


private lemma nbr_size (ho : Odd p) (a : Vert p) : (nbr a).card = p+1 := by
  obtain ⟨b, x⟩ := a
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (Fact.out : p.Prime).two_le
    obtain ⟨m,hm⟩ := ho
    omega
  have h : x+1 ≠ x-1 := by
    intro he
    apply h₂
    linear_combination he
  let S := ((univ : Finset (ZMod p)).erase x).image fun y => (!b,y)
  have hs (z : ZMod p) : (b,z) ∉ S := by cases b <;> simp [S]
  change (insert (b,x+1) (insert (b,x-1) S)).card = p+1
  rw [card_insert_of_notMem (by simp [h, hs]), card_insert_of_notMem (hs _)]
  unfold S
  rw [card_image_of_injective _ (fun _ _ H => congrArg Prod.snd H),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have := (Fact.out : p.Prime).two_le
  omega

private lemma coords (a : V2 p) :
    (finToLayers p a).1.toNat = a.val / p ∧ (finToLayers p a).2.val = a.val % p := by
  have val (x : Fin p) : (ZMod.finEquiv p x).val = x.val := by
    cases p with
    | zero => exact Fin.elim0 x
    | succ => rfl
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective a
  cases x with
  | inl x =>
    rw [finSumFinEquiv_apply_left, finToLayers_left]
    simp [val, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt]
  | inr x =>
    rw [finSumFinEquiv_apply_right, finToLayers_right]
    have hp := (Fact.out : p.Prime).pos
    simp [val, Nat.add_div_right _ hp, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt]

private lemma nearP_iff (a b : V2 p) :
    nearP (finToLayers p a) (finToLayers p b) ↔
      (a.val / p = b.val / p ∧ ((a.val % p + 1) % p = b.val % p ∨ (b.val % p + 1) % p = a.val % p)) ∨
      (a.val / p ≠ b.val / p ∧ a.val % p ≠ b.val % p) := by
  have hbool (x y : Bool) : x = y ↔ x.toNat = y.toNat := by cases x <;> cases y <;> decide
  have hz (x y : ZMod p) : x = y ↔ x.val = y.val := (ZMod.val_injective p).eq_iff.symm
  simp only [nearP, ne_eq, hbool, hz, ZMod.val_add, ZMod.val_one'' (Fact.out : p.Prime).ne_one,
    (coords a).1, (coords a).2, (coords b).1, (coords b).2]

private def realizes (S : Finset (E2 p)) : Prop :=
  ∀ e : E2 p, e ∈ S ↔ ∃ a b, e.val = s(a,b) ∧ nearP (finToLayers p a) (finToLayers p b)

private lemma degreeP (ho : Odd p) {S : Finset (E2 p)} (hS : realizes S) (v : V2 p) :
    (LecCross.Star (feEnds p) S v).card = p + 1 := by
  let F := finToLayers p
  have hne (w : Vert p) (hw : w ∈ nbr (F v)) : F.symm w ≠ v := by
    intro he
    have h := (mem_nbr _ _).mp hw
    rw [F.symm_apply_eq.mp he] at h
    simp [nearP] at h
  rw [← nbr_size ho (F v)]
  symm
  refine card_bij (fun w hw => around v ⟨F.symm w, hne w hw⟩) ?_ ?_ ?_
  · intro w hw
    simp only [LecCross.Star, mem_filter]
    refine ⟨(hS _).mpr ⟨v, F.symm w, rfl, ?_⟩, Sym2.mem_mk_left _ _⟩
    change nearP (F v) (F (F.symm w))
    rw [F.apply_symm_apply]
    exact (mem_nbr _ _).mp hw
  · intro x _ y _ he
    exact F.symm.injective (Sym2.congr_right.mp (congrArg Subtype.val he))
  · intro e he
    simp only [LecCross.Star, mem_filter] at he
    obtain ⟨he, hv⟩ := he
    obtain ⟨a,b,hab,h⟩ := (hS e).mp he
    change v ∈ e.val at hv
    rw [hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · refine ⟨F b, (mem_nbr _ _).mpr h, Subtype.ext ?_⟩
      change s(v,F.symm (F b)) = e.val
      rw [F.symm_apply_apply, hab]
    · refine ⟨F a, (mem_nbr _ _).mpr (flipP h), Subtype.ext ?_⟩
      change s(v,F.symm (F a)) = e.val
      rw [F.symm_apply_apply, hab, Sym2.eq_swap]

private lemma near_graph {e : Edge p} {a b : Vert p} (he : e.val = s(a,b))
    (h : nearP a b) : e ∈ graph p := by
  obtain ⟨c,x⟩ := a
  obtain ⟨d,y⟩ := b
  change (c = d ∧ (x+1 = y ∨ y+1 = x)) ∨ (c ≠ d ∧ x ≠ y) at h
  simp only [graph, mem_filter, mem_univ, true_and]
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨hcd,hxy⟩
  · exact Or.inl ⟨c,x,Subtype.ext he⟩
  · exact Or.inl ⟨c,y,Subtype.ext (he.trans Sym2.eq_swap)⟩
  · cases c <;> cases d
    · exact (hcd rfl).elim
    · refine Or.inr ⟨x,y-x,sub_ne_zero.mpr hxy.symm,Subtype.ext ?_⟩
      rw [he]
      simp [crossEdge]
    · refine Or.inr ⟨y,x-y,sub_ne_zero.mpr hxy,Subtype.ext ?_⟩
      rw [he, Sym2.eq_swap]
      simp [crossEdge]
    · exact (hcd rfl).elim

private lemma graph_realizes {S : Finset (E2 p)} (hS : realizes S) :
    (edgeEquiv p).finsetCongr S = graph p := by
  ext e
  obtain ⟨e,rfl⟩ := (edgeEquiv p).surjective e
  change (edgeEquiv p).toEmbedding e ∈ S.map (edgeEquiv p).toEmbedding ↔ _
  rw [mem_map', hS e]
  constructor
  · rintro ⟨a,b,he,h⟩
    apply near_graph _ h
    change e.val.map (finToLayers p) = _
    rw [he, Sym2.map_mk]
  · have lift (a b : Vert p) (hab : (edgeEquiv p e).val = s(a,b)) (h : nearP a b) :
        ∃ u v, e.val = s(u,v) ∧ nearP (finToLayers p u) (finToLayers p v) := by
      let F := finToLayers p
      refine ⟨F.symm a,F.symm b,?_,?_⟩
      · apply Sym2.map.injective F.injective
        rw [Sym2.map_mk, F.apply_symm_apply, F.apply_symm_apply]
        exact hab
      · simpa only [F, Equiv.apply_symm_apply] using h
    simp only [graph, mem_filter, mem_univ, true_and]
    rintro (⟨b,x,h⟩ | ⟨x,d,hd,h⟩)
    · exact lift (b,x) (b,x+1) (congrArg Subtype.val h) (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact lift (false,x) (true,x+d) (congrArg Subtype.val h)
        (Or.inr ⟨Bool.false_ne_true, by simpa using hd⟩)

theorem regular (ho : Odd p) :
    let adjGp (a b : V2 p) : Prop :=
      (a.val / p = b.val / p ∧ ((a.val % p + 1) % p = b.val % p ∨ (b.val % p + 1) % p = a.val % p)) ∨
      (a.val / p ≠ b.val / p ∧ a.val % p ≠ b.val % p)
    let GpEdges : Finset (E2 p) := Finset.univ.filter (fun e =>
      ∃ a b : V2 p, e.val = s(a, b) ∧ adjGp a b)
    LecCross.Reg (feEnds p) GpEdges (p+1) ∧
    univ.map (feOrd p) = LecCross.Act (feEnds p) GpEdges ∧
    (edgeEquiv p).finsetCongr GpEdges = graph p := by
  intro adjGp GpEdges
  have hS : realizes GpEdges := by
    intro e
    simp only [GpEdges, mem_filter, mem_univ, true_and, nearP_iff, adjGp]
  refine ⟨fun _ he => ⟨parallel_single _ he, fun v _ => degreeP ho hS v⟩, ?_, graph_realizes hS⟩
  ext v
  have hp : 0 < (LecCross.Star (feEnds p) GpEdges v).card := by
    rw [degreeP ho hS]
    exact Nat.succ_pos _
  obtain ⟨e,he⟩ := card_pos.mp hp
  simp only [LecCross.Star, mem_filter] at he
  exact iff_of_true (mem_map.mpr ⟨v,mem_univ _,rfl⟩) (LecCross.vertex.mpr ⟨e,he⟩)
