import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block03

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.ProductEndpoint
section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover
open scoped BigOperators

variable {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
variable {b ell : ℕ} {width : Fin b→ℕ}
variable (S : ReportSystem L b ell width)
variable (Q : L→Set V) (β : W→Bool) (extra : ℕ)
variable (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)

def productOldDeleted {extra : ℕ} (X : Set V) (Y : Slots width extra→Set W) (Z : Set E) :
    Set (OldVertices V W E width extra) :=
  joinVertexSet X (joinVertexSet {z | z.2∈Y z.1} Z)

omit [Fintype V] [Fintype W] [Fintype E] in

theorem endpoint_palette_coloring
    (a : ProductVertex S) (w : ∀ g,Word (width g))
    (X : Set V) (Y : Slots width extra→Set W) (Z : Set E)
    (CF : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))))
    (CP : ∀ i : Slots width extra,
      (deleteVertices P (Y i)).Coloring (Fin (chi (deleteVertices P (Y i)))))
    (CH : (deleteVertices H Z).Coloring (Fin (chi (deleteVertices H Z))))
    (hactive : ∀ p : ProductVertex S,p≠a → Active p.val w →
      ServedAfterDeletion CF (Q (label S p.val)))
    (hbit : ∀ g k,ServedAfterDeletion (CP (Sum.inl ⟨g,k⟩)) (bitNeighborhood β (w g k))) :
    (deleteVertices (realizedGraph S Q β extra F P H)
      (joinVertexSet (productOldDeleted X Y Z) {a})).Colorable
      (chi (deleteVertices F X)+
        (∑ i : Slots width extra,chi (deleteVertices P (Y i)))+chi (deleteVertices H Z)) := by
  classical
  let R : Set (OldVertices V W E width extra) := productOldDeleted X Y Z
  let K := Fin (chi (deleteVertices F X)) ⊕
    ((Σ i : Slots width extra,Fin (chi (deleteVertices P (Y i)))) ⊕
      Fin (chi (deleteVertices H Z)))
  let oldCol : (Rᶜ : Set (OldVertices V W E width extra))→K :=
    fun z => match z with
    | ⟨Sum.inl v,hv⟩ => Sum.inl (CF ⟨v,hv⟩)
    | ⟨Sum.inr (Sum.inl (i,x)),hx⟩ => Sum.inr (Sum.inl ⟨i,CP i ⟨x,hx⟩⟩)
    | ⟨Sum.inr (Sum.inr x),hx⟩ => Sum.inr (Sum.inr (CH ⟨x,hx⟩))
  have oldValid : ∀ x y : (Rᶜ : Set (OldVertices V W E width extra)),
      (deleteVertices (productBase width extra F P H) R).Adj x y →
      oldCol x≠oldCol y := by
    rintro ⟨x|⟨⟨i,x⟩|x⟩,hx⟩ ⟨y|⟨⟨j,y⟩|y⟩,hy⟩ hadj hcol
    · exact CF.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj (Sum.inl.inj hcol)
    · cases hcol
    · cases hcol
    · cases hcol
    · have eqij : i=j := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj hcol))
      subst j
      rcases hadj with hn|ha
      · exact hn rfl
      · exact (CP i).valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) ha (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hcol))).2)
    · cases (Sum.inr.inj hcol)
    · cases hcol
    · cases (Sum.inr.inj hcol)
    · exact CH.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj (Sum.inr.inj (Sum.inr.inj hcol))
  let oldC : (deleteVertices (productBase width extra F P H) R).Coloring K :=
    SimpleGraph.Coloring.mk oldCol (fun h => oldValid _ _ h)
  have canColor (p : ({a}ᶜ : Set (ProductVertex S))) :
      ∃ c : K,∀ z : (Rᶜ : Set (OldVertices V W E width extra)),
        z.val∈productNeighbors (E:=E) S Q β extra p.val → oldC z≠c := by
    by_cases hp : Active p.val.val w
    · obtain ⟨v,hv⟩ := hactive p.val (fun h => ((Set.mem_compl_iff _ _).mp p.property) (Set.mem_singleton_iff.mpr h)) hp
      refine ⟨Sum.inl (CF v),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcol
      · exact hadj (hv ⟨x,hx⟩ (Sum.inl.inj hcol))
      · rcases x with ⟨i,x⟩|x <;> cases hcol
    · obtain ⟨g,k,hno⟩ := inactive_bit_nonadjacent (E:=E) S Q β extra p.val w hp
      let i : Slots width extra := Sum.inl ⟨g,k⟩
      obtain ⟨v,hv⟩ := hbit g k
      refine ⟨Sum.inr (Sum.inl ⟨i,CP i v⟩),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcol
      · cases hcol
      · rcases x with ⟨j,x⟩|x
        · have e : j=i := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj hcol))
          subst j
          have hc : CP i ⟨x,hx⟩=CP i v :=
            eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hcol))).2
          exact hno x (hv ⟨x,hx⟩ hc) hadj
        · cases (Sum.inr.inj hcol)
  choose c hc using canColor
  obtain ⟨col⟩ := extend_after_deletion R ({a} : Set (ProductVertex S)) oldC c hc
  have hcard : Fintype.card K =
      chi (deleteVertices F X)+(∑ i : Slots width extra,chi (deleteVertices P (Y i)))+
        chi (deleteVertices H Z) := by
    simp [K,Fintype.card_sigma,Nat.add_assoc]
  rw [← hcard]
  exact col.colorable

omit [Fintype V] in

theorem restore_served_optimum {G : SimpleGraph V} (hG : VertexCritical G) (z : V)
    (C : (deleteVertices G {z}).Coloring (Fin (chi (deleteVertices G {z})))) :
    ∃ D : G.Coloring (Fin (chi G)),
      ∀ T : Set V,ServedAfterDeletion C T → Served D T := by
  classical
  let e : (Fin (chi (deleteVertices G {z})) ⊕ Fin 1) ≃ Fin (chi G) :=
    Fintype.equivFinOfCardEq (by simpa using hG.2 z)
  let D := G.recolorOfEquiv e (restoreOne G z C)
  refine ⟨D,?_⟩
  intro T hT
  obtain ⟨v,hv⟩ := hT
  have hvz : v.val≠z := fun h => ((Set.mem_compl_iff _ _).mp v.property) (Set.mem_singleton_iff.mpr h)
  refine ⟨v.val,?_⟩
  intro x hx
  have he : restoreOne G z C x=restoreOne G z C v.val := e.injective hx
  change (if h : x = z then Sum.inr (0 : Fin 1)
      else Sum.inl (C ⟨x, by simpa using h⟩)) =
    (if h : v.val = z then Sum.inr (0 : Fin 1)
      else Sum.inl (C ⟨v.val, by simp⟩)) at he
  by_cases hxz : x=z
  · rw [dite_eq_left hxz, dite_eq_right hvz] at he
    cases he
  · rw [dite_eq_right hxz, dite_eq_right hvz] at he
    exact hv ⟨x,by simpa using hxz⟩ (Sum.inl.inj he)

theorem empty_deleted_optimum_served {U : Type*} [Finite U] (G : SimpleGraph U)
    (C : G.Coloring (Fin (chi G))) :
    ∃ D : (deleteVertices G (∅:Set U)).Coloring (Fin (chi (deleteVertices G ∅))),
      ∀ T : Set U,Served C T → ServedAfterDeletion D T := by
  classical
  let e : Fin (chi G) ≃ Fin (chi (deleteVertices G ∅)) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fin,chi_delete_empty])
  let D := (deleteVertices G ∅).recolorOfEquiv e
    (SimpleGraph.Coloring.mk (fun x=>C x.val) (fun h he=>C.valid h he))
  refine ⟨D,?_⟩
  intro T hT
  obtain ⟨x,hx⟩ := hT
  exact ⟨⟨x,by simp⟩,fun y hy=>hx y.val (e.injective hy)⟩

omit [Fintype V] in

theorem intact_incidence_transversal (hF : VertexCritical F)
    (X : Set V) (hReq : RequestConditions F X S.blocks Q)
    (l : L) :
    ∃ D : Set L,l∈D ∧ Transversal S.blocks D ∧
      ∃ C : F.Coloring (Fin (chi F)),
        ∀ k∈D,k≠l → Served C (Q k) := by
  obtain ⟨z,hz⟩ := hReq.proper l
  obtain ⟨D,hl,hD,C,hC⟩ := hReq.incidences l z hz
  obtain ⟨C',hC'⟩ := restore_served_optimum hF z C
  exact ⟨D,hl,hD,C',fun k hk hn=>hC' _ (hC k hk hn)⟩

def endpointF {extra : ℕ} (z : OldVertices V W E width extra) : Set V :=
  match z with
  | Sum.inl x => {x}
  | Sum.inr _ => ∅

def endpointP {extra : ℕ} (z : OldVertices V W E width extra) (i : Slots width extra) : Set W :=
  match z with
  | Sum.inr (Sum.inl (j,x)) => if i=j then {x} else ∅
  | _ => ∅

def endpointH {extra : ℕ} (z : OldVertices V W E width extra) : Set E :=
  match z with
  | Sum.inr (Sum.inr x) => {x}
  | _ => ∅

omit [Fintype V] [Fintype W] [Fintype E] in
theorem endpoint_deleted_set (z : OldVertices V W E width extra) :
    productOldDeleted (endpointF z) (endpointP z) (endpointH z) = {z} := by
  classical
  ext x
  rcases z with z|⟨⟨j,z⟩|z⟩ <;>
    rcases x with x|⟨⟨i,x⟩|x⟩ <;>
    simp [productOldDeleted,joinVertexSet,endpointF,endpointP,endpointH,Prod.ext_iff]

omit [Fintype W] [Fintype E] in

theorem endpoint_F_palette (hF : VertexCritical F)
    {X : Set V} (hReq : RequestConditions F X S.blocks Q)
    (a : ProductVertex S) (z : OldVertices V W E width extra)
    (hz : z∈productNeighbors S Q β extra a) :
    ∃ D : Set L,label S a.val∈D ∧ Transversal S.blocks D ∧
      ∃ C : (deleteVertices F (endpointF z)).Coloring (Fin (chi (deleteVertices F (endpointF z)))),
        ∀ k∈D,k≠label S a.val → ServedAfterDeletion C (Q k) := by
  rcases z with x|z
  · exact hReq.incidences (label S a.val) x hz
  · obtain ⟨D,hl,hD,C,hC⟩ := intact_incidence_transversal S Q F hF X hReq (label S a.val)
    obtain ⟨C',hC'⟩ := empty_deleted_optimum_served F C
    exact ⟨D,hl,hD,C',fun k hk hn=>hC' _ (hC k hk hn)⟩

omit [Fintype V] [Fintype W] [Fintype E] in

theorem endpoint_incidence_word (he : 3≤ell) (hb : 0<b)
    (a : ProductVertex S) (z : OldVertices V W E width extra)
    (hz : z∈productNeighbors S Q β extra a)
    (D : Set L) (hD : Transversal S.blocks D) (hl : label S a.val∈D) :
    ∃ w : ∀ g,Word (width g),
      (∀ p : ProductVertex S,p≠a → Active p.val w →
        label S p.val∈D ∧ label S p.val≠label S a.val) ∧
      (∀ g k x,z=Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) → w g k=β x) := by
  classical
  have bare : ∃ w : ∀ g,Word (width g),
      ∀ p : ProductVertex S,p≠a → Active p.val w →
        label S p.val∈D ∧ label S p.val≠label S a.val := by
    let g : Fin b := ⟨0,hb⟩
    let k : Fin (width g) := ⟨0,S.positive g⟩
    obtain ⟨v,hv⟩ := exists_permitted (a.val.factors g) k
    obtain ⟨w,_,_,hw⟩ := incidence_word S he a.val a.property D hD hl g k v hv
    exact ⟨w,fun p hp ha=>hw p.val p.property ha (fun h=>hp (Subtype.ext h))⟩
  rcases z with x|⟨⟨⟨g,k⟩|j,x⟩|x⟩
  · obtain ⟨w,hw⟩ := bare
    exact ⟨w,hw,by intro g k y h; cases h⟩
  · have hv : Permits (a.val.factors g) k (β x) := hz
    obtain ⟨w,_,hwbit,hw⟩ := incidence_word S he a.val a.property D hD hl g k (β x) hv
    refine ⟨w,fun p hp ha=>hw p.val p.property ha (fun h=>hp (Subtype.ext h)),?_⟩
    intro g' k' y h
    have hs := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
    have hg := Sigma.mk.inj_iff.mp (Sum.inl.inj hs.1)
    have hgi := hg.1
    subst g'
    have hk : k=k' := eq_of_heq hg.2
    subst k'
    have hxy := hs.2
    subst y
    exact hwbit
  · obtain ⟨w,hw⟩ := bare
    exact ⟨w,hw,by intro g k y h; cases h⟩
  · obtain ⟨w,hw⟩ := bare
    exact ⟨w,hw,by intro g k y h; cases h⟩

omit [Fintype V] [Fintype E] in

theorem endpoint_bit_palettes (hbit : BitProperty P β)
    (z : OldVertices V W E width extra) (w : ∀ g,Word (width g))
    (hword : ∀ g k x,z=Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) → w g k=β x) :
    ∃ CP : ∀ i : Slots width extra,
      (deleteVertices P (endpointP z i)).Coloring (Fin (chi (deleteVertices P (endpointP z i)))),
      ∀ g k,ServedAfterDeletion (CP (Sum.inl ⟨g,k⟩)) (bitNeighborhood β (w g k)) := by
  classical
  let part : Slots width extra → Bool := fun i =>
    match i with
    | Sum.inl ⟨g,k⟩ => w g k
    | Sum.inr _ => false
  have each (i : Slots width extra) :
      ∃ C : (deleteVertices P (endpointP z i)).Coloring (Fin (chi (deleteVertices P (endpointP z i)))),
        ∀ g k,i=Sum.inl ⟨g,k⟩ →
          ServedAfterDeletion C (bitNeighborhood β (part i)) := by
    by_cases hd : ∃ x,z=Sum.inr (Sum.inl (i,x))
    · obtain ⟨x,rfl⟩ := hd
      have hy : endpointP (Sum.inr (Sum.inl (i,x)) : OldVertices V W E width extra) i={x} := by simp [endpointP]
      cases i with
      | inl t =>
        rcases t with ⟨g,k⟩
        have hb : β x=w g k := (hword g k x rfl).symm
        rw [hy]
        obtain ⟨C,hC⟩ := hbit.2.2.2 (w g k) x hb
        exact ⟨C,fun _ _ _=>hC⟩
      | inr j =>
        rw [hy]
        obtain ⟨C⟩ := colorable_chi (deleteVertices P {x})
        exact ⟨C,by intro g k h; cases h⟩
    · have hy : endpointP z i=∅ := by
        rcases z with x|⟨⟨j,x⟩|x⟩
        · rfl
        · have hn : i≠j := fun e=>hd ⟨x,by rw [e]⟩
          simp [endpointP,hn]
        · rfl
      rw [hy]
      obtain ⟨C,hC⟩ := empty_deleted_optimum_served P (chooseIntactBitColoring hbit (part i))
      exact ⟨C,fun _ _ _=>hC _ (chosenIntactBitServed hbit (part i))⟩
  choose CP hCP using each
  exact ⟨CP,fun g k=>hCP (Sum.inl ⟨g,k⟩) g k rfl⟩

theorem productBase_vertexCritical (hF : VertexCritical F) (hP : VertexCritical P)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H) :
    VertexCritical (productBase width extra F P H) := by
  classical
  obtain ⟨x⟩ := hF.1
  refine ⟨⟨Sum.inl x⟩,?_⟩
  intro z
  rcases z with x|⟨⟨i,x⟩|x⟩
  · change chi (deleteVertices (join F (join (copyJoin P) H)) {Sum.inl x})+1=_
    simp only [chi_delete_join_singleton_left,productBase,chi_join]
    have hc := hF.2 x
    omega
  · change chi (deleteVertices (join F (join (copyJoin P) H)) {Sum.inr (Sum.inl (i,x))})+1=_
    rw [chi_delete_join_singleton_right,chi_delete_join_singleton_left,productBase,chi_join,chi_join]
    have hc := copyJoin_delete_singleton P hP (i,x)
    omega
  · change chi (deleteVertices (join F (join (copyJoin P) H)) {Sum.inr (Sum.inr x)})+1=_
    rw [chi_delete_join_singleton_right,chi_delete_join_singleton_right,productBase,chi_join,chi_join]
    have hc := hH x
    omega

theorem endpoint_palette_budget (hF : VertexCritical F) (hP : VertexCritical P)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (z : OldVertices V W E width extra) :
    (chi (deleteVertices F (endpointF z))+
      (∑ i : Slots width extra,chi (deleteVertices P (endpointP z i)))+
      chi (deleteVertices H (endpointH z)))+1 =
      chi (productBase width extra F P H) := by
  classical
  rw [productBase,chi_join,chi_join,chi_copyJoin]
  rcases z with x|⟨⟨j,x⟩|x⟩
  · simp only [endpointF,endpointP,endpointH,chi_delete_empty,Finset.sum_const,
      Finset.card_univ,Nat.nsmul_eq_mul]
    have hc := hF.2 x
    omega
  · let Y : Slots width extra→Set W := endpointP (Sum.inr (Sum.inl (j,x)) : OldVertices V W E width extra)
    have hsum : (∑ i : Slots width extra,chi (deleteVertices P (Y i)))+1 =
        Fintype.card (Slots width extra)*chi P := by
      calc
        _ = ∑ i : Slots width extra, (chi (deleteVertices P (Y i)) + if i=j then 1 else 0) := by
          simp [Finset.sum_add_distrib]
        _ = ∑ _i : Slots width extra,chi P := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i=j
          · subst i
            have hY : Y j = ({x} : Set W) := by
              change (if j=j then {x} else ∅)=_
              exact ite_eq_left rfl
            have hnum : (if j=j then (1 : ℕ) else 0)=1 := ite_eq_left rfl
            rw [hY,hnum]
            exact hP.2 x
          · have hY : Y i = (∅ : Set W) := by
              change (if i=j then {x} else ∅)=_
              exact ite_eq_right h
            have hnum : (if i=j then (1 : ℕ) else 0)=0 := ite_eq_right h
            rw [hY,hnum,Nat.add_zero,chi_delete_empty]
        _ = _ := by simp
    change chi (deleteVertices F ∅)+(∑ i,chi (deleteVertices P (Y i)))+
      chi (deleteVertices H ∅)+1=_
    rw [chi_delete_empty,chi_delete_empty]
    omega
  · simp only [endpointF,endpointP,endpointH,chi_delete_empty,Finset.sum_const,
      Finset.card_univ,Nat.nsmul_eq_mul]
    have hc := hH x
    omega

theorem realized_endpoint_critical (he : 3≤ell) (hb : 0<b) (hbl : b<ell)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    {X : Set V} (hReq : RequestConditions F X S.blocks Q)
    (a : ProductVertex S) (z : OldVertices V W E width extra)
    (hz : z∈productNeighbors S Q β extra a) :
    chi (deleteVertices (realizedGraph S Q β extra F P H) {Sum.inr a,Sum.inl z})+2 =
      chi (realizedGraph S Q β extra F P H) := by
  classical
  obtain ⟨D,hl,hD,CF,hCF⟩ := endpoint_F_palette S Q β extra F hF hReq a z hz
  obtain ⟨w,hw,hwbit⟩ := endpoint_incidence_word S Q β extra he hb a z hz D hD hl
  obtain ⟨CP,hCP⟩ := endpoint_bit_palettes β extra P hbit z w hwbit
  obtain ⟨CH⟩ := colorable_chi (deleteVertices H (endpointH z))
  have hcol := endpoint_palette_coloring S Q β extra F P H a w
    (endpointF z) (endpointP z) (endpointH z) CF CP CH
    (fun p hp ha=>hCF (label S p.val) (hw p hp ha).1 (hw p hp ha).2) hCP
  rw [endpoint_deleted_set] at hcol
  have heq : joinVertexSet ({z} : Set (OldVertices V W E width extra)) ({a}:Set (ProductVertex S)) =
      {Sum.inr a,Sum.inl z} := by
    ext v
    cases v <;> simp [joinVertexSet]
  rw [heq] at hcol
  have hcost := endpoint_palette_budget (width:=width) (extra:=extra) F P H hF hbit.1 hH z
  have hextra := realized_chi_extra S hbl Q β extra F P H hbit hReq.obstruction
  let : Finite (ProductVertex S) :=
    Finite.of_injective (fun p : ProductVertex S => p.val) Subtype.val_injective
  let : Fintype (ProductVertex S) := Fintype.ofFinite _
  let : Fintype (OldVertices V W E width extra ⊕ ProductVertex S) := inferInstance
  let : Finite (OldVertices V W E width extra ⊕ ProductVertex S) := Finite.of_fintype _
  exact endpoint_critical_of_colorable _ (k:=
    chi (deleteVertices F (endpointF z))+
      (∑ i : Slots width extra,chi (deleteVertices P (endpointP z i)))+
      chi (deleteVertices H (endpointH z))) (by omega) hcol

theorem realized_extension_and_target_cost (he : 3≤ell) (hb : 0<b) (hbl : b<ell)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (X : Set V) (hReq : RequestConditions F X S.blocks Q) :
    IsExtension (productBase width extra F P H) (productNeighbors (E:=E) S Q β extra) ∧
      chi (deleteVertices (realizedGraph S Q β extra F P H)
        (joinVertexSet (joinVertexSet X ∅) ∅)) =
      chi (deleteVertices (productBase width extra F P H) (joinVertexSet X ∅)) := by
  classical
  have hVC := productBase_vertexCritical (width:=width) (extra:=extra) F P H hF hbit.1 hH
  have hextra := realized_chi_extra S hbl Q β extra F P H hbit hReq.obstruction
  obtain ⟨C⟩ := colorable_chi (productBase width extra F P H)
  obtain ⟨a,_⟩ := realized_blocking S hbl Q β extra F P H hbit hReq.obstruction C
  refine ⟨⟨⟨a⟩,fun p=>product_has_neighbor S Q β extra hReq.proper p,hVC,hextra,
    fun a z hz=>realized_endpoint_critical S Q β extra F P H he hb hbl hF hbit hH hReq a z hz⟩,?_⟩
  obtain ⟨CF,D,hD,hserv⟩ := hReq.target
  have hcol := target_coloring S (by omega : 0<ell) Q β extra F P H hbit X CF D hD hserv
  have hbase : chi (deleteVertices (productBase width extra F P H) (joinVertexSet X ∅)) =
      chi (deleteVertices F X)+Fintype.card (Slots width extra)*chi P+chi H := by
    rw [productBase,chi_delete_join,chi_delete_empty,chi_join,chi_copyJoin]
    omega
  let : Finite (ProductVertex S) :=
    Finite.of_injective (fun p : ProductVertex S => p.val) Subtype.val_injective
  let : Fintype (ProductVertex S) := Fintype.ofFinite _
  let : Fintype (OldVertices V W E width extra ⊕ ProductVertex S) := inferInstance
  let : Finite (OldVertices V W E width extra ⊕ ProductVertex S) := Finite.of_fintype _
  let : Finite ((joinVertexSet (joinVertexSet X ∅) ∅)ᶜ :
      Set (OldVertices V W E width extra ⊕ ProductVertex S)) :=
    Finite.of_injective (fun p => p.val) Subtype.val_injective
  apply le_antisymm
  · rw [hbase]
    exact (chi_le_iff_colorable _ _).mpr hcol
  · apply chi_le_of_hom
    exact ⟨fun x=>⟨Sum.inl x.val,x.property⟩,fun h=>h⟩

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.PrivateCover.Grouping
section
namespace DoubleCritical.PrivateCover

def groupIndex {q m : ℕ} (hm : 0< m) (i : Fin q) : Fin m :=
  ⟨i.val  %  m,Nat.mod_lt _ hm⟩

theorem groupIndex_surjective {q m : ℕ} (hm : 0< m) (hmq : m≤q) :
    Function.Surjective (groupIndex (q:=q) hm) := by
  intro a
  refine ⟨⟨a.val,lt_of_lt_of_le a.isLt hmq⟩,?_⟩
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem groupIndex_fiber_iff {q m : ℕ} (hm : 0< m) (hq : q≤2*m)
    (i : Fin q) (a : Fin m) :
    groupIndex hm i=a ↔ i.val=a.val ∨ i.val=a.val+m := by
  rw [Fin.ext_iff]
  change i.val  %  m=a.val ↔ _
  have hiq := i.isLt
  have ha := a.isLt
  by_cases hi : i.val< m
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi)]
    rw [Nat.mod_eq_of_lt (show i.val-m< m by omega)]
    omega

theorem groupIndex_fiber_single_or_pair {q m : ℕ} (hm : 0< m)
    (hmq : m≤q) (hq : q≤2*m) (a : Fin m) :
    ∃ u : Fin q,
      {i | groupIndex hm i=a}={u} ∨
      ∃ v : Fin q, u≠v ∧ {i | groupIndex hm i=a}={u,v} := by
  let u : Fin q := ⟨a.val,lt_of_lt_of_le a.isLt hmq⟩
  refine ⟨u,?_⟩
  by_cases h : a.val+m<q
  · let v : Fin q := ⟨a.val+m,h⟩
    right
    refine ⟨v,?_,?_⟩
    · intro he
      have hev := congrArg Fin.val he
      change a.val=a.val+m at hev
      omega
    · ext i
      simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
      rw [groupIndex_fiber_iff hm hq,Fin.ext_iff,Fin.ext_iff]
  · left
    ext i
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    rw [groupIndex_fiber_iff hm hq,Fin.ext_iff]
    have hi := i.isLt
    change (i.val=a.val ∨ i.val=a.val+m) ↔ i.val=a.val
    omega

noncomputable def groupFibers (E U : Type*) [Fintype E] [Fintype U]
    (hm : 0<Fintype.card U) : E→U :=
  fun x => (Fintype.equivFin U).symm
    (groupIndex hm (Fintype.equivFin E x))

theorem groupFibers_surjective (E U : Type*) [Fintype E] [Fintype U]
    (hm : 0<Fintype.card U) (h : Fintype.card U≤Fintype.card E) :
    Function.Surjective (groupFibers E U hm) := by
  intro a
  obtain ⟨x,hx⟩ := groupIndex_surjective hm h (Fintype.equivFin U a)
  refine ⟨(Fintype.equivFin E).symm x,?_⟩
  simp [groupFibers,hx]

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.BinaryScalar
section
namespace DoubleCritical.PrivateCover

theorem binary_scalar_cases (r : ZMod 2) : r=0 ∨ r=1 := by
  let x : Fin 2 := r
  have hv : x.val=0 ∨ x.val=1 := by
    have h := x.isLt
    omega
  rcases hv with h0 | h1
  · exact Or.inl (show x=(0:Fin 2) from Fin.ext h0)
  · exact Or.inr (show x=(1:Fin 2) from Fin.ext h1)

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.Carrier
section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2]

def carrier (u : K) (p : K × K) : K :=
  p.2 + (p.1 + u)^3 + p.1^3

def fiber (u : K) : Set (K × K) := {p | carrier u p = 0}

theorem cubic_difference (x c : K) :
    (x+c)^3+x^3 = c*x^2+c^2*x+c^3 := by
  calc
    (x+c)^3+x^3 =
      c*x^2+c^2*x+c^3+(x^3+x^3)+(2:K)*(c*x^2+c^2*x) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, (CharTwo.two_eq_zero : (2 : K) = 0)]; simp

theorem carrier_expansion (u : K) (p : K × K) :
    carrier u p = p.2 + u*p.1^2+u^2*p.1+u^3 := by
  unfold carrier
  rw [add_assoc, cubic_difference]
  ring

theorem carrier_zero_iff (u : K) (p : K × K) :
    p ∈ fiber u ↔ (p.1+u)^3 = p.2+p.1^3 := by
  change p.2+(p.1+u)^3+p.1^3=0 ↔ _
  rw [show p.2+(p.1+u)^3+p.1^3 =
      (p.1+u)^3+(p.2+p.1^3) by ring, CharTwo.add_eq_zero]

theorem fiber_point (u x : K) :
    (x, (x+u)^3+x^3) ∈ fiber u := by
  apply (carrier_zero_iff _ _).mpr
  change (x+u)^3 = (x+u)^3+x^3+x^3
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem fiber_unique (hCube : Function.Bijective (fun z : K => z^3))
    (p : K × K) : ∃! u : K, p ∈ fiber u := by
  obtain ⟨z, hz⟩ := hCube.2 (p.2+p.1^3)
  have hcancel (v : K) : p.1+(v+p.1)=v := by
    rw [add_comm v p.1, CharTwo.add_cancel_left]
  refine ⟨z+p.1, ?_, ?_⟩
  · exact (carrier_zero_iff _ _).mpr (by rwa [hcancel])
  · intro u hu
    have he : p.1+u=z :=
      hCube.1 ((carrier_zero_iff _ _).mp hu |>.trans hz.symm)
    calc u = p.1+(p.1+u) := (CharTwo.add_cancel_left _ _).symm
         _ = z+p.1 := by rw [he, add_comm]

theorem carrier_pair_sum (u v : K) (p : K × K) :
    carrier u p + carrier v p = (p.1+u)^3+(p.1+v)^3 := by
  unfold carrier
  calc
    (p.2+(p.1+u)^3+p.1^3)+(p.2+(p.1+v)^3+p.1^3) =
      (p.1+u)^3+(p.1+v)^3+(p.2+p.2)+(p.1^3+p.1^3) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; simp

theorem carrier_on_fiber (u v : K) (h : u+v≠0) {p : K × K}
    (hp : p ∈ fiber v) :
    carrier u p = (u+v)^3*(1+((p.1+v)/(u+v))^2+(p.1+v)/(u+v)) := by
  change carrier v p=0 at hp
  have he : p.1+v+(u+v)=p.1+u := by
    calc
      p.1+v+(u+v)=p.1+u+(v+v) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  calc
    carrier u p = carrier u p + carrier v p := by rw [hp,add_zero]
    _ = (p.1+u)^3+(p.1+v)^3 := carrier_pair_sum _ _ _
    _ = ((p.1+v)+(u+v))^3+(p.1+v)^3 := by rw [he]
    _ = (u+v)*(p.1+v)^2+(u+v)^2*(p.1+v)+(u+v)^3 := cubic_difference _ _
    _ = _ := by field_simp [h]; ring

theorem carrier_fiber_image (u v : K) (h : u+v≠0) :
    carrier u '' fiber v = {r | ∃ z : K, r=(u+v)^3*(1+z^2+z)} := by
  ext r
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(p.1+v)/(u+v),carrier_on_fiber _ _ h hp⟩
  · rintro ⟨z,rfl⟩
    let x := (u+v)*z+v
    let p : K × K := (x,(x+v)^3+x^3)
    have hp : p ∈ fiber v := fiber_point v x
    have hz : (p.1+v)/(u+v)=z := by
      change ((u+v)*z+v+v)/(u+v)=z
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      field_simp [h]
    refine ⟨p,hp,?_⟩
    rw [carrier_on_fiber u v h hp,hz]

variable [Algebra (ZMod 2) K]

def squarePlus : K →ₗ[ZMod 2] K where
  toFun z := z^2+z
  map_add' x y := by
    change (x+y)^2+(x+y) = (x^2+x)+(y^2+y)
    rw [pow_two,CharTwo.add_mul_self]
    ring
  map_smul' r x := by
    rcases binary_scalar_cases r with rfl | rfl <;> simp

theorem squarePlus_zero_iff (z : K) :
    squarePlus z=0 ↔ z=0 ∨ z=1 := by
  change z^2+z=0 ↔ _
  rw [show z^2+z=z*(z+1) by ring,mul_eq_zero,CharTwo.add_eq_zero]

theorem squarePlus_ker :
    LinearMap.ker (squarePlus (K:=K)) =
      Submodule.span (ZMod 2) ({1}:Set K) := by
  ext z
  rw [LinearMap.mem_ker,squarePlus_zero_iff,Submodule.mem_span_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0,zero_smul _ _⟩
    · exact ⟨1,one_smul _ _⟩
  · rintro ⟨r,rfl⟩
    rcases binary_scalar_cases r with rfl | rfl <;> simp

theorem one_not_mem_squarePlus_range
    (hCube : Function.Injective (fun z : K => z^3)) :
    (1:K) ∉ LinearMap.range (squarePlus (K:=K)) := by
  rintro ⟨z,hz⟩
  change z^2+z=1 at hz
  have hzero : z^2+z+1=0 := by rw [hz,CharTwo.add_self_eq_zero]
  have he : (z+1)*(z^2+z+1)=z^3+1 := by
    calc
      (z+1)*(z^2+z+1)=z^3+1+(2:K)*(z^2+z) := by ring
      _ = _ := by rw [CharTwo.two_eq_zero]; simp
  have hcube : z^3=(1:K)^3 := by
    rw [one_pow]
    apply CharTwo.add_eq_zero.mp
    rw [← he,hzero,mul_zero]
  have hz1 := hCube hcube
  change z=1 at hz1
  rw [hz1,one_pow,CharTwo.add_self_eq_zero] at hz
  exact zero_ne_one hz

theorem squarePlus_range_finrank [FiniteDimensional (ZMod 2) K] :
    Module.finrank (ZMod 2) (LinearMap.range (squarePlus (K:=K))) + 1 =
      Module.finrank (ZMod 2) K := by
  have h := LinearMap.finrank_range_add_finrank_ker (squarePlus (K:=K))
  rw [squarePlus_ker,finrank_span_singleton (one_ne_zero : (1:K)≠0)] at h
  exact h

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.Hyperplane
section
namespace DoubleCritical.PrivateCover
open Submodule

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

omit [CharP K 2] in

theorem hyperplane_sup_line (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (a : K) (ha : a∉T) :
    T ⊔ Submodule.span (ZMod 2) ({a}:Set K)=⊤ := by
  let S := T ⊔ Submodule.span (ZMod 2) ({a}:Set K)
  have haS : a∈S := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hTS : T<S := lt_of_le_of_ne le_sup_left (fun h => ha (h.symm ▸ haS))
  have hlt := Submodule.finrank_lt_finrank_of_lt hTS
  have hle := Submodule.finrank_le S
  change S = ⊤
  exact Submodule.eq_top_of_finrank_eq (S := S) (by omega)

theorem hyperplane_two_cosets (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (x : K) : x∈T ∨ x+1∈T := by
  have htop := hyperplane_sup_line T hcodim 1 h1
  have hx : x∈T ⊔ Submodule.span (ZMod 2) ({1}:Set K) := by rw [htop]; trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rcases binary_scalar_cases r with rfl | rfl
  · left
    rw [zero_smul,add_zero] at hab
    exact hab ▸ ha
  · right
    rw [one_smul] at hab
    rw [← hab,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact ha

theorem binary_hyperplane_scalar_stabilizer (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (c : K)
    (hc : ∀ x : K, c*x∈T ↔ x∈T) : c=1 := by
  by_contra hne
  have hc1 : c+1≠0 := fun h => hne (CharTwo.add_eq_zero.mp h)
  have hall (x : K) : (c+1)*x∈T := by
    rw [add_mul,one_mul]
    by_cases hx : x∈T
    · exact T.add_mem ((hc x).mpr hx) hx
    · have hcx : c*x∉T := fun h => hx ((hc x).mp h)
      have hx1 := (hyperplane_two_cosets T hcodim h1 x).resolve_left hx
      have hcx1 := (hyperplane_two_cosets T hcodim h1 (c*x)).resolve_left hcx
      have hh := T.add_mem hcx1 hx1
      have he : (c*x+1)+(x+1)=c*x+x := by
        calc
          (c*x+1)+(x+1)=c*x+x+(1+1) := by ring
          _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
      exact he ▸ hh
  have hh := hall ((c+1)⁻¹)
  rw [mul_inv_cancel₀ hc1] at hh
  exact h1 hh

theorem hyperplane_coset_spans (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) :
    Submodule.span (ZMod 2) {x:K | ∃ w∈T,x=1+w}=⊤ := by
  let S := Submodule.span (ZMod 2) {x:K | ∃ w∈T,x=1+w}
  have h1S : (1:K)∈S :=
    Submodule.subset_span ⟨0,T.zero_mem,by simp⟩
  have hTS : T≤S := by
    intro w hw
    have hsum : 1+w∈S := Submodule.subset_span ⟨w,hw,rfl⟩
    have h := S.add_mem h1S hsum
    rw [CharTwo.add_cancel_left] at h
    exact h
  have hlt : T<S := lt_of_le_of_ne hTS (fun h => h1 (h.symm ▸ h1S))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hle := Submodule.finrank_le S
  change S = ⊤
  exact Submodule.eq_top_of_finrank_eq (S := S) (by omega)

def scaleLinear (c : K) : K →ₗ[ZMod 2] K where
  toFun x := c*x
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [Algebra.smul_def,mul_left_comm]

omit [CharP K 2] [FiniteDimensional (ZMod 2) K] in
theorem scaleLinear_surjective (c : K) (hc : c≠0) :
    Function.Surjective (scaleLinear c) := by
  intro x
  refine ⟨c⁻¹*x,?_⟩
  change c*(c⁻¹*x)=x
  rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]

theorem cubic_hyperplane_directions (hCube : Function.Injective (fun x:K => x^3))
    (c d : K) (hc : c≠0) (hd : d≠0)
    (h : ∀ x : K, x/c^3 ∈ LinearMap.range (squarePlus (K:=K)) ↔
      x/d^3 ∈ LinearMap.range (squarePlus (K:=K))) : c=d := by
  let T := LinearMap.range (squarePlus (K:=K))
  let g := c^3/d^3
  have hpres (x : K) : g*x∈T ↔ x∈T := by
    have hh := h (c^3*x)
    have hleft : (c^3*x)/c^3=x := by field_simp [hc]
    have hright : (c^3*x)/d^3=g*x := by unfold g; rw [div_eq_mul_inv,div_eq_mul_inv]; ring
    rw [hleft,hright] at hh
    exact hh.symm
  have hg := binary_hyperplane_scalar_stabilizer T squarePlus_range_finrank
    (one_not_mem_squarePlus_range hCube) g hpres
  apply hCube
  exact (div_eq_one_iff_eq (pow_ne_zero 3 hd)).mp hg

theorem carrier_image_spans (hCube : Function.Injective (fun x:K => x^3))
    (u v : K) (hc : u+v≠0) :
    Submodule.span (ZMod 2) (carrier u '' fiber v)=⊤ := by
  let T := LinearMap.range (squarePlus (K:=K))
  let C : Set K := {x | ∃ w∈T,x=1+w}
  have hC : Submodule.span (ZMod 2) C=⊤ :=
    hyperplane_coset_spans T squarePlus_range_finrank
      (one_not_mem_squarePlus_range hCube)
  let f := scaleLinear ((u+v)^3)
  have hImg : carrier u '' fiber v=f '' C := by
    rw [carrier_fiber_image u v hc]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨1+(w^2+w),⟨w^2+w,⟨w,rfl⟩,rfl⟩,?_⟩
      change (u+v)^3*(1+(w^2+w))=(u+v)^3*(1+w^2+w)
      rw [add_assoc]
    · rintro ⟨x,⟨w,⟨r,hr⟩,rfl⟩,rfl⟩
      refine ⟨r,?_⟩
      change r^2+r=w at hr
      change (u+v)^3*(1+w)=(u+v)^3*(1+r^2+r)
      rw [← hr,add_assoc]
  rw [hImg,← Submodule.map_span,hC,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (scaleLinear_surjective _ (pow_ne_zero 3 hc))

def coordinateFlat {ι : Type*} (u : K) (b : Module.Basis ι (ZMod 2) K) (i : ι) :
    Set (K×K) := {p | b.repr (carrier u p) i=1}

theorem single_fiber_private_cover (hCube : Function.Injective (fun x:K => x^3))
    (u v : K) (hc : u+v≠0) :
    ∃ (I : Set K) (b : Module.Basis I (ZMod 2) K),
      (∀ p : K×K,p∉fiber u ↔ ∃ i:I,p∈coordinateFlat u b i) ∧
      (∀ i:I,∃ p∈fiber v,p∈coordinateFlat u b i ∧
        ∀ k:I,k≠i → p∉coordinateFlat u b k) := by
  classical
  have hspan := carrier_image_spans hCube u v hc
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (carrier u '' fiber v) := hspan.ge
  let b := Module.Basis.ofSpan htop
  refine ⟨_,b,?_,?_⟩
  · intro p
    constructor
    · intro hp
      by_contra h
      have hz (i : _) : b.repr (carrier u p) i=0 := by
        rcases binary_scalar_cases (b.repr (carrier u p) i) with h0|h1
        · exact h0
        · exact (h ⟨i,h1⟩).elim
      have he : b.repr (carrier u p)=b.repr 0 := by
        ext i
        simp [hz i]
      exact hp (b.repr.injective he)
    · rintro ⟨i,hi⟩ hp
      change carrier u p=0 at hp
      change b.repr (carrier u p) i=1 at hi
      rw [hp,map_zero,Finsupp.zero_apply] at hi
      exact zero_ne_one hi
  · intro i
    have hb : b i∈carrier u '' fiber v :=
      Module.Basis.ofSpan_subset htop ⟨i,rfl⟩
    obtain ⟨p,hp,he⟩ := hb
    refine ⟨p,hp,?_,?_⟩
    · change b.repr (carrier u p) i=1
      rw [he,b.repr_self_apply,ite_eq_left rfl]
    · intro k hk hf
      change b.repr (carrier u p) k=1 at hf
      rw [he,b.repr_self_apply,ite_eq_right (Ne.symm hk)] at hf
      exact zero_ne_one hf

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.BinaryCharacter
section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

noncomputable def hyperplaneCharacter (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) : K →ₗ[ZMod 2] ZMod 2 := by
  classical
  refine { toFun := fun x => if x∈T then 0 else 1
           map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change (if x+y∈T then 0 else (1:ZMod 2)) =
      (if x∈T then 0 else 1)+(if y∈T then 0 else 1)
    by_cases hx : x∈T
    · by_cases hy : y∈T
      · simp [hx,hy,T.add_mem hx hy]
      · have hs : x+y∉T := by
          intro hm
          have h := T.sub_mem hm hx
          have he : x+y-x=y := by ring
          exact hy (he ▸ h)
        simp [hx,hy,hs]
    · by_cases hy : y∈T
      · have hs : x+y∉T := by
          intro hm
          have h := T.sub_mem hm hy
          have he : x+y-y=x := by ring
          exact hx (he ▸ h)
        simp [hx,hy,hs]
      · have hx1 := (hyperplane_two_cosets T hcodim h1 x).resolve_left hx
        have hy1 := (hyperplane_two_cosets T hcodim h1 y).resolve_left hy
        have hsum := T.add_mem hx1 hy1
        have he : (x+1)+(y+1)=x+y := by
          calc (x+1)+(y+1)=x+y+(1+1) := by ring
               _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
        have hs : x+y∈T := he ▸ hsum
        simp [hx,hy,hs,CharTwo.add_self_eq_zero]
  · intro r x
    rcases binary_scalar_cases r with rfl | rfl
    · simp
    · simp

theorem hyperplaneCharacter_zero_iff (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (x : K) :
    hyperplaneCharacter T hcodim h1 x=0 ↔ x∈T := by
  classical
  change (if x∈T then 0 else (1:ZMod 2))=0 ↔ _
  by_cases h:x∈T <;> simp [h]

theorem hyperplaneCharacter_one_iff (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (x : K) :
    hyperplaneCharacter T hcodim h1 x=1 ↔ x∉T := by
  classical
  change (if x∈T then 0 else (1:ZMod 2))=1 ↔ _
  by_cases h:x∈T <;> simp [h]

noncomputable def cubicCharacter
    (hCube : Function.Injective (fun x:K => x^3)) (c : K) :
    K →ₗ[ZMod 2] ZMod 2 :=
  (hyperplaneCharacter (LinearMap.range (squarePlus (K:=K)))
    squarePlus_range_finrank (one_not_mem_squarePlus_range hCube)).comp
      (scaleLinear ((c^3)⁻¹))

theorem cubicCharacter_zero_iff
    (hCube : Function.Injective (fun x:K => x^3)) (c x : K) :
    cubicCharacter hCube c x=0 ↔ x/c^3∈LinearMap.range (squarePlus (K:=K)) := by
  unfold cubicCharacter
  rw [LinearMap.comp_apply,hyperplaneCharacter_zero_iff]
  change (c^3)⁻¹*x∈_ ↔ x/c^3∈_
  rw [div_eq_mul_inv,mul_comm x]

theorem cubicCharacter_one_iff
    (hCube : Function.Injective (fun x:K => x^3)) (c x : K) :
    cubicCharacter hCube c x=1 ↔ x/c^3∉LinearMap.range (squarePlus (K:=K)) := by
  unfold cubicCharacter
  rw [LinearMap.comp_apply,hyperplaneCharacter_one_iff]
  change (c^3)⁻¹*x∉_ ↔ x/c^3∉_
  rw [div_eq_mul_inv,mul_comm x]

theorem cubicCharacter_nonzero
    (hCube : Function.Injective (fun x:K => x^3)) (c : K) (hc : c≠0) :
    cubicCharacter hCube c (c^3)=1 := by
  apply (cubicCharacter_one_iff hCube c _).mpr
  rw [div_self (pow_ne_zero 3 hc)]
  exact one_not_mem_squarePlus_range hCube

theorem cubicCharacter_distinct
    (hCube : Function.Injective (fun x:K => x^3)) (c d : K)
    (hc : c≠0) (hd : d≠0) (hcd : c≠d) :
    cubicCharacter hCube c≠cubicCharacter hCube d := by
  intro he
  apply hcd
  apply cubic_hyperplane_directions hCube c d hc hd
  intro x
  rw [← cubicCharacter_zero_iff hCube c x,← cubicCharacter_zero_iff hCube d x,he]

theorem carrier_image_level
    (hCube : Function.Injective (fun x:K => x^3)) (u v : K) (hc : u+v≠0) :
    carrier u '' fiber v = {x | cubicCharacter hCube (u+v) x=1} := by
  rw [carrier_fiber_image u v hc]
  ext x
  change (∃ z : K,x=(u+v)^3*(1+z^2+z)) ↔ cubicCharacter hCube (u+v) x=1
  rw [cubicCharacter_one_iff]
  let T := LinearMap.range (squarePlus (K:=K))
  constructor
  · rintro ⟨z,rfl⟩ hx
    change (u+v)^3*(1+z^2+z)/(u+v)^3∈T at hx
    have he : (u+v)^3*(1+z^2+z)/(u+v)^3=1+z^2+z := by field_simp [hc]
    rw [he,add_assoc] at hx
    have hz : z^2+z∈T := ⟨z,rfl⟩
    have h1 := T.sub_mem hx hz
    have hone : 1+(z^2+z)-(z^2+z)=1 := by ring
    exact one_not_mem_squarePlus_range hCube (hone ▸ h1)
  · intro hx
    have hcoset := (hyperplane_two_cosets T squarePlus_range_finrank
      (one_not_mem_squarePlus_range hCube) (x/(u+v)^3)).resolve_left hx
    obtain ⟨z,hz⟩ := hcoset
    change z^2+z=x/(u+v)^3+1 at hz
    have hz' : 1+(z^2+z)=x/(u+v)^3 := by
      rw [hz,add_comm (x/(u+v)^3) 1,CharTwo.add_cancel_left]
    refine ⟨z,?_⟩
    calc x=(u+v)^3*(x/(u+v)^3) := by field_simp [hc]
         _=(u+v)^3*(1+(z^2+z)) := by rw [hz']
         _=_ := by rw [add_assoc]

theorem carrier_two_slices
    (hCube : Function.Injective (fun x:K => x^3)) (u w : K) (hc : u+w≠0)
    (p : K×K) :
    cubicCharacter hCube (u+w) (carrier u p) +
      cubicCharacter hCube (u+w) (carrier w p)=1 := by
  let q : K×K := (p.1,(p.1+w)^3+p.1^3)
  have hq : q∈fiber w := fiber_point w p.1
  have hq0 : carrier w q=0 := hq
  have he : carrier u p+carrier w p=carrier u q := by
    calc
      carrier u p+carrier w p=(p.1+u)^3+(p.1+w)^3 := carrier_pair_sum _ _ _
      _=carrier u q+carrier w q := (carrier_pair_sum u w q).symm
      _=carrier u q := by rw [hq0,add_zero]
  rw [← map_add,he]
  have him : carrier u q∈carrier u '' fiber w := ⟨q,hq,rfl⟩
  rw [carrier_image_level hCube u w hc] at him
  exact him

omit [CharP K 2] [FiniteDimensional (ZMod 2) K] in

theorem restrict_distinct_character
    (lam μ : K →ₗ[ZMod 2] ZMod 2) (hne : lam≠μ)
    (hμ : ∃ x, μ x=1) :
    ∃ x : LinearMap.ker lam, μ x.val=1 := by
  by_contra h
  have hv (x : K) (hx : lam x=0) : μ x=0 := by
    rcases binary_scalar_cases (μ x) with h0|h1
    · exact h0
    · exact (h ⟨⟨x,LinearMap.mem_ker.mpr hx⟩,h1⟩).elim
  obtain ⟨r,hr⟩ := hμ
  have hlamr : lam r=1 := by
    rcases binary_scalar_cases (lam r) with h0|h1
    · exact (zero_ne_one ((hv r h0).symm.trans hr)).elim
    · exact h1
  apply hne
  ext x
  rcases binary_scalar_cases (lam x) with h0|h1
  · exact h0.trans (hv x h0).symm
  · have hker : lam (x+r)=0 := by rw [map_add,h1,hlamr,CharTwo.add_self_eq_zero]
    have hh := hv (x+r) hker
    rw [map_add,hr] at hh
    exact h1.trans (CharTwo.add_eq_zero.mp hh).symm

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.AffineRegion
section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

def carrierLinear (u : K) : (K×K) →ₗ[ZMod 2] K where
  toFun p := p.2+u*p.1^2+u^2*p.1
  map_add' p q := by
    change p.2+q.2+u*(p.1+q.1)^2+u^2*(p.1+q.1)=
      (p.2+u*p.1^2+u^2*p.1)+(q.2+u*q.1^2+u^2*q.1)
    rw [pow_two,CharTwo.add_mul_self]
    ring
  map_smul' r p := by
    rcases binary_scalar_cases r with rfl|rfl <;> simp

omit [FiniteDimensional (ZMod 2) K] in
theorem carrier_decomposition (u : K) (p : K×K) :
    carrier u p=carrierLinear u p+u^3 :=
  carrier_expansion u p

omit [FiniteDimensional (ZMod 2) K] in
theorem carrier_linear_equation (u : K) (ψ : K →ₗ[ZMod 2] ZMod 2)
    (p : K×K) (a : ZMod 2) :
    ψ (carrier u p)=a ↔ (ψ.comp (carrierLinear u)) p=a-ψ (u^3) := by
  rw [carrier_decomposition,map_add,LinearMap.comp_apply,eq_sub_iff_add_eq]

def TwoEquationRegion (F : Set (K×K)) : Prop :=
  ∃ (ψ χ : (K×K)→ₗ[ZMod 2] ZMod 2) (a b : ZMod 2),
    F={p | ψ p=a ∧ χ p=b}

omit [CharP K 2] in
theorem twoEquationRegion_coset {F : Set (K×K)} (h : TwoEquationRegion F)
    {p : K×K} (hp : p∈F) :
    ∃ W : Submodule (ZMod 2) (K×K),
      Module.finrank (ZMod 2) (K×K) ≤ Module.finrank (ZMod 2) W+2 ∧
      F={x | x-p∈W} := by
  obtain ⟨ψ,χ,a,b,rfl⟩ := h
  let L := ψ.prod χ
  refine ⟨LinearMap.ker L,?_,?_⟩
  · have hdim := LinearMap.finrank_range_add_finrank_ker L
    have hle := Submodule.finrank_le (LinearMap.range L)
    have hpair : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2)=2 := by
      simp only [Module.finrank_prod,Module.finrank_self]
    rw [hpair] at hle
    omega
  · ext x
    change (ψ x=a ∧ χ x=b) ↔ x-p∈LinearMap.ker L
    change ψ p=a ∧ χ p=b at hp
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    change (ψ x=a ∧ χ x=b) ↔ (ψ x,χ x)=(ψ p,χ p)
    rw [hp.1,hp.2,Prod.mk.injEq]

omit [FiniteDimensional (ZMod 2) K] in
theorem coordinateFlat_affine {ι : Type*} (u : K)
    (b : Module.Basis ι (ZMod 2) K) (i : ι) : TwoEquationRegion (coordinateFlat u b i) := by
  refine ⟨(b.coord i).comp (carrierLinear u),0,
    1-b.coord i (u^3),0,?_⟩
  ext p
  change b.coord i (carrier u p)=1 ↔
    (b.coord i).comp (carrierLinear u) p=1-b.coord i (u^3) ∧ 0=0
  constructor
  · intro h
    exact ⟨(carrier_linear_equation u (b.coord i) p 1).mp h,rfl⟩
  · intro h
    exact (carrier_linear_equation u (b.coord i) p 1).mpr h.1

def projectKernel (lam : K →ₗ[ZMod 2] ZMod 2) (r : K) (hr : lam r=1) :
    K →ₗ[ZMod 2] LinearMap.ker lam :=
  (LinearMap.id-lam.smulRight r).codRestrict (LinearMap.ker lam) (by
    intro x
    rw [LinearMap.mem_ker]
    change lam (x-lam x • r)=0
    rw [map_sub,map_smul,hr,smul_eq_mul,mul_one,sub_self])

omit [CharP K 2] [FiniteDimensional (ZMod 2) K] in
theorem projectKernel_eq (lam : K→ₗ[ZMod 2] ZMod 2) (r : K) (hr : lam r=1)
    (x : K) (hx : x∈LinearMap.ker lam) :
    projectKernel lam r hr x=⟨x,hx⟩ := by
  apply Subtype.ext
  change x-lam x • r=x
  rw [LinearMap.mem_ker.mp hx,zero_smul,sub_zero]

def sliceFlat {ι : Type*} (u : K) (lam : K→ₗ[ZMod 2] ZMod 2)
    (b : Module.Basis ι (ZMod 2) (LinearMap.ker lam)) (i : ι) : Set (K×K) :=
  {p | ∃ h : carrier u p∈LinearMap.ker lam,
    b.repr ⟨carrier u p,h⟩ i=1}

omit [FiniteDimensional (ZMod 2) K] in

theorem sliceFlat_affine {ι : Type*} (u : K) (lam : K→ₗ[ZMod 2] ZMod 2)
    (r : K) (hr : lam r=1)
    (b : Module.Basis ι (ZMod 2) (LinearMap.ker lam)) (i : ι) :
    TwoEquationRegion (sliceFlat u lam b i) := by
  let ν := (b.coord i).comp (projectKernel lam r hr)
  refine ⟨lam.comp (carrierLinear u),ν.comp (carrierLinear u),
    0-lam (u^3),1-ν (u^3),?_⟩
  ext p
  change (∃ hp : carrier u p∈LinearMap.ker lam,
    b.repr ⟨carrier u p,hp⟩ i=1) ↔
    lam.comp (carrierLinear u) p=0-lam (u^3) ∧
      ν.comp (carrierLinear u) p=1-ν (u^3)
  rw [← carrier_linear_equation u lam p 0,← carrier_linear_equation u ν p 1]
  constructor
  · rintro ⟨hp,hcoord⟩
    refine ⟨LinearMap.mem_ker.mp hp,?_⟩
    change b.coord i (projectKernel lam r hr (carrier u p))=1
    rw [projectKernel_eq lam r hr (carrier u p) hp]
    exact hcoord
  · rintro ⟨hp,hcoord⟩
    let hk := LinearMap.mem_ker.mpr hp
    refine ⟨hk,?_⟩
    change b.coord i (projectKernel lam r hr (carrier u p))=1 at hcoord
    rw [projectKernel_eq lam r hr (carrier u p) hk] at hcoord
    exact hcoord

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.PairPrivateCover
section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] [Finite K]

theorem level_one_spans {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (μ : V→ₗ[ZMod 2] ZMod 2) (hμ : ∃ r,μ r=1) :
    Submodule.span (ZMod 2) {x | μ x=1}=⊤ := by
  obtain ⟨r,hr⟩ := hμ
  let S := Submodule.span (ZMod 2) {x | μ x=1}
  have hrs : r∈S := Submodule.subset_span hr
  apply top_unique
  intro x _
  rcases binary_scalar_cases (μ x) with h0 | h1
  · have hx : x+r∈S := Submodule.subset_span (by
      change μ (x+r)=1
      rw [map_add,h0,hr,zero_add])
    have hh := S.sub_mem hx hrs
    rwa [add_sub_cancel_right] at hh
  · exact Submodule.subset_span h1

def AffinePrivateCover (P : Set (K×K)) (v : K)
    (C : Set (Set (K×K))) : Prop :=
  C.Finite ∧
  (∀ F∈C,TwoEquationRegion F) ∧
  (∀ p,p∈P ↔ ∃ F∈C,p∈F) ∧
  (∀ F∈C,∃ p∈fiber v,p∈F ∧ ∀ B∈C,B≠F → p∉B)

theorem single_affine_private_cover
    (hCube : Function.Injective (fun x:K=>x^3)) (u v : K) (hc : u+v≠0) :
    ∃ C : Set (Set (K×K)), AffinePrivateCover (fiber u)ᶜ v C := by
  obtain ⟨I,b,hcover,hprivate⟩ := single_fiber_private_cover hCube u v hc
  let C := Set.range (coordinateFlat u b)
  refine ⟨C,Set.finite_range _,?_,?_,?_⟩
  · rintro F ⟨i,rfl⟩
    exact coordinateFlat_affine u b i
  · intro p
    change p∉fiber u ↔ _
    rw [hcover p]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨coordinateFlat u b i,⟨i,rfl⟩,hi⟩
    · rintro ⟨F,⟨i,rfl⟩,hi⟩
      exact ⟨i,hi⟩
  · rintro F ⟨i,rfl⟩
    obtain ⟨p,hp,hpi,hpi'⟩ := hprivate i
    refine ⟨p,hp,hpi,?_⟩
    rintro B ⟨k,rfl⟩ hne
    exact hpi' k (fun he=>hne (he ▸ rfl))

omit [Finite K] in

theorem one_slice_private_cover
    (hCube : Function.Injective (fun x:K=>x^3)) (u v : K) (hc : u+v≠0)
    (lam : K→ₗ[ZMod 2] ZMod 2)
    (hlam : ∃ r,lam r=1)
    (hne : lam≠cubicCharacter hCube (u+v)) :
    ∃ C : Set (Set (K×K)), AffinePrivateCover
      {p | lam (carrier u p)=0 ∧ p∉fiber u} v C := by
  classical
  let μ := cubicCharacter hCube (u+v)
  let μ₀ := μ.comp (LinearMap.ker lam).subtype
  obtain ⟨r,hr⟩ := hlam
  obtain ⟨x,hx⟩ := restrict_distinct_character lam μ hne
    ⟨(u+v)^3,cubicCharacter_nonzero hCube _ hc⟩
  have hsp := level_one_spans μ₀ ⟨x,hx⟩
  have htop : ⊤ ≤ Submodule.span (ZMod 2)
      {z : LinearMap.ker lam | μ₀ z=1} := hsp.ge
  let b := Module.Basis.ofSpan htop
  let C := Set.range (sliceFlat u lam b)
  refine ⟨C,Set.finite_range _,?_,?_,?_⟩
  · rintro F ⟨i,rfl⟩
    exact sliceFlat_affine u lam r hr b i
  · intro p
    constructor
    · rintro ⟨hlamp,hup⟩
      let z : LinearMap.ker lam := ⟨carrier u p,LinearMap.mem_ker.mpr hlamp⟩
      have hn : z≠0 := by
        intro h
        exact hup (congrArg Subtype.val h)
      have hi : ∃ i, b.repr z i=1 := by
        by_contra h
        have hz (i : _) : b.repr z i=0 := by
          rcases binary_scalar_cases (b.repr z i) with h0|h1
          · exact h0
          · exact (h ⟨i,h1⟩).elim
        have he : b.repr z=b.repr 0 := by ext i; simp [hz i]
        exact hn (b.repr.injective he)
      obtain ⟨i,hi⟩ := hi
      exact ⟨sliceFlat u lam b i,⟨i,rfl⟩,⟨z.property,hi⟩⟩
    · rintro ⟨F,⟨i,rfl⟩,hp,hcoord⟩
      refine ⟨LinearMap.mem_ker.mp hp,?_⟩
      intro hp0
      have he : (⟨carrier u p,hp⟩ : LinearMap.ker lam)=0 :=
        Subtype.ext hp0
      rw [he,map_zero,Finsupp.zero_apply] at hcoord
      exact zero_ne_one hcoord
  · rintro F ⟨i,rfl⟩
    have hbi : μ₀ (b i)=1 := Module.Basis.ofSpan_subset htop ⟨i,rfl⟩
    have hImg : (b i).val ∈ carrier u '' fiber v := by
      rw [carrier_image_level hCube u v hc]
      exact hbi
    obtain ⟨p,hp,he⟩ := hImg
    have hk : carrier u p∈LinearMap.ker lam := he.symm ▸ (b i).property
    have hbiEq : (⟨carrier u p,hk⟩ : LinearMap.ker lam)=b i := Subtype.ext he
    refine ⟨p,hp,⟨hk,?_⟩,?_⟩
    · rw [hbiEq,b.repr_self_apply,ite_eq_left rfl]
    · rintro B ⟨k,rfl⟩ hneF ⟨hk',hh⟩
      have hik : k≠i := fun he => hneF (he ▸ rfl)
      have hSame : (⟨carrier u p,hk'⟩ : LinearMap.ker lam)=b i := Subtype.ext he
      rw [hSame,b.repr_self_apply,ite_eq_right (Ne.symm hik)] at hh
      exact zero_ne_one hh

omit [Finite K] in

theorem pair_affine_private_cover
    (hCube : Function.Injective (fun x:K=>x^3)) (u w v : K)
    (huw : u≠w) (huv : u≠v) (hwv : w≠v) :
    ∃ C : Set (Set (K×K)),
      AffinePrivateCover (fiber u ∪ fiber w)ᶜ v C := by
  have hc : u+w≠0 := fun h => huw (CharTwo.add_eq_zero.mp h)
  have hcv : u+v≠0 := fun h => huv (CharTwo.add_eq_zero.mp h)
  have hwv' : w+v≠0 := fun h => hwv (CharTwo.add_eq_zero.mp h)
  let lam := cubicCharacter hCube (u+w)
  have hlam : ∃ r,lam r=1 := ⟨(u+w)^3,cubicCharacter_nonzero hCube _ hc⟩
  have hne₀ : lam≠cubicCharacter hCube (u+v) :=
    cubicCharacter_distinct hCube _ _ hc hcv (fun he => hwv (add_left_cancel he))
  have hne₁ : lam≠cubicCharacter hCube (w+v) :=
    cubicCharacter_distinct hCube _ _ hc hwv' (fun he =>
      huv (add_left_cancel (by rwa [add_comm u w] at he)))
  obtain ⟨C₀,hC₀,hA₀,hcov₀,hpriv₀⟩ :=
    one_slice_private_cover hCube u v hcv lam hlam hne₀
  obtain ⟨C₁,hC₁,hA₁,hcov₁,hpriv₁⟩ :=
    one_slice_private_cover hCube w v hwv' lam hlam hne₁
  let P₀ : Set (K×K) := {p | lam (carrier u p)=0 ∧ p∉fiber u}
  let P₁ : Set (K×K) := {p | lam (carrier w p)=0 ∧ p∉fiber w}
  have hsum (p : K×K) : lam (carrier u p)+lam (carrier w p)=1 :=
    carrier_two_slices hCube u w hc p
  have hdis (p : K×K) (h0 : p∈P₀) (h1 : p∈P₁) : False := by
    have h := hsum p
    rw [h0.1,h1.1,zero_add] at h
    exact zero_ne_one h
  have hsplit (p : K×K) : p∉fiber u∪fiber w ↔ p∈P₀ ∨ p∈P₁ := by
    constructor
    · intro h
      have hu : p∉fiber u := fun hp=>h (Or.inl hp)
      have hw : p∉fiber w := fun hp=>h (Or.inr hp)
      rcases binary_scalar_cases (lam (carrier u p)) with h0 | h1
      · exact Or.inl ⟨h0,hu⟩
      · have hh := hsum p
        rw [h1] at hh
        have hz : lam (carrier w p)=0 := add_left_cancel (hh.trans (add_zero _).symm)
        exact Or.inr ⟨hz,hw⟩
    · rintro (h0|h1) (hu|hw)
      · exact h0.2 hu
      · have h := hsum p
        change carrier w p=0 at hw
        rw [h0.1,hw,map_zero,zero_add] at h
        exact zero_ne_one h
      · have h := hsum p
        change carrier u p=0 at hu
        rw [h1.1,hu,map_zero,zero_add] at h
        exact zero_ne_one h
      · exact h1.2 hw
  refine ⟨C₀∪C₁,hC₀.union hC₁,?_,?_,?_⟩
  · rintro F (hF|hF)
    · exact hA₀ F hF
    · exact hA₁ F hF
  · intro p
    change p∉fiber u∪fiber w ↔ _
    rw [hsplit p]
    constructor
    · rintro (h0|h1)
      · obtain ⟨F,hF,hp⟩ := (hcov₀ p).mp h0
        exact ⟨F,Or.inl hF,hp⟩
      · obtain ⟨F,hF,hp⟩ := (hcov₁ p).mp h1
        exact ⟨F,Or.inr hF,hp⟩
    · rintro ⟨F,(hF|hF),hp⟩
      · exact Or.inl ((hcov₀ p).mpr ⟨F,hF,hp⟩)
      · exact Or.inr ((hcov₁ p).mpr ⟨F,hF,hp⟩)
  · rintro F (hF|hF)
    · obtain ⟨p,hp,hpi,hprivate⟩ := hpriv₀ F hF
      refine ⟨p,hp,hpi,?_⟩
      rintro B (hB|hB) hneB
      · exact hprivate B hB hneB
      · intro hpB
        exact hdis p ((hcov₀ p).mpr ⟨F,hF,hpi⟩) ((hcov₁ p).mpr ⟨B,hB,hpB⟩)
    · obtain ⟨p,hp,hpi,hprivate⟩ := hpriv₁ F hF
      refine ⟨p,hp,hpi,?_⟩
      rintro B (hB|hB) hneB
      · intro hpB
        exact hdis p ((hcov₀ p).mpr ⟨B,hB,hpB⟩) ((hcov₁ p).mpr ⟨F,hF,hpi⟩)
      · exact hprivate B hB hneB

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.FiberLabels
section
namespace DoubleCritical.PrivateCover

theorem groupFibers_single_or_pair (E U : Type*) [Fintype E] [Fintype U]
    (hm : 0<Fintype.card U) (hmq : Fintype.card U≤Fintype.card E)
    (hq : Fintype.card E≤2*Fintype.card U) (a : U) :
    ∃ u : E,{x | groupFibers E U hm x=a}={u} ∨
      ∃ v : E,u≠v ∧ {x | groupFibers E U hm x=a}={u,v} := by
  classical
  let e := Fintype.equivFin E
  let g := Fintype.equivFin U
  obtain ⟨i,hi⟩ := groupIndex_fiber_single_or_pair hm hmq hq (g a)
  have hgroup (x : E) :
      groupFibers E U hm x=a ↔ groupIndex hm (e x)=g a := by
    change g.symm (groupIndex hm (e x))=a ↔ _
    constructor
    · intro h
      simpa using congrArg g h
    · intro h
      rw [h,g.symm_apply_apply]
  have heq (x : E) (z : Fin (Fintype.card E)) :
      e x=z ↔ x=e.symm z := by
    constructor
    · intro h
      exact e.injective (by simpa using h)
    · intro h
      rw [h,e.apply_symm_apply]
  refine ⟨e.symm i,?_⟩
  rcases hi with hi | ⟨k,hik,hpair⟩
  · left
    ext x
    change groupFibers E U hm x=a ↔ x=e.symm i
    rw [hgroup,← heq]
    have h := Set.ext_iff.mp hi (e x)
    simpa only [Set.mem_ofPred_eq,Set.mem_singleton_iff] using h
  · right
    refine ⟨e.symm k,(fun h=>hik (e.symm.injective h)),?_⟩
    ext x
    change groupFibers E U hm x=a ↔ x=e.symm i ∨ x=e.symm k
    rw [hgroup,← heq,← heq]
    have h := Set.ext_iff.mp hpair (e x)
    simpa only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff] using h

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def fiberName (hCube : Function.Bijective (fun x:K=>x^3))
    (p : K×K) : K :=
  (fiber_unique hCube p).exists.choose

theorem fiberName_spec (hCube : Function.Bijective (fun x:K=>x^3)) (p : K×K) :
    p∈fiber (fiberName hCube p) :=
  (fiber_unique hCube p).exists.choose_spec

theorem fiberName_eq_iff (hCube : Function.Bijective (fun x:K=>x^3))
    (p : K×K) (u : K) : fiberName hCube p=u ↔ p∈fiber u := by
  constructor
  · intro h
    exact h ▸ fiberName_spec hCube p
  · intro hu
    obtain ⟨z,_,hz⟩ := fiber_unique hCube p
    exact (hz _ (fiberName_spec hCube p)).trans (hz _ hu).symm

noncomputable def groupedCarrier {U : Type*} (hCube : Function.Bijective (fun x:K=>x^3))
    (g : K→U) : K×K→U :=
  fun p=>g (fiberName hCube p)

theorem groupedCarrier_surjective {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (hg : Function.Surjective g) :
    Function.Surjective (groupedCarrier hCube g) := by
  intro a
  obtain ⟨u,hu⟩ := hg a
  let p : K×K := (0,(0+u)^3+0^3)
  have hp : p∈fiber u := fiber_point u 0
  exact ⟨p,by unfold groupedCarrier; rw [(fiberName_eq_iff hCube p u).mpr hp,hu]⟩

theorem groupedCarrier_single_iff {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (a : U) (u : K) (h : {x | g x=a}={u}) (p : K×K) :
    groupedCarrier hCube g p=a ↔ p∈fiber u := by
  have he := Set.ext_iff.mp h (fiberName hCube p)
  simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff] at he
  exact he.trans (fiberName_eq_iff hCube p u)

theorem groupedCarrier_pair_iff {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (a : U) (u w : K) (h : {x | g x=a}={u,w}) (p : K×K) :
    groupedCarrier hCube g p=a ↔ p∈fiber u∪fiber w := by
  have he := Set.ext_iff.mp h (fiberName hCube p)
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  exact he.trans (or_congr (fiberName_eq_iff hCube p u) (fiberName_eq_iff hCube p w))

variable [Finite K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

theorem grouped_affine_private_cover {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (hg : Function.Surjective g)
    (hfib : ∀ a : U,∃ u : K,{x | g x=a}={u} ∨
      ∃ w : K,u≠w ∧ {x | g x=a}={u,w})
    (a b : U) (hab : a≠b) :
    ∃ C : Set (Set (K×K)), 
      C.Finite ∧ (∀ F∈C,TwoEquationRegion F) ∧
      (∀ p,groupedCarrier hCube g p≠a ↔ ∃ F∈C,p∈F) ∧
      (∀ F∈C,∃ p∈F,groupedCarrier hCube g p=b ∧ ∀ B∈C,B≠F → p∉B) := by
  obtain ⟨v,hv⟩ := hg b
  obtain ⟨u,hu⟩ := hfib a
  have hdesired (p : K×K) (hp : p∈fiber v) : groupedCarrier hCube g p=b := by
    unfold groupedCarrier
    rw [(fiberName_eq_iff hCube p v).mpr hp,hv]
  rcases hu with hu | ⟨w,huw,hu⟩
  · have hua : g u=a := by
      change u∈{x|g x=a}
      rw [hu];simp
    have huv : u≠v := by intro he; exact hab (hua.symm.trans (by rwa [he]))
    have hc : u+v≠0 := fun h=>huv (CharTwo.add_eq_zero.mp h)
    obtain ⟨C,hfin,hA,hcov,hpriv⟩ := single_affine_private_cover hCube.1 u v hc
    refine ⟨C,hfin,hA,?_,?_⟩
    · intro p
      rw [ne_eq,groupedCarrier_single_iff hCube g a u hu p]
      exact hcov p
    · intro F hF
      obtain ⟨p,hp,hmem,hother⟩ := hpriv F hF
      exact ⟨p,hmem,hdesired p hp,hother⟩
  · have hua : g u=a := by
      change u∈{x|g x=a}
      rw [hu];simp
    have hwa : g w=a := by
      change w∈{x|g x=a}
      rw [hu];simp
    have huv : u≠v := by intro he; exact hab (hua.symm.trans (by rwa [he]))
    have hwv : w≠v := by intro he; exact hab (hwa.symm.trans (by rwa [he]))
    obtain ⟨C,hfin,hA,hcov,hpriv⟩ := pair_affine_private_cover hCube.1 u w v huw huv hwv
    refine ⟨C,hfin,hA,?_,?_⟩
    · intro p
      rw [ne_eq,groupedCarrier_pair_iff hCube g a u w hu p]
      exact hcov p
    · intro F hF
      obtain ⟨p,hp,hmem,hother⟩ := hpriv F hF
      exact ⟨p,hmem,hdesired p hp,hother⟩

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.GreedyArithmetic
section
namespace DoubleCritical.PrivateCover

theorem greedy_six_step_contraction : 2*7^6 < (8:ℕ)^6 := by decide

theorem greedy_bound (j : ℕ) (hj : 3≤j) :
    2^(6*j+3)*7^(48*j) < (8:ℕ)^(48*j) := by
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt greedy_six_step_contraction) (8*j)
  simp only [Nat.mul_pow,←Nat.pow_mul] at hpow
  rw [show 6*(8*j)=48*j by omega] at hpow
  have hs : 2^(6*j+3) < (2:ℕ)^(8*j) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (by decide : 0 < (7:ℕ)))) hpow

theorem greedy_residual_zero (j r : ℕ) (hj : 3≤j)
    (h : r*8^(48*j) ≤ 2^(6*j+3)*7^(48*j)) : r=0 := by
  by_contra hr
  have hr1 : 1≤r := by omega
  have hb := greedy_bound j hj
  have hle := Nat.mul_le_mul_right (8^(48*j)) hr1
  rw [Nat.one_mul] at hle
  exact (Nat.not_lt_of_ge (Nat.le_trans hle h)) hb

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.GreedyIncidence
section
namespace DoubleCritical.PrivateCover

open scoped BigOperators
variable {A V : Type*} [DecidableEq A] [DecidableEq V] [Fintype V] [Nonempty V]

omit [DecidableEq A] [Nonempty V] in

theorem sum_hits_eq (F : Finset A) (S : A→Finset V) :
    (∑ v : V, (F.filter (fun a => v∈S a)).card) =
      ∑ a∈F, (S a).card := by
  classical
  calc
    (∑ v : V, (F.filter (fun a => v∈S a)).card) =
      ∑ v : V, ∑ a∈F, if v∈S a then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ a∈F, ∑ v : V, if v∈S a then 1 else 0 := Finset.sum_comm
    _ = ∑ a∈F, (S a).card := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.card_eq_sum_ones]

omit [DecidableEq A] in

theorem exists_greedy_point (F : Finset A) (S : A→Finset V)
    (hS : ∀ a∈F, Fintype.card V ≤ 8*(S a).card) :
    ∃ v : V, F.card ≤ 8*(F.filter (fun a => v∈S a)).card := by
  classical
  by_contra h
  have hsmall (v : V) : 8*(F.filter (fun a => v∈S a)).card<F.card :=
    Nat.lt_of_not_ge (fun hle => h ⟨v,hle⟩)
  have hlt :
      (∑ v : V, 8*(F.filter (fun a => v∈S a)).card) <
        ∑ _v : V, F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hsmall v)
  have hge :
      (∑ _a∈F,Fintype.card V) ≤ ∑ a∈F,8*(S a).card :=
    Finset.sum_le_sum hS
  rw [← Finset.mul_sum,sum_hits_eq] at hlt
  rw [← Finset.mul_sum] at hge
  have hconst₁ : (∑ _a∈F,Fintype.card V)=F.card*Fintype.card V :=
    Finset.sum_const_nat (fun _ _ => rfl)
  have hconst₂ : (∑ _v : V,F.card)=Fintype.card V*F.card := by
    rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ]
  rw [hconst₁] at hge
  rw [hconst₂] at hlt
  exact (not_lt_of_ge (by simpa only [Nat.mul_comm (Fintype.card V) F.card] using hge)) hlt

def residualFamily (F : Finset A) (S : A→Finset V) (D : Finset V) :
    Finset A :=
  F.filter (fun a => Disjoint D (S a))

omit [DecidableEq A] [Fintype V] [Nonempty V] in
theorem residual_insert (F : Finset A) (S : A→Finset V) (v : V)
    (D : Finset V) :
    residualFamily F S (insert v D) =
      residualFamily (F.filter (fun a => v∉S a)) S D := by
  ext a
  constructor
  · intro ha
    obtain ⟨hF,hdis⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF,?_⟩,?_⟩
    · exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mpr (fun x hx =>
        Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hx))
  · intro ha
    obtain ⟨ha',hD⟩ := Finset.mem_filter.mp ha
    obtain ⟨hF,hv⟩ := Finset.mem_filter.mp ha'
    refine Finset.mem_filter.mpr ⟨hF,Finset.disjoint_left.mpr ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact Finset.disjoint_left.mp hD hx

omit [DecidableEq A] in

theorem greedy_iterate (n : ℕ) (F : Finset A) (S : A→Finset V)
    (hS : ∀ a∈F,Fintype.card V ≤ 8*(S a).card) :
    ∃ D : Finset V, D.card≤n ∧
      8^n*(residualFamily F S D).card ≤ 7^n*F.card := by
  classical
  induction n generalizing F with
  | zero =>
    exact ⟨∅,by simp,by simp [residualFamily]⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := exists_greedy_point F S hS
    let F' := F.filter (fun a => v∉S a)
    have hF' : ∀ a∈F',Fintype.card V≤8*(S a).card :=
      fun a ha => hS a (Finset.mem_filter.mp ha).1
    obtain ⟨D,hD,hR⟩ := ih F' hF'
    have hpartition := Finset.card_filter_add_card_filter_not (s := F) (fun a => v∈S a)
    have hstep : 8*F'.card≤7*F.card := by
      change (F.filter (fun a => v∈S a)).card+F'.card=F.card at hpartition
      omega
    refine ⟨insert v D, (Finset.card_insert_le _ _).trans (by omega),?_⟩
    rw [residual_insert]
    change 8^(n+1)*(residualFamily F' S D).card ≤ 7^(n+1)*F.card
    calc
      8^(n+1)*(residualFamily F' S D).card =
          8*(8^n*(residualFamily F' S D).card) := by rw [pow_succ]; ac_rfl
      _ ≤ 8*(7^n*F'.card) := Nat.mul_le_mul_left _ hR
      _ = 7^n*(8*F'.card) := by ac_rfl
      _ ≤ 7^n*(7*F.card) := Nat.mul_le_mul_left _ hstep
      _ = 7^(n+1)*F.card := by rw [pow_succ]; ac_rfl

omit [DecidableEq A] in

theorem greedy_hit (j : ℕ) (hj : 3≤j) (F : Finset A) (S : A→Finset V)
    (hS : ∀ a∈F,Fintype.card V≤8*(S a).card)
    (hF : F.card≤2^(6*j+3)) :
    ∃ D : Finset V, D.card≤48*j ∧ ∀ a∈F,∃ v∈D,v∈S a := by
  obtain ⟨D,hD,hR⟩ := greedy_iterate (48*j) F S hS
  have hbound : (residualFamily F S D).card*8^(48*j) ≤
      2^(6*j+3)*7^(48*j) := by
    calc
      (residualFamily F S D).card*8^(48*j) =
          8^(48*j)*(residualFamily F S D).card := Nat.mul_comm _ _
      _ ≤ 7^(48*j)*F.card := hR
      _ ≤ 7^(48*j)*2^(6*j+3) := Nat.mul_le_mul_left _ hF
      _ = _ := Nat.mul_comm _ _
  have hz := greedy_residual_zero j _ hj hbound
  refine ⟨D,hD,?_⟩
  intro a ha
  apply Finset.not_disjoint_iff.mp
  intro hd
  have hmem : a∈residualFamily F S D := Finset.mem_filter.mpr ⟨ha,hd⟩
  have he : residualFamily F S D=∅ := Finset.card_eq_zero.mp hz
  rw [he] at hmem
  exact Finset.notMem_empty a hmem

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.AffineBlocking
section
namespace DoubleCritical.PrivateCover

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]

abbrev BinaryEquation (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  (V→ₗ[ZMod 2] ZMod 2) × ZMod 2

abbrev TripleEquation (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  BinaryEquation V × BinaryEquation V × BinaryEquation V

def tripleLinear (t : TripleEquation V) :
    V→ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) :=
  t.1.1.prod (t.2.1.1.prod t.2.2.1)

def tripleValue (t : TripleEquation V) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (t.1.2,t.2.1.2,t.2.2.2)

noncomputable def solutions (t : TripleEquation V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => tripleLinear t x=tripleValue t)

omit [FiniteDimensional (ZMod 2) V] [DecidableEq V] in
theorem mem_solutions (t : TripleEquation V) (x : V) :
    x∈solutions t ↔ tripleLinear t x=tripleValue t := by
  classical simp [solutions]

omit [FiniteDimensional (ZMod 2) V] [DecidableEq V] in
theorem mem_solutions_equations (t : TripleEquation V) (x : V) :
    x∈solutions t ↔ t.1.1 x=t.1.2 ∧ t.2.1.1 x=t.2.1.2 ∧ t.2.2.1 x=t.2.2.2 := by
  rw [mem_solutions]
  change (t.1.1 x,(t.2.1.1 x,t.2.2.1 x))=(t.1.2,(t.2.1.2,t.2.2.2)) ↔ _
  simp only [Prod.mk.injEq]

noncomputable def solutionsKernelEquiv (t : TripleEquation V)
    (p : V) (hp : p∈solutions t) :
    ↥(solutions t) ≃ LinearMap.ker (tripleLinear t) where
  toFun x := ⟨x.val-p,by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact ((mem_solutions t x).mp x.property).trans ((mem_solutions t p).mp hp).symm⟩
  invFun x := ⟨x.val+p,by
    rw [mem_solutions,map_add,LinearMap.mem_ker.mp x.property,zero_add]
    exact (mem_solutions t p).mp hp⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

omit [FiniteDimensional (ZMod 2) V] [DecidableEq V] in
theorem solution_card_kernel (t : TripleEquation V) (p : V) (hp : p∈solutions t) :
    (solutions t).card = Nat.card (LinearMap.ker (tripleLinear t)) := by
  calc
    (solutions t).card=Nat.card ↥(solutions t) := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _=Nat.card (LinearMap.ker (tripleLinear t)) :=
      Nat.card_congr (solutionsKernelEquiv t p hp)

omit [DecidableEq V] in

theorem solution_density (t : TripleEquation V) (h : (solutions t).Nonempty) :
    Fintype.card V ≤ 8*(solutions t).card := by
  obtain ⟨p,hp⟩ := h
  have hdim := LinearMap.finrank_range_add_finrank_ker (tripleLinear t)
  have hle := Submodule.finrank_le (LinearMap.range (tripleLinear t))
  have hout : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2)=3 := by
    simp [Module.finrank_prod,Module.finrank_self]
  rw [hout] at hle
  let k := Module.finrank (ZMod 2) (LinearMap.ker (tripleLinear t))
  have hk : Module.finrank (ZMod 2) V≤k+3 := by
    change Module.finrank (ZMod 2) (LinearMap.range (tripleLinear t))+k=
      Module.finrank (ZMod 2) V at hdim
    omega
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,
    solution_card_kernel t p hp,Module.natCard_eq_pow_finrank (K:=ZMod 2),
    Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
  change 2^Module.finrank (ZMod 2) V≤8*2^k
  calc
    2^Module.finrank (ZMod 2) V≤2^(k+3) := Nat.pow_le_pow_right (by decide) hk
    _=8*2^k := by rw [pow_add, Nat.mul_comm]; rfl

omit [Fintype V] [DecidableEq V] in

theorem triple_equation_count [Fintype (V→ₗ[ZMod 2] ZMod 2)] (j : ℕ)
    (hdim : Module.finrank (ZMod 2) V=2*j) :
    Fintype.card (TripleEquation V)=2^(6*j+3) := by
  have hcard : Fintype.card (V→ₗ[ZMod 2] ZMod 2)=2^(2*j) := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod 2),
      Module.finrank_linearMap_self,hdim,
      Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
  simp only [TripleEquation,BinaryEquation,Fintype.card_prod,hcard,ZMod.card]
  calc
    _ = 2 ^ ((2*j+1) + ((2*j+1)+(2*j+1))) := by
      simp only [pow_add, pow_one]
    _ = _ := by
      congr 1
      omega

theorem affine_blocking_set (j : ℕ) (hj : 3≤j)
    (hdim : Module.finrank (ZMod 2) V=2*j) :
    ∃ D : Finset V,D.card≤48*j ∧
      ∀ t : TripleEquation V,(solutions t).Nonempty →
        ∃ v∈D,v∈solutions t := by
  classical
  let : Finite (V→ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : V→ₗ[ZMod 2] ZMod 2 => (f:V→ZMod 2))
      DFunLike.coe_injective
  let : Fintype (V→ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  let F : Finset (TripleEquation V) := Finset.univ.filter (fun t => (solutions t).Nonempty)
  have hF : F.card≤2^(6*j+3) := by
    exact (Finset.card_le_univ F).trans_eq (triple_equation_count j hdim)
  have hS : ∀ t∈F,Fintype.card V≤8*(solutions t).card :=
    fun t ht => solution_density t (Finset.mem_filter.mp ht).2
  obtain ⟨D,hD,hcover⟩ := greedy_hit j hj F solutions hS hF
  exact ⟨D,hD,fun t ht => hcover t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

omit [FiniteDimensional (ZMod 2) V] in

theorem blocking_span_two_kernel (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t)
    (ψ χ : V→ₗ[ZMod 2] ZMod 2) :
    let W := LinearMap.ker (ψ.prod χ)
    Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}=⊤ := by
  classical
  let W := LinearMap.ker (ψ.prod χ)
  let T : Submodule (ZMod 2) W :=
    Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}
  change T=⊤
  by_contra hne
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top T (lt_of_le_of_ne le_top hne)
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hf
  change f x≠0 at hx
  have hx1 : f x=1 := (binary_scalar_cases (f x)).resolve_left hx
  obtain ⟨g,hg⟩ := f.exists_extend
  have hfg (y : W) : g y.val=f y := LinearMap.congr_fun hg y
  let t : TripleEquation V := ((ψ,0),(χ,0),(g,1))
  have hxW : ψ x.val=0 ∧ χ x.val=0 := by
    have hh := LinearMap.mem_ker.mp x.property
    change (ψ x.val,χ x.val)=(0,0) at hh
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have hs : (solutions t).Nonempty := by
    refine ⟨x.val,(mem_solutions_equations t x.val).mpr ?_⟩
    exact ⟨hxW.1,hxW.2,(hfg x).trans hx1⟩
  obtain ⟨v,hv,hvs⟩ := hD t hs
  obtain ⟨hvψ,hvχ,hvg⟩ := (mem_solutions_equations t v).mp hvs
  have hvW : v∈W := by
    apply LinearMap.mem_ker.mpr
    change (ψ v,χ v)=(0,0)
    rw [hvψ,hvχ]
  let y : W := ⟨v,hvW⟩
  have hv0 : v≠0 := by
    intro he
    rw [he,map_zero] at hvg
    exact zero_ne_one hvg
  have hyT : y∈T := Submodule.subset_span (Finset.mem_erase.mpr ⟨hv0,hv⟩)
  have hfy : f y=0 := LinearMap.mem_ker.mp (hker hyT)
  have : g v=0 := (hfg y).trans hfy
  exact zero_ne_one (this.symm.trans hvg)

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.DoubledBits
section
namespace DoubleCritical.PrivateCover
open scoped BigOperators

variable {I V : Type*} [DecidableEq I] [Fintype I] [AddCommGroup V]

def singleBitSum (d : I→V) (c : I→Bool) : V :=
  ∑ i, if c i then d i else 0

def doubleBitSum (d : I→V) (w : I→Bool→Bool) : V :=
  ∑ i, ((if w i false then d i else 0)+(if w i true then d i else 0))

def doubleWord (c : I→Bool) (q : I) (b a : Bool) : I→Bool→Bool :=
  fun i k =>
    if i=q then
      if k=b then a else if c i = a then false else true
    else
      if k=false then c i else false

omit [Fintype I] in
theorem doubleWord_prescribed (c : I→Bool) (q : I) (b a : Bool) :
    doubleWord c q b a q b=a := by
  simp [doubleWord]

theorem doubleWord_sum (d : I→V) (hd : ∀ i,d i+d i=0)
    (c : I→Bool) (q : I) (b a : Bool) :
    doubleBitSum d (doubleWord c q b a) = singleBitSum d c := by
  unfold doubleBitSum singleBitSum
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i=q
  · subst i
    cases b <;> cases a <;> cases hc : c q <;>
      simp [doubleWord,hc,hd]
  · simp [doubleWord,he]

theorem doubleBit_reach (d : I→V) (hd : ∀ i,d i+d i=0)
    {x : V} (hx : ∃ c : I→Bool, singleBitSum d c=x)
    (q : I) (b a : Bool) :
    ∃ w : I→Bool→Bool, doubleBitSum d w=x ∧ w q b=a := by
  obtain ⟨c,hc⟩ := hx
  exact ⟨doubleWord c q b a, (doubleWord_sum d hd c q b a).trans hc,
    doubleWord_prescribed c q b a⟩

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.LiftedBoxes
section
namespace DoubleCritical.PrivateCover

open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Module (ZMod 2) V]

abbrev TwinWord (I : Type*) := I→Bool→Bool
abbrev TwinBox (I : Type*) := I→Bool→Option Bool

def TwinMatches (b : TwinBox I) (w : TwinWord I) : Prop :=
  ∀ i k a,b i k=some a → w i k=a

def TwinPermits (b : TwinBox I) (i : I) (k a : Bool) : Prop :=
  b i k=none ∨ b i k=some a

def flatCoset (W : Submodule (ZMod 2) V) (p : V) : Set V :=
  {x | x-p∈W}

noncomputable def freeDirections (d : I→V) (W : Submodule (ZMod 2) V) :
    I→V := by classical exact fun i => if d i∈W then d i else 0

noncomputable def fixedDirections (d : I→V) (W : Submodule (ZMod 2) V) :
    I→V := by classical exact fun i => if d i∈W then 0 else d i

noncomputable def liftMask (d : I→V) (W : Submodule (ZMod 2) V)
    (base : TwinWord I) : TwinBox I := by
  classical
  exact fun i k => if d i∈W then none else some (base i k)

noncomputable def patchFree (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) : TwinWord I := by
  classical
  exact fun i k => if d i∈W then w i k else base i k

omit [Fintype I] [DecidableEq I] in
theorem liftMask_matches_iff (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) :
    TwinMatches (liftMask d W base) w ↔
      ∀ i, d i∉W → ∀ k,w i k=base i k := by
  classical
  constructor
  · intro h i hi k
    exact h i k (base i k) (by simp [liftMask,hi])
  · intro h i k a ha
    by_cases hi : d i∈W
    · simp [liftMask,hi] at ha
    · have he := Option.some.inj (by simpa [liftMask,hi] using ha)
      exact (h i hi k).trans he

omit [Fintype I] [DecidableEq I] in
theorem mask_patch_matches (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) :
    TwinMatches (liftMask d W base) (patchFree d W base w) := by
  classical
  apply (liftMask_matches_iff d W base _).mpr
  intro i hi k
  simp [patchFree,hi]

omit [Fintype I] [DecidableEq I] in

theorem mask_unique (d : I→V) (W : Submodule (ZMod 2) V)
    (base₁ base₂ w : TwinWord I)
    (h₁ : TwinMatches (liftMask d W base₁) w)
    (h₂ : TwinMatches (liftMask d W base₂) w) :
    liftMask d W base₁=liftMask d W base₂ := by
  classical
  funext i k
  by_cases hi : d i∈W
  · simp [liftMask,hi]
  · simp only [liftMask,ite_eq_right hi]
    exact congrArg some (((liftMask_matches_iff d W _ _).mp h₁ i hi k).symm.trans
      ((liftMask_matches_iff d W _ _).mp h₂ i hi k))

omit [DecidableEq I] in

theorem patch_sum (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) :
    doubleBitSum d (patchFree d W base w)=
      doubleBitSum (fixedDirections d W) base+
      doubleBitSum (freeDirections d W) w := by
  classical
  unfold doubleBitSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i∈W
  · simp [patchFree,fixedDirections,freeDirections,hi]
  · simp [patchFree,fixedDirections,freeDirections,hi]

omit [DecidableEq I] in
theorem split_sum (d : I→V) (W : Submodule (ZMod 2) V) (w : TwinWord I) :
    doubleBitSum d w=doubleBitSum (fixedDirections d W) w+
      doubleBitSum (freeDirections d W) w := by
  have he : patchFree d W w w=w := by classical funext i k; simp [patchFree]
  simpa only [he] using patch_sum d W w w

omit [DecidableEq I] in
theorem fixed_sum_eq_of_matches (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) (h : TwinMatches (liftMask d W base) w) :
    doubleBitSum (fixedDirections d W) w=doubleBitSum (fixedDirections d W) base := by
  classical
  unfold doubleBitSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i∈W
  · simp [fixedDirections,hi]
  · have h0 := (liftMask_matches_iff d W base w).mp h i hi false
    have h1 := (liftMask_matches_iff d W base w).mp h i hi true
    simp [fixedDirections,hi,h0,h1]

omit [DecidableEq I] in
theorem free_sum_mem (d : I→V) (W : Submodule (ZMod 2) V)
    (w : TwinWord I) : doubleBitSum (freeDirections d W) w∈W := by
  classical
  unfold doubleBitSum
  apply W.sum_mem
  intro i _
  have hf : freeDirections d W i∈W := by
    by_cases hi : d i∈W <;> simp [freeDirections,hi,W.zero_mem]
  apply W.add_mem <;> split <;> simp [hf,W.zero_mem]

def liftedMasks (d : I→V) (W : Submodule (ZMod 2) V) (p : V) :
    Set (TwinBox I) :=
  {b | ∃ base : TwinWord I,b=liftMask d W base ∧ doubleBitSum d base∈flatCoset W p}

omit [DecidableEq I] in
theorem liftMask_stays_in_flat (d : I→V) (W : Submodule (ZMod 2) V)
    (p : V) (base w : TwinWord I) (hb : doubleBitSum d base∈flatCoset W p)
    (hm : TwinMatches (liftMask d W base) w) :
    doubleBitSum d w∈flatCoset W p := by
  have hb' : doubleBitSum (fixedDirections d W) base-p∈W := by
    change doubleBitSum d base-p∈W at hb
    rw [split_sum d W base] at hb
    have hh := W.sub_mem hb (free_sum_mem d W base)
    convert hh using 1
    abel
  change doubleBitSum d w-p∈W
  rw [split_sum d W w,fixed_sum_eq_of_matches d W base w hm]
  have hh := W.add_mem hb' (free_sum_mem d W w)
  convert hh using 1
  abel

omit [DecidableEq I] in
theorem liftedMasks_partition (d : I→V) (W : Submodule (ZMod 2) V) (p : V)
    (w : TwinWord I) :
    doubleBitSum d w∈flatCoset W p ↔
      ∃! b : TwinBox I,b∈liftedMasks d W p ∧ TwinMatches b w := by
  classical
  constructor
  · intro hw
    refine ⟨liftMask d W w,⟨⟨w,rfl,hw⟩,?_⟩,?_⟩
    · exact (liftMask_matches_iff d W w w).mpr (fun _ _ _=>rfl)
    · rintro b ⟨⟨base,rfl,hbase⟩,hm⟩
      exact mask_unique d W base w w hm
        ((liftMask_matches_iff d W w w).mpr (fun _ _ _=>rfl))
  · rintro ⟨b,⟨⟨base,rfl,hbase⟩,hm⟩,_⟩
    exact liftMask_stays_in_flat d W p base w hbase hm

theorem binary_add_self (v : V) : v+v=0 := by
  calc
    v+v=(1:ZMod 2)•v+(1:ZMod 2)•v := by simp
    _=(1+1:ZMod 2)•v := (add_smul _ _ _).symm
    _=0 := by
      have htwo : (1+1:ZMod 2)=0 := by decide
      rw [htwo,zero_smul]

omit [DecidableEq I] in

theorem span_bit_representation (d : I→V) (x : V)
    (hx : x∈Submodule.span (ZMod 2) (Set.range d)) :
    ∃ c : I→Bool,singleBitSum d c=x := by
  classical
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx
  let c : I→Bool := fun i => decide (a i=1)
  refine ⟨c,?_⟩
  calc
    singleBitSum d c=∑ i,a i•d i := by
      unfold singleBitSum
      apply Finset.sum_congr rfl
      intro i _
      rcases binary_scalar_cases (a i) with h0|h1
      · have h01 : (0:ZMod 2)≠1 := by decide
        simp [c,h0,h01]
      · simp [c,h1]
    _=x := ha

theorem liftMask_reaches_point (d : I→V) (W : Submodule (ZMod 2) V)
    (hspan : Submodule.span (ZMod 2) (Set.range (freeDirections d W))=W)
    (p : V) (b : TwinBox I) (hb : b∈liftedMasks d W p)
    (x : V) (hx : x∈flatCoset W p)
    (q : I) (k a : Bool) (hperm : TwinPermits b q k a) :
    ∃ w : TwinWord I,TwinMatches b w ∧ w q k=a ∧ doubleBitSum d w=x := by
  classical
  obtain ⟨base,rfl,hbase⟩ := hb
  let fixed := doubleBitSum (fixedDirections d W) base
  have hfixed : fixed-p∈W := by
    change doubleBitSum d base-p∈W at hbase
    rw [split_sum d W base] at hbase
    have hh := W.sub_mem hbase (free_sum_mem d W base)
    change doubleBitSum (fixedDirections d W) base-p∈W
    convert hh using 1
    abel
  have hdelta : x-fixed∈W := by
    change x-p∈W at hx
    have hh := W.sub_mem hx hfixed
    convert hh using 1
    abel
  have hs : x-fixed∈Submodule.span (ZMod 2) (Set.range (freeDirections d W)) :=
    hspan.symm ▸ hdelta
  have hcoeff := span_bit_representation (freeDirections d W) (x-fixed) hs
  obtain ⟨w,hw,hbit⟩ := doubleBit_reach (freeDirections d W)
    (fun i=>binary_add_self _) hcoeff q k a
  let z := patchFree d W base w
  refine ⟨z,mask_patch_matches d W base w,?_,?_⟩
  · by_cases hq : d q∈W
    · simp [z,patchFree,hq,hbit]
    · have hval : base q k=a := by
        change liftMask d W base q k=none ∨ liftMask d W base q k=some a at hperm
        simpa [liftMask,hq] using hperm
      simp [z,patchFree,hq,hval]
  · change doubleBitSum d (patchFree d W base w)=x
    rw [patch_sum,hw]
    change fixed+(x-fixed)=x
    abel

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.DirectionSpan
section
namespace DoubleCritical.PrivateCover

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem subspace_two_kernels (W : Submodule (ZMod 2) V)
    (hcodim : Module.finrank (ZMod 2) V≤Module.finrank (ZMod 2) W+2) :
    ∃ ψ χ : V→ₗ[ZMod 2] ZMod 2,W=LinearMap.ker (ψ.prod χ) := by
  classical
  by_cases htop : W=⊤
  · refine ⟨0,0,?_⟩
    rw [LinearMap.ker_prod,LinearMap.ker_zero,inf_top_eq,htop]
  · obtain ⟨ψ,hψ,hWψ⟩ := Submodule.exists_le_ker_of_lt_top W
        (lt_of_le_of_ne le_top htop)
    let K₁ := LinearMap.ker ψ
    have hK₁ : K₁<⊤ := lt_of_le_of_ne le_top
      (fun h => hψ (LinearMap.ker_eq_top.mp h))
    by_cases hW : W=K₁
    · exact ⟨ψ,0,by rw [LinearMap.ker_prod,LinearMap.ker_zero,inf_top_eq]; exact hW⟩
    · have hlt : W<K₁ := lt_of_le_of_ne hWψ hW
      obtain ⟨x,hx,hxW⟩ := Set.not_subset.mp (show ¬ (K₁ : Set V) ⊆ (W : Set V) from hlt.not_ge)
      obtain ⟨χ,hχx,hWχ⟩ := Submodule.exists_le_ker_of_notMem hxW
      let K₂ := LinearMap.ker (ψ.prod χ)
      have hWK₂ : W≤K₂ := by
        change W≤LinearMap.ker (ψ.prod χ)
        rw [LinearMap.ker_prod]
        exact le_inf hWψ hWχ
      have hK₂K₁ : K₂≤K₁ := by
        change LinearMap.ker (ψ.prod χ)≤LinearMap.ker ψ
        rw [LinearMap.ker_prod]
        exact inf_le_left
      have hxK₂ : x∉K₂ := by
        intro h
        change x∈LinearMap.ker (ψ.prod χ) at h
        rw [LinearMap.ker_prod] at h
        exact hχx (LinearMap.mem_ker.mp h.2)
      have hK₂lt : K₂<K₁ :=
        lt_of_le_of_ne hK₂K₁ (fun h => hxK₂ (h.symm ▸ hx))
      have hdim₂ := Submodule.finrank_lt_finrank_of_lt hK₂lt
      have hdim₁ := Submodule.finrank_lt_finrank_of_lt hK₁
      rw [finrank_top (ZMod 2) V] at hdim₁
      have hd : Module.finrank (ZMod 2) K₂≤Module.finrank (ZMod 2) W := by omega
      exact ⟨ψ,χ,Submodule.eq_of_le_of_finrank_le hWK₂ hd⟩

theorem blocking_span_codim_two (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t)
    (W : Submodule (ZMod 2) V)
    (hcodim : Module.finrank (ZMod 2) V≤Module.finrank (ZMod 2) W+2) :
    Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}=⊤ := by
  obtain ⟨ψ,χ,rfl⟩ := subspace_two_kernels W hcodim
  exact blocking_span_two_kernel D hD ψ χ

abbrev DirectionIndex (D : Finset V) := ↥(D.erase 0)

def directionVector (D : Finset V) : DirectionIndex D→V := Subtype.val

omit [FiniteDimensional (ZMod 2) V] [Fintype V] in

theorem freeDirections_span_from_intersection (D : Finset V)
    (W : Submodule (ZMod 2) V)
    (h : Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}=⊤) :
    Submodule.span (ZMod 2) (Set.range (freeDirections (directionVector D) W))=W := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val∈W <;> simp [freeDirections,directionVector,hi,W.zero_mem]
  · have hmap := congrArg (Submodule.map W.subtype) h
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype] at hmap
    refine le_trans hmap.ge ?_
    apply Submodule.span_mono
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x.val,hx⟩,?_⟩
    change (if x.val ∈ W then x.val else 0) = x.val
    exact ite_eq_left x.property

theorem freeDirections_span_codim_two (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t)
    (W : Submodule (ZMod 2) V)
    (hcodim : Module.finrank (ZMod 2) V≤Module.finrank (ZMod 2) W+2) :
    Submodule.span (ZMod 2) (Set.range (freeDirections (directionVector D) W))=W :=
  freeDirections_span_from_intersection D W (blocking_span_codim_two D hD W hcodim)

theorem directions_span_top (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t) :
    Submodule.span (ZMod 2) (Set.range (directionVector D))=⊤ := by
  have h := freeDirections_span_codim_two D hD ⊤ (by rw [finrank_top (ZMod 2) V]; omega)
  have he : freeDirections (directionVector D) ⊤=directionVector D := by
    classical funext i; simp [freeDirections]
  rwa [he] at h

omit [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] [Fintype V] in
theorem direction_index_bit_bound (D : Finset V) (j : ℕ)
    (hD : D.card≤48*j) :
    2*Fintype.card (DirectionIndex D)≤96*j := by
  rw [Fintype.card_coe]
  have h := Finset.card_le_card (Finset.erase_subset 0 D)
  omega

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.ReportingLift
section
namespace DoubleCritical.PrivateCover

variable {I V U : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Module (ZMod 2) V]

def TwinReportingProperties (ρ : TwinWord I→U) : Prop :=
  (∀ u i k a,∃ w,ρ w=u ∧ w i k=a) ∧
  (∀ a b : U,a≠b → ∃ C : Set (TwinBox I),
    (∀ w,ρ w≠a ↔ ∃ c∈C,TwinMatches c w) ∧
    (∀ c∈C,∀ i k v,TwinPermits c i k v →
      ∃ w,ρ w=b ∧ w i k=v ∧ TwinMatches c w ∧
        ∀ e∈C,e≠c → ¬TwinMatches e w))

def GeometricReporting (d : I→V) (report : V→U) : Prop :=
  ∀ a b : U,a≠b → ∃ C : Set (Set V),
    (∀ F∈C,∃ (W : Submodule (ZMod 2) V) (p : V),
      F=flatCoset W p ∧
      Submodule.span (ZMod 2) (Set.range (freeDirections d W))=W) ∧
    (∀ x,report x≠a ↔ ∃ F∈C,x∈F) ∧
    (∀ F∈C,∃ x∈F,report x=b ∧ ∀ G∈C,G≠F → x∉G)

theorem twin_reporting_lift (d : I→V) (report : V→U)
    (hspan : Submodule.span (ZMod 2) (Set.range d)=⊤)
    (hsurj : Function.Surjective report)
    (hgeo : GeometricReporting d report) :
    TwinReportingProperties (fun w => report (doubleBitSum d w)) := by
  classical
  constructor
  · intro u i k a
    obtain ⟨x,hx⟩ := hsurj u
    have hxs : x∈Submodule.span (ZMod 2) (Set.range d) := by rw [hspan]; trivial
    obtain ⟨w,hw,hbit⟩ := doubleBit_reach d (fun _=>binary_add_self _)
      (span_bit_representation d x hxs) i k a
    exact ⟨w,by change report (doubleBitSum d w)=u; rw [hw];exact hx,hbit⟩
  · intro a b hab
    obtain ⟨C,hregions,hcov,hpriv⟩ := hgeo a b hab
    have hR (F : C) := hregions F.val F.property
    choose W p hW hs using hR
    let B : Set (TwinBox I) :=
      {c | ∃ F : C,c∈liftedMasks d (W F) (p F)}
    refine ⟨B,?_,?_⟩
    · intro w
      change report (doubleBitSum d w)≠a ↔ _
      constructor
      · intro hw
        obtain ⟨F,hF,hmem⟩ := (hcov _).mp hw
        let F' : C := ⟨F,hF⟩
        have hcoset : doubleBitSum d w∈flatCoset (W F') (p F') := (hW F') ▸ hmem
        obtain ⟨c,hc,_⟩ := (liftedMasks_partition d (W F') (p F') w).mp hcoset
        exact ⟨c,⟨F',hc.1⟩,hc.2⟩
      · rintro ⟨c,⟨F,hF⟩,hm⟩
        apply (hcov _).mpr
        obtain ⟨base,rfl,hbase⟩ := hF
        have hcoset := liftMask_stays_in_flat d (W F) (p F) base w hbase hm
        exact ⟨F.val,F.property,(hW F).symm ▸ hcoset⟩
    · rintro c ⟨F,hc⟩ i k v hv
      obtain ⟨x,hx,hb,hxpriv⟩ := hpriv F.val F.property
      have hcx : x∈flatCoset (W F) (p F) := hW F ▸ hx
      obtain ⟨w,hm,hbit,hsum⟩ := liftMask_reaches_point d (W F) (hs F)
        (p F) c hc x hcx i k v hv
      refine ⟨w,by change report (doubleBitSum d w)=b; rw [hsum];exact hb,hbit,hm,?_⟩
      rintro e ⟨G,he⟩ hne hem
      by_cases hGF : G=F
      · subst G
        obtain ⟨base₁,rfl,_⟩ := hc
        obtain ⟨base₂,rfl,_⟩ := he
        exact hne (mask_unique d (W F) base₂ base₁ w hem hm)
      · obtain ⟨base,rfl,hbase⟩ := he
        have hcoset := liftMask_stays_in_flat d (W G) (p G) base w hbase hem
        rw [hsum] at hcoset
        exact hxpriv G.val G.property (fun h => hGF (Subtype.ext h))
          ((hW G).symm ▸ hcoset)

variable {n : ℕ}

def unflattenWord (e : Fin n≃I×Bool) (w : Word n) : TwinWord I :=
  fun i k=>w (e.symm (i,k))

def flattenWord (e : Fin n≃I×Bool) (w : TwinWord I) : Word n :=
  fun j=>w (e j).1 (e j).2

def flattenBox (e : Fin n≃I×Bool) (b : TwinBox I) : Box n :=
  fun j=>b (e j).1 (e j).2

omit [Fintype I] [DecidableEq I] in
theorem unflatten_flatten (e : Fin n≃I×Bool) (w : TwinWord I) :
    unflattenWord e (flattenWord e w)=w := by
  funext i k
  simp [unflattenWord,flattenWord]

omit [Fintype I] [DecidableEq I] in
theorem flattenBox_injective (e : Fin n≃I×Bool) :
    Function.Injective (flattenBox e) := by
  intro b c h
  funext i k
  have he := congrFun h (e.symm (i,k))
  simpa [flattenBox] using he

omit [Fintype I] [DecidableEq I] in
theorem matches_flatten (e : Fin n≃I×Bool) (b : TwinBox I) (w : Word n) :
    Matches (flattenBox e b) w ↔ TwinMatches b (unflattenWord e w) := by
  constructor
  · intro h i k a ha
    exact h (e.symm (i,k)) a (by simpa [flattenBox] using ha)
  · intro h j a ha
    have he := h (e j).1 (e j).2 a ha
    change w (e.symm ((e j).1,(e j).2))=a at he
    simpa using he

omit [Fintype I] [DecidableEq I] in

theorem reporting_relabel (e : Fin n≃I×Bool) (ρ : TwinWord I→U)
    (hρ : TwinReportingProperties ρ) :
    ReportingProperties (fun w=>ρ (unflattenWord e w)) := by
  classical
  constructor
  · intro u j a
    obtain ⟨w,hw,hbit⟩ := hρ.1 u (e j).1 (e j).2 a
    refine ⟨flattenWord e w,?_,hbit⟩
    simpa only [unflatten_flatten] using hw
  · intro a b hab
    obtain ⟨C,hC,hpriv⟩ := hρ.2 a b hab
    let C' := (Set.toFinite (flattenBox e '' C)).toFinset
    have hmem (c : Box n) : c∈C' ↔ ∃ z∈C,flattenBox e z=c := by
      simp [C']
    refine ⟨C',?_,?_⟩
    · intro w
      constructor
      · intro h
        obtain ⟨z,hz,hm⟩ := (hC (unflattenWord e w)).mp h
        exact ⟨flattenBox e z,(hmem _).mpr ⟨z,hz,rfl⟩,(matches_flatten e z w).mpr hm⟩
      · rintro ⟨c,hc,hm⟩
        obtain ⟨z,hz,rfl⟩ := (hmem _).mp hc
        exact (hC _).mpr ⟨z,hz,(matches_flatten e z w).mp hm⟩
    · intro c hc j a hperm
      obtain ⟨z,hz,rfl⟩ := (hmem _).mp hc
      have hp : TwinPermits z (e j).1 (e j).2 a := hperm
      obtain ⟨w,hw,hbit,hm,hother⟩ := hpriv z hz (e j).1 (e j).2 a hp
      refine ⟨flattenWord e w,?_,hbit,?_⟩
      · simpa only [unflatten_flatten] using hw
      · refine ⟨(matches_flatten e z _).mpr (by simpa only [unflatten_flatten] using hm),?_⟩
        intro c' hc' hne hmc
        obtain ⟨z',hz',rfl⟩ := (hmem _).mp hc'
        have hneq : z'≠z := fun he=>hne (he ▸ rfl)
        exact hother z' hz' hneq (by
          simpa only [unflatten_flatten] using (matches_flatten e z' _).mp hmc)

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.Assembly
section
namespace DoubleCritical.PrivateCover

variable {K U : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] [Fintype K] [Fintype U] [DecidableEq K]

theorem lemma31_from_field (j : ℕ) (hj : 3≤j)
    (hKdim : Module.finrank (ZMod 2) K=j)
    (hKcard : Fintype.card K=2^j)
    (hCube : Function.Bijective (fun x:K=>x^3))
    (hlo : 2^j/2≤Fintype.card U) (hhi : Fintype.card U≤2^j) :
    Lemma31Conclusion j U := by
  classical
  have hEven : 2∣2^j := dvd_pow (dvd_refl 2) (by omega)
  have hmod : 2^j % 2=0 := Nat.dvd_iff_mod_eq_zero.mp hEven
  have hqpos : 0<2^j := pow_pos (by decide) _
  have hmq : Fintype.card U≤Fintype.card K := hKcard.symm ▸ hhi
  have hq : Fintype.card K≤2*Fintype.card U := by rw [hKcard];omega
  have hm : 0<Fintype.card U := by rw [hKcard] at hq; omega
  let g := groupFibers K U hm
  have hg : Function.Surjective g := groupFibers_surjective K U hm hmq
  have hfib := groupFibers_single_or_pair K U hm hmq hq
  let report := groupedCarrier hCube g
  have hsurj : Function.Surjective report := groupedCarrier_surjective hCube g hg
  have hdim : Module.finrank (ZMod 2) (K×K)=2*j := by
    rw [Module.finrank_prod,hKdim]
    omega
  obtain ⟨D,hDcard,hD⟩ := affine_blocking_set (V:=K×K) j hj hdim
  let I := DirectionIndex D
  let d := directionVector D
  have hspan : Submodule.span (ZMod 2) (Set.range d)=⊤ :=
    directions_span_top D hD
  have hgeo : GeometricReporting d report := by
    intro a b hab
    obtain ⟨C,hC,hA,hcov,hpriv⟩ := grouped_affine_private_cover hCube g hg hfib a b hab
    refine ⟨C,?_,hcov,hpriv⟩
    intro F hF
    obtain ⟨p,hp,_,_⟩ := hpriv F hF
    obtain ⟨W,hW,hEq⟩ := twoEquationRegion_coset (hA F hF) hp
    exact ⟨W,p,hEq,freeDirections_span_codim_two D hD W hW⟩
  let n := 2 * Fintype.card I
  have hnpos : 0<n := by
    by_contra h
    have h0 : Fintype.card I=0 := by unfold n at h;omega
    have he : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    have hrange : Set.range d=∅ := Set.range_eq_empty_iff.mpr he
    rw [hrange,Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  have hnbound : n≤96*j := direction_index_bit_bound D j hDcard
  have hcard : Fintype.card (I×Bool)=n := by
    rw [Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_comm _ _
  let e : Fin n≃I×Bool := (Fintype.equivFinOfCardEq hcard).symm
  let ρ : TwinWord I→U := fun w=>report (doubleBitSum d w)
  have hρ : TwinReportingProperties ρ := twin_reporting_lift d report hspan hsurj hgeo
  exact ⟨n,hnpos,hnbound,(fun w=>ρ (unflattenWord e w)),
    reporting_relabel e ρ hρ⟩

end DoubleCritical.PrivateCover
end

-- DoubleCritical.PrivateCover.NarrowField
section
namespace DoubleCritical.PrivateCover.Narrow
open Polynomial

noncomputable def binaryPolynomial (j : ℕ) : (ZMod 2)[X] :=
  X^(2^j)-X

abbrev SplittingBinary (j : ℕ) := (binaryPolynomial j).SplittingField

noncomputable def binaryRootSubfield (j : ℕ) : Subfield (SplittingBinary j) where
  carrier := {x | x^(2^j)=x}
  zero_mem' := by
    change (0:SplittingBinary j)^(2^j)=0
    exact zero_pow (Nat.ne_of_gt (pow_pos (by decide) _))
  one_mem' := one_pow _; add_mem' := by
    intro x y hx hy
    change (x+y)^(2^j)=x+y
    change x^(2^j)=x at hx
    change y^(2^j)=y at hy
    rw [add_pow_char_pow,hx,hy]
  mul_mem' := by
    intro x y hx hy
    change (x*y)^(2^j)=x*y
    change x^(2^j)=x at hx
    change y^(2^j)=y at hy
    rw [mul_pow,hx,hy]
  neg_mem' := by
    intro x hx
    change (-x)^(2^j)= -x
    rw [CharTwo.neg_eq]
    exact hx
  inv_mem' := by
    intro x hx
    change (x⁻¹)^(2^j)=x⁻¹
    change x^(2^j)=x at hx
    rw [inv_pow,hx]

abbrev RootField (j : ℕ) := ↥(binaryRootSubfield j)

instance rootCharP (j : ℕ) : CharP (RootField j) 2 :=
  Subfield.charP (binaryRootSubfield j) 2

noncomputable instance rootAlgebra (j : ℕ) : Algebra (ZMod 2) (RootField j) :=
  ZMod.algebra _ 2

instance rootFiniteDimensional (j : ℕ) :
    FiniteDimensional (ZMod 2) (RootField j) := Module.Finite.of_finite

theorem binaryPolynomial_ne_zero (j : ℕ) (hj : j≠0) :
    binaryPolynomial j≠0 :=
  X_pow_sub_X_ne_zero (Nat.one_lt_pow hj (by decide))

theorem binaryPolynomial_separable (j : ℕ) (hj : j≠0) :
    (binaryPolynomial j).Separable := by
  unfold binaryPolynomial
  have h : 2∣2^j := dvd_pow (dvd_refl 2) hj
  use 1, (X^(2^j)-X-1 : (ZMod 2)[X])
  rw [← CharP.cast_eq_zero_iff (ZMod 2)[X] 2] at h
  rw [derivative_sub,derivative_X_pow,derivative_X,C_eq_natCast,h]
  ring

theorem binaryRootSet_eq (j : ℕ) (hj : j≠0) :
    (binaryPolynomial j).rootSet (SplittingBinary j) =
      (binaryRootSubfield j : Set (SplittingBinary j)) := by
  ext x
  rw [mem_rootSet_of_ne (binaryPolynomial_ne_zero j hj)]
  change aeval x (binaryPolynomial j)=0 ↔ x^(2^j)=x
  simp [binaryPolynomial,map_sub,sub_eq_zero]

theorem rootField_card (j : ℕ) (hj : j≠0) :
    Nat.card (RootField j)=2^j := by
  classical
  have hcard : Fintype.card ((binaryPolynomial j).rootSet (SplittingBinary j)) =
      (binaryPolynomial j).natDegree :=
    card_rootSet_eq_natDegree (binaryPolynomial_separable j hj)
      (SplittingField.splits (binaryPolynomial j))
  have hdeg : (binaryPolynomial j).natDegree=2^j :=
    natDegree_X_pow_sub_X (Nat.one_lt_pow hj (by decide))
  rw [← Nat.card_eq_fintype_card,binaryRootSet_eq j hj,hdeg] at hcard
  exact hcard

theorem rootField_finrank (j : ℕ) (hj : j≠0) :
    Module.finrank (ZMod 2) (RootField j)=j := by
  have h : Nat.card (RootField j)=2^Module.finrank (ZMod 2) (RootField j) := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),
      Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
  exact Nat.pow_right_injective (by decide : 1<2) (h.symm.trans (rootField_card j hj))

theorem two_pow_odd_mod_three (j : ℕ) (hj : Odd j) :
    (2^j) % 3=2 := by
  rcases hj with ⟨k,rfl⟩
  have h4 (n : ℕ) : (4^n) % 3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  calc (2^(2*k+1)) % 3=(4^k*2) % 3 := by
         rw [pow_add,pow_mul,pow_one,show (2 : ℕ)^2 = 4 by decide]
       _=2 := by rw [Nat.mul_mod,h4]

theorem odd_cube_coprime (j : ℕ) (hj : Odd j) :
    (2^j-1).Coprime 3 := by
  have hm := two_pow_odd_mod_three j hj
  have hp : 0<2^j := pow_pos (by decide) _
  apply Nat.Coprime.symm
  apply (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
  intro hd
  have hz := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

theorem cube_bijective (j : ℕ) (hj : Odd j) (hj0 : j≠0) :
    Function.Bijective (fun x : RootField j => x^3) := by
  have hu : (Nat.card (RootField j)ˣ).Coprime 3 := by
    rw [Nat.card_units,rootField_card j hj0]
    exact odd_cube_coprime j hj
  have hp : Function.Bijective (fun x : (RootField j)ˣ => x^3) :=
    Nat.Coprime.pow_left_bijective hu
  apply Function.Injective.bijective_of_finite
  intro x y h
  by_cases hx : x=0
  · subst x
    have hy : y^3=0 := by simpa using h.symm
    exact (eq_zero_of_pow_eq_zero hy).symm
  by_cases hy : y=0
  · subst y
    have hx3 : x^3=0 := by
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using h
    exact (hx (eq_zero_of_pow_eq_zero hx3)).elim
  have he : (Units.mk0 x hx)^3=(Units.mk0 y hy)^3 := by
    apply Units.ext
    simpa using h
  exact congrArg Units.val (hp.1 he)

end DoubleCritical.PrivateCover.Narrow
end

