import Mathlib.Data.Set.Card
import Conjectures.TriangleLogSaving.Rq10.Pages
import Conjectures.TriangleLogSaving.Rq07.Core

/- SPDX-License-Identifier: Apache-2.0
   Certificates use the choice representation and public row lemmas of Rq10. -/
noncomputable section
namespace Seven
open Finset JR11Code JG11 RQTenPub RQTenRefine RQTenData
open scoped Classical

def onSide (s : Bool) (r : ℕ) := ((if s then 0x1f7f6dbffffbedfdfff else 0x1fbcfbdfff7fbefbfff) : ℕ).testBit r

def indexOf (x : ℕ) := unpack 0x325a31305a2f2e5b2d2c2b2a2928272659252459235b225821201f1e1d1c585b571b1a19571817165b5615565b145513121155100f0e5b540d540c0b5b0a530908530706055204035b025250014f5b515000514f5b5b4e5b4c4e494d4d5b4b4c5b4b4a495b5b484a485b445b5b4647475b4245465b455b44435b3e434141425b5b5b3e40403f5b3f5b3d5b3c3a3b3c3d5b5b3b3a5b5b3739373439385b3836365b3534355b5b5b5b33335b x

def finalist (j : ℕ) : ℕ :=
  if j = 0 then 0x7d2812775a41219a799815880706a8569359a0111e970c955e294691056b308b6c178022030a13248a7c0f7486427e858d6a08891666812084019b967f50339063409f09343ba28e73997b5fa42570a70261a17a6f69009c524c3f641b62a9388f548347875576a557724d6d75943c6568042f924a3e5d4544518c1d103d9e535c36a64337182d2b35264971589d820e2731322a233a4b4faaa3485b1a0d2e4e39606e67140b2c1f78191c else
  if j = 1 then 0x7d2812775a41219a799815880706a856935ea0111e970c9559294691056b308b6c178022030a13248a7c0f7486427e858d6a08891666812084019b967f50339063409f09343ba28e73997b5fa42570a70261a17a6f69009c524c3f641b62a9388f548347875576a557724d6d75943c6568042f924a3e5d4544518c1d103d9e535c36a64337182d2b35264971589d820e2731322a233a4b4faaa3485b1a0d2e4e39606e67140b2c1f78191c else
  if j = 2 then 0x7d2812a05a41059a7996170977228d1e9329851180970c305e2146916a6b958b6c980f66035013598a7c0a7486a87e9b42630889163481208401569f7f88339099401507063ba28e73a47b5f242570a70261a17a6f69009c524c3f641b62a9388f54a547875576835772456d75943c6568042f924a3e5d4d44518c1d103d9e535c36a63743182d2b352649715832820e27319d2a233a4b4faaa3480d1a5b2e4e39606e67140b2c1f78191c else
  if j = 3 then 0x7d2812175a41249a1396980977228d1e9329851180970c30617946916a6b958b6c070f6603505e598a7c0a7486a87ea006630889163481018420569f7f8833909940159b423ba28e73a47b5f212570a70205a17a6f69009c524c3f641b62a9388f54a547875576835772456d75923c6568042f944a3e5d4d44518c1d103d9e535c36a63743182d2b352649715832820e27319d2a233a4b4faaa3480d1a5b2e4e39606e67140b2c1f78191c else
  if j = 4 then 0x7d2812175a41249a1396980977228d1e9329851180970c305e7946916a6b958b6c070f66035061598a7c0a7486a87ea006630889163481018420569f7f8833909940159b423ba28e73a47b5f212570a70205a17a6f69009c524c3f641b62a9388f54a547875576835772456d75923c6568042f944a3e5d4d44518c1d103d9e535c36a63743182d2b352649715832820e27319d2a233a4b4faaa3480d1a5b2e4e39606e67140b2c1f78191c else
  if j = 5 then 0x7d2812175a41059a1396980977228d1e9329851180970c30a47946916a6b958b6c070f6603505e598a7c0a7486a87ea006630889163481018420569f7f8833909940159b423ba28e73247b5f212570a70261a17a6f69009c524c3f641b62a9388f54a547875576835772456d75923c6568042f944a3e5d4d44518c1d103d9e535c36a63743182d2b352649715832820e27319d2a233a4b4faaa3480d1a5b2e4e39606e67140b2c1f78191c else
  if j = 6 then 0x7d2812175a41249a1396980977228d1e9329851180970c30057946916a6b958b6c070f6603505e598a7c0a7486a87ea006630889163481018420569f7f8833909940159b423ba28e73a47b5f212570a70261a17a6f69009c524c3f641b62a9388f54a547875576835772456d75923c6568042f944a3e5d4d44518c1d103d9e535c36a63743182d2b352649715832820e27319d2a233a4b4faaa3480d1a5b2e4e39606e67140b2c1f78191c else
  0


def team (j : ℕ) : ℕ → ℕ := q ∘ unpack (finalist j)
def hits (j : ℕ) := tSet.filter fun i => cheap (finalist j) i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma rowsTable :
    (∀ r ∈ range 51, rowNo code r < 73 ∧ onSide false (rowNo code r) = true ∧
      ∀ i ∈ [number.get (rowNo code r),nested.get (rowNo code r),third.get (rowNo code r)],
        i < 175 ∧ i ∈ bSet) ∧
    (pool.map Prod.fst).Nodup ∧ tSet.card = 17 ∧
    (∀ p ∈ pool, p.1 ∈ tSet ∧ p.2 < 73 ∧ onSide false p.2 = true ∧
      ∀ i ∈ [number.get p.2,nested.get p.2,third.get p.2],
        i < 175 ∧ (i ∈ bSet ∨ i = p.1)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma indexTable :
    (∀ x ∈ D, x ∈ centers ∨ (indexOf x < 91 ∧ x ∈ piece (indexOf x))) ∧
    (∀ i ∈ range 91, ∀ a ∈ xlist i, a < 971 ∧ xindex.get a = i) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
lemma lastTable : ∀ j ∈ range 7,
    (∀ x ∈ centers, baseline.get x = unpack (finalist j) x) ∧
    (∀ i ∈ range 91, ∀ a ∈ xlist i, (without j).testBit a = false →
      ∀ y ∈ piece i, readChoice a y = unpack (finalist j) y) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
lemma existence : ∀ j ∈ range 7,
    certified (finalist j) false = true ∧ twist fzero (team j) ∧
    (∀ i ∈ bSet, cheap (finalist j) i = true) ∧ (hits j).card = 9 ∧ team j 114 = 15187 := by
  unfold twist
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma apart : ∀ j ∈ range 7, ∀ k ∈ range 7,
    team j 94 = team k 94 → team j 146 = team k 146 → j = k := by
  decide +kernel

end Seven
end

noncomputable section
namespace Seven
open Finset JR11Code JG11 RQTenPub RQTenRefine RQTenData
open scoped Classical

def ValidExams := ∀ r : ℕ, r < 73 → onSide false r = true → exam false r = true

variable {σ : ℕ → ℕ} {J : Finset ℕ}

lemma selected (l : List (ℕ × ℕ)) (k : ℕ) : List.Sublist (chosenRows l k) l := by
  induction l generalizing k with
  | nil => exact List.Sublist.slnil
  | cons p l ih =>
    rw [chosenRows]
    split
    · exact List.Sublist.cons_cons p (ih _)
    exact List.Sublist.cons p (ih _)

lemma meets (hj : J ⊆ tSet) (nine : 9 ≤ J.card) {l : List (ℕ × ℕ)}
    (sl : List.Sublist l pool) (long : 9 ≤ l.length) : ∃ p ∈ l, p.1 ∈ J := by
  by_contra missing
  have sub : (l.map Prod.fst).toFinset ⊆ tSet \ J := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact mem_sdiff.mpr ⟨(rowsTable.2.2.2 p (sl.subset hp)).1,
      fun h => missing ⟨p,hp,h⟩⟩
  have nd := rowsTable.2.1.sublist (sl.map Prod.fst)
  have h := card_le_card sub
  rw [List.toFinset_card_of_nodup nd,List.length_map,card_sdiff_of_subset hj,rowsTable.2.2.1] at h
  omega

lemma maskMember (P : ℕ → Prop) {p : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : free P (masksOf l)) (hp : p ∈ l) : free P (rows.get p.2) := by
  intro i hi
  have hv := h i hi
  clear h
  induction l with
  | nil => cases hp
  | cons a l ih =>
    change (rows.get a.2 ||| masksOf l).testBit i = false at hv
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at hv
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hv.1
    apply ih <;> first | exact hv.2 | exact hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma named (hx : Cover σ xlist) (hl : Law σ) (j : ℕ) (hj : j ∈ range 7)
    (h : free (allowed σ) (without j)) : ∀ x ∈ D, σ x = unpack (finalist j) x := by
  intro x dx
  rcases indexTable.1 x dx with hc|⟨bound,mem⟩
  · exact (hl.fixed x hc).trans ((lastTable j hj).1 x hc)
  obtain ⟨a,ha,ca⟩ := hx _ bound
  obtain ⟨lim,ix⟩ := indexTable.2 _ (mem_range.mpr bound) a ha
  have z := h a (mkBase lim ca).1
  have he := hl.image a lim ca
  rw [ix] at he
  exact (he x mem).trans ((lastTable j hj).2 _ (mem_range.mpr bound) a ha z x mem)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem identify (ok : ValidExams) (finished : Cleared machine 0)
    (hp : Legal σ) (hx : Cover σ xlist) (hl : Law σ)
    (hj : J ⊆ tSet) (nine : 9 ≤ J.card)
    (cost : ∀ i ∈ bSet ∪ J, i < 175 → RQTenNeed.price (rotate false ∘ σ) i ≤ 73) :
    ∃ j ∈ range 7, ∀ x ∈ D, σ x = unpack (finalist j) x := by
  by_contra noneFound
  have baseOK : Consistent (frame code) (allowed σ) := by
    apply consistent hp hx
    intro r hr
    obtain ⟨bd,on,good⟩ := rowsTable.1 r (mem_range.mpr hr)
    refine ⟨bd,woven_of false hp hx hl bd (ok _ bd on) ?_⟩
    intro i hi
    exact cost i (mem_union_left _ (good i hi).2) (good i hi).1
  apply RQTenRefine.root finished (P := allowed σ)
  refine ⟨?_,baseOK.dichotomy⟩
  intro k
  change ¬free (allowed σ) (exitMask k)
  unfold exitMask
  split
  · exact baseOK.goals k
  split
  · intro h
    have b : k - 3000 ∈ range 7 := mem_range.mpr (by omega)
    exact noneFound ⟨_,b,named hx hl _ b h⟩
  change ¬free (allowed σ) (if 9 ≤ (chosenRows pool (k-4000)).length then
    masksOf (chosenRows pool (k-4000)) else (frame code).goal 0)
  split
  · rename_i long
    obtain ⟨p,hp',pj⟩ := meets hj nine (selected pool (k-4000)) long
    obtain ⟨_,bd,on,good⟩ := rowsTable.2.2.2 p ((selected pool (k-4000)).subset hp')
    have hw : Woven σ p.2 := by
      apply woven_of false hp hx hl bd (ok _ bd on)
      intro i hi
      apply cost i _ (good i hi).1
      rcases (good i hi).2 with ib|ip
      · exact mem_union_left _ ib
      exact mem_union_right _ (ip.symm ▸ pj)
    exact fun h => liveRow bd hw (maskMember _ h hp')
  exact baseOK.goals 0

end Seven
end

/- SPDX-License-Identifier: Apache-2.0
   Strengthen RQTenData.lower by keeping the image of each labelled point. -/
noncomputable section
namespace Seven
open Finset JR11Code JG11 RQTenRefine RQTenData
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma readWithImage (s : Bool) {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn (sourceF s) g) (hs : RQTenPub.short g J) :
    ∃ σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      (∀ x ∈ D, q ((rotate s ∘ σ) x) = g x) ∧
      ∀ i ∈ J, i < 175 → RQTenNeed.price (rotate s ∘ σ) i ≤ 73 := by
  obtain ⟨m,⟨⟨im,inj⟩,valid,_⟩,small⟩ := hs
  have ex (x) : ∃ y, x ∈ D → y ∈ D ∧ q y = g x := by
    by_cases hx : x ∈ D
    · have hg : g x ∈ D.image q := by rw [imageQ,← im]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := mem_image.mp hg
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose raw hq using ex
  have hd (x) (hx : x ∈ D) : raw x ∈ D := (hq x hx).1
  have hi : Set.InjOn (q ∘ raw) (↑D : Set ℕ) := by
    intro x hx y hy he
    exact inj hx hy ((hq x hx).2.symm.trans (he.trans (hq y hy).2))

  let σ := rotate s ∘ raw
  have hd' (x) (hx : x ∈ D) : σ x ∈ D := (rotate_ok s _ (hd _ hx)).1
  have er : rotate s ∘ σ = raw := funext (fun x => twice s (raw x))
  have hp : Legal σ := by
    intro x hx y hy he
    have hx' : raw x = raw y := by
      have hh : (rotate s ∘ σ) x = (rotate s ∘ σ) y := congrArg (rotate s) he
      rwa [er] at hh
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q hx')
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = sourceF s y) :
      σ x = baseline.get y := by
    have h := distinct (hd _ hx) (rotate_ok s _ (base_ok _ hy).1).1
      ((hq _ hx).2.trans (he.trans (source_ok s y hy).symm))
    change rotate s (raw x) = baseline.get y
    rw [h,twice]
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hm : RGTwo.atRow (q ∘ raw) m := by
    intro i h
    have hrow : (row i).image (q ∘ raw) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩

  have col := RQTenNeed.forces_color hd hi hm fun x hx he =>
    (rotate_ok s _ (hd _ hx)).2.1.symm.trans (frozen ht' x ((base_ok x hx).2.2.2 he)).1
  have colors (x) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x :=
    (rotate_ok s _ (hd _ hx)).2.1.trans (col _ hx)
  refine ⟨σ,hp,coverX ht' hp hd' colors,readLaw ht',?_,?_⟩
  · intro x hx
    rw [er]
    exact (hq x hx).2
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  rw [er]
  exact (RQTenNeed.value raw hd hi i hv.1 hv.2).trans (small i hJ)

end Seven
end

noncomputable section
namespace Seven
open Finset JR11Code JG11 RQTenPub RQTenRefine RQTenData
open scoped Classical

def reaches (g : ℕ → ℕ) (n : ℕ) := turn fzero g ∧
  ∃ J ∈ T.powerset, n ≤ J.card ∧ short g (B ∪ J)
def recordOf (g : ℕ → ℕ) := D.image (fun x => (x,g x))
def report (j : ℕ) := recordOf (team j)
def winners := {p : Finset (ℕ × ℕ) | ∃ g : ℕ → ℕ, reaches g 9 ∧ p = recordOf g}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma cost_eq {σ τ : ℕ → ℕ} {i : ℕ} (eq : ∀ x ∈ D, τ x = σ x) :
    price τ i = price σ i := by
  have e : RQTenNeed.valTag τ (RQTenNeed.cells i) = RQTenNeed.valTag σ (RQTenNeed.cells i) :=
    tag_congr fun x hx => eq x (by
      have h := List.mem_toFinset.mpr hx
      rw [RQTenNeed.cells_eq] at h
      exact (mem_filter.mp h).1)
  change RQTenNeed.price τ i = RQTenNeed.price σ i
  rw [RQTenNeed.price,RQTenNeed.price,e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma qualify (j : ℕ) (hj : j ∈ range 7) : reaches (team j) 9 := by
  obtain ⟨cert,spin,light,size,_⟩ := existence j hj
  refine ⟨(turn_iff _ _).mpr spin, hits j, ?_,size.ge,?_⟩
  · rw [trio_eq]
    exact mem_powerset.mpr (filter_subset _ _)
  rw [cheap_eq]
  apply witness cert
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact light i h
  exact (mem_filter.mp h).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma classify (ok : ValidExams) (finished : Cleared machine 0)
    {g : ℕ → ℕ} {n : ℕ} (hn : 9 ≤ n) (h : reaches g n) :
    n ≤ 9 ∧ ∃ j ∈ range 7, ∀ x ∈ D, g x = team j x := by
  obtain ⟨ht,J,hj,big,hs⟩ := h
  rw [trio_eq,mem_powerset] at hj
  rw [cheap_eq] at hs
  obtain ⟨σ,hp,hx,hl,lifted,cost⟩ := readWithImage false ht hs
  obtain ⟨j,jr,eq⟩ := identify ok finished hp hx hl hj (hn.trans big) cost
  have sub : J ⊆ hits j := by
    intro i hi
    refine mem_filter.mpr ⟨hj hi,(cheap_spec _ _).mpr ?_⟩
    have bound : i < 175 := by
      have it := hj hi
      rw [← trio_eq] at it
      exact mem_range.mp (mem_filter.mp it).1
    have hcost : price σ i ≤ 73 := cost i (mem_union_right _ hi) bound
    rw [← cost_eq (i := i) eq]
    exact hcost
  refine ⟨big.trans ((card_le_card sub).trans (existence j jr).2.2.2.1.le),j,jr,?_⟩
  intro x hx'
  exact (lifted x hx').symm.trans (congrArg q (eq x hx'))

lemma readBack {f g : ℕ → ℕ} (e : recordOf f = recordOf g)
    (x : ℕ) (hx : x ∈ D) : f x = g x := by
  have hm : (x,f x) ∈ recordOf g := e ▸ mem_image_of_mem (fun y => (y,f y)) hx
  obtain ⟨y,_,hy⟩ := mem_image.mp hm
  have eq : y = x := congrArg Prod.fst hy
  subst y
  exact (congrArg Prod.snd hy).symm

lemma distinctReports : Set.InjOn report (↑(range 7) : Set ℕ) := by
  intro j hj k hk eq
  have e : recordOf (team j) = recordOf (team k) := eq
  exact apart j hj k hk (readBack e 94 (by decide)) (readBack e 146 (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem answer (ok : ValidExams) (finished : Cleared machine 0) :
    winners.ncard = 7 ∧ (∀ g : ℕ → ℕ, reaches g 9 → g 114 = 15187) ∧
    ¬ ∃ g : ℕ → ℕ, reaches g 10 := by
  have all : winners = (↑((range 7).image report) : Set (Finset (ℕ × ℕ))) := by
    ext p
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨j,hj,eq⟩ := (classify ok finished le_rfl hg).2
      exact mem_image.mpr ⟨j,hj,image_congr (fun x hx =>
        congrArg (fun y => (x,y)) (eq x hx).symm)⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨team j,qualify j hj,rfl⟩
  refine ⟨?_,?_,?_⟩
  · rw [all,Set.ncard_coe_finset,card_image_of_injOn distinctReports,card_range]
  · intro g hg
    obtain ⟨j,hj,eq⟩ := (classify ok finished le_rfl hg).2
    exact (eq 114 (by decide)).trans (existence j hj).2.2.2.2
  rintro ⟨g,hg⟩
  exact (by decide : ¬(10 ≤ 9)) (classify ok finished (by decide) hg).1

end Seven
end

