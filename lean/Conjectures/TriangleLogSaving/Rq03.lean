import Conjectures.TriangleLogSaving.Rq06.Pages

/- SPDX-License-Identifier: Apache-2.0
   RQ03 shares the verified path table and the slice argument with RQ06.
   The two designated rows meet the free vertices only at vertex 114. -/
noncomputable section
namespace RQThree
open Finset JR11Code RQSix RQSixData
open JG11 (row tag ker)

def init : ℕ := 0xa85a90a028a4a29a999f9b98968d7d899391881185978e6c84796b6a6366038a7c8077467456615e869550308b427e1e34590817221681204101150f7f0a401229330907067b242173133b5f0c7a70a70205a1256f694d9c524547641b51a9388f54a53f875576835772a66d753d653c689e3e10362f5d8c44494c1d949204535c4a004f482b1a1835436282589d71372d31322a233aaa264ba30e5b270d4e2e39676e60140b2c1f78191c
def sub11 : ℕ := 0xa85a90a028a4a29a999f9b98968d7d899391881185978e6c84796b6a6366038a7c8077467456615e869550308b427e1e34590817221681202101150f7f0a401229330907067b244173133b5f0c7a70a70205a1256f694d9c524547641b51a9388f54a53f875576835772a66d753d653c689e3e10362f5d8c44494c1d949204535c4a004f482b1a1835436282589d71372d31322a233aaa264ba30e5b270d4e2e39676e60140b2c1f78191c
def changes : Finset ℕ := {0xa85a90a028a4a29a999f9b98968d7d899391881185978e6c84796b6a6366038a7c8077467456615e869550308b427e1e34590817221681200c01150f7f0a401229330907067b242173133b5f417a70a70205a1256f694d9c524547641b51a9388f54a53f875576835772a66d753d653c689e3e10362f5d8c44494c1d949204535c4a004f482b1a1835436282589d71372d31322a233aaa264ba30e5b270d4e2e39676e60140b2c1f78191c,0xa85a90a028a4a29a999f9b98968d7d899391881185978e6c84796b6a6366038a7c8077467456615e869550308b427e1e34410817221681205901150f7f0a401229330907067b242173133b5f0c7a70a70205a1256f694d9c524547641b51a9388f54a53f875576835772a66d753d653c689e3e10362f5d8c44494c1d949204535c4a004f482b1a1835436282589d71372d31322a233aaa264ba30e5b270d4e2e39676e60140b2c1f78191c,0xa85a90a028a4419a999f9b98968d7d899391881185978e6c84796b6a6366038a7c8077467456615e869550308b427e1e3459081722168120a201150f7f0a401229330907067b242173133b5f0c7a70a70205a1256f694d9c524547641b51a9388f54a53f875576835772a66d753d653c689e3e10362f5d8c44494c1d949204535c4a004f482b1a1835436282589d71372d31322a233aaa264ba30e5b270d4e2e39676e60140b2c1f78191c}
def mate := unpack 0xaaa6a8a7a9a5a4a3a2a1a09f9e9d9c9b9799989a9695948c9291908f8e8d938b868988878a858483827f80817e7d787b7a797c77767574717273706f6e6d696b6a6c6867666064636261655a5e575c585f595b5d565551534b54474e4f4d49524a4c4350464542484441333f3e373b3c3a2c353d363834402f3128322d2e392b2a29302627232425221b201c17181f211a191d1e161512101408130d0e0f0b0c0a07110906050403010200
def fw := unpack 0x6b6a696867666564636261605f5e5b5a59585d5c57565554535251504f4e4d4c4b4a45443d3c494843422b2a3f3e33323b3a393837363534474641402f2e2d2c3130292827262524232221201f1e1d1c00000000000000000000000000000000000000000000000000000000
def bw := unpack 0x6b6a696867666564636261605f5e59585d5c5b5a57565554535251504f4e4d4c4b4a454433324948434231303f3e47463b3a3938373635343d3c2b2a2f2e2d2c4140292827262524232221201f1e1d1c00000000000000000000000000000000000000000000000000000000
def yset : Finset ℕ := {5,12,19,33,36,41,65,89,94,97,99,106,121,132,142,145,153,162,164}
def v := unpack init
def f := q ∘ v
def basket := eSet ∪ {1,169}
def edges (a : ℕ → ℕ) := eSet.image fun i => (row i).image a
def agree (a b : ℕ → ℕ) := ∀ x ∈ uSet, a x = b x
def opts (a : ℕ → ℕ) (x : ℕ) : Finset ℕ := {a x,a (mate x)}
def bill (l : List ℕ) :=
  let w := l.foldr (fun x n => packedTag x ^^^ n) 0
  min (weight w) (weight (w ^^^ ker))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma initial : certified init false = true ∧
    (∀ i ∈ basket, cheap init i = true) ∧
    certified sub11 false = true ∧ (∀ i ∈ insert 11 basket, cheap sub11 i = true) ∧
    (∀ x ∈ uSet, v x = unpack sub11 x) := by
  rw [basket]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma pathIndex : (∀ i ∈ eSet, fw i ∈ eSet ∧ (row i).image v = (row (fw i)).image baseline.get) ∧
    (∀ i ∈ eSet, bw i ∈ eSet ∧ (row i).image baseline.get = (row (bw i)).image v) := by
  rw [full]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma table : (∀ c ∈ centers, mate (lhs.get c) = rhs.get c ∧ mate (rhs.get c) = lhs.get c) ∧
    (∀ x ∈ uSet, mate x ∈ uSet ∧ RGTwo.code (mate x) = RGTwo.code x) ∧
    (∀ x ∈ D, RGTwo.code x = RGTwo.code 114 → x ∉ uSet.image v → x ∈ yset) ∧
    114 ∉ uSet ∧ 114 ∈ D ∧ 27 ∈ uSet ∧ 40 ∈ uSet := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma extendChoices : (∀ b ∈ changes, certified b false = true ∧ ∀ x ∈ uSet, unpack b x = v x) ∧
    (∀ a ∈ opts v 27, ∀ b ∈ opts v 40, ∃ m ∈ changes, bill [a,b,unpack m 114] ≤ 73) ∧
    (∃ m ∈ changes, cheap m 132 = true ∧ cheap m 1 = true ∧ cheap m 169 = true ∧
       ∀ i ∈ eSet, cheap m i = true) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma noJoint : ∀ a ∈ opts v 27, ∀ b ∈ opts v 40, ∀ y ∈ yset, bill [a,b,y] ≤ 73 →
    ∀ l ∈ opts v 25, ∀ m ∈ opts v 31, ∀ n ∈ opts v 36,
    ∀ o ∈ opts v 54, ∀ p ∈ opts v 62, ∀ t ∈ opts v 66,
    ∀ u ∈ opts v 74, ∀ w ∈ opts v 78, ∀ h ∈ opts v 126, ∀ k ∈ opts v 129,
    73 < bill [l,a,m,n,b,o,p,t,u,w,y,h,k] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma small : ∀ x ∈ ({25,31,36,54,62,66,74,78,126,129} : Finset ℕ), x ∈ uSet := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma ends_ok : ∀ i ∈ eSet, i ∈ range 175 ∧ row i ⊆ uSet := by
  rw [full]
  decide +kernel

end RQThree
end

/- The orbit calculation and the use of parity slices here follow
   RQSixData.lower and RQSixData.frozen. -/
noncomputable section
namespace RQThree
open Finset JR11Code RQSix RQSixData
open JG11 (row tag ker)
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma usub : uSet ⊆ D := included

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma refE : edges f = edges fzero := by
  have trans (i : ℕ) : (row i).image fzero = ((row i).image baseline.get).image q := by
    rw [image_image]
    exact image_congr fun _ hx => (base_ok _ (mem_filter.mp hx).1).2.1.symm
  apply Subset.antisymm
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨a,b⟩ := pathIndex.1 i hi
    exact mem_image.mpr ⟨fw i,a,by rw [trans,← b,image_image]; rfl⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨a,b⟩ := pathIndex.2 i hi
    exact mem_image.mpr ⟨bw i,a,by rw [trans,b,image_image]; rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma deal : ∀ i ∈ ({11,132} : Finset ℕ), ∃ g, agree f g ∧ short g (insert i basket) := by
  intro i hi
  rcases mem_insert.mp hi with e|e
  · subst i
    obtain ⟨_,_,a,b,h⟩ := initial
    exact ⟨q ∘ unpack sub11,fun x hx => congrArg q (h x hx),witness a b⟩
  have eq := mem_singleton.mp e
  subst i
  obtain ⟨m,hm,vc,vc1,vc2,ve⟩ := extendChoices.2.2
  obtain ⟨c,t⟩ := extendChoices.1 m hm
  refine ⟨q ∘ unpack m,fun x hx => congrArg q (t x hx).symm,witness c ?_⟩
  intro i h
  simp only [basket,mem_insert,mem_union,mem_singleton] at h
  rcases h with rfl|(h|rfl|rfl)
  · exact vc
  · exact ve _ h
  · exact vc1
  · exact vc2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma keep {a σ : ℕ → ℕ} (ht : twist a σ) (x : ℕ) (hx : x ∈ uSet) :
    σ x ∈ opts a x := by
  let c := owner.get x
  have r : c ∈ centers ∧ (x = c ∨ x = lhs.get c ∨ x = rhs.get c) := owner_ok x hx
  obtain ⟨cc,sw⟩ := ht c r.1
  obtain ⟨l,m⟩ := table.1 c r.1
  rcases r.2 with e|e|e
  · rw [e,cc]; exact mem_insert_self _ _
  · rw [e,opts,l]
    exact mem_insert.mpr (sw.imp And.left fun t => mem_singleton.mpr t.1)
  rw [e,opts,m]
  exact mem_insert.mpr (sw.imp And.right fun t => mem_singleton.mpr t.2)

structure Chart (g σ : ℕ → ℕ) (J : Finset ℕ) : Prop where
  perm : D.image σ = D
  lift : ∀ x ∈ D, q (σ x) = g x
  showU : ∀ x ∈ uSet, σ x ∈ opts v x
  same : uSet.image σ = uSet.image v
  col : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x
  fees : ∀ i ∈ J, i ∈ range 175 → price σ i ≤ 73

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma readChart {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn f g) (hs : short g J) :
    ∃ σ, Chart g σ J := by
  obtain ⟨m,⟨⟨im,inj⟩,valid,_⟩,small⟩ := hs
  have ex (x) : ∃ y, x ∈ D → y ∈ D ∧ q y = g x := by
    by_cases hx : x ∈ D
    · have hg : g x ∈ D.image q := by rw [imageQ,← im]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := mem_image.mp hg
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose σ hq using ex
  have hd (x) (hx : x ∈ D) : σ x ∈ D := (hq x hx).1
  have hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ) := by
    intro x hx y hy he
    exact inj hx hy ((hq x hx).2.symm.trans (he.trans (hq y hy).2))
  have one : Set.InjOn σ (↑D : Set ℕ) := by
    intro x hx y hy e
    exact hi hx hy (congrArg q e)
  have perm : D.image σ = D := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn one).symm.le
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hd _ hx
  have hv := of_decide_eq_true initial.1
  have pv : D.image v = D := covers hv.1
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = f y) : σ x = v y :=
    distinct (hd _ hx) (moved pv hy) ((hq _ hx).2.trans he)
  have ht' : twist v σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hu : uSet.image σ = uSet.image v := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rcases mem_insert.mp (keep ht' x hx) with e|e
      · exact e.symm ▸ mem_image_of_mem v hx
      · exact (mem_singleton.mp e).symm ▸ mem_image_of_mem v (table.2.1 x hx).1
    rw [card_image_of_injOn (show Set.InjOn σ (↑uSet : Set ℕ) from one.mono usub)]
    exact card_image_le
  have hm : RGTwo.atRow (q ∘ σ) m := by
    intro i h
    have hrow : (row i).image (q ∘ σ) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩
  refine ⟨σ,perm,fun x hx => (hq x hx).2,keep ht',hu,?_,?_⟩
  · apply RQSixNeed.forces_color hd hi hm
    intro x hx he
    have xu : x ∈ uSet := (base_ok x hx).2.2.2 he
    rcases mem_insert.mp (keep ht' x xu) with e|e
    · rw [e]; exact hv.2 x hx
    rw [mem_singleton.mp e]
    obtain ⟨h1,h2⟩ := table.2.1 x xu
    exact (show RGTwo.code (v (mate x)) = RGTwo.code (mate x) from hv.2 _ (usub h1)).trans h2
  intro i hJ hi'
  have hh := hm i hi'
  exact (RQSixNeed.value σ hd hi i hh.1 hh.2).trans (small i hJ)

end RQThree
end

noncomputable section
namespace RQThree
open Finset JR11Code RQSix RQSixData
open JG11 (row tag ker)
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma early (σ : ℕ → ℕ) : price σ 132 = bill [σ 27,σ 40,σ 114] := by
  have h : quick 132 = [27,40,114] := by decide +kernel
  rw [fast_eq]
  simp only [fastPrice,codeList,h,bill,List.foldr_cons,List.foldr_nil,weight_eq,tag_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma long (σ : ℕ → ℕ) : price σ 11 = bill [σ 25,σ 27,σ 31,σ 36,σ 40,σ 54,σ 62,
    σ 66,σ 74,σ 78,σ 114,σ 126,σ 129] := by
  have h : quick 11 = [25,27,31,36,40,54,62,66,74,78,114,126,129] := by decide +kernel
  rw [fast_eq]
  simp only [fastPrice,codeList,h,bill,List.foldr_cons,List.foldr_nil,weight_eq,tag_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma hit {σ τ : ℕ → ℕ} {i : ℕ} (eq : ∀ x ∈ row i, τ x = σ x) :
    price τ i = price σ i := by
  have e : RQSixNeed.valTag τ (RQSixNeed.cells i) = RQSixNeed.valTag σ (RQSixNeed.cells i) :=
    tag_congr fun _ hx => eq _ (by rw [← RQSixNeed.cells_eq]; exact List.mem_toFinset.mpr hx)
  change RQSixNeed.price τ i = RQSixNeed.price σ i
  rw [RQSixNeed.price,RQSixNeed.price,e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma extend (g : ℕ → ℕ) (ht : turn f g) (hs : short g eSet) :
    ∃ h : ℕ → ℕ, agree g h ∧ short h (insert 132 eSet) := by
  obtain ⟨σ,t⟩ := readChart ht hs
  obtain ⟨_,_,_,out,_,x27,x40⟩ := table
  obtain ⟨m,hm,b⟩ := extendChoices.2.1 _ (t.showU _ x27) _ (t.showU _ x40)
  obtain ⟨hc,mm⟩ := extendChoices.1 m hm
  have hm' := of_decide_eq_true hc
  have mp : D.image (unpack m) = D := covers hm'.1
  let τ := fun x => if x ∈ uSet then σ x else unpack m x
  have hold (x : ℕ) (hx : x ∈ uSet) : τ x = σ x := ite_eq_left hx
  have alt (x : ℕ) (hx : x ∉ uSet) : τ x = unpack m x := ite_eq_right hx
  have tp : D.image τ = D := by
    have du : uSet ∪ (D \ uSet) = D := union_sdiff_of_subset usub
    have e : (D \ uSet).image τ = (D \ uSet).image (unpack m) :=
      image_congr fun x hx => alt x (mem_sdiff.mp hx).2
    calc
      D.image τ = uSet.image τ ∪ (D \ uSet).image τ := by rw [← image_union,du]
      _ = uSet.image (unpack m) ∪ (D \ uSet).image (unpack m) := by
        rw [image_congr hold,t.same,e,image_congr mm]
      _ = D := by rw [← image_union,du,mp]
  have col (x : ℕ) (hx : x ∈ D) : RGTwo.code (τ x) = RGTwo.code x := by
    by_cases xu : x ∈ uSet
    · rw [hold x xu]; exact t.col x hx
    rw [alt x xu]; exact hm'.2 x hx
  refine ⟨q ∘ τ,?_,short_of tp col _ ?_⟩
  · intro x hx
    rw [Function.comp_apply,hold x hx,t.lift _ (usub hx)]
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · rw [early,hold 27 x27,hold 40 x40,alt 114 out]
    exact b
  rw [hit (τ := τ) (σ := σ) (i := i) (fun x hx => hold x ((ends_ok i h).2 hx))]
  exact t.fees i h (ends_ok i h).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma block : ¬ ∃ g : ℕ → ℕ, turn f g ∧ short g (eSet ∪ {11,132}) := by
  rintro ⟨g,ht,hs⟩
  obtain ⟨σ,t⟩ := readChart ht hs
  obtain ⟨_,_,choices,out,dx,x27,x40⟩ := table
  have ny : σ 114 ∉ uSet.image v := by
    rw [← t.same]
    intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact out ((perm_inj t.perm (usub hx) dx e) ▸ hx)
  have cy := choices (σ 114) (moved t.perm dx) (t.col 114 dx) ny
  have a := t.fees 132 (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) (by decide)
  have b := t.fees 11 (mem_union_right _ (mem_insert_self _ _)) (by decide)
  rw [early] at a
  rw [long] at b
  have bad := noJoint _ (t.showU _ x27) _ (t.showU _ x40) _ cy a
  exact (not_le_of_gt (bad
    _ (t.showU 25 (small 25 (by decide))) _ (t.showU 31 (small 31 (by decide)))
    _ (t.showU 36 (small 36 (by decide))) _ (t.showU 54 (small 54 (by decide)))
    _ (t.showU 62 (small 62 (by decide))) _ (t.showU 66 (small 66 (by decide)))
    _ (t.showU 74 (small 74 (by decide))) _ (t.showU 78 (small 78 (by decide)))
    _ (t.showU 126 (small 126 (by decide))) _ (t.showU 129 (small 129 (by decide))))) b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma answer : ∃ a : ℕ → ℕ, short a (E ∪ {1,169}) ∧ E.image (fun i => (row i).image a) = E.image (fun i => (row i).image fzero) ∧
    (∀ i ∈ ({11,132} : Finset ℕ), ∃ g : ℕ → ℕ, (∀ x ∈ U, a x = g x) ∧ short g (insert i (E ∪ {1,169}))) ∧
    (∀ g : ℕ → ℕ, turn a g → short g E → ∃ h : ℕ → ℕ, (∀ x ∈ U, g x = h x) ∧ short h (insert 132 E)) ∧
    ¬ ∃ g : ℕ → ℕ, turn a g ∧ short g (E ∪ {11,132}) := by
  rw [fixed_eq,edge_eq]
  exact ⟨f,witness initial.1 initial.2.1,refE,deal,extend,block⟩

end RQThree
end

theorem Conjectures.TriangleLogSaving.Rq03 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let E := I.filter fun i => (row i).card = 2
let U := E.biUnion row
let short := fun (f : ℕ → ℕ) (J : Finset ℕ) =>
  ∃ m, valid f m ∧ ∀ i ∈ J, (m i).card ≤ 73
let packed : ℕ := 7084036123302300199217467688750299621093086587221592295488588962438471911243944494557113350746604108913251001119540558692831657928660264031627775682935576710362137279042297399664605297906912824965438716144395800827974809144090878283446425779435717489869428572225403385067485048612552874925165518356064338890273450963685193783767131644532866775058604274421049352050048876444986508785887063382924496743124690580449462670817080485087341943665266896873898030224343112123720811818786332493305436590083285316298472774978943545805766151012477471243461424118780657221649671497694857818282549415405155559789707316831340477326163259987085292216115834323263425165291908261433225629797202791408007988135045876383013073318304768713480011038188316315299564980207333237103080237146351349
let f₀ := fun x : ℕ => (packed / 2^(15*x)) % 32768
let edges := fun f : ℕ → ℕ => E.image fun i => (row i).image f
let nbr := fun x : ℕ => U.filter fun y => x ≠ y ∧ ∃ i ∈ E, x ∈ row i ∧ y ∈ row i
let turn := fun f g : ℕ → ℕ => ∀ x ∈ U, (nbr x).card = 2 →
  g x = f x ∧ (nbr x).image g = (nbr x).image f
let agree := fun f g : ℕ → ℕ => ∀ x ∈ U, f x = g x
let K := E ∪ {1, 169}
∃ f : ℕ → ℕ, short f K ∧ edges f = edges f₀ ∧
  (∀ i ∈ ({11, 132} : Finset ℕ), ∃ g : ℕ → ℕ, agree f g ∧ short g (insert i K)) ∧
  (∀ g : ℕ → ℕ, turn f g → short g E →
    ∃ h : ℕ → ℕ, agree g h ∧ short h (insert 132 E)) ∧
  ¬ ∃ g : ℕ → ℕ, turn f g ∧ short g (E ∪ {11, 132})) := by
  classical
  intro D I tape row rows nonres bit
  have he : bit = PhaseRows.bit := by
    funext y j
    simp only [bit,nonres,PhaseRows.bit,ite_not]
  rw [he]
  exact RQThree.answer
