import Mathlib

import Conjectures.TriangleLogSaving.Rq09

/- The length test is exact, also for noncanonical masks. We use the
   verified JR11Code enumeration, JG11 decoder and RQ cost evaluation
   from Rq09. We extract exact finite constraints on local and simultaneous assignments. -/
noncomputable section
open Finset JR11Code JG11 RQ
namespace LocalGlue

def nbr (x : ℕ) := U.filter fun y => x ≠ y ∧ ∃ i ∈ E, x ∈ row i ∧ y ∈ row i
def edges (f : ℕ → ℕ) := E.image fun i => (row i).image f
def turn (f g : ℕ → ℕ) := ∀ x ∈ uSet, (nbr x).card = 2 →
  g x = f x ∧ (nbr x).image g = (nbr x).image f
def agree (f g : ℕ → ℕ) := ∀ x ∈ uSet, f x = g x

set_option maxRecDepth 8192 in
lemma UD : uSet ⊆ D := by
  decide +kernel

lemma decode_short {g : ℕ → ℕ} {J : Finset ℕ} (hg : short g J) :
    ∃ σ : ℕ → ℕ, D.image σ = D ∧ (∀ x ∈ D, g x = q (σ x)) ∧
      balanced σ ∧ (∀ i ∈ J, i ∈ range 175 → price σ i ≤ 73) := by
  obtain ⟨m,⟨⟨sur,inj⟩,hm,_⟩,hJ⟩ := hg
  have h (x : ℕ) : ∃ y, x ∈ D → y ∈ D ∧ g x = q y := by
    by_cases hx : x ∈ D
    · have hi : g x ∈ D.image q := by rw [imageQ, ← sur]; exact mem_image_of_mem g hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hi
      exact ⟨y,fun _ => ⟨hy,he.symm⟩⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose σ hσ using h
  have hs : D.image σ = D := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => (hσ x hx).1) ?_
    have hi : Set.InjOn σ (↑D : Set ℕ) := by
      intro x hx y hy e
      apply inj hx hy
      rw [(hσ x hx).2,(hσ y hy).2,e]
    rw [card_image_of_injOn hi]
  have he (i : ℕ) : (row i).image g = (row i).image (q ∘ σ) :=
    image_congr fun x hx => (hσ x (mem_filter.mp hx).1).2
  have hb : balanced σ := by
    intro i hi k
    have hr := (hm i hi).2
    unfold fits at hr
    rw [he, ← image_image] at hr
    have si : row i ⊆ D := filter_subset _ _
    have hc := colourSum (show (row i).image σ ⊆ D from
      image_subset_iff.mpr fun _ hx => moved hs (si hx)) (mem_powerset.mp (hm i hi).1) hr k
    rwa [sum_image ((perm_inj hs).mono si)] at hc
  refine ⟨σ,hs,fun x hx => (hσ x hx).2,hb,?_⟩
  intro i hij hi
  have hc := (hm i hi).2
  unfold fits at hc
  rw [he] at hc
  have ha := realizes hs hb i hi (Or.inl rfl)
  have hc' := alternatives ker slice slsub sleven dual (mem_powerset.mp (hm i hi).1) hc ha
  have hm73 := hJ i hij
  unfold price
  rcases hc' with e|e
  · exact (min_le_left _ _).trans (e ▸ hm73)
  · exact (min_le_right _ _).trans (e ▸ hm73)

def board : ℕ := 0xa85a90a028a4a29a999f9b98968d7d899391881185978e9584796b6a6366308b6c8077460356615e8a7c507486427e1e34590817221681204101150f7f0a401229330907067b242173133b5f0c7a70a70205a1256f694c9c520047641b62a9388f54a53f8755768357724d6d7594653c689e3e924a2f5d454451a61d3d1004535c368c43372b2d1835264982589d710e2731322a233aaa4f4ba3485b1a0d4e2e39676e60140b2c1f78191c
def base := unpack board

def center := unpack 0xa30000a30000a30000000000000000950000950095008b0000000000008b8b8200000082000000827e007e7e007400000074000000746e006e00006e00620000620000005c000062005c5500535c565500565356554d53464d3f4a4a4d45464a45413f46453e413e41313f3e363a3a3a2a3436363434312b31202b29292a2b2a29202424222422221a20191516191a1a1916151615060e06030e0a0e0a05050a04030406050403000000
def other := unpack 0xa60000a90000a300000000000000009700009a0095008c000000000000938b860000008a000000827f00817e00780000007c0000007471007300006e006900006c0000006000006200655a00575c585f005b5d565551534b54474e4f4d49524a4c4350464542484441333f3e373b3c3a2c353d363834402f3128322d2e392b2a29302627232425221b201c17181f211a191d1e161512101408130d0e0f0b0c0a07110906050403010200

def adjacent (x : ℕ) := ((eSet.filter fun i => x ∈ tab i).biUnion tab).erase x

lemma nbr_adj (x : ℕ) : nbr x = adjacent x := by
  ext y
  simp only [nbr, adjacent, mem_filter, mem_erase, mem_biUnion, edge_eq, ← full]
  constructor
  · rintro ⟨_,h,i,hi,hx,hy⟩
    exact ⟨Ne.symm h,i,⟨hi,hx⟩,hy⟩
  · rintro ⟨h,i,⟨hi,hx⟩,hy⟩
    refine ⟨?_,Ne.symm h,i,hi,hx,hy⟩
    rw [U,edge_eq,mem_biUnion]
    exact ⟨i,hi,hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma geometry : ∀ x ∈ uSet, center x ∈ uSet ∧ (nbr (center x)).card = 2 ∧
    (x = center x ∨ nbr (center x) = {x, other x}) ∧ other x ∈ uSet ∧
    RGTwo.code (other x) = RGTwo.code x := by
  simp only [nbr_adj]
  decide +kernel

def home (x : ℕ) : Finset ℕ := {base x,base (other x)}
def options (σ : ℕ → ℕ) := ∀ x ∈ uSet, σ x ∈ home x

set_option maxRecDepth 8192 in
lemma startFacts : certified board false = true ∧ ∀ x ∈ D, RGUpper.q x = q (base x) := by
  decide +kernel

lemma baseFacts : D.image base = D ∧ ∀ x ∈ D, RGTwo.code (base x) = RGTwo.code x := by
  have h := of_decide_eq_true startFacts.1
  exact ⟨covers h.1,fun x hx => by simpa [base,RQ.flip] using h.2 x hx⟩

variable {σ : ℕ → ℕ}

lemma in_place (h : options σ) {x : ℕ} (hx : x ∈ uSet) :
    σ x = base x ∨ σ x = base (other x) := by
  simpa only [home, mem_insert, mem_singleton] using h x hx

set_option maxRecDepth 8192 in
lemma on_paths (h : options σ) (x : ℕ) (hx : x ∈ uSet) :
    RGTwo.code (σ x) = RGTwo.code x := by
  have he := (geometry x hx).2.2.2
  rcases in_place h hx with e|e
  · rw [e,baseFacts.2 _ (UD hx)]
  · rw [e,baseFacts.2 _ (UD he.1),he.2]

set_option maxRecDepth 8192 in
lemma paths_surj (hp : D.image σ = D) (h : options σ) : uSet.image σ = uSet.image base := by
  apply eq_of_subset_of_card_le
  · refine image_subset_iff.mpr fun x hx => ?_
    rcases in_place h hx with e|e
    · rw [e]; exact mem_image_of_mem base hx
    · rw [e]; exact mem_image_of_mem base (geometry x hx).2.2.2.1
  · rw [card_image_of_injOn ((perm_inj hp).mono UD)]
    exact card_image_le

/- Small costs are tested on the list of indices on the row. -/
def fee (l : List ℕ) :=
  let t := l.foldr (fun x a => packedTag x ^^^ a) 0
  min (weight t) (weight (t ^^^ ker))

lemma fee_eq (ρ : ℕ → ℕ) (i : ℕ) : price ρ i = fee ((quick i).map ρ) := by
  simp only [fast_eq, fastPrice, codeList, fee, weight_eq, tag_eq, List.foldr_map]

def slots := ({5,12,19,33,36,41,65,89,94,97,99,106,121,132,142,145,153,162,164} : Finset ℕ)

def lower := ({7,9,10,15,21,23,30,80,86,119,128,133,136,137,150,152,155,159,160} : Finset ℕ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma slots_ok : ∀ i ∈ D, i ∉ uSet →
    (RGTwo.code i = 3 → base i ∈ slots) ∧ (RGTwo.code i = 1 → base i ∈ lower) := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma locate (hp : D.image σ = D) (h : options σ)
    {x : ℕ} (hx : x ∈ D) (hn : x ∉ uSet) (he : RGTwo.code (σ x) = RGTwo.code x) :
    (RGTwo.code x = 3 → σ x ∈ slots) ∧ (RGTwo.code x = 1 → σ x ∈ lower) := by
  have hi := moved hp hx
  rw [← baseFacts.1] at hi
  obtain ⟨i,hid,hie⟩ := mem_image.mp hi
  have hnu : i ∉ uSet := by
    intro hi'
    have hz := mem_image_of_mem base hi'
    rw [← paths_surj hp h, hie] at hz
    obtain ⟨y,hy,hey⟩ := mem_image.mp hz
    exact hn ((perm_inj hp (UD hy) hx hey) ▸ hy)
  rw [← hie] at he ⊢
  rw [baseFacts.2 i hid] at he
  rw [← he]
  exact slots_ok _ hid hnu

lemma force_color (hb : balanced σ) (i x : ℕ) (hi : i ∈ range 175)
    (hx : x ∈ tab i) (hh : ∀ y ∈ (tab i).erase x, RGTwo.code (σ y) = RGTwo.code y) :
    RGTwo.code (σ x) = RGTwo.code x := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h₁ := hb i hi k
  have h₂ := balanced_of (σ := id) (fun _ _ => rfl) i hi k
  simp only [full, id_eq] at h₁ h₂
  have e (y) (hy : y ∈ (tab i).erase x) :
      dig (RGTwo.code (σ y)) k = dig (RGTwo.code y) k := by rw [hh y hy]
  rw [← add_sum_erase _ _ hx, sum_congr rfl e] at h₁
  rw [← add_sum_erase _ _ hx] at h₂
  have he := add_right_cancel (h₁.trans h₂.symm)
  unfold dig at he
  cases ht : (RGTwo.code (σ x)).testBit k <;> cases hs : (RGTwo.code x).testBit k <;>
    simp [ht,hs] at he ⊢

set_option maxRecDepth 8192 in
lemma single_free (hp : D.image σ = D) (h : options σ) (hb : balanced σ)
    (i x : ℕ) (hi : i ∈ range 175) (hx : x ∈ tab i)
    (hh : (tab i).erase x ⊆ uSet) (hn : x ∉ uSet) :
    RGTwo.code (σ x) = RGTwo.code x ∧ (RGTwo.code x = 3 → σ x ∈ slots) ∧
      (RGTwo.code x = 1 → σ x ∈ lower) := by
  have he := force_color hb i x hi hx fun y hy => on_paths h y (hh hy)
  rw [← full] at hx
  exact ⟨he,locate hp h (mem_filter.mp hx).1 hn he⟩

def ref := q ∘ base
lemma covers_near (x : ℕ) : nbr x ⊆ uSet := by
  rw [← fixed_eq]
  exact filter_subset _ _

set_option maxRecDepth 8192 in
lemma ref_turn (g : ℕ → ℕ) : turn RGUpper.q g ↔ turn ref g := by
  have he (x) (hx : x ∈ uSet) : RGUpper.q x = ref x := startFacts.2 _ (UD hx)
  unfold turn
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have hh (s : Finset ℕ) (hs : s ⊆ uSet) : s.image RGUpper.q = s.image ref :=
    image_congr fun z hy => he z (hs hy)
  rw [he x hx,hh (nbr x) (covers_near x)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
lemma near_data : ∀ x ∈ uSet, (nbr x).card = 2 →
    other x = x ∧ ∀ y ∈ nbr x, other y ∈ nbr x := by
  simp only [nbr_adj]
  decide +kernel

set_option maxRecDepth 8192 in
lemma closed_image (hp : D.image σ = D) (h : options σ)
    (s : Finset ℕ) (sub : s ⊆ uSet) (x : ℕ) (hr : other x = x ∧ ∀ y ∈ s, other y ∈ s) :
    s.image σ = s.image base := by
  apply eq_of_subset_of_card_le
  · refine image_subset_iff.mpr fun y hy => ?_
    rcases in_place h (sub hy) with e|e
    · rw [e]; exact mem_image_of_mem _ hy
    rw [e]
    exact mem_image_of_mem _ (hr.2 _ hy)
  rw [card_image_of_injOn ((perm_inj hp).mono (sub.trans UD))]
  exact card_image_le

set_option maxRecDepth 8192 in
lemma mkturn (hp : D.image σ = D) (h : options σ) :
    turn RGUpper.q (q ∘ σ) := by
  rw [ref_turn]
  intro x hx hd
  have hnear := near_data _ hx hd
  have hi : σ x = base x := by
    rcases in_place h hx with e|e
    · exact e
    · rwa [hnear.1] at e
  refine ⟨congrArg q hi,?_⟩
  unfold ref
  rw [← image_image,← image_image]
  refine congrArg (image q) ?_
  exact closed_image hp h (nbr x) (covers_near x) x hnear

def cfg : ℕ := 0x222846155a21a49a84778909886b8d8593a21e11a09729955e917d634112308b030f17166c9b59618a740a7c86427e8034130856a80681206a019f967f50406699339807903b248e73057b5f0c7a70a70279a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c

def nearby : ℕ → ℕ
  | 145 => 0x62812075a41059a0c77090a9b16229893130f1115972195249134295942308b03171e466c505e618a74567c86667e806b6308857d8d81206a0188897f96409079339fa0a83b848e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 155 => 0x62812075a21059a0c15090a8816228593130f1117972495294134595e42308b031e50466c5661638a74777c86667e806b6a08897d8d8120790196987f9b409084339fa0a83b8e9173997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 158 => 0x62812075a21059a0c15090a8816229f93130f1117972495294134595e42308b031e50466c5661638a74777c86667e806b6a08857d8d8120790189967f98409084339ba0a83b8e9173997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 161 => 0x62812075a41059a0c77090a9b16229893130f1115972195249134295942308b03171e466c505e618a74567c86667e806b6308857d8d81206a0188897f96409079339fa0a83b848e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 165 => 0x62812075a21059a0c15090a8816229f93130f1117972495294134595e42308b031e50466c5661638a74777c86667e806b6a08857d8d8120790189967f98409084339ba0a83b8e9173997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | _ => cfg

def deleteOne : ℕ → ℕ
  | 115 => 0x62812155a910c9a13980709a016220a93210f1117972495290534594142308b031e50466c565e618a74777c86667e806b6308857d8d81206a0188897f96409079339b9fa83b848e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 124 => 0x62812155a410c9a137707099b16220a93210f1117972495299134598e42308b031e50466c565e618a74807c86667e856b6308887d8d81206a0189967f98409079339fa0a83b840573997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 137 => 0x62812155a240c9a1307090aa016220f932117111e9729955905345e4142308b035056466c7761638a74807c86667e856b6a08887d8d8120790189967f98409084339b9fa83b918e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 143 => 0x62812075a21059a0c0f090a1516221793131e1150972495296134594142308b035677466c805e638a74857c86667e886b6a08897d8d8120790196987f9b409084339fa0a83b918e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 155 => 0x62812155a410c9a137707099b16220a93210f1117972495299134590542308b031e50466c565e618a74807c86667e856b6308887d8d81206a0189967f98409079339fa0a83b848e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 166 => 0x628120f5a21059a0c15090a0716221793131e1150972495296134594142308b035677466c805e638a74857c86667e886b6a08897d8d8120790196987f9b409084339fa0a83b918e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | 173 => 0x628120f5a21059a0c07090a1516221793131e1150972495296134594142308b035677466c805e638a74857c86667e886b6a08897d8d8120790196987f9b409084339fa0a83b918e73997b5fa27a70a702a4a1256f69009c524c47641b62a9388f54a53f875576835772456d75923c6568043e944a2f5d4d44518c1d103d9e535c36a643372b2d18350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c
  | _ => cfg


def J := ({115,124,137,143,155,166,173} : Finset ℕ)
def core := ({145,155,158,161,165} : Finset ℕ)
def hits (m : ℕ) (L : Finset ℕ) := ∀ i ∈ L, cheap m i = true
def pass (m : ℕ) (L : Finset ℕ) := certified m false = true ∧ hits m L
def fixed (m : ℕ) := ∀ x ∈ uSet, unpack m x = unpack cfg x
def inside := ({1,111,115,137,166,169,173} : Finset ℕ) ∪ eSet
def outside := bSet \ {111,115,137,166,173}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma samples :
    (certified cfg false = true ∧ options (unpack cfg) ∧ hits cfg outside) ∧
    (∀ x ∈ core, fixed (nearby x) ∧ unpack (nearby x) x = unpack cfg x ∧
      pass (nearby x) inside) ∧
    (∀ i ∈ J, fixed (deleteOne i) ∧ pass (deleteOne i) (eSet ∪ J.erase i)) := by
  unfold fixed pass hits options
  decide +kernel

def adj (x y : ℕ) := x ≠ y ∧ ∃ i ∈ bSet, x ∈ tab i \ uSet ∧ y ∈ tab i \ uSet
open scoped Classical in
def piece (x : ℕ) := bSet.filter fun i =>
    ∀ y ∈ tab i \ uSet, Relation.ReflTransGen adj x y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma components :
    (eSet ∪ {1,169} ⊆ outside) ∧
    ∀ i ∈ bSet,
      (i ∈ inside ∧ ∀ x ∈ tab i \ uSet, x ∈ core) ∨
      (i ∈ outside ∧ ∀ x ∈ tab i \ uSet, x ∉ core) := by decide +kernel

set_option maxRecDepth 8192 in
lemma constant {x y : ℕ} (h : Relation.ReflTransGen adj x y) :
    x ∈ core ↔ y ∈ core := by
  induction h with
  | refl => rfl
  | @tail y z _ he ih =>
    obtain ⟨i,hi,hy,hz⟩ := he.2
    rcases components.2 _ hi with ha|ha
    · exact ih.trans (iff_of_true (ha.2 _ hy) (ha.2 _ hz))
    · exact ih.trans (iff_of_false (ha.2 _ hy) (ha.2 _ hz))

set_option maxRecDepth 8192 in
open scoped Classical in
lemma side (x : ℕ) : piece x ⊆ if x ∈ core then inside else outside := by
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  split
  · rename_i hx
    by_contra hn
    have he : ∀ i ∈ bSet, i ∉ inside → ∃ y ∈ tab i \ uSet, y ∉ core := by decide +kernel
    obtain ⟨y,hy,h⟩ := he _ hi hn
    exact h ((constant (ht _ hy)).mp hx)
  · rename_i hx
    by_contra hn
    have he : ∀ i ∈ bSet, i ∉ outside → ∃ y ∈ tab i \ uSet, y ∈ core := by decide +kernel
    obtain ⟨y,hy,h⟩ := he _ hi hn
    exact hx ((constant (ht _ hy)).mpr h)

def witnessMap (m : ℕ) := q ∘ unpack m

lemma valid_on {m : ℕ} {A : Finset ℕ} (hm : pass m A)
    {L : Finset ℕ} (hs : L ⊆ A) : short (witnessMap m) L :=
  witness hm.1 fun i hi => hm.2 i (hs hi)

lemma local_agree {m : ℕ} (h : fixed m) : agree (witnessMap cfg) (witnessMap m) :=
  fun x hx => congrArg q (h x hx).symm

set_option maxRecDepth 8192 in
lemma extend (x : ℕ) :
    ∃ g : ℕ → ℕ, agree (witnessMap cfg) g ∧ g x = witnessMap cfg x ∧ short g (piece x) := by
  have h := side x
  split at h
  · rename_i hx
    have hv := samples.2.1 _ hx
    exact ⟨_,local_agree hv.1,congrArg q hv.2.1,valid_on hv.2.2 h⟩
  · exact ⟨witnessMap cfg,fun _ _ => rfl,rfl,valid_on ⟨samples.1.1,samples.1.2.2⟩ h⟩

/- The obstruction uses weak information on only seven free indices.
   We retain all colors forced by balanced rows, even on rows without a cap. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma conflict :
    ∀ r ∈ slots, fee [103,75,r] ≤ 73 →
    ∀ u ∈ slots, r ≠ u → fee [13,130,24,u] ≤ 73 →
    ∀ a ∈ slots, a ≠ u → fee [120,79,130,a] ≤ 73 →
    ∀ b ∈ slots, b ≠ u → b ≠ a → fee [77,1,8,b,a] ≤ 73 →
    ∀ w ∈ lower, fee [163,88,118,37,w] ≤ 73 →
    ∀ d ∈ lower, w ≠ d → fee [61,4,b,d] ≤ 73 →
    ∀ e ∈ lower, w ≠ e → d ≠ e → 73 < fee [157,63,161,95,e,a] := by
  decide +kernel

def pinned := ({2,19,28,7,20,51,113,120,17,30,68,87,13,35,45,57,29,71,88,95} : Finset ℕ)

set_option maxRecDepth 8192 in
lemma fixed_part : pinned ⊆ uSet := by decide +kernel

set_option maxRecDepth 8192 in
lemma linked (hp : D.image σ = D) (h : options σ) (hb : balanced σ)
    (i x y : ℕ) (hi : i ∈ range 175) (hx : x ∈ tab i)
    (hh : (tab i).erase x ⊆ insert y uSet) (hn : x ∉ uSet)
    (hy : RGTwo.code (σ y) = RGTwo.code y) :
    RGTwo.code (σ x) = RGTwo.code x ∧ (RGTwo.code x = 3 → σ x ∈ slots) ∧
      (RGTwo.code x = 1 → σ x ∈ lower) := by
  have he := force_color hb i x hi hx (by
    intro z hz
    rcases mem_insert.mp (hh hz) with rfl|hu
    · exact hy
    exact on_paths h z hu)
  rw [← full] at hx
  exact ⟨he,locate hp h (mem_filter.mp hx).1 hn he⟩

lemma step115 : quick 115 = [2,19,28,165] := by decide +kernel
lemma step124 : quick 124 = [7,20,99] := by decide +kernel
lemma step137 : quick 137 = [51,113,120,145,165] := by decide +kernel
lemma step143 : quick 143 = [17,30,68,87,167] := by decide +kernel
lemma step155 : quick 155 = [13,28,35,142] := by decide +kernel
lemma step166 : quick 166 = [45,57,145,158] := by decide +kernel
lemma step173 : quick 173 = [29,71,88,95,161,165] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
lemma incompatible {g : ℕ → ℕ} (hh : agree (witnessMap cfg) g)
    (hs : short g (eSet ∪ J)) : False := by
  obtain ⟨σ,hp,he,hb,hj⟩ := decode_short hs
  have hf (x) (hx : x ∈ uSet) : σ x = unpack cfg x :=
    distinct (moved hp (UD hx)) (moved (covers (of_decide_eq_true samples.1.1).1) (UD hx))
      ((he x (UD hx)).symm.trans (hh x hx).symm)
  have h : options σ := by
    intro x hx
    rw [hf x hx]
    exact samples.1.2.1 x hx
  have ne (x y : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) : σ x ≠ σ y :=
    fun e => hxy (perm_inj hp hx hy e)
  have h165 := single_free hp h hb 115 165 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h99 := single_free hp h hb 124 99 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h142 := single_free hp h hb 155 142 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h167 := single_free hp h hb 143 167 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h145 := linked hp h hb 137 145 165 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h165.1
  have h158 := linked hp h hb 166 158 145 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h145.1
  have h161 := linked hp h hb 173 161 165 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h165.1
  have fixedAt (x) (hx : x ∈ pinned) : σ x = unpack cfg x := hf x (fixed_part hx)
  have feeJ (i) (hi : i ∈ J) (ht : i ∈ range 175) :
      fee ((quick i).map σ) ≤ 73 := by
    rw [← fee_eq]
    exact hj _ (mem_union_right _ hi) ht
  have c115 := feeJ 115 (by decide) (by decide)
  simp only [step115,List.map_cons,List.map_nil,
    fixedAt 2 (by decide),fixedAt 19 (by decide),fixedAt 28 (by decide)] at c115
  have c124 := feeJ 124 (by decide) (by decide)
  simp only [step124,List.map_cons,List.map_nil,
    fixedAt 7 (by decide),fixedAt 20 (by decide)] at c124
  have c137 := feeJ 137 (by decide) (by decide)
  simp only [step137,List.map_cons,List.map_nil,
    fixedAt 51 (by decide),fixedAt 113 (by decide),fixedAt 120 (by decide)] at c137
  have c143 := feeJ 143 (by decide) (by decide)
  simp only [step143,List.map_cons,List.map_nil,
    fixedAt 17 (by decide),fixedAt 30 (by decide),fixedAt 68 (by decide),fixedAt 87 (by decide)] at c143
  have c155 := feeJ 155 (by decide) (by decide)
  simp only [step155,List.map_cons,List.map_nil,
    fixedAt 13 (by decide),fixedAt 28 (by decide),fixedAt 35 (by decide)] at c155
  have c166 := feeJ 166 (by decide) (by decide)
  simp only [step166,List.map_cons,List.map_nil,
    fixedAt 45 (by decide),fixedAt 57 (by decide)] at c166
  have c173 := feeJ 173 (by decide) (by decide)
  simp only [step173,List.map_cons,List.map_nil,
    fixedAt 29 (by decide),fixedAt 71 (by decide),fixedAt 88 (by decide),fixedAt 95 (by decide)] at c173
  have bad := conflict _ (h99.2.1 (by decide)) c124 _ (h142.2.1 (by decide))
    (ne 99 142 (by decide) (by decide) (by decide)) c155
    _ (h165.2.1 (by decide)) (ne 165 142 (by decide) (by decide) (by decide)) c115
    _ (h145.2.1 (by decide)) (ne 145 142 (by decide) (by decide) (by decide))
    (ne 145 165 (by decide) (by decide) (by decide)) c137
    _ (h167.2.2 (by decide)) c143 _ (h158.2.2 (by decide))
    (ne 167 158 (by decide) (by decide) (by decide)) c166 _ (h161.2.2 (by decide))
    (ne 167 161 (by decide) (by decide) (by decide)) (ne 158 161 (by decide) (by decide) (by decide))
  exact (not_lt_of_ge c173) bad

set_option maxRecDepth 8192 in
lemma solve :
    ∃ f : ℕ → ℕ, turn RGUpper.q f ∧ short f (eSet ∪ {1,169}) ∧
    (∀ x ∈ D \ uSet, ∃ g : ℕ → ℕ, agree f g ∧ g x = f x ∧ short g (piece x)) ∧
    (∀ i ∈ J, ∃ g : ℕ → ℕ, agree f g ∧ short g (eSet ∪ J.erase i)) ∧
    ¬ ∃ g : ℕ → ℕ, agree f g ∧ short g (eSet ∪ J) := by
  have hp := covers (of_decide_eq_true samples.1.1).1
  refine ⟨witnessMap cfg,mkturn hp samples.1.2.1,
    valid_on ⟨samples.1.1,samples.1.2.2⟩ components.1,fun x _ => extend x,?_,?_⟩
  · intro i hi
    have h := samples.2.2 _ hi
    exact ⟨_,local_agree h.1, valid_on h.2 (Subset.refl _)⟩
  · rintro ⟨g,ha,hs⟩
    exact incompatible ha hs

end LocalGlue
end

theorem Conjectures.TriangleLogSaving.Rq05 : (open scoped Classical in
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
let nbr := fun x : ℕ => U.filter fun y => x ≠ y ∧ ∃ i ∈ E, x ∈ row i ∧ y ∈ row i
let turn := fun f g : ℕ → ℕ => ∀ x ∈ U, (nbr x).card = 2 →
  g x = f x ∧ (nbr x).image g = (nbr x).image f
let B := I.filter fun i => (row i \ U).card ≤ 2
let agree := fun f g : ℕ → ℕ => ∀ x ∈ U, f x = g x
let adj := fun x y : ℕ => x ≠ y ∧ ∃ i ∈ B, x ∈ row i \ U ∧ y ∈ row i \ U
let piece := fun x : ℕ => B.filter fun i => ∀ y ∈ row i \ U, Relation.ReflTransGen adj x y
let J : Finset ℕ := {115, 124, 137, 143, 155, 166, 173}
∃ f : ℕ → ℕ, turn f₀ f ∧ short f (E ∪ {1, 169}) ∧
  (∀ x ∈ D \ U, ∃ g : ℕ → ℕ, agree f g ∧ g x = f x ∧ short g (piece x)) ∧
  (∀ i ∈ J, ∃ g : ℕ → ℕ, agree f g ∧ short g (E ∪ J.erase i)) ∧
  ¬ ∃ g : ℕ → ℕ, agree f g ∧ short g (E ∪ J)) := by
  classical
  intro D I tape row rows nonres bit
  have he : bit = PhaseRows.bit := by
    funext y j
    simp only [bit, nonres, PhaseRows.bit, ite_not]
  rw [he]
  have final := LocalGlue.solve
  unfold LocalGlue.turn LocalGlue.agree LocalGlue.piece LocalGlue.adj at final
  rw [← RQ.fixed_eq, ← RQ.edge_eq, ← RQ.cheap_eq, ← RQ.full] at final
  have hq : RGUpper.q = fun x => (RGUpper.permute / 2^(15*x)) % 32768 := by
    funext x
    rw [RGUpper.q, Nat.shiftRight_eq_div_pow]
  rw [hq] at final
  exact final
