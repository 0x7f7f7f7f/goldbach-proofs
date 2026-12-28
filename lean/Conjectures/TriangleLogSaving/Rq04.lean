import Mathlib

import Conjectures.TriangleLogSaving.Rq09

/- The length test is exact, also for noncanonical masks. We use the
   verified JR11Code enumeration, JG11 decoder and RQ cost evaluation
   from Rq09. We count traces by their ordered row entries. -/
noncomputable section
open Finset JR11Code JG11 RQ
namespace PathPatterns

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
lemma restrict {g σ : ℕ → ℕ} (perm : D.image σ = D)
    (he : ∀ x ∈ D, g x = q (σ x)) (ht : turn (q ∘ base) g)
    (good : D.image base = D) : options σ := by
  intro x hx
  have hh := geometry x hx
  have ht' := ht _ hh.1 hh.2.1
  have hec := ht'.1
  have hn := ht'.2
  have ha := hh.2.2.1
  have ho := hh.2.2.2.1
  have hs : g x ∈ (home x).image q := by
    rcases ha with eq|eq
    · rw [eq,hec]
      exact mem_image_of_mem _ (by simp [home])
    · rw [eq,image_insert,image_singleton,image_insert,image_singleton] at hn
      have hz : g x ∈ {g x,g (other x)} := mem_insert_self _ _
      rw [hn] at hz
      simpa only [home,image_insert,image_singleton,Function.comp_apply] using hz
  obtain ⟨y,hy,hy'⟩ := mem_image.mp hs
  have hyD : y ∈ D := by
    simp only [home,mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact moved good (UD hx)
    · exact moved good (UD ho)
  rw [he x (UD hx)] at hy'
  rwa [← distinct hyD (moved perm (UD hx)) hy']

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

set_option maxRecDepth 4096 in
lemma xdata : (114:ℕ) ∈ D ∧ (114:ℕ) ∉ uSet ∧
    (27:ℕ) ∈ uSet ∧ (40:ℕ) ∈ uSet ∧
    quick 132 = [27,40,114] ∧
    quick 11 = [25,27,31,36,40,54,62,66,74,78,114,126,129] := by decide +kernel

def test (a b z : ℕ) := fee [a,b,z]

lemma triple (ρ : ℕ → ℕ) :
    price ρ 132 = test (ρ 27) (ρ 40) (ρ 114) := by
  rw [fee_eq,xdata.2.2.2.2.1]
  rfl

def slots := ({5,12,19,33,36,41,65,89,94,97,99,106,121,132,142,145,153,162,164} : Finset ℕ)

def lower := ({6,18,22,34,52,66,70,102,107,125,141,144,168} : Finset ℕ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma slots_ok : ∀ i ∈ D, i ∉ uSet →
    (RGTwo.code i = 3 → base i ∈ slots) ∧ (RGTwo.code i = 2 → base i ∈ lower) := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma locate (hp : D.image σ = D) (h : options σ)
    {x : ℕ} (hx : x ∈ D) (hn : x ∉ uSet) (he : RGTwo.code (σ x) = RGTwo.code x) :
    (RGTwo.code x = 3 → σ x ∈ slots) ∧ (RGTwo.code x = 2 → σ x ∈ lower) := by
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
      (RGTwo.code x = 2 → σ x ∈ lower) := by
  have he := force_color hb i x hi hx fun y hy => on_paths h y (hh hy)
  rw [← full] at hx
  exact ⟨he,locate hp h (mem_filter.mp hx).1 hn he⟩

def need := ({0,1,2,4,10,13,15,23,25,27,28,31,35,36,37,40,49,50,51,54,58,62,66,68,74,76,78,82,93,101,116,124,126,127,129,154} : Finset ℕ)

set_option maxRecDepth 8192 in
lemma required : need ⊆ uSet := by decide +kernel

set_option maxRecDepth 8192 in
lemma atPath (h : options σ) (x : ℕ) (hx : x ∈ need) : σ x ∈ home x := h x (required hx)

lemma anchors : home 0 = {28} ∧
    home 4 = {44} ∧
    home 10 = {57} ∧
    home 25 = {49} ∧
    home 36 = {45} ∧
    home 49 = {81} ∧
    home 54 = {74} ∧
    home 58 = {104} ∧
    home 62 = {117} ∧
    home 74 = {143} ∧
    home 116 = {129} ∧
    home 126 = {134} := by decide +kernel

lemma fix0 (h : options σ) : σ 0 = 28 := by
  have e := atPath h 0 (by decide)
  rwa [anchors.1,mem_singleton] at e

lemma fix4 (h : options σ) : σ 4 = 44 := by
  have e := atPath h 4 (by decide)
  rwa [anchors.2.1,mem_singleton] at e

lemma fix10 (h : options σ) : σ 10 = 57 := by
  have e := atPath h 10 (by decide)
  rwa [anchors.2.2.1,mem_singleton] at e

lemma fix25 (h : options σ) : σ 25 = 49 := by
  have e := atPath h 25 (by decide)
  rwa [anchors.2.2.2.1,mem_singleton] at e

lemma fix36 (h : options σ) : σ 36 = 45 := by
  have e := atPath h 36 (by decide)
  rwa [anchors.2.2.2.2.1,mem_singleton] at e

lemma fix49 (h : options σ) : σ 49 = 81 := by
  have e := atPath h 49 (by decide)
  rwa [anchors.2.2.2.2.2.1,mem_singleton] at e

lemma fix54 (h : options σ) : σ 54 = 74 := by
  have e := atPath h 54 (by decide)
  rwa [anchors.2.2.2.2.2.2.1,mem_singleton] at e

lemma fix58 (h : options σ) : σ 58 = 104 := by
  have e := atPath h 58 (by decide)
  rwa [anchors.2.2.2.2.2.2.2.1,mem_singleton] at e

lemma fix62 (h : options σ) : σ 62 = 117 := by
  have e := atPath h 62 (by decide)
  rwa [anchors.2.2.2.2.2.2.2.2.1,mem_singleton] at e

lemma fix74 (h : options σ) : σ 74 = 143 := by
  have e := atPath h 74 (by decide)
  rwa [anchors.2.2.2.2.2.2.2.2.2.1,mem_singleton] at e

lemma fix116 (h : options σ) : σ 116 = 129 := by
  have e := atPath h 116 (by decide)
  rwa [anchors.2.2.2.2.2.2.2.2.2.2.1,mem_singleton] at e

lemma fix126 (h : options σ) : σ 126 = 134 := by
  have e := atPath h 126 (by decide)
  rwa [anchors.2.2.2.2.2.2.2.2.2.2.2,mem_singleton] at e

lemma row11 : quick 11 = [25,27,31,36,40,54,62,66,74,78,114,126,129] := by decide +kernel
lemma row27 : quick 27 = [0,2,4,10,15,23,49,51,58,62,68,116,124,143,170] := by decide +kernel
lemma row113 : quick 113 = [37,68,78,101,118] := by decide +kernel
lemma row125 : quick 125 = [27,50,93,127,143,154] := by decide +kernel
lemma row132 : quick 132 = [27,40,114] := by decide +kernel
lemma row155 : quick 155 = [13,28,35,142] := by decide +kernel
lemma row169 : quick 169 = [1,66,76,82,154] := by decide +kernel
lemma row174 : quick 174 = [23,143,170] := by decide +kernel

/- The two missing traces share a common forced configuration.
   First synchronize the opposite leaves. Then rows 169, 113 and 155
   force three more leaves, leaving a small inconsistent triangle of tests. -/
lemma opposite :
    (∀ a ∈ home 68, a ≠ 118 → a = 87) ∧
    (∀ b ∈ home 127, b ≠ 124 → b = 116) := by decide +kernel

lemma forcing169 : ∀ a ∈ home 1, ∀ b ∈ home 2, a ≠ b →
    ∀ c ∈ home 76, ∀ d ∈ home 82, ∀ e ∈ home 154,
    fee [a,118,c,d,e] ≤ 73 → b = 25 ∧ e = 147 := by decide +kernel

lemma forcing113 : ∀ a ∈ home 35, ∀ b ∈ home 37, a ≠ b →
    ∀ c ∈ home 101, ∀ d ∈ lower, fee [b,87,100,c,d] ≤ 73 → a = 24 := by
  decide +kernel

lemma forcing155 : ∀ a ∈ home 13, ∀ b ∈ home 15, a ≠ b →
    ∀ c ∈ home 28, ∀ d ∈ slots, d ≠ 106 → fee [a,c,24,d] ≤ 73 → b = 91 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
lemma impossible :
    ∀ a ∈ home 50, ∀ b ∈ home 93, ∀ z ∈ slots,
      fee [38,a,b,116,z,147] ≤ 73 →
      ∀ c ∈ home 23, ∀ w ∈ lower, fee [c,z,w] ≤ 73 →
        ∀ d ∈ home 51, ∀ e ∈ home 124,
          73 < fee [28,25,44,57,91,c,81,d,104,117,87,129,e,z,w] := by
  decide +kernel

def forbidden (a d e l z : ℕ) :=
  a = 38 ∧ d = 118 ∧ e = 100 ∧ l = 124 ∧ z = 106

instance (a d e l z : ℕ) : Decidable (forbidden a d e l z) := by
  unfold forbidden
  infer_instance

lemma sep (hp : D.image σ = D) {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b) :
    σ a ≠ σ b := fun h => hne (perm_inj hp ha hb h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma exclude (hp : D.image σ = D) (h : options σ) (hb : balanced σ)
    (hj : ∀ i ∈ bSet, i ∈ range 175 → price σ i ≤ 73) :
    ¬ forbidden (σ 27) (σ 66) (σ 78) (σ 129) (σ 114) := by
  rintro ⟨e27,e66,e78,e129,e114⟩
  have h118 := (single_free hp h hb 113 118 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2.2 (by decide)
  have h142 := (single_free hp h hb 155 142 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2.1 (by decide)
  have h143 := single_free hp h hb 125 143 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have e170 : RGTwo.code (σ 170) = RGTwo.code 170 := by
    refine force_color hb 174 170 (by decide) (by decide +kernel) ?_
    intro y hy
    have hmem : y ∈ insert 143 uSet := (show (tab 174).erase 170 ⊆ insert 143 uSet by
      decide +kernel) hy
    rcases mem_insert.mp hmem with rfl|hu
    · exact h143.1
    exact on_paths h y hu
  have h170 := (locate hp h (x := 170) (by decide) (by decide +kernel) e170).2 (by decide)
  have e68 := opposite.1 _ (atPath h 68 (by decide))
    (e66 ▸ sep hp (a := 68) (b := 66) (by decide) (by decide) (by decide))
  have e127 := opposite.2 _ (atPath h 127 (by decide))
    (e129 ▸ sep hp (a := 127) (b := 129) (by decide) (by decide) (by decide))
  have pair := forcing169 _ (atPath h 1 (by decide)) _ (atPath h 2 (by decide))
    (sep hp (by decide) (by decide) (by decide)) _ (atPath h 76 (by decide))
    _ (atPath h 82 (by decide)) _ (atPath h 154 (by decide))
    (by
      have he := hj 169 (by decide +kernel) (by decide)
      simpa only [fee_eq,row169,List.map_cons,List.map_nil,e66] using he)
  have e35 := forcing113 _ (atPath h 35 (by decide)) _ (atPath h 37 (by decide))
    (sep hp (by decide) (by decide) (by decide)) _ (atPath h 101 (by decide))
    _ h118 (by
      have he := hj 113 (by decide +kernel) (by decide)
      simpa only [fee_eq,row113,List.map_cons,List.map_nil,e68,e78] using he)
  have e15 := forcing155 _ (atPath h 13 (by decide)) _ (atPath h 15 (by decide))
    (sep hp (by decide) (by decide) (by decide)) _ (atPath h 28 (by decide)) _ h142
    (e114 ▸ sep hp (a := 142) (b := 114) (by decide) (by decide) (by decide)) (by
      have he := hj 155 (by decide +kernel) (by decide)
      simpa only [fee_eq,row155,List.map_cons,List.map_nil,e35] using he)
  have bad := impossible _ (atPath h 50 (by decide)) _ (atPath h 93 (by decide))
    _ (h143.2.1 (by decide)) (by
      have he := hj 125 (by decide +kernel) (by decide)
      simpa only [fee_eq,row125,List.map_cons,List.map_nil,e27,e127,pair.2] using he)
    _ (atPath h 23 (by decide)) _ h170 (by
      have he := hj 174 (by decide +kernel) (by decide)
      simpa only [fee_eq,row174,List.map_cons,List.map_nil] using he)
    _ (atPath h 51 (by decide)) _ (atPath h 124 (by decide))
  apply not_lt_of_ge _ bad
  have he := hj 27 (by decide +kernel) (by decide)
  simpa only [fee_eq,row27,List.map_cons,List.map_nil,fix0 h,pair.1,fix4 h,fix10 h,
    e15,fix49 h,fix58 h,fix62 h,e68,fix116 h] using he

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

def small := eSet ∪ {11,132}
def cap (full : Bool) := if full then bSet else small
def bankB : Finset ℕ := {
  0x7d5a661728595e9a6a09771e9f12a88893410f1180979930290c2291846b958b6ca09642039813618a74567c86467e0706630850168d810105200a857f9b339024408915343b218e73a47b5fa22570a70279a17a6f69009c524c3f1b6462a9388f548347875576a557724d6d75943c6568042f924a3e5d451d51a6443d109e535c368c4337182d2b352649825832710e27319d2a233a4b48aaa34f5b1a0d2e4e39606e67140b2c1f78191c,
  0x665a12502821639a610a98158846a885935e1e11a097a43084597d91056b958b039f9b166c8079248a7c967486427e078d990889342281010c200f567f17400629330977907ba28e73413b5f6a2570a70213a17a6f69009c524c3f641b62a9388f548347875557a57672456d75923c6568042f944a3e5d4d4451a61d103d9e535c368c3743182d2b352649715832820e27319d2a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f19781c,
  0x7d2812885aa4249a910996a077228d1e930c1511179759307984345e616b958b6c568946038513058a7c077486660880426a7e5016a8812099019b9f7f98339063400a0f063ba28e73417b02212570a75f29a17a6f694c9c5200471b646254388fa9a53f875576835772456d7594653c68042f924a3e5d4d1d518c443d109e535c36a63743182d2b352649825832710e27319d2a233a4b4faa6e485b1a0d4e2e3960a367140b2c1f19781c,
  0x222812775aa4059a630798a096428d1593911711509721958429160c6aa8308b6c858846039b59138a7c89748666080f6b417e097d34810199200a9f7f56400679331e80907ba28e73243b5f5e2570a70261a17a6f694c9c520047641b62a9388f54a53f8755578376724d6d75923c6568042f944a3e5d451d518c44103d9e535c36a643372b2d18352649825832710e27319d2a233a4b4faaa3480d1a5b2e4e39606e67140b2c1f19781c,
  0x7d2812775a0c249a211e9850096ba88093798811a0972930845966916a34958b6c850f22039b61998a7c0a7486067e968d6308891646810105209f567f173390a4400715423ba28e73417b5f5e2570a70213a17a6f69009c524c471b6462a9388f54833f875557a576724d6d75923c6568042f944a3e5d4544518c1d3d109e535c36a637432b2d18352649825832710e27319d2a233a4b48aaa34f0d1a5b2e4e39606e67140b2c1f19781c,
  0x7d5a12a02821639a7950778088908d9f93991e110a9741302959a891056b958b6c9b85220315135e8a7c077486067e96426a088916468120840198567f1733660c400f09343ba28e73247b02a42570a75f61a17a6f69009c524c47641b62a9388f54a53f8755768357724d6d75943c6568043e924a2f5d4544518c1d103d9e535c36a63743182d2b352649715832820e27319d2a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c,
  0x665a12502821249a0c179815098da88093611e1188976a95a45916914146308b6c07857d030f795e8a7c0a7486427e9b90840877066b8101992056967f9f40222933a089347ba28e73633b5f052570a70213a17a6f694c9c5200471b6462a9388f54833f875557a57672456d75923c6568043e944a2f5d4d44518c1d3d109e535c36a637432b2d18352649715832820e27319d2a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f19781c,
  0xa85a660f2841a29a6198899f09068d80935915110a97913029794284057d958b6c1e56120396635e8a74a07c864608176b137e50162281016a2088857f9b4090a4330777343b218e73247b020c7a70a75f99a1256f69009c524c3f641b62a9388f54a547875576835772456d75923c6568042f944a3e5d4d1d518c44103d9e535c36a63743182d2b350e4971589d82262731322a233a4b4faaa3485b1a0d4e2e39606e67140b2c1f78191c}
def bankJ : Finset ℕ := insert
  0xa85a90a028a4a29a999f9b98968d7d899391881185978e9584796b416366308b6c8077460356615e8a7c507486427e1e34590817221681206a01150f7f0a401229330907067b242173133b5f0c7a70a70205a1256f694c9c5200471b6462a9388f54a53f8755578376724d6d7594653c689e3e924a2f5d4544518c1d3d1004535c36a643372b2d18350e4982589d71262731322a233aaa4f4ba3485b1a0d4e2e39676e60140b2c1f78191c (insert
  0xa85a90a028a4a29a999f9b98968d7d899391881185978e9584796b416366308b6c8077460356615e8a7c507486427e1e34590817221681206a01150f7f0a401229330907067b242173133b5f0c7a70a70205a1256f694c9c5200471b6462a9388f54a53f8755578376724d6d7594653c689e3e924a2f5d4544518c1d3d1004535c36a643372b2d18350e4971589d82262731322a233aaa4f4ba3485b1a0d4e2e39676e60140b2c1f78191c bankB)
def bank (full : Bool) := if full then bankB else bankJ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma valid_tables : ∀ t : Bool, ∀ m ∈ bank t, certified m false = true ∧
    (∀ i ∈ cap t, cheap m i = true) ∧
    (∀ x ∈ uSet, unpack m x ∈ home x) := by decide +kernel

set_option maxRecDepth 8192 in
lemma tables (t : Bool) (m : ℕ) (hm : m ∈ bank t) :
    turn RGUpper.q (q ∘ unpack m) ∧ short (q ∘ unpack m) (cap t) := by
  have h := valid_tables t m hm
  have hp := covers (of_decide_eq_true h.1).1
  exact ⟨mkturn hp h.2.2, witness h.1 h.2.1⟩

def shape (a b c d e l z : ℕ) : List ℕ :=
  [49,a,c,45,b,74,117,d,143,e,z,134,l]
def shapeOf (ρ : ℕ → ℕ) := shape (ρ 27) (ρ 40) (ρ 31) (ρ 66) (ρ 78) (ρ 129) (ρ 114)

lemma row_shape (h : options σ) : (quick 11).map σ = shapeOf σ := by
  simp only [row11,List.map_cons,List.map_nil,fix25 h,fix36 h,fix54 h,fix62 h,fix74 h,fix126 h]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma enumerate :
    ∀ a ∈ home 27, ∀ b ∈ home 40, ∀ z ∈ slots, test a b z ≤ 73 →
    ∀ c ∈ home 31, ∀ d ∈ home 66, ∀ e ∈ home 78, ∀ l ∈ home 129,
      fee (shape a b c d e l z) ≤ 73 →
        ∀ t : Bool, (t = true → ¬ forbidden a d e l z) →
        ∃ m ∈ bank t, shape a b c d e l z = (quick 11).map (unpack m) := by
  decide +kernel

def graph (g : ℕ → ℕ) := (row 11).image fun x => (x,g x)

lemma map_graph {a b : ℕ → ℕ} (h : (quick 11).map a = (quick 11).map b) :
    graph a = graph b ∧ a 114 = b 114 := by
  have he (x) (hx : x ∈ row 11) : a x = b x := by
    rw [full,tab,List.mem_toFinset] at hx
    exact List.map_inj_left.mp h _ hx
  exact ⟨image_congr fun x hx => congrArg (Prod.mk x) (he x hx),
    he 114 (by rw [full, tab, row11]; decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma traces (t : Bool) {g : ℕ → ℕ} (ht : turn RGUpper.q g) (hs : short g (cap t)) :
    ∃ m ∈ bank t, graph g = graph (q ∘ unpack m) ∧ g 114 = q (unpack m 114) := by
  obtain ⟨σ,hp,he,hb,hj⟩ := decode_short hs
  have h := restrict hp he ((ref_turn _).mp ht) baseFacts.1
  have hz := (single_free hp h hb 132 114 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).2.1 (by decide)
  have h3 := hj 132 (by cases t <;> decide +kernel) (by decide)
  have h1 := hj 11 (by cases t <;> decide +kernel) (by decide)
  rw [triple] at h3
  rw [fee_eq,row_shape h] at h1
  obtain ⟨m,hm,hv⟩ := enumerate _ (atPath h 27 (by decide)) _ (atPath h 40 (by decide))
    _ hz h3 _ (atPath h 31 (by decide)) _ (atPath h 66 (by decide))
    _ (atPath h 78 (by decide)) _ (atPath h 129 (by decide)) h1 t
    (by rintro rfl; exact exclude hp h hb hj)
  refine ⟨m,hm,map_graph ?_⟩
  have hid : (quick 11).map g = (quick 11).map (q ∘ σ) := by
    refine List.map_congr_left fun x hx => he x ?_
    have hxx : x ∈ row 11 := by rwa [full,tab,List.mem_toFinset]
    exact (mem_filter.mp hxx).1
  rw [hid,← List.map_map,← List.map_map,row_shape h]
  exact congrArg (List.map q) hv

def patterns (J : Finset ℕ) := {p : Finset (ℕ × ℕ) |
    ∃ g : ℕ → ℕ, turn RGUpper.q g ∧ short g J ∧ p = graph g}
open scoped Classical in
def values (J : Finset ℕ) := PhaseRows.rowset.filter fun y =>
    ∃ g : ℕ → ℕ, turn RGUpper.q g ∧ short g J ∧ g 114 = y
def graphs (t : Bool) := (bank t).image fun m => graph (q ∘ unpack m)
def reading (t : Bool) := (bank t).image fun m => q (unpack m 114)

open scoped Classical in
set_option maxRecDepth 8192 in
lemma equality (t : Bool) :
    patterns (cap t) = ↑(graphs t) ∧ values (cap t) = reading t := by
  constructor
  · ext p
    change (∃ g, turn RGUpper.q g ∧ short g (cap t) ∧ p = graph g) ↔ p ∈ graphs t
    constructor
    · rintro ⟨g,ht,hs,rfl⟩
      obtain ⟨m,hm,he,_⟩ := traces t ht hs
      exact mem_image.mpr ⟨m,hm,he.symm⟩
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      exact ⟨_,(tables _ _ hm).1,(tables _ _ hm).2,rfl⟩
  · ext y
    rw [values, mem_filter, reading, mem_image]
    constructor
    · rintro ⟨_,g,ht,hs,rfl⟩
      obtain ⟨m,hm,_,he⟩ := traces t ht hs
      exact ⟨_,hm,he.symm⟩
    · rintro ⟨m,hm,rfl⟩
      have hh := tables _ _ hm
      exact ⟨by
        obtain ⟨_,⟨⟨sur,_⟩,_⟩,_⟩ := hh.2
        rw [← sur]
        exact mem_image_of_mem _ xdata.1,
        _,hh.1,hh.2,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma totals :
    (graphs false).card = 10 ∧ (graphs true).card = 8 ∧
    reading false = reading true ∧
    reading true = {8647,8941,14143,15187,16063} := by
  simp only [graphs,graph,full,tab,row11]
  decide +kernel

lemma solve :
    (patterns (E ∪ {11,132})).ncard = 10 ∧ (patterns B).ncard = 8 ∧
      values (E ∪ {11,132}) = values B ∧
      values B = {8647,8941,14143,15187,16063} := by
  rw [edge_eq,cheap_eq]
  change (patterns (cap false)).ncard = 10 ∧ (patterns (cap true)).ncard = 8 ∧
    values (cap false) = values (cap true) ∧
      values (cap true) = {8647,8941,14143,15187,16063}
  rw [(equality false).1,(equality true).1,(equality false).2,(equality true).2,
    Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact totals

end PathPatterns
end

theorem Conjectures.TriangleLogSaving.Rq04 : (open scoped Classical in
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
let patterns := fun J : Finset ℕ => {p : Finset (ℕ × ℕ) |
  ∃ g : ℕ → ℕ, turn f₀ g ∧ short g J ∧ p = (row 11).image (fun x => (x, g x))}
let values := fun J : Finset ℕ => Q.filter fun q =>
  ∃ g : ℕ → ℕ, turn f₀ g ∧ short g J ∧ g 114 = q
let J := E ∪ {11, 132}
(patterns J).ncard = 10 ∧ (patterns B).ncard = 8 ∧
  values J = values B ∧ values B = {8647, 8941, 14143, 15187, 16063}) := by
  classical
  intro D I tape row rows nonres bit
  have he : bit = PhaseRows.bit := by
    funext y j
    simp only [bit, nonres, PhaseRows.bit, ite_not]
  rw [he]
  have final := PathPatterns.solve
  unfold PathPatterns.patterns PathPatterns.values PathPatterns.turn at final
  rw [← RQ.fixed_eq] at final
  have hq : RGUpper.q = fun x => (RGUpper.permute / 2^(15*x)) % 32768 := by
    funext x
    rw [RGUpper.q, Nat.shiftRight_eq_div_pow]
  rw [hq] at final
  exact final
