import Conjectures.TriangleLogSaving.Rq06.Public
import Conjectures.TriangleLogSaving.Rq06.PageCore

section
/- Derived from the bit projection and parity-check lemmas of Jg11 and Rg02,
   goldbach-proofs revision cd44c8710a3f920943b1be83e880c8fca9abab4a. -/
open Finset
noncomputable section
namespace RQSixNeed
open PhaseRows JR11Code JG11

def cells (i : ℕ) := (List.range 171).filter fun x => (incident x).testBit i
def valTag (σ : ℕ → ℕ) (l : List ℕ) := l.foldr (fun x a => tag (σ x) ^^^ a) 0
def price (σ : ℕ → ℕ) (i : ℕ) :=
  min (decode (valTag σ (cells i))).card (decode (valTag σ (cells i) ^^^ ker)).card

lemma valTag_eq (σ : ℕ → ℕ) (j : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (valTag σ l) j = ∑ x ∈ l.toFinset, dig (tag (σ x)) j := by
  induction l with
  | nil => simp [valTag,digit_zero]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,sum_insert (by simpa using hx)]
    change dig (tag (σ x) ^^^ valTag σ l) j = _
    rw [digit_xor,ih hl]

lemma cells_eq (i : ℕ) : (cells i).toFinset = row i := by
  ext x
  simp only [cells,List.mem_toFinset,List.mem_filter,List.mem_range,row,mem_filter,D,mem_range]
  by_cases hx : x < 171
  · have hxd : x ∈ D := mem_range.mpr hx
    rw [incident_iff hxd]
    simp [row,D,hx]
  simp [hx]

lemma value (σ : ℕ → ℕ) (hσ : ∀ x ∈ D, σ x ∈ D) (hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ))
    (i : ℕ) {u : Finset ℕ} (hu : u ⊆ range 169)
    (hc : cut u = (row i).image (q ∘ σ) ∨ cut u = rowset \ (row i).image (q ∘ σ)) :
    price σ i ≤ u.card := by
  let a := valTag σ (cells i)
  have test (j : ℕ) : dig a j =
      (if j ∈ u then 1 else 0) + (if 167 ∈ u then dig ker j else 0) := by
    rw [← projected_slice ker slice slsub sleven dual hu hc j]
    have hh : slice j ∩ (row i).image (q ∘ σ) =
        ((row i).image (q ∘ σ)).filter (· ∈ slice j) := by ext x; simp [and_comm]
    rw [hh,← sum_boole, sum_image (show Set.InjOn (q ∘ σ) (↑(row i) : Set ℕ) from hi.mono (filter_subset _ _))]
    rw [show dig a j = ∑ x ∈ row i, dig (tag (σ x)) j by
      simpa only [cells_eq] using valTag_eq σ j (cells i)
        (List.nodup_range.filter (fun x => (incident x).testBit i))]
    apply sum_congr rfl
    intro x hx
    exact (RGTwo.stripeIndicator (hσ x (mem_filter.mp hx).1) j).symm
  have hm : u = JG11.decode a ∨ u = JG11.decode (a ^^^ ker) := by
    by_cases hb : 167 ∈ u
    · right
      ext j
      by_cases hj : j ∈ range 169
      · have t := test j
        rw [ite_eq_left hb] at t
        simp only [dig] at t
        simp only [JG11.decode,mem_filter,hj,true_and,Nat.testBit_xor]
        by_cases hh : j ∈ u <;> cases ha : a.testBit j <;> cases hk : ker.testBit j <;>
          simp [ha,hk,hh,CharTwo.add_self_eq_zero] at t ⊢
      · exact iff_of_false (fun h' => hj (hu h')) (fun h' => hj (mem_filter.mp h').1)
    · left
      ext j
      by_cases hj : j ∈ range 169
      · have t := test j
        simp only [ite_eq_right hb,add_zero,dig] at t
        simp only [JG11.decode,mem_filter,hj,true_and]
        by_cases hh : j ∈ u <;> cases ha : a.testBit j <;> simp [ha,hh] at t ⊢
      · exact iff_of_false (fun h' => hj (hu h')) (fun h' => hj (mem_filter.mp h').1)
  rcases hm with rfl|rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma stripe_eq {x : ℕ} (hx : x ∈ D) (j : ℕ) :
    (if q x ∈ RGTwo.stripe j then (1 : K) else 0) = dig (RGTwo.code x) j := by
  have he : q x ∈ RGTwo.stripe j ↔ (RGTwo.code x).testBit j = true := by
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      rwa [← distinct hz hx e]
    exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  simp only [he,dig]

lemma color_sum (σ : ℕ → ℕ) (hσ : ∀ x ∈ D, σ x ∈ D) (hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ))
    (i : ℕ) {u : Finset ℕ} (hu : u ⊆ range 169)
    (hc : cut u = (row i).image (q ∘ σ) ∨ cut u = rowset \ (row i).image (q ∘ σ)) (j : ℕ) :
    (∑ x ∈ row i,dig (RGTwo.code (σ x)) j) = 0 := by
  have hh : RGTwo.stripe j ∩ (row i).image (q ∘ σ) =
      ((row i).image (q ∘ σ)).filter (· ∈ RGTwo.stripe j) := by ext x; simp [and_comm]
  have h := RGTwo.nullCut hu hc j
  rw [hh,← sum_boole,sum_image (show Set.InjOn (q ∘ σ) (↑(row i) : Set ℕ) from hi.mono (filter_subset _ _))] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x hx
  exact (stripe_eq (hσ x (mem_filter.mp hx).1) j).symm


def freeBits : ℕ := 0x5b7fb57e3b92ee5adda420000000000000000000000
def coeff : List ℕ := [
  0x4102354213800810012000000000000000000000000,
  0x0,
  0x4066105611104800800020000000000000000000000,
  0x406484423182880a802000000000000000000000000,
  0x5168211013904210990000000000000000000000000,
  0x5168041611104a00992000000000000000000000000,
  0x402ca50231908a10182000000000000000000000000,
  0x5122314611800a00198020000000000000000000000,
  0x400c841219000800002020000000000000000000000,
  0x514235461392481a112020000000000000000000000,
  0x116eb5462282c21a192020000000000000000000000,
  0x1166b5022280c850812020000000000000000000000,
  0x114484123000c800812000000000000000000000000,
  0x2690442012800a800000000000000000000000000,
  0x114c84542082c20a192000000000000000000000000,
  0xa10442012800a800000000000000000000000000,
  0x1106901020928208990000000000000000000000000,
  0x1106901420908000810000000000000000000000000,
  0x0,
  0x402e940231908a00182000000000000000000000000,
  0x400694563112880a802020000000000000000000000,
  0x402ca50233908a10182000000000000000000000000,
  0x516214561112480a012000000000000000000000000,
  0x400e941231108a00182020000000000000000000000,
  0x512e940231928a0a992020000000000000000000000,
  0x402ca50633908810002000000000000000000000000,
  0x406c80123102c80a000020000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x4e14400012420a182000000000000000000000000,
  0x112634100082000a812000000000000000000000000,
  0x0,
  0x4821440212001a800400000000000000000000000,
  0x1152145000902600192000000000000000000000000,
  0x0,
  0x206902620908800000400000000000000000000000,
  0x1132314602800a10190020000000000000000000000,
  0x0,
  0x42310402124210180000000000000000000000000,
  0x114694142080c000810000000000000000000000000,
  0x0,
  0x20311000800010000020000000000000000000000,
  0x0,
  0x66b5542180c20098a020000000000000000000000,
  0x0,
  0x5142354e3982ca0a192020000000000000000000000,
  0x114e94540812400a012000000000000000000000000,
  0x0,
  0x4231000212421a080000000000000000000000000,
  0x1164800420104000910020000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x1132314612800a101d0020000000000000000000000,
  0x110214061082080ac12020000000000000000000000,
  0x6a145610104800802000000000000000000000000,
  0x0,
  0x1124a16022108210190420000000000000000000000,
  0x1168211000904200990000000000000000000000000,
  0x0,
  0x22141000800000002020000000000000000000000,
  0x106214140092400a012000000000000000000000000,
  0x0,
  0x1926b1040202021a990020000000000000000000000,
  0x0,
  0x3e94102090a202182020000000000000000000000,
  0x42310002124018080000000000000000000000000,
  0x0,
  0x1105a11022908210990400000000000000000000000,
  0x0,
  0x0,
  0xa10400012020a980000000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]
def c (i : ℕ) := coeff.getD i 0
def chain (y : ℕ) (l : List ℕ) :=
  l.foldr (fun i v => (if (incident y).testBit i then c i else 0) ^^^ v) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
lemma chainOK : ∀ y ∈ D, freeBits.testBit y = true → chain y (List.range 175) =
    unit y := by decide +kernel

lemma chain_eval {y : ℕ} (hy : y ∈ D) (x : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (chain y l) x = ∑ i ∈ l.toFinset, if y ∈ row i then dig (c i) x else 0 := by
  induction l with
  | nil => simp [chain, digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    change dig ((if (incident y).testBit i then c i else 0) ^^^ chain y l) x = _
    rw [digit_xor, ih hnd]
    simp only [incident_iff hy]
    split <;> simp [digit_zero]

lemma force (b : ℕ → K) (hb : ∀ i ∈ range 175, ∑ y ∈ row i, b y = 0)
    (hu : ∀ y ∈ D, freeBits.testBit y = false → b y = 0) {x : ℕ} (hx : x ∈ D) : b x = 0 := by
  calc
    b x = ∑ y ∈ D, (if y = x then (1 : K) else 0) * b y := by simp [ite_mul,hx]
    _ = ∑ y ∈ D, ∑ i ∈ range 175, if y ∈ row i then dig (c i) x * b y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      cases h : freeBits.testBit y with
      | false => simp [hu y hy h]
      | true =>
        have hh := chain_eval hy x (List.range 175) List.nodup_range
        rw [List.toFinset_range,chainOK y hy h,digit_unit] at hh
        rw [hh,sum_mul]
        simp only [ite_mul,zero_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum]
      have he : D.filter (fun y => y ∈ row i) = row i := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [he,hb i hi,mul_zero]

theorem forces_color {σ : ℕ → ℕ} (hσ : ∀ x ∈ D, σ x ∈ D) (hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ))
    {m : ℕ → Finset ℕ} (hm : RGTwo.atRow (q ∘ σ) m)
    (hu : ∀ x ∈ D, freeBits.testBit x = false → RGTwo.code (σ x) = RGTwo.code x)
    (x : ℕ) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x := by
  apply Nat.eq_of_testBit_eq
  intro j
  let b := fun y => dig (RGTwo.code (σ y)) j - dig (RGTwo.code y) j
  have hb (i : ℕ) (hi' : i ∈ range 175) : ∑ y ∈ row i, b y = 0 := by
    have ha := color_sum σ hσ hi i (hm i hi').1 (hm i hi').2 j
    have hi0 : Set.InjOn (q ∘ id) (↑D : Set ℕ) := distinct
    have hc := color_sum id (fun _ h => h) hi0 i (filter_subset _ _) (realizes i hi') j
    simp only [id_eq] at hc
    unfold b
    rw [sum_sub_distrib,ha,hc,sub_zero]
  have hh := force b hb (fun y hy he => by unfold b; rw [hu y hy he,sub_self]) hx
  have hq := sub_eq_zero.mp hh
  simp only [dig] at hq
  cases h₁ : (RGTwo.code (σ x)).testBit j <;> cases h₂ : (RGTwo.code x).testBit j <;>
    simp [h₁,h₂] at hq ⊢

end RQSixNeed
end
end

section
open Finset JG11 RQSixRefine
noncomputable section
namespace RQSixData

variable {σ : ℕ → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_append (σ : ℕ → ℕ) (l q : List ℕ) :
    RQSixNeed.valTag σ (l ++ q) = RQSixNeed.valTag σ l ^^^ RQSixNeed.valTag σ q := by
  induction l with
  | nil => simp [RQSixNeed.valTag]
  | cons x l ih =>
    change tag (σ x) ^^^ RQSixNeed.valTag σ (l ++ q) =
      (tag (σ x) ^^^ RQSixNeed.valTag σ l) ^^^ RQSixNeed.valTag σ q
    rw [ih,Nat.xor_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_congr {τ : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, σ x = τ x) :
    RQSixNeed.valTag σ l = RQSixNeed.valTag τ l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change tag (σ x) ^^^ RQSixNeed.valTag σ l = tag (τ x) ^^^ RQSixNeed.valTag τ l
    rw [h x List.mem_cons_self,ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma deck_cost (σ : ℕ → ℕ) (r : ℕ) (hr : r < 53) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r]) :
    RQSixNeed.valTag σ (deck r i) = RQSixNeed.valTag σ (RQSixNeed.cells i) := by
  obtain ⟨hn,he⟩ := (arranged r (mem_range.mpr hr)).2.2 i hi
  change (deck r i).toFinset = (RQSixNeed.cells i).toFinset at he
  apply Nat.eq_of_testBit_eq
  intro j
  have hs := RQSixNeed.valTag_eq σ j (deck r i) hn
  rw [he,← RQSixNeed.valTag_eq σ j (RQSixNeed.cells i) (List.nodup_range.filter _)] at hs
  simp only [dig] at hs
  cases h : (RQSixNeed.valTag σ (deck r i)).testBit j <;>
    cases hk : (RQSixNeed.valTag σ (RQSixNeed.cells i)).testBit j <;> simp [h,hk] at hs ⊢

def Tail (σ : ℕ → ℕ) (i : ℕ) (xs : List ℕ) := RQSixNeed.valTag σ (xs.flatMap (part i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_next (hl : Law σ) (i x : ℕ) (xs : List ℕ) (t : ℕ) (a : ℕ) (ha : a < 971)
    (hc : chosen σ a) (he : xindex.get a = x) :
    t ^^^ Tail σ i (x::xs) =
    (t ^^^ RQSixNeed.valTag (readChoice a) (part i x)) ^^^ Tail σ i xs := by
  have hm : RQSixNeed.valTag σ (part i x) = RQSixNeed.valTag (readChoice a) (part i x) := by
    apply tag_congr
    intro y hy
    exact hl.image a ha hc y (he.symm ▸ (List.mem_filter.mp hy).1)
  simp only [Tail,List.flatMap_cons,tag_append,hm,Nat.xor_assoc]

def Clear (σ : ℕ → ℕ) (seen : ℕ) (xs : List ℕ) : Prop :=
  ∀ k, seen.testBit k = true →
    ∃ a, a < 971 ∧ chosen σ a ∧ yindex.get a = k ∧ xindex.get a ∉ xs

def Output (σ : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma keep (hp : Legal σ) {seen x a : ℕ} {xs : List ℕ}
    (hs : Clear σ seen (x::xs)) (hx : x ∉ xs)
    (ha : a < 971) (hc : chosen σ a) (he : xindex.get a = x) :
    seen &&& (1 <<< yindex.get a) = 0 ∧ Clear σ (seen ||| (1 <<< yindex.get a)) xs := by
  have hg : seen.testBit (yindex.get a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨b,hb,cb,hy,hx'⟩ := hs _ h
    obtain ⟨hya,hma⟩ := (facts ha).2.2.2
    have hmb := (facts hb).2.2.2.2
    rw [hy] at hmb
    have hab := unique testY hp hya hma hmb hc cb
    apply hx'
    rw [hab,he]
    exact List.mem_cons_self
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : yindex.get a = k
    · subst k; simp [Nat.testBit_and,hg]
    simp [Nat.testBit_and,Nat.one_shiftLeft,h]
  intro k h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
    decide_eq_true_eq] at h
  rcases h with h|h
  · obtain ⟨b,hb,cb,hy,hx'⟩ := hs _ h
    exact ⟨b,hb,cb,hy,fun hh => hx' (List.mem_cons_of_mem _ hh)⟩
  exact ⟨a,ha,hc,h,he.symm ▸ hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma trial_ok (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i j : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 91)
    (t u mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial (i != j) (issue i j xs) t u mask seen = true)
    (ht : dose (t ^^^ Tail σ i xs) = true) (hu : dose (u ^^^ Tail σ j xs) = true) :
    Output σ mask xs := by
  induction xs generalizing t u mask seen with
  | nil =>
    simp only [Tail,List.flatMap_nil,RQSixNeed.valTag,List.foldr_nil,Nat.xor_zero] at ht hu
    have hmask : mask ≠ 0 := by
      simpa only [issue,List.map_nil,trial,ht,hu,Bool.not_true,Bool.and_false,
        Bool.or_false,bne_iff_ne] using h
    have live : ∃ k, mask.testBit k = true := by
      by_contra hn
      apply hmask
      apply Nat.eq_of_testBit_eq
      intro k
      have h0 : mask.testBit k = false := Bool.eq_false_iff.mpr fun hh => hn ⟨k,hh⟩
      simp [h0]
    obtain ⟨k,hk⟩ := live
    exact ⟨k,hk,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp nd
    have hb := bd x List.mem_cons_self
    obtain ⟨a,ha,ca⟩ := hc x hb
    obtain ⟨hb',he,_⟩ := (gro testX hb).2 a ha
    obtain ⟨hz,hs'⟩ := keep hp hs hx hb' ca he
    rw [tag_next hl i x xs t a hb' ca he] at ht
    rw [tag_next hl j x xs u a hb' ca he] at hu
    rw [issue,List.map_cons,trial] at h
    have h' := List.all_eq_true.mp h (showCard i j x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    simp only [showCard,hz,show ((0 : ℕ) != 0) = false from rfl,Bool.false_or] at h'
    obtain ⟨k,hk,hpick⟩ := ih hnd (fun y hy => bd y (List.mem_cons_of_mem _ hy))
      _ _ _ _ hs' h' ht hu
    rw [Nat.testBit_and,Bool.and_eq_true] at hk
    refine ⟨k,hk.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hxy|hy
    · subst y; exact ⟨a,ha,ca,hk.2⟩
    exact hpick y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma dose_ok (hl : Law σ) (r : ℕ) (hr : r < 53) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r]) (hp : RQSixNeed.price σ i ≤ 73) :
    dose (RQSixNeed.valTag baseline.get (fixed i) ^^^ Tail σ i (scope r)) = true := by
  have h : RQSixNeed.valTag σ (fixed i) = RQSixNeed.valTag baseline.get (fixed i) :=
    tag_congr fun x hx => hl.fixed x (List.mem_filter.mp hx).1
  have he := deck_cost σ r hr i hi
  rw [deck,tag_append,h] at he
  rw [Tail,he]
  have hw : RQSixLite.weight = RQSix.weight := rfl
  have hk : RQSixLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQSixNeed.price,RQSix.weight_eq,min_le_iff] using hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma woven_of (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    {r : ℕ} (hr : r < 53) (h : exam r = true)
    (cost : ∀ i ∈ [number.get r,nested.get r], RQSixNeed.price σ i ≤ 73) : Woven σ r := by
  obtain ⟨nd,bd,_⟩ := arranged r (mem_range.mpr hr)
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  exact trial_ok hp hc hl (number.get r) (nested.get r) (scope r) nd bd
    (RQSixNeed.valTag baseline.get (fixed (number.get r)))
    (RQSixNeed.valTag baseline.get (fixed (nested.get r))) (rows.get r) 0 zero h
    (dose_ok hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok hl r hr _ (by simp) (cost _ (by simp)))

end RQSixData
end
end

section
open Finset JR11Code JG11 RQSixRefine
noncomputable section
namespace RQSixData
def owner : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x31) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0x0)) (.fork (.tip 0x3f) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x3) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x20) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x3e) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x0)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x8b)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0x0)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x74) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x82)) (.fork (.tip 0x3e) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0x0)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x0)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x82)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1a) (.tip 0x95)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x6) (.tip 0x82)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0xa3)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xe) (.tip 0x0)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x3e) (.tip 0x0)) (.fork (.tip 0x7e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x7e)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x1a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x3) (.tip 0x0)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x31) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0xa3)) (.fork (.tip 0x62) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x0)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x95)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x34) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x4d) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0x0)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x3) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0xa3)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0x8b)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x31) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x8b)) (.fork (.tip 0x46) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1a) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0))) (.fork (.fork (.tip 0x3a) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x3f) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x95)) (.fork (.tip 0x53) (.tip 0x0))) (.fork (.fork (.tip 0x36) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x4a) (.tip 0x0))) (.fork (.fork (.tip 0x2b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x55) (.tip 0x0))) (.fork (.fork (.tip 0x3f) (.tip 0x0)) (.fork (.tip 0x7e) (.tip 0x0)))))))))
def lhs : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x28) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x7) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x26) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x35) (.tip 0x0)) (.fork (.tip 0x78) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x60) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x86)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x23) (.tip 0x0)) (.fork (.tip 0x69) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xd) (.tip 0x0)) (.fork (.tip 0x4e) (.tip 0x0))) (.fork (.fork (.tip 0x2c) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x3b) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x12) (.tip 0x0)) (.fork (.tip 0x4b) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x18) (.tip 0x0)) (.fork (.tip 0x58) (.tip 0x0))) (.fork (.fork (.tip 0x37) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x10) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x71) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x42) (.tip 0x0)) (.fork (.tip 0x7f) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x43) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x33) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2d) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1c) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0x0)) (.fork (.tip 0x49) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x17) (.tip 0x97)) (.fork (.tip 0x5a) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x51) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x8) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0xa6)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x57) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x8c)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2f) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x47) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))))
def rhs : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x2) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x30) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x9) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x27) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x38) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x65) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x8a)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x25) (.tip 0x0)) (.fork (.tip 0x6c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xf) (.tip 0x0)) (.fork (.tip 0x4f) (.tip 0x0))) (.fork (.fork (.tip 0x39) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x21) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x3c) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x14) (.tip 0x0)) (.fork (.tip 0x52) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1d) (.tip 0x0)) (.fork (.tip 0x5b) (.tip 0x0))) (.fork (.fork (.tip 0x3d) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x13) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x73) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x44) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x48) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x40) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x2e) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1f) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x0)) (.fork (.tip 0x4c) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1e) (.tip 0x9a)) (.fork (.tip 0x5f) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x54) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x11) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0xa9)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x5d) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x93)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x32) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x50) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))))))))
def vpoint : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x24)) (.fork (.tip 0x91) (.tip 0x0))) (.fork (.fork (.tip 0x77) (.tip 0x55)) (.fork (.tip 0xa7) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6a) (.tip 0x3e)) (.fork (.tip 0x9d) (.tip 0x0))) (.fork (.fork (.tip 0x85) (.tip 0x8b)) (.fork (.tip 0xa) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x64) (.tip 0x31)) (.fork (.tip 0x98) (.tip 0x0))) (.fork (.fork (.tip 0x7d) (.tip 0x6e)) (.fork (.tip 0x3) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x70) (.tip 0x46)) (.fork (.tip 0xa1) (.tip 0x0))) (.fork (.fork (.tip 0x8d) (.tip 0x0)) (.fork (.tip 0x19) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x2a)) (.fork (.tip 0x94) (.tip 0x0))) (.fork (.fork (.tip 0x7a) (.tip 0x5c)) (.fork (.tip 0xaa) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6d) (.tip 0x41)) (.fork (.tip 0x9f) (.tip 0x0))) (.fork (.fork (.tip 0x88) (.tip 0xa3)) (.fork (.tip 0x15) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x67) (.tip 0x36)) (.fork (.tip 0x9b) (.tip 0x0))) (.fork (.fork (.tip 0x83) (.tip 0x7e)) (.fork (.tip 0x5) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x75) (.tip 0x4d)) (.fork (.tip 0xa4) (.tip 0x0))) (.fork (.fork (.tip 0x8f) (.tip 0x0)) (.fork (.tip 0x20) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x29)) (.fork (.tip 0x92) (.tip 0x0))) (.fork (.fork (.tip 0x79) (.tip 0x56)) (.fork (.tip 0xa8) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6b) (.tip 0x3f)) (.fork (.tip 0x9e) (.tip 0x0))) (.fork (.fork (.tip 0x87) (.tip 0x95)) (.fork (.tip 0xe) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x66) (.tip 0x34)) (.fork (.tip 0x99) (.tip 0x0))) (.fork (.fork (.tip 0x80) (.tip 0x74)) (.fork (.tip 0x4) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x72) (.tip 0x4a)) (.fork (.tip 0xa2) (.tip 0x0))) (.fork (.fork (.tip 0x8e) (.tip 0x0)) (.fork (.tip 0x1a) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x2b)) (.fork (.tip 0x96) (.tip 0x0))) (.fork (.fork (.tip 0x7b) (.tip 0x62)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6f) (.tip 0x45)) (.fork (.tip 0xa0) (.tip 0x0))) (.fork (.fork (.tip 0x89) (.tip 0x0)) (.fork (.tip 0x16) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x68) (.tip 0x3a)) (.fork (.tip 0x9c) (.tip 0x0))) (.fork (.fork (.tip 0x84) (.tip 0x82)) (.fork (.tip 0x6) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x76) (.tip 0x53)) (.fork (.tip 0xa5) (.tip 0x0))) (.fork (.fork (.tip 0x90) (.tip 0x0)) (.fork (.tip 0x22) (.tip 0x0))))))))
def inverseRank : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x51) (.tip 0x89)) (.fork (.tip 0x6c) (.tip 0x0))) (.fork (.fork (.tip 0x73) (.tip 0xa7)) (.fork (.tip 0x7) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x2d) (.tip 0xa8)) (.fork (.tip 0x80) (.tip 0x0))) (.fork (.fork (.tip 0x8c) (.tip 0x0)) (.fork (.tip 0x5c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x78) (.tip 0x98)) (.fork (.tip 0x10) (.tip 0x0))) (.fork (.fork (.tip 0xa6) (.tip 0xaa)) (.fork (.tip 0x3a) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x23) (.tip 0x9f)) (.fork (.tip 0x1e) (.tip 0x0))) (.fork (.fork (.tip 0x4b) (.tip 0x0)) (.fork (.tip 0x2) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x2c) (.tip 0x92)) (.fork (.tip 0x32) (.tip 0x0))) (.fork (.fork (.tip 0x64) (.tip 0xa5)) (.fork (.tip 0x4f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x3d)) (.fork (.tip 0x49) (.tip 0x0))) (.fork (.fork (.tip 0x7a) (.tip 0x0)) (.fork (.tip 0x7f) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x28)) (.fork (.tip 0x54) (.tip 0x0))) (.fork (.fork (.tip 0x4) (.tip 0x0)) (.fork (.tip 0x8a) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x53)) (.fork (.tip 0x2a) (.tip 0x0))) (.fork (.fork (.tip 0x3b) (.tip 0x0)) (.fork (.tip 0x81) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x5a) (.tip 0x1f)) (.fork (.tip 0x7d) (.tip 0x0))) (.fork (.fork (.tip 0x76) (.tip 0xa4)) (.fork (.tip 0x4d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x6b) (.tip 0x37)) (.fork (.tip 0x52) (.tip 0x0))) (.fork (.fork (.tip 0x18) (.tip 0x0)) (.fork (.tip 0x41) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x6d) (.tip 0x82)) (.fork (.tip 0x36) (.tip 0x0))) (.fork (.fork (.tip 0x17) (.tip 0x14)) (.fork (.tip 0x8f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0xe) (.tip 0xa3)) (.fork (.tip 0xa9) (.tip 0x0))) (.fork (.fork (.tip 0x15) (.tip 0x0)) (.fork (.tip 0x5d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x66) (.tip 0x7e)) (.fork (.tip 0x87) (.tip 0x0))) (.fork (.fork (.tip 0x21) (.tip 0x30)) (.fork (.tip 0x8d) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x75) (.tip 0x9e)) (.fork (.tip 0x85) (.tip 0x0))) (.fork (.fork (.tip 0x29) (.tip 0x0)) (.fork (.tip 0x44) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x1b) (.tip 0x94)) (.fork (.tip 0xc) (.tip 0x0))) (.fork (.fork (.tip 0xb) (.tip 0x0)) (.fork (.tip 0x8) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x7b) (.tip 0x39)) (.fork (.tip 0x83) (.tip 0x0))) (.fork (.fork (.tip 0x38) (.tip 0x0)) (.fork (.tip 0x7c) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x71) (.tip 0x74)) (.fork (.tip 0x72) (.tip 0x0))) (.fork (.fork (.tip 0x63) (.tip 0x58)) (.fork (.tip 0x84) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x97) (.tip 0x99)) (.fork (.tip 0x31) (.tip 0x0))) (.fork (.fork (.tip 0x19) (.tip 0x0)) (.fork (.tip 0x1c) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x68) (.tip 0x9b)) (.fork (.tip 0x20) (.tip 0x0))) (.fork (.fork (.tip 0x6a) (.tip 0x4c)) (.fork (.tip 0x55) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x1) (.tip 0xa2)) (.fork (.tip 0x79) (.tip 0x0))) (.fork (.fork (.tip 0xa) (.tip 0x0)) (.fork (.tip 0x91) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x96)) (.fork (.tip 0x33) (.tip 0x0))) (.fork (.fork (.tip 0x57) (.tip 0x48)) (.fork (.tip 0x3c) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x70) (.tip 0x93)) (.fork (.tip 0x45) (.tip 0x0))) (.fork (.fork (.tip 0x22) (.tip 0x0)) (.fork (.tip 0x3e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xd) (.tip 0x9d)) (.fork (.tip 0x40) (.tip 0x0))) (.fork (.fork (.tip 0x24) (.tip 0x0)) (.fork (.tip 0x3f) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x2f) (.tip 0x1d)) (.fork (.tip 0x34) (.tip 0x0))) (.fork (.fork (.tip 0x2e) (.tip 0x0)) (.fork (.tip 0x9c) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x86) (.tip 0x43)) (.fork (.tip 0x27) (.tip 0x0))) (.fork (.fork (.tip 0x16) (.tip 0x11)) (.fork (.tip 0x8e) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x61) (.tip 0x9a)) (.fork (.tip 0x2b) (.tip 0x0))) (.fork (.fork (.tip 0x69) (.tip 0x0)) (.fork (.tip 0x62) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x8b)) (.fork (.tip 0x12) (.tip 0x0))) (.fork (.fork (.tip 0x25) (.tip 0x0)) (.fork (.tip 0x90) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x4e) (.tip 0xa0)) (.fork (.tip 0xf) (.tip 0x0))) (.fork (.fork (.tip 0x60) (.tip 0x0)) (.fork (.tip 0x65) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x67) (.tip 0x46)) (.fork (.tip 0x50) (.tip 0x0))) (.fork (.fork (.tip 0x1a) (.tip 0x5b)) (.fork (.tip 0x9) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x77) (.tip 0x95)) (.fork (.tip 0x42) (.tip 0x0))) (.fork (.fork (.tip 0x26) (.tip 0x0)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x6f) (.tip 0x4a)) (.fork (.tip 0x13) (.tip 0x0))) (.fork (.fork (.tip 0x35) (.tip 0x0)) (.fork (.tip 0x56) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x3) (.tip 0xa1)) (.fork (.tip 0x5f) (.tip 0x0))) (.fork (.fork (.tip 0x47) (.tip 0x0)) (.fork (.tip 0x6e) (.tip 0x0)))))))))
def startPack : ℕ := 7084036123302300199217467688750299621093086587221592295488588962438471911243944494557113350746604108913251001119540558692831657928660264031627775682935576710362137279042297399664605297906912824965438716144395800827974809144090878283446425779435717489869428572225403385067485048612552874925165518356064338890273450963685193783767131644532866775058604274421049352050048876444986508785887063382924496743124690580449462670817080485087341943665266896873898030224343112123720811818786332493305436590083285316298472774978943545805766151012477471243461424118780657221649671497694857818282549415405155559789707316831340477326163259987085292216115834323263425165291908261433225629797202791408007988135045876383013073318304768713480011038188316315299564980207333237103080237146351349

def fzero (x : ℕ) := (startPack / 2^(15*x)) % 32768
def near (x : ℕ) := RQSix.U.filter fun y =>
  x ≠ y ∧ ∃ i ∈ RQSix.E, x ∈ row i ∧ y ∈ row i
def turn (f g : ℕ → ℕ) : Prop :=
  ∀ x ∈ RQSix.U, (near x).card = 2 → g x = f x ∧ (near x).image g = (near x).image f

def twist (f g : ℕ → ℕ) : Prop :=
  ∀ c ∈ centers, g c = f c ∧
    ((g (lhs.get c) = f (lhs.get c) ∧ g (rhs.get c) = f (rhs.get c)) ∨
      (g (lhs.get c) = f (rhs.get c) ∧ g (rhs.get c) = f (lhs.get c)))

def adjacent (x : ℕ) := ((RQSix.eSet.filter fun i => x ∈ RQSix.tab i).biUnion RQSix.tab).erase x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma near_eq (x : ℕ) : near x = adjacent x := by
  ext y
  simp only [near,RQSix.U,mem_filter,mem_biUnion,RQSix.edge_eq,RQSix.full,
    adjacent,mem_erase]
  constructor
  · rintro ⟨_,h,i,hi,hx,hy⟩
    exact ⟨Ne.symm h,i,⟨hi,hx⟩,hy⟩
  rintro ⟨h,i,⟨hi,hx⟩,hy⟩
  exact ⟨⟨i,hi,hy⟩,Ne.symm h,i,hi,hx,hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem centers_ok : ∀ c ∈ centers,
    c ∈ RQSix.uSet ∧ (adjacent c).card = 2 ∧ adjacent c = {lhs.get c,rhs.get c} ∧
      c ∈ D ∧ lhs.get c ∈ D ∧ rhs.get c ∈ D := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem deg_ok : ∀ c ∈ RQSix.uSet, (adjacent c).card = 2 → c ∈ centers := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem turn_iff (f g : ℕ → ℕ) : turn f g ↔ twist f g := by
  simp only [turn,RQSix.fixed_eq,near_eq]
  constructor
  · intro h c hc
    obtain ⟨hu,hn,he,_⟩ := centers_ok c hc
    obtain ⟨hh,hh'⟩ := h c hu hn
    rw [he,image_insert,image_singleton,image_insert,image_singleton] at hh'
    refine ⟨hh,?_⟩
    have hm : ∀ y, y = g (lhs.get c) ∨ y = g (rhs.get c) ↔
        y = f (lhs.get c) ∨ y = f (rhs.get c) := by
      intro y
      simpa only [mem_insert,mem_singleton] using Finset.ext_iff.mp hh' y
    have h₁ := hm (g (lhs.get c))
    have h₂ := hm (g (rhs.get c))
    have h₃ := hm (f (lhs.get c))
    have h₄ := hm (f (rhs.get c))
    grind
  intro h c hu hn
  have hc := deg_ok c hu hn
  obtain ⟨hh,h'⟩ := h c hc
  refine ⟨hh,?_⟩
  rw [(centers_ok c hc).2.2.1,image_insert,image_singleton,image_insert,image_singleton]
  rcases h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂]
  ext y
  simp [or_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem base_ok : ∀ x ∈ D, baseline.get x ∈ D ∧ q (baseline.get x) = fzero x ∧
    baseline.get (inverseRank.get x) = x ∧
    (RQSixNeed.freeBits.testBit x = false → x ∈ RQSix.uSet) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem owner_ok : ∀ x ∈ RQSix.uSet,
    let c := owner.get x
    c ∈ centers ∧ (x = c ∨ x = lhs.get c ∨ x = rhs.get c) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem path_ok : ∀ c ∈ centers, c ∈ RQSix.uSet ∧ lhs.get c ∈ RQSix.uSet ∧ rhs.get c ∈ RQSix.uSet ∧
    RGTwo.code (baseline.get c) = RGTwo.code c ∧
    RGTwo.code (baseline.get (lhs.get c)) = RGTwo.code (lhs.get c) ∧
    RGTwo.code (baseline.get (rhs.get c)) = RGTwo.code (rhs.get c) ∧
    RGTwo.code (lhs.get c) = RGTwo.code (rhs.get c) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem free_ok : ∀ i ∈ range 51, vpoint.get i ∈ D ∧ vpoint.get i ∉ RQSix.uSet ∧
    ∀ t ∈ D, RGTwo.code t = RGTwo.code (vpoint.get i) →
      inverseRank.get t ∈ RQSix.uSet ∨ ∃ a ∈ xlist i,
        source.get a = vpoint.get i ∧ target.get a = t := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem leaf_ok : ∀ i ∈ Ico 51 91,
    vpoint.get i ∈ centers ∧ ∀ y ∈ [lhs.get (vpoint.get i),rhs.get (vpoint.get i)],
      ∃ a ∈ xlist i, source.get a = lhs.get (vpoint.get i) ∧ target.get a = baseline.get y := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem choice_ok : ∀ i ∈ range 91, ∀ a ∈ xlist i, ∀ y ∈ piece i,
    (y = source.get a ∧ readChoice a y = target.get a) ∨
    (vpoint.get i ∈ centers ∧ source.get a = lhs.get (vpoint.get i) ∧
      y = rhs.get (vpoint.get i) ∧
      (target.get a = baseline.get (lhs.get (vpoint.get i)) →
        readChoice a y = baseline.get (rhs.get (vpoint.get i))) ∧
      (target.get a = baseline.get (rhs.get (vpoint.get i)) →
        readChoice a y = baseline.get (lhs.get (vpoint.get i)))) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem included : RQSix.uSet ⊆ D := by decide +kernel
end RQSixData
end
end

section
open Finset JR11Code JG11 RQSixRefine
noncomputable section
namespace RQSixData

variable {σ : ℕ → ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma frozen (ht : twist baseline.get σ) (x : ℕ) (hx : x ∈ RQSix.uSet) :
    RGTwo.code (σ x) = RGTwo.code x ∧
      ∃ y ∈ RQSix.uSet, σ y = baseline.get x := by
  let c := owner.get x
  have facts : c ∈ centers ∧ (x = c ∨ x = lhs.get c ∨ x = rhs.get c) := owner_ok x hx
  obtain ⟨hc,hl,hr,hcc,hcl,hcr,hlr⟩ := path_ok c facts.1
  obtain ⟨fc,hpair⟩ := ht c facts.1
  rcases facts.2 with e|e|e
  · rw [e]
    exact ⟨by rw [fc,hcc],c,hc,fc⟩
  · rw [e]
    rcases hpair with h|h
    · exact ⟨by rw [h.1,hcl],_,hl,h.1⟩
    exact ⟨by rw [h.1,hcr,hlr],_,hr,h.2⟩
  rw [e]
  rcases hpair with h|h
  · exact ⟨by rw [h.2,hcr],_,hr,h.2⟩
  exact ⟨by rw [h.2,hcl,hlr],_,hl,h.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma coverX (ht : twist baseline.get σ) (hp : Legal σ)
    (hd : ∀ x ∈ D, σ x ∈ D)
    (hc : ∀ x ∈ D, RGTwo.code (σ x) = RGTwo.code x) : Cover σ xlist := by
  intro i hi
  by_cases hf : i < 51
  · obtain ⟨hx,hx',h⟩ := free_ok i (mem_range.mpr hf)
    have hy := hd _ hx
    rcases h _ hy (hc _ hx) with hin|⟨a,ha,hs,he⟩
    · obtain ⟨y,hy',hh⟩ := (frozen ht _ hin).2
      rw [(base_ok _ hy).2.2.1] at hh
      have eq := hp y (mem_range.mp (included hy')) _ (mem_range.mp hx) hh
      exact (hx' (eq ▸ hy')).elim
    exact ⟨a,ha,by rw [chosen,hs,he]⟩
  obtain ⟨hv,h⟩ := leaf_ok i (mem_Ico.mpr ⟨le_of_not_gt hf,hi⟩)
  rcases (ht _ hv).2 with h1|h1
  · obtain ⟨a,ha,hs,he⟩ := h (lhs.get (vpoint.get i)) (by simp)
    exact ⟨a,ha,by rw [chosen,hs,he,h1.1]⟩
  obtain ⟨a,ha,hs,he⟩ := h (rhs.get (vpoint.get i)) (by simp)
  exact ⟨a,ha,by rw [chosen,hs,he,h1.1]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma readLaw (ht : twist baseline.get σ) : Law σ := by
  refine ⟨fun c hc => (ht c hc).1,?_⟩
  intro a ha ca y hy
  obtain ⟨hi,hmem⟩ := (facts ha).2.2.1
  rcases choice_ok _ (mem_range.mpr hi) a hmem y hy with ⟨he,hh⟩|⟨hc,hs,hy',h1,h2⟩
  · rw [hh,he]; exact ca
  unfold chosen at ca
  rw [hs] at ca
  rcases (ht _ hc).2 with h|h
  · rw [h1 (ca.symm.trans h.1),hy',h.2]
  rw [h2 (ca.symm.trans h.1),hy',h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma lower {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn fzero g) (hs : RQSix.short g J) :
    ∃ σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      ∀ i ∈ J, i < 175 → RQSixNeed.price σ i ≤ 73 := by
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
  have hp : Legal σ := by
    intro x hx y hy he
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q he)
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = fzero y) :
      σ x = baseline.get y :=
    distinct (hd _ hx) (base_ok _ hy).1
      ((hq _ hx).2.trans (he.trans (base_ok _ hy).2.1.symm))
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hm : RGTwo.atRow (q ∘ σ) m := by
    intro i h
    have hrow : (row i).image (q ∘ σ) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩
  have col := RQSixNeed.forces_color hd hi hm fun x hx he =>
    (frozen ht' x ((base_ok x hx).2.2.2 he)).1
  refine ⟨σ,hp,coverX ht' hp hd col,readLaw ht',?_⟩
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  exact (RQSixNeed.value σ hd hi i hv.1 hv.2).trans (small i hJ)

end RQSixData
end
end

section
open Finset JR11Code
noncomputable section
namespace RQSixData

def plan : List (ℕ × Finset ℕ) := [
  (0x665a12772821a49a6a0a96158890a8859361a0111797633024591691056b958b6c801e7d0309a25e8a7c077486427e5022790889468d81010c2098567f9f400629330f9b347b998e73413b5f132570a70284a17a6f694c9c52003f641b62a9388f548347875557a57672456d7592653c68042f944a3e5d4d4451a61d103d9e535c368c3743182d2b35264971589d820e2731322a233a4b4faaa3485b1a0d2e4e39606e67140b2c1f19781c, {109, 116, 154, 157, 162}),
  (0x7d2812a05a41219a5998801509428d9b935e17111e970c9579290691056b308b035677226c5013248a7c967486467e0f906a088916348120840188857f0a33666340079fa83ba28e73997b02a42570a75f61a17a6f69009c524c3f641b62a9388f54a5478755768357724d6d75943c6568043e924a2f5d4544518c1d103d9e535c36a63743182d2b35264971589d820e2731322a233a4b4faaa3485b1a0d2e4e39606e67140b2c1f78191c, {109, 112, 116, 154, 157}),
  (0x7d5a66a02859a29a6a1e89079f22a8889341961117971395290c1691616b308b037709426c565e798a74157c86467e0a349908508d12810105200f857f9b330624409880907b218e73633b5f842570a702a4a17a6f69009c524c3f1b6462a9388f548347875576a557724d6d75923c6568042f944a3e5d451d51a6443d109e535c368c4337182d2b35264982589d710e2731322a233a4b48aaa34f5b1a0d4e2e39606e67140b2c1f78191c, {109, 112, 116, 162}),
  (0xa82812155aa4219a2996989ba0908d0a93241e1185975e3079052213846b958b6c775642039f6a618a7c177486067e097d0c0850163481019920880f7f07406663338089463ba28e73917b5f597a70a70241a1256f69009c524c471b646254388fa9a53f8755768357724d6d7594653c68043e924a2f5d451d518c44103d9e535c36a63743182d2b35264982589d710e2731322a233a4b4faa6e485b1a0d4e2e3960a367140b2c1f19781c, {109, 112, 154, 162}),
  (0x7d5a22a02859a49a1356891e8012a80993290f118897a29579840691616b308b6c179642039f5e418a74077c86467e0a906a0850168d8101052077857f9b336624409815343b998e73637b5f0c2570a70221a17a6f69009c524c3f1b6462a9388f548347875576a557724d6d75923c6568043e944a2f5d451d51a6443d109e535c368c4337182d2b35264982589d710e2731322a233a4b48aaa34f5b1a0d2e4e39606e67140b2c1f78191c, {109, 112, 157, 162}),
  (0x345a12882879219a139f98560f908d8993841e110a9759304129220c616b958b039b077d6c155e918a7c177486420885a86a7e5016068120990180967fa0336663400977463ba28e73247b02a42570a75f05a17a6f694c9c5200471b646254388fa9a53f8755768357724d6d7594653c68043e924a2f5d451d518c44103d9e535c36a63743182d2b35264982589d710e2731322a233a4b4faa6e485b1a0d4e2e3960a367140b2c1f19781c, {112, 116, 154, 162}),
  (0x7d5a12172859a49a6a8988a01e06a8569329961107975e9541a22291846b308b6c778042039861248a749f7c86467e0f90630850168d8101052009857f9b33660c400a15343b998e73217b5f132570a70279a17a6f69009c524c3f1b6462a9388f548347875576a557724d6d7592653c68043e944a2f5d451d51a644103d9e535c368c4337182d2b35264982589d710e2731322a233a4b48aaa34f5b1a0d4e2e39606e67140b2c1f78191c, {112, 116, 157, 162}),
  (0x7d2846775a0ca49aa20715a01e6ba80a935e881196972995415942910534308b6c9b8066035013798a7c097486067e98126a0889168d8101992085567f0f339063409f17223b248e73847b5f612570a70221a17a6f694c9c5200471b6462a9388f54833f875576a557724d6d75943c6568042f924a3e5d4544518c1d3d109e535c36a64337182d2b35264982589d710e2731322a233a4b48aaa34f5b1a0d2e4e39606e67140b2c1f78191c, {112, 154, 157, 162})]

def rotated : ℕ := 0x7d5a1277280c919a6a071588898d229b93411e1117971395218e9029616b308b6c9f0aa80385a4248a7c0f7486420898065e7e5066168101992056967f8040467933a0093467a2057363605f59252ca70284a17a6f694c9c5200471b6462a9388f54833f875576a557724d6d75943c65689e3e924a2f5d451d518c44103d04535c36a63743182d2b35264982589d710e2731322a233aaa484ba34f5b1a0d4e2e393b6e7b140b701f78191c

def tau := Equiv.swap (4 : ℕ) 92 * Equiv.swap (7 : ℕ) 96 * Equiv.swap (9 : ℕ) 101
def Can (f : ℕ → ℕ) (J : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn f g ∧ RQSix.short g (RQSix.bSet ∪ J)
def Good (J : Finset ℕ) : Prop := J.card ≤ 4 ∨ 112 ∉ J ∨ 162 ∉ J

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
lemma validated : ∀ w ∈ plan, RQSix.certified w.1 false = true ∧
    (∀ i ∈ RQSix.bSet ∪ w.2, RQSix.cheap w.1 i = true) ∧
    twist fzero (q ∘ RQSix.unpack w.1) := by
  unfold twist
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma enough : ∀ J ∈ RQSix.hSet.powerset, Good J → ∃ w ∈ plan, J ⊆ w.2 := by
  unfold Good
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma rotatedOK : RQSix.certified rotated false = true ∧
    (∀ i ∈ RQSix.bSet ∪ RQSix.hSet, RQSix.cheap rotated i = true) ∧
    twist (fun x => fzero (tau x)) (q ∘ RQSix.unpack rotated) := by
  unfold twist
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma positive {J : Finset ℕ} (hj : J ∈ RQSix.hSet.powerset) (hg : Good J) : Can fzero J := by
  obtain ⟨w,hw,sub⟩ := enough J hj hg
  obtain ⟨hc,hb,ht⟩ := validated w hw
  refine ⟨_,(turn_iff _ _).mpr ht,RQSix.witness hc ?_⟩
  intro i hi
  apply hb i
  rcases mem_union.mp hi with h|h
  · exact mem_union.mpr (Or.inl h)
  exact mem_union.mpr (Or.inr (sub h))

lemma extra : Can (fun x => fzero (tau x)) RQSix.hSet :=
  ⟨_,(turn_iff _ _).mpr rotatedOK.2.2,RQSix.witness rotatedOK.1 rotatedOK.2.1⟩

end RQSixData
end
end
