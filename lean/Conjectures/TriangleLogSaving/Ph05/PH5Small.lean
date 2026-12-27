import Conjectures.TriangleLogSaving.Ph05.PH5Stationary
import Conjectures.TriangleLogSaving.Ph05.PH5Tiny
import Conjectures.TriangleLogSaving.Ph05.PH5Tiny1
import Conjectures.TriangleLogSaving.Ph05.PH5Tiny12
import Conjectures.TriangleLogSaving.Ph05.PH5Tiny6
import Conjectures.TriangleLogSaving.Ph05.PH5Transport

/- PH5Tiny0 -/
section
/- SPDX-License-Identifier: Apache-2.0
   PH05 branch 424. Paired minimal 179-row subsystems.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.Tiny

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data0 : valid 0 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch0_0 : ((List.range' 0 40).all (sub 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch0_40 : ((List.range' 40 78).all (sub 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch0_118 : ((List.range' 118 26).all (sub 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch0_144 : ((List.range' 144 21).all (sub 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch0_165 : ((List.range' 165 14).all (sub 0)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start0 : audit 0 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 0) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch0_0,batch0_40,batch0_118,batch0_144,batch0_165,Bool.and_self]

end F.Tiny
end

/- PH5Branch424 -/
section
/- SPDX-License-Identifier: Apache-2.0
   PH05 branch 424. Paired minimal 179-row subsystems.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.Tiny
open Finset
open scoped Classical

def base (i : ℕ) := if i < 169 then main i else if i = 169 then Choices.mask 43 else Choices.mask 630
def missing : Finset ℕ := {2,11}
def den (j : ℕ) : ℕ := if j = 2 then 10 else 3386940
def coeffWord : ℕ := 0x20488a161810472c34042310e24fb7309cf9d89071e23fed8b14fd0e0e5d70c73ac8845b0d61fd073929967ca37b7a46a108246cda14cda4c7621ac4ca3cd266cbc93a881095cc2853b0cd2607f994cd0b0c439785ce69d37853b16b4c70bfa07a5378ba2364408c193247042f043ba1a19a9a30f6eefc7fb398484d552092018f5d3c8777cb4272d3217e0d70ed0dd8d425e05e136f2f9f74171f3f4b716da4c52061d65480de6c385c5aa63aee6213a7c40f5c2205d5d525578c7182c0b8ea8af4649f3630dca61bcfb481af1188b600848402b18d7b9926d29885a35c3f2f591c2d590943898b33b8c35ea9330c7f78b327f8a0ec2a4df7be21630a1063d58a7bd9837914027716b8d8c6d47c6eea59ffaa2abfa68be1d98b16dac480cf5246d6610ac3c87bb5fe3e8ea025707b1317c0c8c0288370acc1a0b3212d5a3c5894524121242786220d9f20ccdb5ca3144982a065e09b96c473ef5e28ad4c1368e78cd301c5e35e2252ff020d7119460fc8b24d1220bf4c22db5e0cc02b48bd3941f6a072660c60b0c01c80b2fc51932416fa8c0884ed4a0d438443d5f1977f80c4516861c1d0382c1d1ed1d51557b34952b7e38141c2a00b690c3a286eb21e1ff92c24b0fc88bb0e339a0c9b9fd74d33a6a6bc7c0f684cc1a8698dd194e96f3c0074b4487beee83e2e77decb379f5297ff9a6685d9a8416e6b00b830601c63a08e29d9d7564f5b954b59c00692ce51c6703f6e390026bbffffd9ffffecfffff67ffffb3ffffd9ffffed00000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000007000003800001c00000e00001b000003800001c00000e000007000003800001c00000e000007000003800001c00000e000007000003800001c00000e000007000003800001c00000e000007000003
def weight (j i : ℕ) : ℤ :=
  (((coeffWord >>> (25*((if j = 2 then 0 else 171)+i))) % 2^25 : ℕ) : ℤ) - 2^24
def supp (j : ℕ) := (range 171).filter fun i => weight j i ≠ 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem check :
    ∀ j ∈ missing, 0 < den j ∧
      ∀ x ∈ D, (∑ i ∈ supp j, if (base i).testBit x then -weight j i else weight j i) =
         if (addMask j).testBit x then -(den j : ℤ) else den j := by
  decide +kernel

theorem recover {j : ℕ} (hj : j ∈ missing) (d : ℕ → ℝ)
    (hd : ∀ i ∈ range 171, lin (paint (base i)) d = 0) : lin (paint (addMask j)) d = 0 := by
  obtain ⟨nz,eq⟩ := check j hj
  have h : (den j : ℝ) * lin (paint (addMask j)) d =
      ∑ i ∈ supp j, (weight j i : ℝ) * lin (paint (base i)) d := by
    unfold lin
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := supp j)]
    refine sum_congr rfl ?_
    intro x hx
    have t := congrArg (fun y : ℤ => (y : ℝ)) (eq x hx)
    rw [Int.cast_sum] at t
    trans (∑ i ∈ supp j,
      ((if (base i).testBit x then -weight j i else weight j i : ℤ) : ℝ)) * d x
    · rw [t]
      by_cases e : (addMask j).testBit x <;> simp [paint,hx,e]
    rw [Finset.sum_mul]
    refine sum_congr rfl ?_
    intro i _
    by_cases e : (base i).testBit x <;> simp [paint,hx,e]
  have z : (den j : ℝ) * lin (paint (addMask j)) d = 0 := by
    rw [h]
    apply sum_eq_zero
    intro i hi
    rw [hd _ (mem_filter.mp hi).1,mul_zero]
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast nz.ne')

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem classify :
    (∀ i ∈ Twin.board, (i < 169) ∨
         (i-169 ∈ PH4.Span.oldQuiet ∧ main i = addMask (i-169)) ∨
         (i-169 ∈ missing ∧ main i = addMask (i-169)) ∨
         main i = Choices.mask 43 ∨ main i = Choices.mask 630) ∧
    (∀ h ∈ range 18, sig h 172 = Choices.mask 43 ∧ sig h 175 = Choices.mask 630) := by
  decide +kernel

theorem rank {h : ℕ} (hh : h ∈ range 18) (z : ℕ → ℝ)
    (hz : ∀ i ∈ range 179, lin (row h i) z = 0) :
    ∀ x ∈ D, z x = 0 := by
  have hb (i : ℕ) (hi : i < 169) : lin (paint (main i)) z = 0 := by
    have hv := hz i (mem_range.mpr (by omega))
    rwa [row,sig,ite_eq_left hi] at hv
  have ha : lin (paint (Choices.mask 43)) z = 0 := by
    rw [← (classify.2 h hh).1]
    exact hz 172 (by decide)
  have hc : lin (paint (Choices.mask 630)) z = 0 := by
    rw [← (classify.2 h hh).2]
    exact hz 175 (by decide)
  have hr : ∀ i ∈ range 171, lin (paint (base i)) z = 0 := by
    intro i hi
    unfold base
    split
    · exact hb i ‹_›
    split
    · exact ha
    exact hc
  have hB : ∀ U ∈ B, lin U z = 0 := by
    rw [B,← Twin.deck, image_image]
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have h' := hb i (mem_range.mp hi)
    rw [main,ite_eq_left (mem_range.mp hi)] at h'
    exact h'
  apply Twin.baseRank
  intro i hi
  rw [Twin.row]
  rcases classify.1 i hi with lt | ⟨hj,e⟩ | ⟨hj,e⟩ | e | e
  · exact hb i lt
  · rw [e]
    by_contra hn
    exact PH4.Span.quiet hj ⟨z,hB,hn⟩
  · rw [e]
    exact recover hj z hr
  · exact Eq.mpr (congrArg (fun m => lin (paint m) z = 0) e) ha
  exact Eq.mpr (congrArg (fun m => lin (paint m) z = 0) e) hc

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem distinct : ∀ h ∈ range 18, ∀ i ∈ range 179, 169 ≤ i →
    ∀ j ∈ range i, sig h i % 2^171 ≠ sig h j % 2^171 := by
  decide +kernel

theorem row_ne {h : ℕ} (hh : h ∈ range 18) :
    ∀ i ∈ range 179, ∀ j ∈ range 179, i ≠ j → row h i ≠ row h j := by
  have go {i j : ℕ} (hi : i ∈ range 179) (lt : j < i) : row h i ≠ row h j := by
    intro eq
    by_cases hii : 169 ≤ i
    · exact distinct h hh i hi hii j (mem_range.mpr lt) (Twin.same eq)
    have hjj : j < 169 := by omega
    have hij : i < 169 := by omega
    have q := PH4.row_ne i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) (by omega)
    rw [row,row,sig,sig,ite_eq_left hij,ite_eq_left hjj] at eq
    rw [PH4.row,PH4.row,PH4.sig,PH4.sig,ite_eq_left hij,ite_eq_left hjj] at q
    exact q eq
  intro i hi j hj hn he
  rcases lt_or_gt_of_ne hn with lt | lt
  · exact go hj lt he.symm
  exact go hi lt he

end F.Tiny


/- SPDX-License-Identifier: Apache-2.0
   PH05 branch 424. Paired minimal 179-row subsystems.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.Tiny
open Finset
open scoped Classical
open F.Run (sum_lin sub_lin)

variable {sheet : ℕ}
theorem pk (u : ℕ → ℤ) : lane u = pack u := by
  rw [lane,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

def Rel (sheet : ℕ) (u : ℕ → ℤ) := ∀ z : ℕ → ℝ, ∑ i ∈ range 179, (u i : ℝ) * lin (row sheet i) z = 0

theorem rel {u : ℕ → ℤ} (h : assoc sheet u) : Rel sheet u := by
  intro z
  unfold lin
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro x hx
  let sign := fun i => if (sig sheet i).testBit x then -u i else u i
  have hs := beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_range.mpr (mem_range.mp hx)))
  have ht : ∑ i ∈ range 179, sign i = 0 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact hs
  have hcast : ∑ i ∈ range 179, (sign i : ℝ) = 0 := by exact_mod_cast ht
  rw [← zero_mul (z x),← hcast,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [sign,row,paint,mem_filter,hx,true_and]
  split <;> simp

theorem mix_rel (data : valid sheet) (m : Mix) : Rel sheet (m.value sheet) := by
  intro z
  obtain ⟨_,_,_,_,ha,hb,hc,hd⟩ := data
  have single (i : ℕ) : (m.value sheet i : ℝ) * lin (row sheet i) z =
      (m.p : ℝ) * ((a sheet i : ℝ) * lin (row sheet i) z) + (m.q : ℝ) * ((b sheet i : ℝ) * lin (row sheet i) z) +
      (m.r : ℝ) * ((c sheet i : ℝ) * lin (row sheet i) z) + (m.t : ℝ) * ((d sheet i : ℝ) * lin (row sheet i) z) := by
    unfold Mix.value
    push_cast
    ring
  simp_rw [single]
  simp only [sum_add_distrib,← mul_sum,rel ha z,rel hb z,rel hc z,rel hd z,mul_zero,add_zero]

theorem mix_lane (sheet : ℕ) (m : Mix) : lane (m.value sheet) = m.word sheet := by
  rw [Mix.word,← pk,← pk,← pk,← pk]
  simp only [lane,Mix.value,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem flags_iff (s : List ℕ) (i : ℕ) : (flags s).testBit (128*i+127) = true ↔ i ∈ s := by
  induction s with
  | nil => simp [flags]
  | cons j s ih =>
    change (2^(128*j+127) ||| flags s).testBit (128*i+127) = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,List.mem_cons]
    simp only [decide_eq_true_eq, Nat.add_right_cancel_iff]
    apply or_congr_left
    omega

theorem scale {x : ℤ} {u : ℕ → ℤ} {i : ℕ} (hx : x.natAbs < 2^91)
    (hu : fits u) (hi : i ∈ range 179) : |x * u i| ≤ (2:ℤ)^120 := by
  have he := of_decide_eq_true (List.all_eq_true.mp hu i (List.mem_range.mpr (mem_range.mp hi)))
  have ha : |x| ≤ (2:ℤ)^91 := by rw [abs_le]; omega
  have hb : |u i| ≤ (2:ℤ)^29 := by rw [abs_le]; omega
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem proof (data : valid sheet) {s : List ℕ} (hs : keep sheet s = true) :
    ∀ i ∈ range 179, (combo sheet s).value sheet i = 0 ↔ i ∈ s := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hr⟩,ht⟩,hs⟩,w⟩ := hs
  have bnd : ∀ i ∈ range 179, |(combo sheet s).value sheet i| < (2:ℤ)^126 := by
    intro i hi
    obtain ⟨ha,hb,hc,hd,_⟩ := data
    have u := scale hp ha hi
    have v := scale hq hb hi
    have y := scale hr hc hi
    have z := scale ht hd hi
    rw [abs_le] at u v y z
    rw [abs_lt]
    unfold Mix.value
    omega
  intro i hi
  constructor
  · intro eq
    have hb := bit bnd hi eq
    rw [mix_lane] at hb
    have e := congrArg (fun n : ℕ => n.testBit (128*i+127)) w
    have ht := (flags_iff pool i).mpr (List.mem_range.mpr (mem_range.mp hi))
    apply (flags_iff s i).mp
    simpa only [Nat.testBit_or,Nat.testBit_and,hb,ht,Bool.true_and,Bool.true_or] using e.symm
  intro mem
  exact beq_iff_eq.mp (List.all_eq_true.mp hs i mem)

theorem extinguish (data : valid sheet) {s : List ℕ} (hs : keep sheet s = true) (z : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ range 179) (hj' : j ∉ s)
    (ho : ∀ i ∈ range 179, i ∉ s → i ≠ j → lin (row sheet i) z = 0) : lin (row sheet j) z = 0 := by
  have h := mix_rel data (combo sheet s) z
  rw [sum_eq_single_of_mem j hj] at h
  · have hn : ((combo sheet s).value sheet j : ℝ) ≠ 0 := by exact_mod_cast mt (proof data hs j hj).mp hj'
    exact (mul_eq_zero.mp h).resolve_left hn
  intro i hi hn
  by_cases m : i ∈ s
  · simp only [(proof data hs i hi).mpr m,Int.cast_zero,zero_mul]
  rw [ho i hi m hn,mul_zero]

def noisy (sheet : ℕ) (z : ℕ → ℝ) (e i : ℕ) : Prop := i ≠ e ∧ lin (row sheet i) z ≠ 0

def linked (sheet : ℕ) (z : ℕ → ℝ) (e : ℕ) :=
  ∀ i ∈ range 179, ∀ j ∈ range 179, i ≠ j →
    noisy sheet z e i → noisy sheet z e j → TQuad.adj (sig sheet i) (sig sheet j) = true

theorem clear (data : valid sheet) (z : ℕ → ℝ) (e : ℕ) (cross : linked sheet z e) (n : ℕ) (s u : List ℕ)
    (ch : audit sheet n s u = true)
    (subset : ∀ i ∈ range 179, i ∉ s → noisy sheet z e i → i ∈ u) :
    ∀ i ∈ range 179, i ∉ s → lin (row sheet i) z = 0 := by
  classical
  induction n generalizing s u with
  | zero =>
    rw [audit,Bool.and_eq_true,List.isEmpty_iff] at ch
    intro i hi hn
    by_contra nz
    have emp : ∀ j ∈ range 179, j ∉ s → noisy sheet z e j → False := by
      intro j hj hf no
      have h := subset j hj hf no
      simp [ch.2] at h
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (extinguish data ch.1 z hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))
  | succ n ih =>
    rw [audit,Bool.and_eq_true] at ch
    let C := (range 179).filter fun i => i ∉ s ∧ noisy sheet z e i
    by_cases hC : C.Nonempty
    · let j := C.max' hC
      have hj := C.max'_mem hC
      obtain ⟨hj',hj'',hnj⟩ := mem_filter.mp hj
      have hu := subset j hj' hj'' hnj
      have res := ih (j::s) (smaller sheet u j) (List.all_eq_true.mp ch.2 j hu) (by
        intro k hk kn nz
        simp only [List.mem_cons,not_or] at kn
        have le : k ≤ j := Finset.le_max' C k (mem_filter.mpr ⟨hk,kn.2,nz⟩)
        exact List.mem_filter.mpr ⟨subset k hk kn.2 nz,by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (lt_of_le_of_ne le kn.1),cross j hj' k hk (Ne.symm kn.1) hnj nz⟩⟩)
      exfalso
      exact hnj.2 (extinguish data ch.1 z hj' hj'' fun k hk hf ne =>
        res k hk (fun h => (List.mem_cons.mp h).elim ne hf))
    have emp : ∀ j ∈ range 179, j ∉ s → noisy sheet z e j → False :=
      fun j hj hf no => hC ⟨j,mem_filter.mpr ⟨hj,hf,no⟩⟩
    intro i hi hn
    by_contra nz
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (extinguish data ch.1 z hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))


def system (sheet : ℕ) := (range 179).image (row sheet)
theorem survives (hh : sheet ∈ range 18) (data : valid sheet)
    (start : audit sheet 3 [] pool = true) : safe pos (system sheet) := by
  intro C hc f g pf pg he
  unfold system at hc he
  obtain ⟨e,heme,rfl⟩ := mem_image.mp hc
  let z := fun x => f x - g x
  have bal (i : ℕ) (hi : i ∈ range 179) (hn : noisy sheet z e i) :
      lin (row sheet i) (fun x => f x + g x) = 0 := by
    have hx := he (row sheet i) (mem_erase.mpr ⟨row_ne hh i hi e heme hn.1,mem_image_of_mem (row sheet) hi⟩)
    have nz : lin (row sheet i) f - lin (row sheet i) g ≠ 0 := by rw [← sub_lin]; exact hn.2
    rw [sum_lin]
    apply (mul_eq_zero.mp (show (lin (row sheet i) f - lin (row sheet i) g) *
      (lin (row sheet i) f + lin (row sheet i) g) = 0 by rw [mul_comm,← sq_sub_sq,hx,sub_self])).resolve_left nz
  have cross : linked sheet z e := fun i hi j hj ne a b =>
    TQuad.adj_ok (fun x hx => add_pos (pf x hx) (pg x hx))
      (bal i hi a) (bal j hj b) (row_ne hh i hi j hj ne)
  have hz := clear data z e cross 3 [] pool start fun _ hi _ _ => List.mem_range.mpr (mem_range.mp hi)
  have hd : ∀ x ∈ D, z x = 0 := rank hh z (fun i hi => hz i hi (by simp))
  exact fun x hx => sub_eq_zero.mp (hd x hx)

end F.Tiny


/- Branch 424 has one free extra tag in addition to tag 25. Pair each
   possible tag with its repair tag. This makes a single recovery
   certificate sufficient for both directions of each pair. -/
namespace F.PH5Layout
open Finset
open PH5Clean (smallMask)
open PH5Merge (Rows)

def rest424 (Z : List ℕ) := [43,665,630,4117,849,424] ++ Z
def sheet424 (Z : List ℕ) := ((List.range 18).find? fun k =>
  decide (Tiny.first k ∈ Z ∨ Tiny.second k ∈ Z)).getD 18
def repair424 (Z : List ℕ) :=
  let k := sheet424 Z
  if Tiny.first k ∈ Z then Tiny.second k else Tiny.first k

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem covered424 : ∀ Z ∈ specialMenu,
    sheet424 Z ∈ range 18 ∧ repair424 Z ∈ Choices.menu ∧
    (∀ i ∈ range 10, Tiny.tag (sheet424 Z) i ∈ [4690,repair424 Z] ++ rest424 Z) ∧
    (∀ h ∈ [11,12], swapOK h (h+4681) 4690 (repair424 Z) (rest424 Z)) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem pair424 : ∀ h ∈ [11,12],
    PH5Merge.pair (smallMask h) (smallMask (h+4681)) := by
  unfold PH5Merge.pair
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem shape424 {H : Rows} {p : Port} {h j : ℕ} {Z : List ℕ}
    (sp : Split H p h 424 j) (gr : Groups H [43,665,630] Z) :
    H = table p j h (h+4681) (rest424 Z) := by
  rw [sp.form,gr.form,← rows_append,table]
  ext C
  rw [mem_rows,mem_rows]
  apply exists_congr
  intro i
  refine and_congr ?_ Iff.rfl
  simp only [rest424,Port.ids,Port.tail,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_assoc,or_left_comm,or_comm]

theorem sub424 {p : Port} {j : ℕ} {Z : List ℕ} (hz : Z ∈ specialMenu) :
    (range 179).image (Tiny.row (sheet424 Z)) ⊆
      B ∪ table p j 4690 (repair424 Z) (rest424 Z) := by
  intro C hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  rw [Tiny.row,Tiny.sig]
  by_cases h : i < 169
  · apply mem_union_left
    rw [ite_eq_left h,main,ite_eq_left h,B,← Twin.deck]
    exact mem_image_of_mem r (mem_image_of_mem idx (mem_range.mpr h))
  apply mem_union_right
  rw [ite_eq_right h]
  have hi' := mem_range.mp hi
  have htag := (covered424 Z hz).2.2.1 (i-169) (mem_range.mpr (by omega))
  exact mem_rows.mpr ⟨_,List.mem_append_left _ htag,rfl⟩

end F.PH5Layout


namespace F.Tiny
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem all_done {k : ℕ} (hk : k ∈ range 18) :
    valid k ∧ audit k 3 [] pool = true := by
  have h := mem_range.mp hk
  interval_cases k
  · exact ⟨data0,start0⟩
  · exact ⟨data1,start1⟩
  · exact ⟨data2,start2⟩
  · exact ⟨data3,start3⟩
  · exact ⟨data4,start4⟩
  · exact ⟨data5,start5⟩
  · exact ⟨data6,start6⟩
  · exact ⟨data7,start7⟩
  · exact ⟨data8,start8⟩
  · exact ⟨data9,start9⟩
  · exact ⟨data10,start10⟩
  · exact ⟨data11,start11⟩
  · exact ⟨data12,start12⟩
  · exact ⟨data13,start13⟩
  · exact ⟨data14,start14⟩
  · exact ⟨data15,start15⟩
  · exact ⟨data16,start16⟩
  · exact ⟨data17,start17⟩

theorem certified {k : ℕ} (hk : k ∈ range 18) : safe pos (system k) :=
  survives hk (all_done hk).1 (all_done hk).2

end F.Tiny

namespace F.PH5Layout
open Finset
open PH5Merge (Rows optimum exchanges)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem exchange424 {H : Rows} {p : Port} {h j : ℕ} {Z : List ℕ}
    (ho : H ∈ optimum) (sp : Split H p h 424 j)
    (gr : Groups H [43,665,630] Z) (memZ : Z ∈ specialMenu) : exchanges H := by
  obtain ⟨hk,hv,_,hok⟩ := covered424 Z memZ
  have hh : h ∈ [11,12] := by
    rcases sp.hh with e|e
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl e)))
  apply useMain ho sp.hj (shape424 sp gr) (hok h hh) (pair424 h hh) hv
  intro _
  have hne : (Tiny.system (sheet424 Z)).Nonempty :=
    ⟨_,mem_image_of_mem _ (show 0 ∈ range 179 by decide)⟩
  exact PH5Merge.safe_superset hne (sub424 memZ) (Tiny.certified hk)

end F.PH5Layout
end
