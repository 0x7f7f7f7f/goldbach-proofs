import Conjectures.TriangleLogSaving.Ph05.PH5ExceptionGrid
import Conjectures.TriangleLogSaving.Ph05.PH5Foundations
import Conjectures.TriangleLogSaving.Ph05.PH5Layout
import Conjectures.TriangleLogSaving.Ph05.PH5Matrix

/- PH5ExceptionMass -/
section
/- SPDX-License-Identifier: Apache-2.0
   The A0 design merges the two anchors into 667 and splits 4690 into
   h and h+4681. The sparse decompositions in PH5Mass then have four
   leaves beyond the root in both the first and the last block.
   The first 169 positions retain their compact OW05 numbering.
   Positions 169 to 174 now denote 667, h, 4117, 849, 408, h+4681. -/
namespace F.PH5Exception
open Finset
open scoped Classical
open F.PH5Support (affected total thin_indexed)

def root (k : Fin 4) : ℕ := ![21,11,22,1] k
def leaves (k : Fin 4) : Finset ℕ :=
  ![{165,166,167,168,169},{140,141,142,143,144,171},
    {39,43,52,54,76,80,92,96,172},{117,118,119,170,174}] k
def block (k : Fin 4) := insert (root k) (leaves k)
def mult (k : Fin 4) : ℕ := ![4,5,8,4] k

theorem data : ∀ k : Fin 4, 0 < mult k ∧ root k ∈ range 26 ∧
    (∀ i ∈ leaves k, 26 ≤ i) ∧ (∀ i ∈ block k, i ∈ range 175) ∧
    (∀ j : Fin 4, ∀ i ∈ block k, i ∈ block j → k = j) := by
  decide +kernel


theorem total_zero {z : ℕ → ℝ} {T : ℝ}
    (size : (affected z).card ≤ 4)
    (large : ∑ i ∈ range 26, z i = 20 * T)
    (part : ∀ k, ∑ i ∈ leaves k, z i = z (root k) + mult k * T) :
    T = 0 := by
  by_contra nt
  have sq : 0 < T * T := mul_self_pos.mpr nt
  obtain ⟨a,ha,pa⟩ : ∃ a ∈ range 26, 0 < z a * T := by
    by_contra! hn
    have e := sum_nonpos hn
    rw [← sum_mul,large,mul_assoc] at e
    exact (not_lt.mpr e) (mul_pos (by norm_num) sq)
  have witnesses : ∀ k : Fin 4, ∃ b ∈ block k, z b ≠ 0 ∧ a ≠ b := by
    intro k
    by_cases h : z (root k) * T < 0
    · refine ⟨root k,mem_insert_self _ _,?_,?_⟩
      · intro e
        rw [e,zero_mul] at h
        exact lt_irrefl _ h
      · intro e
        rw [e] at pa
        exact (not_lt.mpr pa.le) h
    have nz : ∑ i ∈ leaves k, z i ≠ 0 := by
      intro e
      have p : 0 < (mult k : ℝ) * (T * T) :=
        mul_pos (by exact_mod_cast (data k).1) sq
      have f := congrArg (fun x : ℝ => x * T) ((part k).symm.trans e)
      change (z (root k) + mult k * T) * T = 0 * T at f
      rw [add_mul,mul_assoc,zero_mul] at f
      exact (not_lt.mpr (le_of_eq f)) (add_pos_of_nonneg_of_pos (le_of_not_gt h) p)
    obtain ⟨b,hb,q⟩ := exists_ne_zero_of_sum_ne_zero nz
    refine ⟨b,mem_insert_of_mem hb,q,?_⟩
    exact ne_of_lt (lt_of_lt_of_le (mem_range.mp ha) ((data k).2.2.1 b hb))
  choose f hf hn he using witnesses
  have inj : Function.Injective f := by
    intro j k h
    exact (data j).2.2.2.2 k _ (hf j) (h.symm ▸ hf k)
  have sub : insert a (univ.image f) ⊆ affected z := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact mem_filter.mpr ⟨mem_range.mpr (lt_trans (mem_range.mp ha) (by decide)),
        fun e => (ne_of_gt pa) (by rw [e,zero_mul])⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(data k).2.2.2.1 _ (hf k),hn k⟩
  have na : a ∉ univ.image f := by
    intro h
    obtain ⟨k,_,e⟩ := mem_image.mp h
    exact he k e.symm
  have bad := (card_le_card sub).trans size
  rw [card_insert_of_notMem na,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bad
  exact (by decide : ¬4 + 1 ≤ 4) bad

def mask (p : Fin 2) (i : ℕ) : ℕ :=
  if i < 169 then code (idx i)
  else if i = 169 then 5580631482117390019448904131032733460729856
  else if i = 170 then (if p = 0 then 9223372037928517632 else 9223372037928648704)
  else if i = 171 then 748288838313528632359949427620569210628659889569792
  else if i = 172 then 356833701247972910326233148373278214280183808
  else if i = 173 then 2722258935367507707706996929822889869312
  else if p = 0 then 2831149292782208016015276733832311519444993
    else 2831149292782208016015276733832311519313921
def row (p : Fin 2) (i : ℕ) := paint (mask p i)
def sign (p : Fin 2) (i x : ℕ) : ℤ := if (mask p i).testBit x then -1 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem distinct : ∀ p : Fin 2, ∀ i ∈ range 175, ∀ j ∈ range 175,
    mask p i % 2^171 = mask p j % 2^171 → i = j := by
  decide +kernel

theorem injective (p : Fin 2) : Set.InjOn (row p) (↑(range 175) : Set ℕ) :=
  fun i hi j hj e => distinct p i hi j hj (Twin.same e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem signs : ∀ p : Fin 2, ∀ x ∈ D, (∑ i ∈ range 26, sign p i x) = 20 ∧
    ∀ k, (∑ i ∈ leaves k, sign p i x) = sign p (root k) x + mult k := by
  decide +kernel

theorem expand (p : Fin 2) (i : ℕ) (w : ℕ → ℝ) :
    lin (row p i) w = ∑ x ∈ D, (sign p i x : ℝ) * w x := by
  apply sum_congr rfl
  intro x hx
  simp only [row,paint,mem_filter,hx,true_and,sign]
  split <;> simp

noncomputable def z (p : Fin 2) (w v : ℕ → ℝ) (i : ℕ) :=
  lin (row p i) w - lin (row p i) v

theorem sum_over (s : Finset ℕ) (p : Fin 2) (w v : ℕ → ℝ) :
    ∑ i ∈ s, z p w v i =
      ∑ x ∈ D, ((∑ i ∈ s, sign p i x : ℤ) : ℝ) * (w x - v x) := by
  simp only [z,expand,← sum_sub_distrib,← mul_sub,Int.cast_sum,sum_mul]
  rw [sum_comm]

theorem first26 (p : Fin 2) (w v : ℕ → ℝ) :
    ∑ i ∈ range 26, z p w v i = 20 * total w v := by
  rw [sum_over,total,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(signs p x hx).1]
  norm_num

theorem parts (p : Fin 2) (w v : ℕ → ℝ) (k : Fin 4) :
    ∑ i ∈ leaves k, z p w v i = z p w v (root k) + mult k * total w v := by
  rw [sum_over,z,expand,expand,total,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [(signs p x hx).2 k,Int.cast_add,Int.cast_natCast,add_mul,mul_sub]

def choice (h : ℕ) : Fin 2 := if h = 11 then 0 else 1




set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem tail {h : ℕ} (hh : h = 11 ∨ h = 12) :
    ∀ i ∈ range 175, 169 ≤ i →
      ∃ j ∈ [4117,849,408,667,h,h+4681], mask (choice h) i = PH5Clean.smallMask j := by
  rcases hh with rfl|rfl <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem mass {M : PH5Merge.Rows} {h : ℕ} {w v : ℕ → ℝ} {C : Finset ℕ}
    (hh : h = 11 ∨ h = 12) (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : B ⊆ M)
    (inc : ∀ i ∈ [4117,849,408,667,h,h+4681], PH5Reduce.row i ∈ M) :
    lin (paint 0) (fun x => w x - v x) = 0 := by
  have incl : ∀ i ∈ range 175, row (choice h) i ∈ M := by
    intro i hi
    by_cases small : i < 169
    · have old : idx i ∈ I \ L := Twin.deck ▸ mem_image_of_mem idx (mem_range.mpr small)
      rw [row,mask,ite_eq_left small]
      exact sub (mem_image_of_mem r old)
    obtain ⟨j,hj,eq⟩ := tail hh i hi (le_of_not_gt small)
    rw [row,eq]
    exact inc j hj
  have zero := total_zero (thin_indexed hf hw hv he incl (injective (choice h)))
    (first26 (choice h) w v) (parts (choice h) w v)
  simpa [total,lin,paint] using zero

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem rank {h : ℕ} (hh : h = 11 ∨ h = 12) (z : ℕ → ℝ)
    (hz : ∀ U ∈ B, lin U z = 0) (h1 : lin (PH5Reduce.row h) z = 0)
    (h2 : lin (PH5Reduce.row 408) z = 0) : ∀ x ∈ D, z x = 0 := by
  have det : PH5Span.independent (PH5Clean.smallMask h) (PH5Clean.smallMask 408) := by
    rcases hh with rfl|rfl <;> decide +kernel
  exact PH5Span.rank_of_two z hz h1 h2 det

end F.PH5Exception
end

/- PH5ExceptionMenu -/
section
/- The exceptional anchor exchanges group into 29 sheets. Additional
   coordinates are used only in the cases requiring a larger subsystem. -/
namespace F.PH5Exception

def sheets := List.range 29
def hh (k : ℕ) : ℕ := (0xccbcbcbccbbbcbbcbcbcbbcbcbccb >>> (4*k)) % 16
def vv (k : ℕ) : ℕ := (0x1bb158ac562bdd0ac582bdd0b0562bdd0b0562b158ac59bbdd8b0582b15eec562b >>> (9*k)) % 512
def frames (k : ℕ) := List.range ((0x41081042081040e0108104208208220108204104208 >>> (6*k)) % 64)
def offset (k : ℕ) : ℕ := (0xdbd7cfcbc7bfb7b3afac8c88807c787068605850302c241c1814100800 >>> (8*k)) % 256
def entries : ℕ := 0x1e206001f800000006001f806e00000007880fc01400000000fc03700a00000001e2060010c000000060010c06e0000000788086014000000008603700a00000001e206001f80000000f1030008600000003000fc037000000018004301b80000001e203f00500000000f1010c02800000001f806e014000000008603700a0000000124037006400000006081b8032000000049003201200000001820190090000000124037006400000006081b803200000004900320120000000182019009000000006e01f006400000003700f802e00000000f8032012000000007c017009000000006e00c8044000000037005c0220000000064024011000000002e012008800000006e01f006400000003700f802e00000000f8032012000000007c017009000000006e00c8044000000037005c0220000000064024011000000002e01200880000001e2032803400000003280dc01a000000078803600d000000006e01b00680000001e209c819400000009c819406e000000078827201b000000027203700d800000006501b80340000000f1006c01a00000000dc03600d3a229703c40650069d014b81e20328034e78a5c0f1019401a73852e07880ca00d3a2296c3c40650069d014b61e20328034e78a5b0f1019401a73852d87880ca00d3a229603c40650069d014b01e20328034e78a580f1019401a73852c07880ca00d3a2295c3c40650069d014ae1e20328034e78a570f1019401a73852b87880ca00d3a229503c40650069d014a81e20328034e78a540f1019401a73852a07880ca00d3a2294c3c40650069d014a61e20328034e78a530f1019401a73852987880ca00d3a229403c40650069d014a01e20328034e78a500f1019401a73852807880ca00d3a2293c3c40650069d0149e1e20328034e78a4f0f1019401a73852787880ca00d00000003c4139032800000013903280dc0000000f104e403600000004e406e01b000000024809c01000000000c104e0080000000092015c04000000003040ae020000000024809c00480000000c104e0024000000092015c01200000003040ae009000000024809c01000000000c104e0080000000092015c04000000003040ae020000000024809c00480000000c104e0024000000092015c01200000003040ae009000000013807e010000000007e02b808000000004e010c040000000015c086020000000013807e004800000007e02b802400000004e010c012000000015c086009000000013807e010000000007e02b808000000004e010c040000000015c086020000000013807e004800000007e02b802400000004e010c012000000015c08600900000000fc02000c8000000043010006400000003f008002e000000010c04001700000000fc019004800000004300c802400000003f005c012000000010c02e00900000000fc02000c8000000043010006400000003f008002e000000010c04001700000000fc019004800000004300c802400000003f005c012000000010c02e009000000007c02000c800000003e010005c0000000100064022000000008002e011000000007c019004800000003e00b802400000000c8044012000000005c022009000297007c02000c80014b603e0100064000a5801f008003200052b80f8040019000295007c02000c80014a603e0100064000a5001f008003200052780f8040019000297007c02000b80014b603e010005c000a5801f008002e00052b80f8040017000295007c02000b80014a603e010005c000a5001f008002e00052780f8040017000297007c01900480014b603e00c8024000a5801f006401200052b80f8032009000295007c01900480014a603e00c8024000a5001f006401200052780f8032009000297007c01700480014b603e00b8024000a5801f005c01200052b80f802e009000295007c01700480014a603e00b8024000a5001f005c01200052780f802e0090000000040019008800000002000b804400000000c8044012000000005c02200900000001fe06f032800000006f03280d800000007f81bc03600000001bc06c01b00000001fe065004000000006501b002000000007f806c01000000000d803600800000001fe06f032800000006f03280d800000007f81bc03600000001bc06c01b00000001fe065004000000006501b002000000007f806c01000000000d803600800000000de03e004800000006f008802400000001f0024010000000004401200800000000de03e004800000006f008802400000001f0024010000000004401200800000001fe06f002000000006f01b001000000007f802000800000000d8010004000000024a0c000780000000c002b003c000000092805001e000000015802800f000000024a0c000100000000c002b000800000009280500040000000158028002000000024a0c000780000000c002b003c000000092805001e000000015802800f000000024a0c000100000000c002b000800000009280500040000000158028002
def fieldAt (k t i : ℕ) := (entries >>> (65*(offset k+t)+13*i)) % 8192
def zs (k t : ℕ) := [fieldAt k t 0,fieldAt k t 1,fieldAt k t 2]
def opts (k t : ℕ) := [fieldAt k t 3,fieldAt k t 4].filter (· != 0)
def atoms (k t : ℕ) :=
  zs k t ++ [4117,849,408,667,hh k,hh k+4681,vv k] ++ opts k t
def exceptional (h v : ℕ) (Z : List ℕ) : Bool :=
  sheets.any fun k => hh k == h && vv k == v && (frames k).any fun t => zs k t == Z

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
theorem menus :
    ∀ k ∈ sheets, (hh k = 11 ∨ hh k = 12) ∧
    ∀ t ∈ frames k, ∀ a ∈ PH5Clean.p3, ∀ j ∈ PH5Clean.js, ∃ u ∈ frames k,
      zs k u = zs k t ∧ ∀ x ∈ opts k u, x = a ∨ x = j := by
  decide +kernel

theorem realize {a j h v : ℕ} {Z : List ℕ}
    (ha : a ∈ PH5Clean.p3) (hj : j ∈ PH5Clean.js)
    (ex : exceptional h v Z = true) :
    ∃ k ∈ sheets, ∃ t ∈ frames k,
      hh k = h ∧ vv k = v ∧ zs k t = Z ∧ ∀ x ∈ opts k t, x = a ∨ x = j := by
  simp only [exceptional,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ex
  obtain ⟨k,hk,⟨u,w⟩,t,ht,eq⟩ := ex
  obtain ⟨i,hi,e,r⟩ := (menus k hk).2 t ht a ha j hj
  exact ⟨k,hk,i,hi,u,w,e.trans eq,r⟩

end F.PH5Exception
end

/- PH5ExceptionProof -/
section
/- SPDX-License-Identifier: Apache-2.0
   PH05 A0 exceptions. Scenario masks let one check serve several matrices.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.PH5Exception.Grid
open Finset
open scoped Classical
open F.Run (sum_lin sub_lin)




set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def lane (Z : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range 196, Z i * (2:ℤ)^(128*i)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem col_eq : col = lane (fun _ => 1) := by
  rw [lane,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def lowDigits (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, 2^(128*j) * d j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_bound (d : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, d j < 2^128) :
    lowDigits d n < 2^(128*n) := by
  induction n with
  | zero => simp [lowDigits]
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := Nat.mul_le_mul_left (2^(128*n)) (Nat.succ_le_of_lt (h n (by omega)))
    rw [Nat.mul_succ] at h₂
    rw [lowDigits,sum_range_succ,← lowDigits,Nat.mul_succ 128 n,pow_add]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_bit (d : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, d j < 2^128) (i : ℕ) (hi : i < n) :
    (lowDigits d n).testBit (128*i+127) = (d i).testBit 127 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h₁ : ∀ j < n, d j < 2^128 := fun j hj => h j (by omega)
    rw [lowDigits,sum_range_succ,← lowDigits,add_comm _ (2^(128*n) * d n),
      Nat.testBit_two_pow_mul_add (d n) (low_bound d n h₁)]
    by_cases g : i < n
    · rw [ite_eq_left (by omega)]
      exact ih h₁ g
    · have he : i = n := by omega
      subst i
      rw [ite_eq_right (by omega),show 128*n + 127 - 128*n = 127 by omega]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lane_bit_at {Z : ℕ → ℤ} (hZ : ∀ j ∈ range 196, |Z j| < (2:ℤ)^126)
    {i : ℕ} (hi : i ∈ range 196) (h0 : Z i = 0)
    (t : ℤ) (ht : 2^127 - 1 ≤ t) (ht' : t ≤ 2^127) :
    (lane Z + t * col).toNat.testBit (128*i+127) = t.toNat.testBit 127 := by
  let d := fun j => (Z j + t).toNat
  have hd : ∀ j ∈ range 196, 0 ≤ Z j + t ∧ Z j + t < (2:ℤ)^128 := by
    intro j hj
    obtain ⟨hl,hu⟩ := abs_lt.mp (hZ j hj)
    omega
  have he : lane Z + t * col = (lowDigits d 196 : ℤ) := by
    rw [col_eq]
    unfold lane lowDigits
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    dsimp [d]
    rw [Int.toNat_of_nonneg (hd j hj).1]
    ring
  rw [he,Int.toNat_natCast,low_bit d 196 _ i (mem_range.mp hi)]
  · simp [d,h0]
  · intro j hj
    have hj' := hd j (mem_range.mpr hj)
    dsimp [d]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bit {Z : ℕ → ℤ} (hZ : ∀ i ∈ range 196, |Z i| < (2:ℤ)^126)
    {i : ℕ} (hi : i ∈ range 196) (h0 : Z i = 0) :
    (diff (lane Z)).testBit (128*i+127) = true := by
  rw [diff,Nat.testBit_xor,lane_bit_at hZ hi h0 (2^127) (by omega) le_rfl,
    lane_bit_at hZ hi h0 (2^127-1) le_rfl (by omega)]
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def vertex (k i : ℕ) := paint (sig k i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
theorem sig_ok : ∀ k ∈ sheets, ∀ i ∈ pool,
    sig k i = if label k i < 169 then main (label k i)
      else PH5Clean.smallMask (label k i - 169) := by decide +kernel

variable {sheet t : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pk (u : ℕ → ℤ) : lane u = pack u := by
  rw [lane,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
noncomputable def response (sheet t : ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  if assigned sheet t i then lin (vertex sheet i) z else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def Rel (sheet t : ℕ) (u : ℕ → ℤ) := ∀ z : ℕ → ℝ, lin (paint 0) z = 0 →
  ∑ i ∈ range 196, (u i : ℝ) * response sheet t z i = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rel {u : ℕ → ℤ} (h : assoc sheet t u = true) : Rel sheet t u := by
  intro z mass0
  obtain ⟨fits',hword⟩ := Bool.and_eq_true_iff.mp h
  have hbound : ∀ i ∈ range 197, (take sheet t u i).natAbs ≤ 2^29 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp fits' i (List.mem_range.mpr (mem_range.mp hi)))
  have hw : ∑ i ∈ range 197, take sheet t u i * Packed.word 40 (sig sheet i) = 0 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    exact beq_iff_eq.mp hword
  have hr := Packed.rel (n:=197) (b:=40) (bound:=2^29) (u:=take sheet t u)
    (sig:=sig sheet) (by decide) hbound hw z
  rw [sum_range_succ,show sig sheet 196 = 0 by simp [sig],mass0,mul_zero,add_zero] at hr
  refine Eq.trans (sum_congr rfl fun i hi => ?_) hr
  have ne := (mem_range.mp hi).ne
  simp only [take,ite_eq_right ne,response,vertex]
  split <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mix_rel (data : valid sheet t) (m : Mix) : Rel sheet t (m.value sheet) := by
  intro z mass0
  obtain ⟨_,ha,hb,hc,hd⟩ := data
  have single (i : ℕ) : (m.value sheet i : ℝ) * response sheet t z i =
      (m.p : ℝ) * ((a sheet i : ℝ) * response sheet t z i) + (m.q : ℝ) * ((b sheet i : ℝ) * response sheet t z i) +
      (m.r : ℝ) * ((c sheet i : ℝ) * response sheet t z i) + (m.t : ℝ) * ((d sheet i : ℝ) * response sheet t z i) := by
    unfold Mix.value
    push_cast
    ring
  simp_rw [single]
  simp only [sum_add_distrib,← mul_sum,rel ha z mass0,rel hb z mass0,rel hc z mass0,rel hd z mass0,mul_zero,add_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mix_lane (sheet : ℕ) (m : Mix) : lane (m.value sheet) = m.word sheet := by
  rw [Mix.word,← pk,← pk,← pk,← pk]
  simp only [lane,Mix.value,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem flags_iff (s : List ℕ) (i : ℕ) : (flags s).testBit (128*i+127) = true ↔ i ∈ s := by
  induction s with
  | nil => simp [flags]
  | cons j s ih =>
    change (2^(128*j+127) ||| flags s).testBit (128*i+127) = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,List.mem_cons]
    simp only [decide_eq_true_eq, Nat.add_right_cancel_iff]
    apply or_congr_left
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem scale {x : ℤ} {u : ℕ → ℤ} {i : ℕ} (hx : x.natAbs < 2^91)
    (hu : fits u) (hi : i ∈ range 196) : |x * u i| ≤ (2:ℤ)^120 := by
  have he := of_decide_eq_true (List.all_eq_true.mp hu i (List.mem_range.mpr (mem_range.mp hi)))
  have ha : |x| ≤ (2:ℤ)^91 := by rw [abs_le]; omega
  have hb : |u i| ≤ (2:ℤ)^29 := by rw [abs_le]; omega
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem usage_ne {i : ℕ} (hi : assigned sheet t i = true) : usage sheet i ≠ 0 := by
  intro e
  simp [assigned,e] at hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem together {i j : ℕ} (hi : assigned sheet t i = true) (hj : assigned sheet t j = true) :
    overlap sheet i j = true := by
  apply bne_iff_ne.mpr
  intro e
  have bit := congrArg (fun n : ℕ => n.testBit (t + shift sheet)) e
  unfold assigned at hi hj
  simp only [Nat.testBit_and,hi,hj,Bool.true_and,Nat.zero_testBit] at bit
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem active {i : ℕ} (hi : i ∈ range 196) (ai : assigned sheet t i = true) :
    i ∈ used sheet :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hi),bne_iff_ne.mpr (usage_ne ai)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem holes_iff {s : List ℕ} (hs : ∀ j ∈ s, assigned sheet t j = true)
    {i : ℕ} (ai : assigned sheet t i = true) :
    (holes sheet s).testBit (128*i+127) = true ↔ i ∈ s := by
  have no : (s.foldr (fun j z => off sheet j ||| z) 0).testBit (128*i+127) = false := by
    induction s with
    | nil => simp
    | cons j s ih =>
      have notOff : (off sheet j).testBit (128*i+127) = false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        have mem := (flags_iff _ i).mp eq
        have h := (List.mem_filter.mp mem).2
        rw [together (hs j (by simp)) ai] at h
        contradiction
      rw [List.foldr_cons,Nat.testBit_or,notOff,ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))]
      rfl
  rw [holes,Nat.testBit_or,no,Bool.or_false,flags_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem proof (data : good sheet) {s : List ℕ} (hs : keep sheet s = true)
    (selected : ∀ j ∈ s, assigned sheet t j = true) :
    ∀ i ∈ range 196, assigned sheet t i = true → ((combo sheet s).value sheet i = 0 ↔ i ∈ s) := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hr⟩,ht⟩,hs⟩,w⟩ := hs
  have bnd : ∀ i ∈ range 196, |(combo sheet s).value sheet i| < (2:ℤ)^126 := by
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
  intro i hi ai
  constructor
  · intro eq
    have hb := bit bnd hi eq
    rw [mix_lane] at hb
    have e := congrArg (fun n : ℕ => n.testBit (128*i+127)) w
    have ht := (flags_iff (used sheet) i).mpr (active hi ai)
    apply (holes_iff selected ai).mp
    simpa only [Nat.testBit_or,Nat.testBit_and,hb,ht,Bool.true_and,Bool.true_or] using e.symm
  intro mem
  exact beq_iff_eq.mp (List.all_eq_true.mp hs i mem)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem extinguish (data : good sheet) (caseOK : valid sheet t)
    {s : List ℕ} (hs : keep sheet s = true) (selected : ∀ j ∈ s, assigned sheet t j = true)
    (z : ℕ → ℝ) (mass0 : lin (paint 0) z = 0)
    {j : ℕ} (hj : j ∈ range 196) (hj' : j ∉ s)
    (ho : ∀ i ∈ range 196, i ∉ s → i ≠ j → response sheet t z i = 0) :
    response sheet t z j = 0 := by
  by_cases aj : assigned sheet t j = true
  · have h := mix_rel caseOK (combo sheet s) z mass0
    rw [sum_eq_single_of_mem j hj] at h
    · have hn : ((combo sheet s).value sheet j : ℝ) ≠ 0 := by
        exact_mod_cast mt (proof data hs selected j hj aj).mp hj'
      exact (mul_eq_zero.mp h).resolve_left hn
    intro i hi hn
    by_cases m : i ∈ s
    · simp only [(proof data hs selected i hi (selected i m)).mpr m,Int.cast_zero,zero_mul]
    rw [ho i hi m hn,mul_zero]
  simp [response,aj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def noisy (sheet t : ℕ) (z : ℕ → ℝ) (e i : ℕ) : Prop :=
  i ≠ e ∧ response sheet t z i ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem noisy.active {z : ℕ → ℝ} {e i : ℕ} (hn : noisy sheet t z e i) :
    assigned sheet t i = true := by
  by_contra na
  exact hn.2 (by simp [response,na])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def linked (sheet t : ℕ) (z : ℕ → ℝ) (e : ℕ) :=
  ∀ i ∈ range 196, ∀ j ∈ range 196, i ≠ j →
    noisy sheet t z e i → noisy sheet t z e j → TQuad.adj (sig sheet i) (sig sheet j) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem clear (data : good sheet) (caseOK : valid sheet t) (z : ℕ → ℝ) (mass0 : lin (paint 0) z = 0)
    (e : ℕ) (cross : linked sheet t z e) (n : ℕ) (s u : List ℕ)
    (ch : audit sheet n s u = true) (selected : ∀ j ∈ s, assigned sheet t j = true)
    (subset : ∀ i ∈ range 196, i ∉ s → noisy sheet t z e i → i ∈ u) :
    ∀ i ∈ range 196, i ∉ s → response sheet t z i = 0 := by
  classical
  induction n generalizing s u with
  | zero =>
    rw [audit,Bool.and_eq_true,List.isEmpty_iff] at ch
    intro i hi hn
    by_contra nz
    have emp : ∀ j ∈ range 196, j ∉ s → noisy sheet t z e j → False := by
      intro j hj hf no
      have h := subset j hj hf no
      simp [ch.2] at h
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (extinguish data caseOK ch.1 selected z mass0 hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))
  | succ n ih =>
    rw [audit,Bool.and_eq_true] at ch
    let C := (range 196).filter fun i => i ∉ s ∧ noisy sheet t z e i
    by_cases hC : C.Nonempty
    · let j := C.max' hC
      have hj := C.max'_mem hC
      obtain ⟨hj',hj'',hnj⟩ := mem_filter.mp hj
      have hu := subset j hj' hj'' hnj
      have res := ih (j::s) (smaller sheet u j) (List.all_eq_true.mp ch.2 j hu) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact hnj.active
        exact selected i hi) (by
        intro k hk kn nz
        simp only [List.mem_cons,not_or] at kn
        have le : k ≤ j := Finset.le_max' C k (mem_filter.mpr ⟨hk,kn.2,nz⟩)
        exact List.mem_filter.mpr ⟨subset k hk kn.2 nz,by
          rw [Bool.and_eq_true,Bool.and_eq_true]
          exact ⟨⟨decide_eq_true (lt_of_le_of_ne le kn.1),together hnj.active nz.active⟩,
            cross j hj' k hk (Ne.symm kn.1) hnj nz⟩⟩)
      exfalso
      exact hnj.2 (extinguish data caseOK ch.1 selected z mass0 hj' hj'' fun k hk hf ne =>
        res k hk (fun h => (List.mem_cons.mp h).elim ne hf))
    have emp : ∀ j ∈ range 196, j ∉ s → noisy sheet t z e j → False :=
      fun j hj hf no => hC ⟨j,mem_filter.mpr ⟨hj,hf,no⟩⟩
    intro i hi hn
    by_contra nz
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (extinguish data caseOK ch.1 selected z mass0 hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem vertex_ne (data : good sheet) {i j : ℕ} (hi : i ∈ range 196) (hj : j ∈ range 196)
    (ai : assigned sheet t i = true) (aj : assigned sheet t j = true) (ne : i ≠ j) :
    vertex sheet i ≠ vertex sheet j := by
  have unique' := data.2.2.2.2
  have step {p q : ℕ} (hp : p ∈ range 196) (lt : q < p) (both : overlap sheet p q = true) :
      vertex sheet p ≠ vertex sheet q := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp unique' p
      (List.mem_range.mpr (mem_range.mp hp))) q (List.mem_range.mpr lt)
    rw [both,Bool.not_true,Bool.false_or] at h
    exact fun eq => bne_iff_ne.mp h (Twin.same eq)
  rcases ne.lt_or_gt with lt|gt
  · exact Ne.symm (step hj lt (together aj ai))
  exact step hi gt (together ai aj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem start (h : checked sheet) : audit sheet 3 [] (used sheet) = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨h.2.2.1,List.all_eq_true.mpr ?_⟩
  intro i hi
  obtain ⟨mem,use⟩ := List.mem_filter.mp hi
  have res := List.all_eq_true.mp h.2.2.2 i mem
  rw [sub,Bool.or_eq_true] at res
  exact res.resolve_left (fun e => bne_iff_ne.mp use (beq_iff_eq.mp e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem marker_iff (l : List ℕ) (n : ℕ) : (marker l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [marker]
  | cons x xs ih =>
    change (2^x ||| marker xs).testBit n = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,List.mem_cons,decide_eq_true_eq]
    exact or_congr eq_comm Iff.rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem label_mem (data : valid sheet t) (n : ℕ) :
    n ∈ ((pool.filter (assigned sheet t)).map (label sheet)) ↔
    n ∈ List.range 169 ++ (atoms sheet t).map (169 + ·) := by
  have eq : marker ((pool.filter (assigned sheet t)).map (label sheet)) =
      marker (List.range 169 ++ (atoms sheet t).map (169 + ·)) := beq_iff_eq.mp data.1
  rw [← marker_iff,← marker_iff,eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def fromLabel (n : ℕ) := if n < 169 then r (idx n) else PH5Reduce.row (n-169)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem label_eq (hk : sheet ∈ sheets) {i : ℕ} (hi : i ∈ range 196) :
    vertex sheet i = fromLabel (label sheet i) := by
  rw [vertex,sig_ok sheet hk i (List.mem_range.mpr (mem_range.mp hi)),fromLabel]
  split
  · rename_i h
    rw [main,ite_eq_left h]
    rfl
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem atom_eq (i : ℕ) : fromLabel (169+i) = PH5Reduce.row i := by
  rw [fromLabel,ite_eq_right (by omega),Nat.add_sub_cancel_left]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rows_spec (hk : sheet ∈ sheets) (data : valid sheet t) (R : Finset ℕ) :
    (∃ i ∈ range 196, assigned sheet t i = true ∧ vertex sheet i = R) ↔
    R ∈ B ∨ ∃ j ∈ atoms sheet t, PH5Reduce.row j = R := by
  constructor
  · rintro ⟨i,hi,ai,rfl⟩
    have use : i ∈ pool.filter (assigned sheet t) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hi),ai⟩
    have mem := (label_mem data (label sheet i)).mp (List.mem_map.mpr ⟨i,use,rfl⟩)
    rw [label_eq hk hi]
    rcases List.mem_append.mp mem with left|right
    · have lt := List.mem_range.mp left
      have old : idx (label sheet i) ∈ I \ L :=
        Twin.deck ▸ mem_image_of_mem idx (mem_range.mpr lt)
      rw [fromLabel,ite_eq_left lt]
      exact .inl (mem_image_of_mem r old)
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp right
    rw [← eq,atom_eq]
    exact .inr ⟨j,hj,rfl⟩
  have find (n : ℕ) (hn : n ∈ List.range 169 ++ (atoms sheet t).map (169 + ·))
      (e : fromLabel n = R) :
      ∃ i ∈ range 196, assigned sheet t i = true ∧ vertex sheet i = R := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp ((label_mem data n).mpr hn)
    obtain ⟨mem,use⟩ := List.mem_filter.mp hi
    have hi' : i ∈ range 196 := mem_range.mpr (List.mem_range.mp mem)
    exact ⟨i,hi',use,(label_eq hk hi').trans ((congrArg fromLabel eq).trans e)⟩
  rintro (inside|⟨j,hj,eq⟩)
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp inside
    rw [← Twin.deck] at hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact find j (List.mem_append.mpr (.inl (List.mem_range.mpr (mem_range.mp hj))))
      (by rw [fromLabel,ite_eq_left (mem_range.mp hj)])
  exact find (169+j) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,hj,rfl⟩)))
    ((atom_eq j).trans eq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem survives {M : PH5Merge.Rows} (hk : sheet ∈ sheets) (ht : t ∈ frames sheet)
    (check : checked sheet) (subM : B ⊆ M)
    (inc : ∀ i ∈ atoms sheet t, PH5Reduce.row i ∈ M) (hf : free M) : safe pos M := by
  intro C _ f g pf pg he
  let z := fun x => f x - g x
  have data := check.1
  have ok := check.2.1 t ht
  have fixed := (menus sheet hk).1
  have key (i : ℕ) (h : i ∈ [4117,849,408,667,hh sheet,hh sheet+4681]) :
      i ∈ atoms sheet t := by
    refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr ?_)))
    exact show i ∈ [4117,849,408,667,hh sheet,hh sheet+4681] ++ [vv sheet] from
      List.mem_append.mpr (.inl h)
  have mass0 : lin (paint 0) z = 0 :=
    mass fixed hf pf pg he subM (fun i hi => inc i (key i hi))
  have incl {i : ℕ} (hi : i ∈ range 196) (ai : assigned sheet t i = true) :
      vertex sheet i ∈ M := by
    rcases (rows_spec hk ok _).mp ⟨i,hi,ai,rfl⟩ with old|⟨j,hj,e⟩
    · exact subM old
    exact e ▸ inc j hj
  obtain ⟨e,erase⟩ : ∃ e : ℕ, ∀ i ∈ range 196, assigned sheet t i = true →
      i ≠ e → vertex sheet i ≠ C := by
    by_cases mem : ∃ j ∈ range 196, assigned sheet t j = true ∧ vertex sheet j = C
    · obtain ⟨j,hj,aj,ej⟩ := mem
      exact ⟨j,fun i hi ai ne eq => vertex_ne data hi hj ai aj ne (eq.trans ej.symm)⟩
    exact ⟨196,fun i hi ai _ eq => mem ⟨i,hi,ai,eq⟩⟩
  have bal (i : ℕ) (hi : i ∈ range 196) (hn : noisy sheet t z e i) :
      lin (vertex sheet i) (fun x => f x + g x) = 0 := by
    have hx := he (vertex sheet i) (mem_erase.mpr
      ⟨erase i hi hn.active hn.1,incl hi hn.active⟩)
    have nz : lin (vertex sheet i) f - lin (vertex sheet i) g ≠ 0 := by
      rw [← sub_lin]
      simpa only [response,ite_eq_left hn.active,z] using hn.2
    rw [sum_lin]
    apply (mul_eq_zero.mp (show (lin (vertex sheet i) f - lin (vertex sheet i) g) *
      (lin (vertex sheet i) f + lin (vertex sheet i) g) = 0 by nlinarith [hx])).resolve_left nz
  have cross : linked sheet t z e := fun i hi j hj ne a b =>
    TQuad.adj_ok (fun x hx => add_pos (pf x hx) (pg x hx))
      (bal i hi a) (bal j hj b) (vertex_ne data hi hj a.active b.active ne)
  have hz := clear data ok z mass0 e cross 3 [] (used sheet) (start check)
    (by simp) (fun _ hi _ no => active hi no.active)
  have vanish {R : Finset ℕ} (mem : R ∈ B ∨ ∃ j ∈ atoms sheet t, PH5Reduce.row j = R) :
      lin R z = 0 := by
    obtain ⟨i,hi,ai,rfl⟩ := (rows_spec hk ok R).mpr mem
    simpa only [response,ite_eq_left ai] using hz i hi (by simp)
  have hd := rank fixed z (fun _ h => vanish (.inl h))
    (vanish (.inr ⟨hh sheet,key _ (by simp),rfl⟩))
    (vanish (.inr ⟨408,key _ (by simp),rfl⟩))
  exact fun x hx => sub_eq_zero.mp (hd x hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem conclude (verify : ∀ k ∈ sheets, checked k)
    {M : PH5Merge.Rows} {a j h v : ℕ} {Z : List ℕ}
    (ha : a ∈ PH5Clean.p3) (hj : j ∈ PH5Clean.js)
    (ex : exceptional h v Z = true) (subM : B ⊆ M)
    (contains : ∀ i ∈ Z ++ [4117,849,408,667,h,h+4681,v,a,j], PH5Reduce.row i ∈ M)
    (hf : free M) : safe pos M := by
  obtain ⟨k,hk,t,ht,eh,ev,ez,extra⟩ := realize ha hj ex
  refine survives hk ht (verify k hk) subM ?_ hf
  intro i hi
  apply contains
  rw [atoms,ez,eh,ev] at hi
  rcases List.mem_append.mp hi with core|opt
  · exact List.mem_append.mpr ((List.mem_append.mp core).imp_right fun m =>
      show i ∈ [4117,849,408,667,h,h+4681,v] ++ [a,j] from List.mem_append.mpr (.inl m))
  rcases extra i opt with rfl|rfl <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Only the rows participating in a scenario depend on the scenario
    offset. Thus a second group using the same coefficient table needs
    only the linear relations and the list of rows checked afresh. -/
theorem share {k h : ℕ} (eq : bank k = bank h) (base : checked h)
    (modes : ∀ t ∈ frames k, valid k t) : checked k := by
  have data : raw k = raw h := by funext i; rw [raw,raw,eq]
  have a' : a k = a h := by funext i; rw [a,a,data]
  have b' : b k = b h := by funext i; rw [b,b,data]
  have c' : c k = c h := by funext i; rw [c,c,data]
  have d' : d k = d h := by funext i; rw [d,d,data]
  have u' : usage k = usage h := by funext i; rw [usage,usage,data]
  have l' : label k = label h := by funext i; rw [label,label,data]
  have s' : sig k = sig h := by
    funext i
    exact congrArg (fun f : ℕ → ℕ => if i = 196 then 0 else display (f i)) l'
  have o' : overlap k = overlap h := by funext i j; simp only [overlap,u']
  have m' : combo k = combo h := by
    funext s
    match s with
    | [] => rfl
    | [_] => rw [combo,combo,a',b']
    | [_,_] => rw [combo,combo,a',b',c']
    | _::_::_::_ => rw [combo,combo,a',b',c',d']
  have keep' : keep k = keep h := by
    funext s
    simp only [keep,m',Mix.value,Mix.word,a',b',c',d',used,u',holes,off,o']
  have smaller' : smaller k = smaller h := by
    funext u i
    simp only [smaller,s',o']
  have audit' (n : ℕ) : audit k n = audit h n := by
    induction n with
    | zero => funext s u; rw [audit,audit,keep']
    | succ n ih => funext s u; simp only [audit,keep',smaller',ih]
  have sub' : sub k = sub h := by
    funext i
    simp only [sub,u',audit',smaller',used]
  refine ⟨?_,modes,?_,?_⟩
  · simp only [good,a',b',c',d',unique,o',s']
    exact base.1
  · rw [keep']
    exact base.2.2.1
  rw [sub']
  exact base.2.2.2

end F.PH5Exception.Grid
end
