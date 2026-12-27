import Mathlib
import Conjectures.Erdos.P89.RoadArea

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SmallControl -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

structure Uniform (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι)
    (U : Finset ℂ) : Prop where
  inside : U ⊆ Small.inside axes ps O
  fixed : ∃ t : O → Bool, ∀ x ∈ U, ∀ y ∈ U, code axes ps O t x = code axes ps O t y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Uniform.sub (h : Uniform axes ps O U) (ho : O' ⊆ O) : Uniform axes ps O' U := by
  obtain ⟨t,ht⟩ := h.fixed
  refine ⟨h.inside.trans (inside_anti ho),fun i => t ⟨i.val,ho i.property⟩,?_⟩
  exact fun x hx y hy => funext fun i => congrFun (ht x hx y hy) ⟨i.val,ho i.property⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma uniform_bin (h : U ⊆ inside axes ps O) (t : O → Bool) (a) :
    Uniform axes ps O (Classes.bin U (code axes ps O t) a) := by
  exact ⟨(Classes.bin_sub ..).trans h,t,fun x hx y hy =>
    (Classes.mem_bin.mp hx).2.trans (Classes.mem_bin.mp hy).2.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Uniform.diffuse (h : Uniform axes ps O U) (d : GoodList I ps axes u n)
    (ho : O ⊆ I) (hi : O.Nonempty) : (U.card:ℝ) ≤ P.card/u := by
  have hu := d.up
  obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty U
  · rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨i,hi⟩ := hi
  obtain ⟨t,ht⟩ := h.fixed
  let b := t ⟨i,hi⟩
  let X := axes i b
  have hs : U ⊆ Classes.bin (X.interior (ps i) P) (X.residue (ps i)) (X.residue (ps i) x) :=
    fun y hy => Classes.mem_bin.mpr
      ⟨inside_interior hi b (h.inside hy),congrFun (ht y hy x hx) ⟨i,hi⟩⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((d.good i (ho hi) b).diffuse _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Capped (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (n : ℕ) (W : Finset ℂ) (T : ℝ) :=
  ∀ D ⊆ I, D.card ≤ n → ∀ U ⊆ W, Uniform axes ps D U →
    U.card * Classes.prodP ps D ≤ T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Capped.sub (h : Capped axes ps I n W T) (hV : V ⊆ W) : Capped axes ps I n V T :=
  fun D hd hn U hu => h D hd hn U (hu.trans hV)

set_option maxRecDepth 8192 in
structure Highest (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (n : ℕ) (W S : Finset ℂ) (O : Finset ι) (T : ℝ) : Prop where
  places : O ⊆ I
  length : O.card ≤ n
  sub : S ⊆ W
  constant : Uniform axes ps O S
  heavy : P.card*T^64 < S.card*Classes.prodP ps O
  upper : Capped axes ps I n W (S.card*Classes.prodP ps O)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma choose_highest (h : ¬ Capped axes ps I n W (P.card*T^64)) :
    ∃ S O, Highest axes ps I n W S O T := by
  unfold Capped at h
  push Not at h
  obtain ⟨D,hd,hl,U,hu,hf,hb⟩ := h
  let A := (I.powerset ×ˢ W.powerset).filter fun e =>
    e.1.card ≤ n ∧ Uniform axes ps e.1 e.2
  have hm (O : Finset ι) (hO : O ⊆ I) (ho : O.card ≤ n) (S : Finset ℂ) (hs : S ⊆ W)
      (h : Uniform axes ps O S) : (O,S) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hO,mem_powerset.mpr hs⟩,ho,h⟩
  obtain ⟨⟨O,S⟩,he,hmax⟩ := exists_max_image A
    (fun e => e.2.card*Classes.prodP ps e.1) ⟨_,hm D hd hl U hu hf⟩
  obtain ⟨hs,ho,hc⟩ := mem_filter.mp he
  obtain ⟨hO,hS⟩ := mem_product.mp hs
  exact ⟨S,O,mem_powerset.mp hO,ho,mem_powerset.mp hS,hc,
    hb.trans_le (hmax _ (hm D hd hl U hu hf)),
    fun D hd hl U hu hf => hmax _ (hm D hd hl U hu hf)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Highest.nonempty (h : Highest axes ps I n W S O T) : S.Nonempty := by
  have he := h.heavy
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul] at he
  exact he.not_ge (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Highest.size (h : Highest axes ps I n W S O T) (d : GoodList I ps axes u n)
    (ht : 1 ≤ T) : (S.card:ℝ) ≤ P.card/u := by
  apply h.constant.diffuse d h.places
  by_contra hn
  have he := h.heavy
  rw [not_nonempty_iff_eq_empty.mp hn,Classes.prodP,prod_empty,mul_one] at he
  have hs := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (h.constant.inside.trans inside_sub_P))
  exact he.not_ge (hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)))

set_option maxRecDepth 110000 in
structure Grades (P : Finset ℂ) (I : Finset ι) (ps : ι → Place F.K)
    (C H T Y M : ℝ) (n l : ℕ) : Prop extends Contest P C H T where
  omitted : ∀ D ⊆ I, D.card ≤ 2*l → Classes.prodP ps D ≤ T
  large : ∀ D ⊆ I, D.card ≤ n → Classes.prodP ps D*T^8 ≤ H
  source : 2*M^9204 ≤ T^16
  saving : 2*overhead n*Y ≤ T
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Grades
variable (j : Grades P I ps C H T Y M n l)
include j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma omit_bound (ho : O ⊆ I) (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l) :
    Classes.prodP ps O ≤ T*Classes.prodP ps O' := by
  have h := j.omitted _ (sdiff_subset.trans ho) hd
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Classes.prime_product_pos ps O').le)
  exact (prod_sdiff he).ge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma remaining (h : Highest axes ps I n W S O T)
    (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l)
    (t : O' → Bool) (b) :
    ((Classes.bin (W ∩ inside axes ps O') (code axes ps O' t) b).card:ℝ) ≤ S.card*T^8 := by
  have hf := uniform_bin (axes:=axes) (ps:=ps) (O:=O')
    (inter_subset_right (s₁:=W)) t b
  have hm := h.upper O' (he.trans h.places) ((card_le_card he).trans h.length) _
    ((Classes.bin_sub ..).trans inter_subset_left) hf
  have ht := j.toContest.zp
  have hq := Classes.prime_product_pos ps O'
  apply le_of_mul_le_mul_right _ hq
  apply hm.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((j.omit_bound h.places he hd).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ j.toContest.z1 (by decide)) hq.le)) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma still_high (h : Highest axes ps I n W S O T)
    (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l) :
    (P.card:ℝ)*T^8 ≤ S.card*(Classes.prodP ps O'/T^32) := by
  have ht := j.toContest.zp
  have ht₁ := j.toContest.z1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < T^32)]
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = (P.card:ℝ)*T^41 := by ring
    _ ≤ (P.card:ℝ)*T^64 := by gcongr; norm_num
    _ ≤ S.card*Classes.prodP ps O := h.heavy.le
    _ ≤ S.card*(T*Classes.prodP ps O') :=
      mul_le_mul_of_nonneg_left (j.omit_bound h.places he hd) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma safe_cap (O : Finset ι) (t : O → Bool) (b) :
    ((Classes.bin (safe axes ps O M) (code axes ps O t) b).card:ℝ) ≤
      P.card/(Classes.prodP ps O/T^32*T^16) := by
  have ht := j.toContest.zp
  have hp := Classes.prime_product_pos ps O
  apply bin_cap (by positivity) _ safe_inside
  intro x hx
  have hf := safe_thin hx t
  unfold ThinAt at hf
  rw [le_div_iff₀ (by positivity : 0 < Classes.prodP ps O/T^32*T^16)]
  calc
    _ = (freq (inside axes ps O) (code axes ps O t) (code axes ps O t x) *
        Classes.prodP ps O)/T^16 := by field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
      (hf.trans (mul_le_mul_of_nonneg_left j.source (Nat.cast_nonneg _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trimmed (h : Highest axes ps I n W S O T)
    (he : O' ⊆ O) (hd : (O \ O').card ≤ 2*l)
    (ha : Both P H A)
    (hs : ∀ z ∈ A, z.1.1 ∈ S ∧ z.2.2 ∈ W ∧ Across axes ps O' M z) :
    (A.card:ℝ) ≤ 2*(Classes.pay P C S.card/T) := by
  have ht := j.toContest.zp
  have hp := Classes.prime_product_pos ps O'
  have hc := h.constant.sub he
  obtain ⟨t,ht'⟩ := hc.fixed
  have hh : Classes.prodP ps O'/T^32*T^8 ≤ H :=
    (mul_le_mul_of_nonneg_right (div_le_self hp.le (one_le_pow₀ j.toContest.z1))
      (by positivity)).trans (j.large _ (he.trans h.places) ((card_le_card he).trans h.length))
  apply j.toContest.cell ha hc.inside inside_sub_P inter_subset_right safe_inside ht'
    (j.remaining h he hd t) (by positivity) hh (j.still_high h he hd) (j.safe_cap O' t)
  intro z hz
  obtain ⟨hs',hw,hz'⟩ := hs z hz
  exact ⟨hs',partner_safe hz'.last,hz'.target,mem_inter.mpr ⟨hw,hz'.other⟩,
    hz'.moves (ha.direct.all hz) t,hz'.swapped.moves (opposite_mem (ha.direct.all hz)) t⟩

end Grades
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def FewOut (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) (l : ℕ)
    (U : Finset ℂ) :=
  U ⊆ P ∧ ∀ x ∈ U, (outliers axes ps I x).card ≤ l

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma FewOut.sub (h : FewOut axes ps I l U) (hv : V ⊆ U) : FewOut axes ps I l V :=
  ⟨hv.trans h.1,fun _ hx => h.2 _ (hv hx)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma FewOut.trim (h : FewOut axes ps I l U) (ho : O ⊆ I) (ha : x ∈ U) (hb : y ∈ U) :
    ∃ D ⊆ O, (O \ D).card ≤ 2*l ∧ x ∈ inside axes ps D ∧ y ∈ inside axes ps D := by
  let S := outliers axes ps I x ∪ outliers axes ps I y
  have hs : S.card ≤ 2*l := (card_union_le ..).trans
    ((Nat.add_le_add (h.2 x ha) (h.2 y hb)).trans_eq (two_mul l).symm)
  have hm : O \ (O \ S) ⊆ S := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
    exact Classical.byContradiction (fun hn => h' (mem_sdiff.mpr ⟨hi,hn⟩))
  have he (w) (hw : w ∈ U) (hh : outliers axes ps I w ⊆ S) :
      w ∈ inside axes ps (O \ S) := by
    refine mem_filter.mpr ⟨h.1 hw,?_⟩
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact Classical.byContradiction fun hn =>
      hi' (hh (mem_filter.mpr ⟨ho hi,mem_sdiff.mpr ⟨h.1 hw,hn⟩⟩))
  exact ⟨O \ S,sdiff_subset,(card_le_card hm).trans hs,he x ha subset_union_left,
    he y hb subset_union_right⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def price (P : Finset ℂ) (C T : ℝ) (n : ℕ) (S : Finset ℂ) :=
  overhead n*(2*(Classes.pay P C S.card/T))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma price_add {S' : Finset ℂ} (h : Disjoint S S') :
    price P C T n (S ∪ S') = price P C T n S + price P C T n S' := by
  unfold price Classes.pay
  rw [card_union_of_disjoint h,Nat.cast_add]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Priced (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (n : ℕ) (C H M T : ℝ) (U S W : Finset ℂ) :=
  ∃ L : ℂ → Finset ι, (∀ x ∈ S, L x ⊆ I ∧ (L x).card ≤ n) ∧
    ∀ A, Both P H A → (∀ z ∈ A, z.1.1 ∈ S ∧ z.1.2 ∈ partner axes ps (L z.1.1) M z.1.1 ∧
      z.2.1 ∈ U ∧ z.2.2 ∈ W) → (A.card:ℝ) ≤ price P C T n S

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma priced_empty : Priced axes ps I n C H M T U ∅ W := by
  refine ⟨fun _ => ∅,by simp,?_⟩
  intro A ha h
  have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => notMem_empty _ (h z hz).1
  simp [he,price,Classes.pay]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Priced.sub (h : Priced axes ps I n C H M T U S W) (hv : V ⊆ W) :
    Priced axes ps I n C H M T U S V := by
  obtain ⟨L,hL,he⟩ := h
  exact ⟨L,hL,fun A ha h' => he A ha fun z hz =>
    (h' _ hz).imp_right fun hh => hh.imp_right fun ht => ht.imp_right (fun h => hv h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Priced.join {S' : Finset ℂ} (h : Priced axes ps I n C H M T U S W)
    (h' : Priced axes ps I n C H M T U S' W) (hd : Disjoint S S') :
    Priced axes ps I n C H M T U (S ∪ S') W := by
  obtain ⟨L,hL,he⟩ := h
  obtain ⟨L',hL',he'⟩ := h'
  let f (x) := if x ∈ S then L x else L' x
  have ha (x) (hx : x ∈ S) : f x = L x := if_pos hx
  have hb (x) (hx : x ∈ S') : f x = L' x := if_neg (disjoint_right.mp hd hx)
  refine ⟨f,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [ha _ hx]; exact hL _ hx
    · rw [hb _ hx]; exact hL' _ hx
  intro A hg h
  rw [price_add hd]
  apply Classes.card_or (fun z => z.1.1 ∈ S) (fun z => z.1.1 ∈ S')
    (fun z hz => mem_union.mp (h z hz).1)
  · intro B hB hm
    apply he _ (hg.mono hB)
    intro z hz
    rw [← ha _ (hm z hz)]
    exact ⟨hm z hz,(h z (hB hz)).2⟩
  intro B hB hm
  apply he' _ (hg.mono hB)
  intro z hz
  rw [← hb _ (hm z hz)]
  exact ⟨hm z hz,(h z (hB hz)).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Grades.priced (j : Grades P I ps C H T Y M n l)
    (hu : FewOut axes ps I l U) (hw : W ⊆ U) (h : Highest axes ps I n W S O T) :
    Priced axes ps I n C H M T U S W := by
  refine ⟨fun _ => O,fun _ _ => ⟨h.places,h.length⟩,?_⟩
  intro A ha hs
  apply (Classes.by_options (D:=A) (I:=O.powerset) (X:=2*(Classes.pay P C S.card/T))
    (fun z D => (O \ D).card ≤ 2*l ∧ Across axes ps D M z) ?_ ?_).trans
  · have := j.toContest.zp
    have := j.one
    have hL : 0 ≤ Erdos89.L P.card := (log_scale
      (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (choices_le h.length) (by unfold Classes.pay; positivity)
  · intro z hz
    obtain ⟨hx,hy,hx',hy'⟩ := hs _ hz
    obtain ⟨D,hd,hl,h₁,h₂⟩ := hu.trim h.places hx' (hw hy')
    exact ⟨D,mem_powerset.mpr hd,hl,inside_anti hd (h.constant.inside hx),partner_anti hd hy,h₁,h₂⟩
  intro D hd B hB h'
  obtain rfl|⟨z,hz⟩ := eq_empty_or_nonempty B
  · have := j.toContest.zp
    have := j.one
    have hL : 0 ≤ Erdos89.L P.card := (log_scale
      (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
    rw [card_empty,Nat.cast_zero]
    unfold Classes.pay
    positivity
  apply j.trimmed h (mem_powerset.mp hd) (h' z hz).1 (ha.mono hB)
  intro w hw
  exact ⟨(hs w (hB hw)).1,(hs w (hB hw)).2.2.2,(h' w hw).2⟩
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {L : ℂ → Finset ι} {f : ℂ → ℝ} {T₀ : Finset (Finset ι)}

namespace Budget
variable (q : Budget I n u v R B N) (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (d : GoodList I ps axes u n)
include q c d

variable (j : Grades P I ps C H T Y M n l)
include j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma paid (hu : U ⊆ P) (hs : S ⊆ U) (hw : W ⊆ U) (hw' : (P.card:ℝ) ≤ 4*v*W.card)
    (hp : Priced axes ps I n C H M T U S W) : (S.card:ℝ) ≤ P.card/v := by
  have hv := q.vp
  have hy := c.stage.yp
  have ht := j.toContest.zp
  rw [le_div_iff₀ hv,mul_comm]
  by_contra! h
  obtain ⟨L,hL,he⟩ := hp
  have hs' : (P.card:ℝ) ≤ 4*v*S.card := by linarith [mul_nonneg hv.le (Nat.cast_nonneg S.card)]
  obtain ⟨A,ha,h₁,h₂,hgt⟩ := q.many c d (hs.trans hu) (hw.trans hu) hs' hw' hL
  have hf : (A.card:ℝ) ≤ price P C T n S := by
    apply he _ ha
    intro z hz
    obtain ⟨hx,hy⟩ := mem_filter.mp (h₁ z hz)
    obtain ⟨hx',_⟩ := mem_filter.mp (h₂ z hz)
    exact ⟨(mem_product.mp hx).1,hy,hs (mem_product.mp hx').1,(mem_product.mp hx').2⟩
  apply hgt.not_ge
  apply hf.trans
  have hh : 0 ≤ Erdos89.L P.card :=
    (log_scale (by exact_mod_cast (show 1 ≤ P.card from j.nonempty))).trans' (by norm_num)
  have hc := c.stage.pos
  have ho : 0 ≤ overhead n := by linarith [overhead_one n]
  have hm : Classes.pay P C S.card ≤ Local.scale P C := by
    rw [← Classes.pay_id]
    unfold Classes.pay
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hs.trans hu))) (by positivity)
  unfold price
  rw [le_div_iff₀ hy]
  calc
    _ = Classes.pay P C S.card * (2*overhead n*Y/T) := by ring
    _ ≤ _ := (mul_le_of_le_one_right (by unfold Classes.pay; positivity)
      ((div_le_one ht).mpr j.saving)).trans hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma maintain (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v)
    (hw : W ⊆ U) (hw' : (P.card:ℝ) ≤ 4*v*W.card)
    (hp : Priced axes ps I n C H M T U (U \ W) W)
    (h : Highest axes ps I n W S O T) :
    (P.card:ℝ) ≤ 4*v*(W \ S).card := by
  have hs := h.size d j.toContest.z1
  have h₁ := q.paid c d j hu.1 sdiff_subset hw hw' hp
  have h₂ := loss_trans hu' h₁
  have h₃ := q.vp
  have h₄ := q.save
  have h₅ : (S.card:ℝ) ≤ P.card/v :=
    hs.trans (div_le_div_of_nonneg_left (by positivity) h₃ (by linarith [q.ample]))
  have hh : ((P \ W).card:ℝ) + W.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (hw.trans hu.1)
  have hh' : ((W \ S).card:ℝ) + S.card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h.sub
  have hc : (P.card:ℝ) - (W \ S).card ≤ 3*(P.card/v) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ h₃] at hc
  linarith [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),
    mul_nonneg h₃.le (Nat.cast_nonneg (W \ S).card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma finish (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v)
    (hw : W ⊆ U) (hw' : (P.card:ℝ) ≤ 4*v*W.card)
    (hp : Priced axes ps I n C H M T U (U \ W) W) :
    ∃ V ⊆ U, ((U \ V).card:ℝ) ≤ P.card/v ∧ Capped axes ps I n V (P.card*T^64) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases he : Capped axes ps I n W (P.card*T^64)
    · exact ⟨W,hw,q.paid c d j hu.1 sdiff_subset hw hw' hp,he⟩
    obtain ⟨S,O,h⟩ := choose_highest he
    have hss : W \ S ⊂ W := by
      refine ⟨sdiff_subset,fun h' => ?_⟩
      obtain ⟨x,hx⟩ := h.nonempty
      exact (mem_sdiff.mp (h' (h.sub hx))).2 hx
    apply ih _ hss (sdiff_subset.trans hw) (q.maintain c d j hu hu' hw hw' hp h)
    rw [sdiff_sdiff_eq_sdiff_union (h.sub.trans hw)]
    exact (hp.join (j.priced hu hw h) (disjoint_left.mpr
      (fun x hx hx' => (mem_sdiff.mp hx).2 (h.sub hx')))).sub sdiff_subset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem simultaneous (hu : FewOut axes ps I l U) (hu' : ((P \ U).card:ℝ) ≤ P.card/v) :
    ∃ V ⊆ U, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Capped axes ps I n V (P.card*T^64) := by
  have hv := q.vp
  have hU : (P.card:ℝ) ≤ 4*v*U.card := by
    have hh : ((P \ U).card:ℝ) + U.card = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hu.1
    have he : (P.card:ℝ)/v ≤ P.card/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [q.save])
    nlinarith [q.save,Nat.cast_nonneg (α:=ℝ) U.card]
  have hp : Priced axes ps I n C H M T U (U \ U) U := by rw [sdiff_self]; exact priced_empty
  obtain ⟨V,hV,h₁,h₂⟩ := q.finish c d j hu hu' (Subset.refl U) hU hp
  exact ⟨V,hV,(loss_trans hu' h₁).trans_eq (two_mul _).symm,h₂⟩

end Budget
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Compatible (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (S : Finset ℂ) :=
  ∀ i ∈ O, ∃ b, ∀ x ∈ S, x ∈ (axes i).common (ps i) P →
    ∀ y ∈ S, y ∈ (axes i).common (ps i) P →
      (axes i b).residue (ps i) x = (axes i b).residue (ps i) y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Compatible.uniform (h : Compatible axes ps O S) (hd : O' ⊆ O)
    (hs : U ⊆ S) (hi : U ⊆ inside axes ps O') : Uniform axes ps O' U := by
  let t (i : O') := (h i (hd i.property)).choose
  refine ⟨hi,t,?_⟩
  intro x hx y hy
  funext i
  exact (h i (hd i.property)).choose_spec x (hs hx) ((mem_filter.mp (hi hx)).2 i i.property)
    y (hs hy) ((mem_filter.mp (hi hy)).2 i i.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma FewOut.cover (h : FewOut axes ps I l U) (ho : O ⊆ I) (hx : x ∈ U) :
    ∃ D ∈ O.powerset, (O \ D).card ≤ 2*l ∧ x ∈ inside axes ps D := by
  obtain ⟨D,hd,hl,hx',_⟩ := h.trim ho hx hx
  exact ⟨D,mem_powerset.mpr hd,hl,hx'⟩

structure Controlled (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (U : Finset ℂ) (n l : ℕ) (T : ℝ) : Prop where
  few : FewOut axes ps I l U
  cap : ∀ O ⊆ I, O.card ≤ n → ∀ S ⊆ U, Compatible axes ps O S →
    S.card*Classes.prodP ps O ≤ P.card*T^66

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Grades.control (j : Grades P I ps C H T Y M n l) (hY : 1 ≤ Y)
    (h : FewOut axes ps I l U) (hc : Capped axes ps I n U (P.card*T^64)) :
    Controlled axes ps I U n l T := by
  refine ⟨h,?_⟩
  intro O ho hn S hs he
  have ht := j.toContest.zp
  have hp := Classes.prime_product_pos ps O
  have hb : (S.card:ℝ) ≤ (O.powerset.card:ℝ) * (P.card*T^65/Classes.prodP ps O) := by
    apply Classes.by_options (fun x D => (O \ D).card ≤ 2*l ∧ x ∈ inside axes ps D)
      (fun x hx => h.cover ho (hs hx))
    intro D hd A ha hD
    obtain rfl|⟨x,hx⟩ := eq_empty_or_nonempty A
    · rw [card_empty,Nat.cast_zero]; positivity
    have hd := mem_powerset.mp hd
    have he' := hc D (hd.trans ho) ((card_le_card hd).trans hn) A (ha.trans hs)
      (he.uniform hd ha (fun _ hx => (hD _ hx).2))
    rw [le_div_iff₀ hp]
    calc
      _ ≤ A.card*(T*Classes.prodP ps D) :=
        mul_le_mul_of_nonneg_left (j.omit_bound ho hd (hD _ hx).1) (Nat.cast_nonneg _)
      _ = A.card*Classes.prodP ps D*T := by ring
      _ ≤ P.card*T^64*T := mul_le_mul_of_nonneg_right he' ht.le
      _ = _ := by ring
  have h₁ : (O.powerset.card:ℝ) ≤ T := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact (choices_le hn).trans (le_trans (by nlinarith [overhead_one n]) j.saving)
  rw [← le_div_iff₀ hp]
  exact hb.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring))

namespace Controlled

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sub (h : Controlled axes ps I U n l T) (hv : V ⊆ U) : Controlled axes ps I V n l T :=
  ⟨h.few.sub hv,fun O ho hn S hs => h.cap O ho hn S (hs.trans hv)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma joint (h : Controlled axes ps I U n l T) (ht : 1 ≤ T) (ho : O ⊆ I) (hn : O.card ≤ n)
    (M : ℝ) : Classes.JointCap U axes ps O M T := by
  intro D hd hc
  have hh : Compatible axes ps O D := by
    intro i hi
    obtain ⟨b,hb⟩ := hc i hi
    exact ⟨b,fun x hx _ y hy _ => hb _ hx _ hy⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg _)).trans
    ((h.cap O ho hn D hd hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (by decide)) (Nat.cast_nonneg _)))

end Controlled
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

structure Schedule (P : Finset ℂ) (I : Finset ι) (ps : ι → Place F.K)
    (C H R Y J N K Q Z B M u v T : ℝ) (k m n a : ℕ) : Prop where
  campaign : Campaign P I ps C H R Y J N K Q Z B M k m n
  budget : Budget I n u v R B N
  cuts : Cutoffs I ps M Y H n a
  grades : Grades P I ps C H T Y M n (8*a)
  size : 16*u < P.card
  area : 3*(4*(256*u^2))^(a+1) ≤ R

namespace Schedule
variable (s₀ : Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
include s₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sub (ho : O ⊆ I) : Schedule P O ps C H R Y J N K Q Z B M u v T k m n a where
  campaign := s₀.campaign.sub ho
  budget := {s₀.budget with places :=
    (Nat.cast_le.mpr (card_le_card ho)).trans s₀.budget.places}
  cuts := {s₀.cuts with prices := fun _ hd => s₀.cuts.prices _ (hd.trans ho)}
  grades := {s₀.grades with
    omitted := fun _ hd => s₀.grades.omitted _ (hd.trans ho)
    large := fun _ hd => s₀.grades.large _ (hd.trans ho)}
  size := s₀.size
  area := s₀.area

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma slack : 1024*overhead n ≤ u :=
  le_trans (by nlinarith [s₀.budget.save,overhead_one n]) s₀.budget.slack

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma big (ho : O ⊆ I) (hn : O.card = a) : M^9204 < Classes.prodP ps O := by
  have hm := s₀.campaign.mp
  have hy : 1 ≤ ((Y^64)^17)^8 := one_le_pow₀ (one_le_pow₀ (one_le_pow₀ s₀.cuts.y1))
  have hsplit : M^9204 = (M^78)^118 := by
    rw [← pow_mul,show (78:ℕ)*118 = 9204 by decide]
  have hc := s₀.cuts.prices _ ho hn
  rw [hsplit] at hc ⊢
  exact (show (M^78)^118 < 2*(M^78)^118 by linarith [show 0 < (M^78)^118 by positivity]).trans_le
    ((le_mul_of_one_le_right (by positivity) hy).trans hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma from_axes (h : ∀ i ∈ I, GoodAt (axes i) (ps i) u) :
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Controlled axes ps I V n (8*a) T := by
  have d : GoodList I ps axes u n := ⟨h,by linarith [s₀.slack,overhead_one n]⟩
  obtain ⟨U,hU,hc,ho⟩ := s₀.budget.bounded_outliers s₀.campaign d s₀.cuts
  have he : FewOut axes ps I (8*a) U := ⟨hU,ho⟩
  obtain ⟨V,hV,hv,ht⟩ := s₀.budget.simultaneous s₀.campaign d s₀.grades he hc
  exact ⟨V,hV.trans hU,hv,s₀.grades.control s₀.cuts.y1 (he.sub hV) ht⟩

set_option maxRecDepth 135000 in
set_option maxHeartbeats 450000 in
theorem control (h : Realization P F) :
    ∃ (axes : ι → Pair P F) (O : Finset ι), O ⊆ I ∧ ((I \ O).card:ℝ) ≤ u^3 ∧
      ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ 2*(P.card/v) ∧ Controlled axes ps O V n (8*a) T := by
  have hn : a ≤ n := by have := s₀.cuts.length; omega
  have hs : 1024*(a:ℝ) ≤ u :=
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hn).trans (overhead_card n))
      (by norm_num)).trans s₀.slack
  obtain ⟨axes,O,ho,hc,hf⟩ := s₀.campaign.typical h
    (by linarith [s₀.slack,overhead_one n]) s₀.size s₀.cuts.pos hn hs s₀.area
    (fun D hd hl => s₀.big hd hl)
  exact ⟨axes,O,ho,hc,(s₀.sub ho).from_axes hf⟩

end Schedule
end Erdos89.Small

end
end


/- ListPatterns -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SquareLaw (P : Finset ℂ) (E : Finset Segment) (w R : ℝ) :=
  ∀ U ⊆ P, ∀ D ⊆ E, D ⊆ U ×ˢ U →
    (D.card:ℝ) ≤ w*U.card*(U.card+P.card/R)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma squares (P : Finset ℂ) (E : Finset Segment) (hR : 0 < R) :
    SquareLaw P E 1 R := by
  intro U _ D _ hd
  apply (Nat.cast_le.mpr (card_le_card hd)).trans
  rw [card_product,Nat.cast_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)

namespace Controlled
variable (h : Controlled axes ps I U n l T)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma one_code (ht : 1 ≤ T) (ho : O ⊆ I) (hn : O.card ≤ n)
    (hw : 0 ≤ w) (hr : Classes.prodP ps O ≤ R) (he : SquareLaw P E w R)
    (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U) (t : O → Bool)
    (hc : ∀ s ∈ D, code axes ps O t s.1 = code axes ps O t s.2) :
    (D.card:ℝ) ≤ w*(P.card:ℝ)^2*(2*T^66)/Classes.prodP ps O := by
  let X := code axes ps O t
  have hp := Classes.prime_product_pos ps O
  have hh : 0 < R := hp.trans_le hr
  have h₀ := zero_lt_one.trans_le ht
  have hq : (P.card:ℝ)/R ≤ P.card*T^66/Classes.prodP ps O :=
    div_le_div₀ (by positivity) (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ht))
      hp hr
  have ht' (a) : ((Classes.bin U X a).card:ℝ) ≤ P.card*T^66/Classes.prodP ps O := by
    apply (le_div_iff₀ hp).mpr
    apply h.cap O ho hn _ (Classes.bin_sub ..)
    intro i hi
    exact ⟨t ⟨i,hi⟩, fun x hx _ y hy _ => congrFun
      ((Classes.mem_bin.mp hx).2.trans (Classes.mem_bin.mp hy).2.symm) ⟨i,hi⟩⟩
  have he' (a) (_ : a ∈ U.image X) :
      ((D.filter fun s => X s.1 = a).card:ℝ) ≤
        w*(Classes.bin U X a).card*(P.card*T^66/Classes.prodP ps O + P.card*T^66/Classes.prodP ps O) := by
    have hs : (D.filter fun s => X s.1 = a) ⊆ Classes.bin U X a ×ˢ Classes.bin U X a := by
      intro s hs
      obtain ⟨hs',hx⟩ := mem_filter.mp hs
      obtain ⟨ha,hb⟩ := mem_product.mp (hu hs')
      exact mem_product.mpr ⟨Classes.mem_bin.mpr ⟨ha,hx⟩,Classes.mem_bin.mpr
        ⟨hb,(hc s hs').symm.trans hx⟩⟩
    exact (he _ ((Classes.bin_sub ..).trans h.few.1) _ ((filter_subset ..).trans hd) hs).trans
      (mul_le_mul_of_nonneg_left (add_le_add (ht' a) hq) (by positivity))
  have hf : (D.card:ℝ) ≤ ∑ a ∈ U.image X, ((D.filter fun s => X s.1 = a).card:ℝ) :=
    (freq_sum (A:=D) (f:=fun s => X s.1) (B:=U.image X)
      (fun s hs => mem_image_of_mem X (mem_product.mp (hu hs)).1)).ge
  apply hf.trans ((sum_le_sum he').trans ?_)
  rw [← sum_mul,← mul_sum,Classes.bin_sum]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h.few.1)) hw) (by positivity)).trans_eq
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma touches (ht : 1 ≤ T) (ho : O ⊆ I) (hn : O.card ≤ n)
    (hw : 0 ≤ w) (hr : Classes.prodP ps O ≤ R) (he : SquareLaw P E w R)
    (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U) (hc : ∀ s ∈ D, ∀ i ∈ O, Classes.touched axes ps s i) :
    (D.card:ℝ) ≤ 2^O.card*(w*(P.card:ℝ)^2*(2*T^66)/Classes.prodP ps O) := by
  let p (s : Segment) (t : O → Bool) := code axes ps O t s.1 = code axes ps O t s.2
  have hh (s) (hs : s ∈ D) : ∃ t ∈ univ, p s t := by
    choose t ht using fun i : O => hc s hs i i.property
    exact ⟨t,mem_univ _,funext ht⟩
  have hh' (t) (_ : t ∈ univ) (A) (ha : A ⊆ D) (hp : ∀ s ∈ A, p s t) :=
    h.one_code ht ho hn hw hr he (ha.trans hd) (ha.trans hu) t hp
  simpa only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_ofNat] using Classes.by_options p hh hh'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moment (ht : 1 ≤ T) (hi : Set.InjOn (prime ∘ ps) ↑I)
    (hw : 0 ≤ w) (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ R)
    (he : SquareLaw P E w R) (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U)
    (hv : 0 ≤ v) (hs : ∑ i ∈ I, (prime (ps i):ℝ)⁻¹ ≤ u)
    (hg : ∀ s ∈ D, v+n ≤ ((Classes.hitsAt axes ps I s).card:ℝ)) :
    (D.card:ℝ)*v^n ≤ 2^n*(w*(P.card:ℝ)^2*(2*T^66))*u^n := by
  have hm : Classes.Multiplicity I (prime ∘ ps) 1 := by
    intro p
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro i hi' j hj
    exact hi (mem_filter.mp hi').1 (mem_filter.mp hj).1
      ((mem_filter.mp hi').2.trans (mem_filter.mp hj).2.symm)
  apply Classes.moment_bound (q:=Classes.touched axes ps) hv (by positivity)
    (by norm_num) hm (fun _ _ => by positivity) hs
  · intro O ho _ hn
    have hb := h.touches ht ho hn.le hw (hr _ ho hn) he
      ((filter_subset _ _).trans hd) ((filter_subset _ _).trans hu)
      (fun s hs => (mem_filter.mp hs).2)
    rw [hn] at hb
    rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^n)]
    exact hb
  · intro s hs
    rw [mul_one]
    exact hg _ hs

end Controlled
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma harmonic_cost (hi : Set.InjOn (prime ∘ ps) ↑I) (ht : 1 ≤ t)
    (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t) :
    ∑ i ∈ I, (prime (ps i):ℝ)⁻¹ ≤ 1+log t := by
  have h : I.image (prime ∘ ps) ⊆ Icc 1 ⌊t⌋₊ := by
    intro p hp'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp'
    exact mem_Icc.mpr ⟨(natPrime _).pos,Nat.le_floor (hp _ hi)⟩
  have he := harmonic_floor_le_one_add_log t ht
  rw [harmonic_eq_sum_Icc] at he
  push_cast at he
  apply le_trans _ he
  exact (sum_image (f:=fun p : ℕ => (p:ℝ)⁻¹) hi).ge.trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))

structure PairUpper (P : Finset ℂ) (E : Finset Segment) (w r : ℝ) : Prop where
  weight : 0 ≤ w
  positive : 0 < r
  off : E ⊆ P.offDiag
  square : SquareLaw P E w r
  row : ∀ U ⊆ P, ∀ D ⊆ E, (∀ s ∈ D, s.1 ∈ U ∨ s.2 ∈ U) →
    (D.card:ℝ) ≤ 2*w*P.card*(U.card + P.card/r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma plain (P : Finset ℂ) (hr : 0 < r) : PairUpper P P.offDiag 1 r := by
  refine ⟨zero_le_one,hr,Subset.refl _,squares _ _ hr,?_⟩
  intro U hu D he h
  apply (Classes.card_or (x:=(U.card:ℝ)*P.card) (y:=(P.card:ℝ)*U.card) _ _ h ?_ ?_).trans
  · nlinarith [show 0 ≤ (P.card:ℝ)*(P.card/r) by positivity]
  · intro S hs hh
    have h' : S ⊆ U ×ˢ P := fun s h => mem_product.mpr
      ⟨hh _ h,(mem_offDiag.mp (he (hs h))).2.1⟩
    exact (Nat.cast_le.mpr (card_le_card h')).trans_eq (by rw [card_product,Nat.cast_mul])
  · intro S hs hh
    have h' : S ⊆ P ×ˢ U := fun s h => mem_product.mpr
      ⟨(mem_offDiag.mp (he (hs h))).1, hh _ h⟩
    exact (Nat.cast_le.mpr (card_le_card h')).trans_eq (by rw [card_product,Nat.cast_mul])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma PairUpper.loss (p : PairUpper P E w r) (hu : ((P \ U).card:ℝ) ≤ 2*(P.card/v))
    (hv : 0 < v) (hr : v ≤ r) :
    ((E \ (U ×ˢ U)).card:ℝ) ≤ 6*w*(P.card:ℝ)^2/v := by
  have hw := p.weight
  have he (s) (hs : s ∈ E \ (U ×ˢ U)) : s.1 ∈ P \ U ∨ s.2 ∈ P \ U := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (p.off hs)
    simp only [mem_sdiff,mem_product] at *
    tauto
  have hh := p.row _ sdiff_subset _ sdiff_subset he
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (add_le_add hu (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hv hr)) (by positivity)).trans_eq
      (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Controlled.loss (h : Controlled axes ps I U n l T) (ht : 1 ≤ T)
    (hi : Set.InjOn (prime ∘ ps) ↑I) (p : PairUpper P E w r)
    (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ r)
    (hd : D ⊆ E) (hu : D ⊆ U ×ˢ U) (hv : 0 < v) (ht₁ : 1 ≤ t)
    (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t)
    (hd₁ : 0 < d) (hb : 2^n*(2*T^66)*(1+log t)^n * v ≤ d^n)
    (hg : ∀ s ∈ D, d+n ≤ ((Classes.hitsAt axes ps I s).card:ℝ)) :
    (D.card:ℝ) ≤ w*(P.card:ℝ)^2/v := by
  have he := h.moment ht hi p.weight hr p.square hd hu hd₁.le (harmonic_cost hi ht₁ hp) hg
  have hw := p.weight
  rw [le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (show 0 < d^n by positivity)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he hv.le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hb (by positivity)))
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def RareAt (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (Λ : ι → WithZero (Multiplicative ℤ)) (d : ℝ) (s : Segment) :=
  ∃ J ⊆ I, (J.card:ℝ) ≤ d ∧ ∀ i ∈ I, i ∉ J → val (ps i) (X.delta s) = Λ i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def MostlyFixed (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (E : Finset Segment) (u d : ℝ) :=
  ∃ D ⊆ E, ((E \ D).card:ℝ) ≤ u ∧ ∃ Λ, ∀ s ∈ D, RareAt X ps I Λ d s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma baseline (axes : ι → Pair P F) (ps : ι → Place F.K) (X : Axis P F b) :
    ∃ Λ : ι → WithZero (Multiplicative ℤ), ∀ i, ∀ s ∈ P.offDiag,
      val (ps i) ((axes i b).delta s) = 1 → val (ps i) (X.delta s) = Λ i := by
  have hh (i : ι) : ∃ x, ∀ s ∈ P.offDiag,
      val (ps i) ((axes i b).delta s) = 1 → val (ps i) (X.delta s) = x := by
    by_cases h : ∃ z ∈ P.offDiag, val (ps i) ((axes i b).delta z) = 1
    · obtain ⟨z,hz,he⟩ := h
      exact ⟨_,fun s hs h => Classes.same_order (axes i b) X hs hz (h.trans he.symm)⟩
    · exact ⟨1,fun s hs h' => (h ⟨s,hs,h'⟩).elim⟩
  exact Classical.axiomOfChoice hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma FewOut.fixed (h : FewOut axes ps O l U) (ho : O ⊆ I)
    (hx : ((I \ O).card:ℝ) ≤ u)
    (he : ∀ i, ∀ s ∈ P.offDiag,
      val (ps i) ((axes i b).delta s) = 1 → val (ps i) (X.delta s) = Λ i)
    (hs : s ∈ P.offDiag) (hu : s ∈ U ×ˢ U)
    (hh : ((Classes.hitsAt axes ps O s).card:ℝ) ≤ d) :
    RareAt X ps I Λ (u + (l:ℝ) + l + d) s := by
  let J := (I \ O) ∪ outliers axes ps O s.1 ∪ outliers axes ps O s.2 ∪ Classes.hitsAt axes ps O s
  have hb {A B : Finset ι} : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+B.card :=
    by exact_mod_cast card_union_le A B
  have hc : (J.card:ℝ) ≤ u + (l:ℝ) + l + d := by
    obtain ⟨ha,hb'⟩ := mem_product.mp hu
    exact hb.trans (add_le_add (hb.trans (add_le_add
      (hb.trans (add_le_add hx (Nat.cast_le.mpr (h.2 _ ha))))
      (Nat.cast_le.mpr (h.2 _ hb')))) hh)
  refine ⟨J ∩ I,inter_subset_right,(Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hc,?_⟩
  intro i hi hn
  have hn' : i ∉ J := fun hj => hn (mem_inter.mpr ⟨hj,hi⟩)
  simp only [J,mem_union,not_or] at hn'
  have hm : i ∈ O := Classical.byContradiction fun h' =>
    hn'.1.1.1 (mem_sdiff.mpr ⟨hi,h'⟩)
  have ha (x) (hp : x ∈ P) (h : i ∉ outliers axes ps O x) :
      x ∈ (axes i).common (ps i) P := Classical.byContradiction fun h' =>
    h (mem_filter.mpr ⟨hm,mem_sdiff.mpr ⟨hp,h'⟩⟩)
  have ht : ¬Classes.touched axes ps s i := fun hc => hn'.2 (mem_filter.mpr ⟨hm,hc⟩)
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  apply he i s hs
  exact (Pair.within (X:=axes i) (p:=ps i) (Subset.refl _) b).unit
    (ha _ h₁ hn'.1.1.2) (ha _ h₂ hn'.1.2) (fun h => ht ⟨b,h⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Schedule.orders (c : Schedule P I ps C H R Y J N K Q Z B M u v T k m n a)
    (h : Realization P F) (p : PairUpper P E w r)
    (hv : v ≤ r) (hr : ∀ O ⊆ I, O.card = n → Classes.prodP ps O ≤ r)
    (ht : 1 ≤ t) (hp : ∀ i ∈ I, (prime (ps i):ℝ) ≤ t)
    (hd : 0 < d) (hb : 2^n*(2*T^66)*(1+log t)^n * v ≤ d^n)
    (X : Axis P F b) :
    MostlyFixed X ps I E (7*w*(P.card:ℝ)^2/v) (u^3 + ((8*a:ℕ):ℝ) + (8*a:ℕ) + (d+n)) := by
  obtain ⟨axes,O,ho,h₁,U,hU,h₂,hs⟩ := c.control h
  let S := E ∩ (U ×ˢ U)
  let D := S.filter fun s => ((Classes.hitsAt axes ps O s).card:ℝ) ≤ d+n
  have he : S ⊆ E := inter_subset_left
  have hu : S ⊆ U ×ˢ U := inter_subset_right
  have hd' : D ⊆ S := filter_subset ..
  have h₃ : ((E \ S).card:ℝ) ≤ 6*w*(P.card:ℝ)^2/v := by
    rw [show E \ S = E \ (U ×ˢ U) from sdiff_inter_self_left ..]
    exact p.loss h₂ c.budget.vp hv
  have h₄ : ((S \ D).card:ℝ) ≤ w*(P.card:ℝ)^2/v := by
    apply hs.loss c.grades.toContest.z1 (c.campaign.sub ho).ip p
      (fun _ hO => hr _ (hO.trans ho)) (sdiff_subset.trans he) (sdiff_subset.trans hu)
      c.budget.vp ht (fun _ hi => hp _ (ho hi)) hd hb
    intro s hs
    obtain ⟨hs',hn⟩ := mem_sdiff.mp hs
    exact le_of_not_ge fun h' => hn (mem_filter.mpr ⟨hs',h'⟩)
  obtain ⟨Λ,hΛ⟩ := baseline axes ps X
  refine ⟨D,hd'.trans he,(loss_trans h₃ h₄).trans_eq (by ring),Λ,?_⟩
  intro s hs'
  exact hs.few.fixed ho h₁ hΛ (p.off (he (hd' hs'))) (hu (hd' hs')) (mem_filter.mp hs').2
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma RareAt.add {Λ' : ι → WithZero (Multiplicative ℤ)}
    (h : RareAt X ps I Λ d s) (h' : RareAt X ps O Λ' t s) :
    RareAt X ps (I ∪ O) (fun i => if i ∈ I then Λ i else Λ' i) (d+t) s := by
  obtain ⟨J,hJ,hc,he⟩ := h
  obtain ⟨K,hK,hc',he'⟩ := h'
  refine ⟨J ∪ K,union_subset_union hJ hK,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]; exact add_le_add hc hc'
  intro i hi hn
  dsimp only
  split_ifs with h
  · exact he i h (fun h => hn (mem_union_left _ h))
  · exact he' i ((mem_union.mp hi).resolve_left h) (fun h => hn (mem_union_right _ h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma MostlyFixed.add (h : MostlyFixed X ps I E u d) (h' : MostlyFixed X ps O E v t) :
    MostlyFixed X ps (I ∪ O) E (u+v) (d+t) := by
  obtain ⟨A,ha,h₁,Λ,hΛ⟩ := h
  obtain ⟨B,hb,h₂,Λ',hΛ'⟩ := h'
  refine ⟨A ∩ B,inter_subset_left.trans ha,?_,_,fun s hs =>
    (hΛ s (mem_inter.mp hs).1).add (hΛ' s (mem_inter.mp hs).2)⟩
  rw [sdiff_inter_distrib_right]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]; exact add_le_add h₁ h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma thin_layer {f : ι → ℕ} (h : Classes.Multiplicity I f ((k+1:ℕ):ℝ)) :
    ∃ O ⊆ I, Set.InjOn f ↑O ∧ Classes.Multiplicity (I \ O) f k := by
  have hs : Set.SurjOn f ↑I ↑(I.image f) := by rw [coe_image]; exact Set.surjOn_image ..
  obtain ⟨O,ho,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨O,coe_subset.mp ho,hi,?_⟩
  intro p
  apply Nat.cast_le.mpr
  have hp := Nat.cast_le.mp (h p)
  by_cases h' : p ∈ I.image f
  · rw [← he] at h'
    obtain ⟨i,hI,rfl⟩ := mem_image.mp h'
    have hh : ((I \ O).filter fun j => f j = f i) ⊂ I.filter fun j => f j = f i :=
      ⟨filter_subset_filter _ sdiff_subset,fun h' => (mem_sdiff.mp (mem_filter.mp
        (h' (mem_filter.mpr ⟨ho hI,rfl⟩))).1).2 hI⟩
    have := card_lt_card hh; omega
  have hz : ((I \ O).filter fun i => f i = p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact h' (mem_image.mpr ⟨i,(mem_sdiff.mp hi).1,he⟩)
  rw [hz,card_empty]
  exact Nat.zero_le _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma by_layers {f : ι → ℕ} (h : Classes.Multiplicity I f k)
    (hc : ∀ O ⊆ I, Set.InjOn f ↑O → MostlyFixed X ps O E u d) :
    MostlyFixed X ps I E (k*u) (k*d) := by
  induction k generalizing I with
  | zero =>
    have hi : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have he := h (f i)
      rw [Nat.cast_zero] at he
      exact he.not_gt (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩))
    rw [hi,Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨E,Subset.refl _,by simp,fun _ => 1,fun s _ => ⟨∅,Subset.refl _,by simp,by simp⟩⟩
  | succ k ih =>
    obtain ⟨O,ho,hf,hm⟩ := thin_layer h
    have he := (ih hm (fun D hd => hc _ (hd.trans sdiff_subset))).add (hc _ ho hf)
    rwa [sdiff_union_of_subset ho,← add_one_mul,← add_one_mul,← Nat.cast_succ] at he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma small_size {f : ι → ℕ} (h : Classes.Multiplicity I f d) (hd : 0 ≤ d)
    (hf : ∀ i ∈ I, (f i:ℝ) ≤ t) (ht : 0 ≤ t) :
    (I.card:ℝ) ≤ (t+1)*d := by
  apply Classes.by_options (I:=range (⌊t⌋₊+1)) (X:=d)
    (fun i p => f i = p) (D:=I) ?_ ?_ |>.trans
  · rw [card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le ht) _) hd
  · exact fun i hi => ⟨f i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hf i hi))),rfl⟩
  · exact fun p _ A ha hA => (Nat.cast_le.mpr (card_le_card
      (show A ⊆ I.filter (fun x => f x = p) from fun _ hx => mem_filter.mpr
        ⟨ha hx,hA _ hx⟩))).trans (h p)
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tuple_bound {α β : Type*} [DecidableEq β] {A : Finset α} {f : α → ι → β}
    (_hb : 0 ≤ B) (h : ∀ i ∈ I, ((A.image fun x => f x i).card:ℝ) ≤ B) :
    ((A.image fun x => fun i : I => f x i).card:ℝ) ≤ B^I.card := by
  let W (i : I) := A.image (fun x => f x i)
  have he : (A.image fun x => fun i : I => f x i) ⊆ Fintype.piFinset W := by
    intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx'
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [Fintype.card_piFinset,Nat.cast_prod]
  apply (prod_le_prod₀ (s:=univ) (f:=fun i : I => ((W i).card:ℝ)) (g:=fun _ => B) (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i i.property)).trans
  rw [prod_const,card_univ,Fintype.card_coe]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def patternLimit (u d B : ℝ) := ((⌊d⌋₊+1:ℕ):ℝ)*u^⌊d⌋₊*B^⌊d⌋₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sparse_count (hb : 1 ≤ B) (hu : 1 ≤ u) (hi : (I.card:ℝ) ≤ u)
    (hs : ∀ s ∈ D, RareAt X ps I Λ d s)
    (h : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B) :
    ((D.image (Classes.valuations X ps I)).card:ℝ) ≤ patternLimit u d B := by
  let f (s : Segment) (i : ι) := val (ps i) (X.delta s)
  let S (s : Segment) := I.filter (fun i => f s i ≠ Λ i)
  have he (s) (h : s ∈ D) : S s ⊆ I ∧ ((S s).card:ℝ) ≤ d := by
    obtain ⟨J,_,hc,hJ⟩ := hs _ h
    have hh : S s ⊆ J := by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_filter.mp hi
      exact Classical.byContradiction (fun hn => hi'' (hJ i hi' hn))
    exact ⟨filter_subset ..,(Nat.cast_le.mpr (card_le_card hh)).trans hc⟩
  have hh : D.image S ⊆ Classes.shortLists I d := by
    intro J hj
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hj
    exact Classes.mem_shortLists (he s hs').1 (he s hs').2
  have hm := (Nat.cast_le.mpr (card_le_card hh)).trans (Classes.card_shortLists hu hi d)
  have hb₀ := zero_lt_one.trans_le hb
  apply Spatial.image_by _ hm (by positivity : 0 ≤ B^⌊d⌋₊)
  intro W hw he'
  obtain rfl|⟨z,hz⟩ := eq_empty_or_nonempty W
  · rw [image_empty,card_empty,Nat.cast_zero]; positivity
  have h' (i) (hi : i ∈ S z) : ((W.image fun s => f s i).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image hw))).trans (h _ ((he _ (hw hz)).1 hi))
  have hn := Nat.le_floor (he _ (hw hz)).2
  apply le_trans _ ((tuple_bound (f:=f) hb₀.le h').trans (pow_le_pow_right₀ hb hn))
  apply Nat.cast_le.mpr
  apply Classes.image_refine (f:=fun s => fun i : S z => f s i)
  intro s hs t ht heq
  funext i
  by_cases hi : i.val ∈ S z
  · exact congrFun heq ⟨_,hi⟩
  have hf (s) (hs : s ∈ W) : f s i = Λ i := Classical.byContradiction fun h =>
    hi ((he' s hs z hz) ▸ (show i.val ∈ S s from mem_filter.mpr ⟨i.property,h⟩))
  exact (hf s hs).trans (hf t ht).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem MostlyFixed.patterns (h : MostlyFixed X ps I E v d) (hb : 1 ≤ B) (hu : 1 ≤ u)
    (hi : (I.card:ℝ) ≤ u)
    (hc : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B) :
    ∃ W ⊆ E, ((E \ W).card:ℝ) ≤ v ∧
      (((D ∩ W).image (Classes.valuations X ps I)).card:ℝ) ≤ patternLimit u d B := by
  obtain ⟨W,hw,hl,Λ,hs⟩ := h
  exact ⟨W,hw,hl,sparse_count hb hu hi (fun s h => hs s (mem_inter.mp h).2)
    (fun i hi => (Nat.cast_le.mpr (card_le_card (image_subset_image inter_subset_left))).trans
      (hc i hi))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mostly_trivial (X : Axis P F b) (ps : ι → Place F.K) (E : Finset Segment)
    (hi : (I.card:ℝ) ≤ d) :
    MostlyFixed X ps I E 0 d :=
  ⟨E,Subset.refl _,by simp,fun _ => 1,fun s _ => ⟨I,Subset.refl _,hi,fun _ hi hn => (hn hi).elim⟩⟩
end Erdos89.Small

end
end
