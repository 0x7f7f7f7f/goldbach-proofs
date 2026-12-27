import Mathlib
import Conjectures.Erdos.P89.Contract

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- DigitVolume -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Digits
open Erdos89.Additive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Module.End ℝ V} {m N : ℕ} {A B : ℝ} {w s : ℕ → ℝ} {u : V}

structure Relation (D : Module.End ℝ V) (m : ℕ) (w : ℕ → ℝ) (A : ℝ) : Prop where
  pos : 0 < m
  nonneg : 0 ≤ A
  coeff : ∀ j < m, |w j| ≤ A
  identity : ∀ x, x = ∑ j ∈ range m, w j • ((D ^ (j+1)) x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Allowed (m N : ℕ) (A : ℝ) (s : ℕ → ℝ) :=
  |s 0| ≤ N ∧ ∀ j : ℕ, 0 < j → |s j| ≤ ((m-j:ℕ):ℝ)*A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def next (w s : ℕ → ℝ) (m j : ℕ) :=
  if j < m then s (j+1) + (s 0 - (⌊s 0⌋:ℝ))*w j else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem floor_mem {t : ℝ} (ht : |t| ≤ N) : ⌊t⌋ ∈ interval N := by
  rw [interval,mem_Icc]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor
  · exact Int.le_floor.mpr (by push_cast;exact h₁)
  have hh := Int.floor_le_floor h₂
  simpa using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.bound (hs : Allowed m N A s) (hA : 0 ≤ A) (hN : (m:ℝ)*A ≤ N) (j : ℕ) :
    |s j| ≤ N := by
  by_cases hj : j = 0
  · exact hj.symm ▸ hs.1
  exact (hs.2 j (by omega)).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hA).trans hN)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.carry (hs : Allowed m N A s) (h : Relation D m w A) (j : ℕ) :
    |next w s m j| ≤ ((m-j:ℕ):ℝ)*A := by
  unfold next
  split_ifs with hj
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hr : |s 0 - (⌊s 0⌋:ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (s 0),Int.lt_floor_add_one (s 0)]
    have he : m-j = m-(j+1)+1 := by omega
    rw [he,Nat.cast_add,Nat.cast_one,add_mul]
    exact add_le_add (hs.2 _ (by omega))
      (mul_le_mul hr (h.coeff _ hj) (abs_nonneg _) zero_le_one)
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) h.nonneg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.step (hs : Allowed m N A s) (h : Relation D m w A) (hN : (m:ℝ)*A ≤ N) :
    Allowed m N A (next w s m) :=
  ⟨(hs.carry h 0).trans (by simpa using hN),fun j _ => hs.carry h j⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def value (D : Module.End ℝ V) (u : V) (m : ℕ) (s : ℕ → ℝ) :=
  ∑ j ∈ range m, s j • ((D ^ j) u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.zero_end (hs : Allowed m N A s) (hm : 0 < m) : s m = 0 := by
  have he := hs.2 m hm
  simpa using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.shift (hs : Allowed m N A s) (hm : 0 < m) (D : Module.End ℝ V) (u : V) :
    (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + s 0 • u = value D u m s := by
  have he := sum_range_succ' (fun j => s j • ((D ^ j) u)) m
  rw [sum_range_succ] at he
  simpa only [value,hs.zero_end hm,zero_smul,add_zero,pow_zero,Module.End.one_apply]
    using he.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.decompose (hs : Allowed m N A s) (h : Relation D m w A) (u : V) :
    value D u m s = ⌊s 0⌋ • u + D (value D u m (next w s m)) := by
  have hh :
      D (value D u m (next w s m)) =
        (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + (s 0 - (⌊s 0⌋:ℝ)) • u := by
    unfold value
    rw [map_sum]
    conv_rhs =>
      rhs
      rw [h.identity u,smul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [map_smul, next, if_pos (mem_range.mp hj),add_smul,mul_smul,
      pow_succ',Module.End.mul_apply]
  rw [hh,← hs.shift h.pos D u,sub_smul,Int.cast_smul_eq_zsmul]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pow_le {r : ℝ} (h : ∀ x, ‖D x‖ ≤ r * ‖x‖) (hr : 0 ≤ r)
    (j : ℕ) (u : V) : ‖(D^j) u‖ ≤ r^j * ‖u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Allowed.size (hs : Allowed m N A s) (hA : 0 ≤ A) (hN : (m:ℝ)*A ≤ N)
    (hd : ∀ x, ‖D x‖ ≤ ‖x‖) (hu : (N:ℝ)*‖u‖ ≤ B) :
    ‖value D u m s‖ ≤ m*B := by
  unfold value
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  have he (j : ℕ) : ‖(D^j) u‖ ≤ ‖u‖ := by
    simpa using pow_le (D:=D) (r:=1) (by simpa) zero_le_one j u
  apply le_trans (sum_le_card_nsmul _ _ B ?_)
  · rw [card_range]
  intro j _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (hs.bound hA hN j) (he j) (norm_nonneg _) (Nat.cast_nonneg _)).trans hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def segment (u : V) (N : ℕ) : Set V := {x | ∃ t : ℝ, |t| ≤ N ∧ t • u = x}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lineBody (D : Module.End ℝ V) (u : V) (m N : ℕ) (A : ℝ) : Set V :=
  {x | ∃ s : ℕ → ℝ, Allowed m N A s ∧ value D u m s = x}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Relation.segment_subset (h : Relation D m w A) :
    segment u N ⊆ lineBody D u m N A := by
  rintro _ ⟨t,ht,rfl⟩
  let s : ℕ → ℝ := fun j => if j = 0 then t else 0
  have hs : Allowed m N A s := by
    refine ⟨by simpa [s] using ht,fun j hj => ?_⟩
    simp only [s,if_neg (ne_of_gt hj),abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h.nonneg
  refine ⟨s,hs,?_⟩
  unfold value
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h.pos)]
  · simp [s]
  intro j _ hj
  simp [s,hj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Relation.line_step (h : Relation D m w A) (hN : (m:ℝ)*A ≤ N)
    {x : V} (hx : x ∈ lineBody D u m N A) :
    ∃ i ∈ interval N, ∃ y ∈ lineBody D u m N A, x = i • u + D y := by
  obtain ⟨s,hs,rfl⟩ := hx
  exact ⟨_,floor_mem hs.1,_,⟨_,hs.step h hN,rfl⟩,hs.decompose h u⟩

end Erdos89.Digits

end

noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D : Module.End ℝ V} {m N k : ℕ} {A B : ℝ} {w : ℕ → ℝ} {u : V}
    {U F : Finset G} {K T : Set V} {φ : G →+ V}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem segment_eq (u : V) (N : ℕ) :
    segment u N = (LinearMap.toSpanSingleton ℝ V u) '' Set.Icc (-(N:ℝ)) N := by
  ext x
  simp [segment, Set.mem_image,abs_le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem segment_convex : Convex ℝ (segment u N) := by
  rw [segment_eq]
  exact (convex_Icc _ _).linear_image _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem segment_compact : IsCompact (segment u N) := by
  rw [segment_eq]
  exact isCompact_Icc.image (show Continuous (fun t : ℝ => t • u) by fun_prop)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem segment_neg {x : V} (hx : x ∈ segment u N) : -x ∈ segment u N := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨-t,by simpa using ht,neg_smul _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem segment_zero : (0:V) ∈ segment u N := ⟨0,by simp,zero_smul ..⟩

structure Body (D : Module.End ℝ V) (φ : G →+ V) (U F : Finset G)
    (K T : Set V) (b : ℝ) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  zero : 0 ∈ K
  neg : ∀ x ∈ K, -x ∈ K
  sub : K ⊆ T
  bounded : ∀ x ∈ T, ‖x‖ ≤ b
  cover : ∀ z ∈ U, ∃ f ∈ F, φ z - φ f ∈ K
  step : ∀ x ∈ T, ∃ z ∈ U, ∃ y ∈ T, x = φ z + D y

omit [DecidableEq G] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem base (D : Module.End ℝ V) (φ : G →+ V) :
    Body D φ {0} {0} {0} {0} 0 := by
  exact ⟨isCompact_singleton,convex_singleton _,rfl,by simp,Set.Subset.rfl,by simp,by simp,by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Body.short (h : Body D φ U F K T B) (v : G) (n : ℕ) :
    Body D φ (extend U v n) (extend F v n) K T B := by
  refine ⟨h.compact,h.convex,h.zero,h.neg,h.sub,h.bounded,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_extend.mp hz
    obtain ⟨f,hf,he⟩ := h.cover _ ht
    exact ⟨_,mem_extend.mpr ⟨i,hi,f,hf,rfl⟩,by simpa only [map_add,add_sub_add_left_eq_sub] using he⟩
  intro x hx
  obtain ⟨z,hz,y,hy,he⟩ := h.step _ hx
  exact ⟨z,subset_extend _ _ _ hz,y,hy,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Body.long (h : Body D φ U F K T B) (v : G) (n : ℕ) (hw : Relation D m w A)
    (hn : (m:ℝ)*A ≤ n) (hd : ∀ x, ‖D x‖ ≤ ‖x‖) {b : ℝ} (hb : (n:ℝ)*‖φ v‖ ≤ b) :
    Body D φ (extend U v n) F (segment (φ v) n + K) (lineBody D (φ v) m n A + T)
      (m*b+B) := by
  refine ⟨segment_compact.add h.compact,segment_convex.add h.convex,
    by simpa using Set.add_mem_add (segment_zero (u:=φ v) (N:=n)) h.zero,?_,
    Set.add_subset_add hw.segment_subset h.sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hx
    simpa only [neg_add] using Set.add_mem_add (segment_neg ha) (h.neg _ hc)
  · intro x hx
    obtain ⟨a,⟨s,hs,rfl⟩,c,hc,rfl⟩ := Set.mem_add.mp hx
    exact norm_add_le_of_le (hs.size hw.nonneg hn hd hb) (h.bounded _ hc)
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_extend.mp hz
    obtain ⟨f,hf,he⟩ := h.cover _ ht
    refine ⟨f,hf,?_⟩
    rw [map_add,map_zsmul,add_sub_assoc]
    exact Set.add_mem_add ⟨(i:ℝ),interval_abs hi,Int.cast_smul_eq_zsmul ..⟩ he
  intro x hx
  obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨i,hi,l,hl,h₁⟩ := hw.line_step hn ha
  obtain ⟨z,hz,y,hy,h₂⟩ := h.step c hc
  refine ⟨_,mem_extend.mpr ⟨i,hi,z,hz,rfl⟩,_,Set.add_mem_add hl hy,?_⟩
  rw [h₁,h₂,map_add,map_add,map_zsmul]
  abel

omit [DecidableEq G] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Body.mono (h : Body D φ U F K T B) {b : ℝ} (hb : B ≤ b) :
    Body D φ U F K T b :=
  {h with bounded := fun _ hx => (h.bounded _ hx).trans hb}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Relation.body (h : Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G) (hu : Boxed k U) (φ : G →+ V)
    (hb : ∀ z ∈ U, ‖φ z‖ ≤ B) :
    ∃ F K T, F.card ≤ (2*N+1)^k ∧ Body D φ U F K T (k*(m:ℝ)*B) := by
  induction hu with
  | base hz hs =>
    rw [hg.singleton hz hs]
    exact ⟨{0},{0},{0},by simp,by simpa using base D φ⟩
  | @step k U v n hu _ ih =>
    obtain ⟨F,K,T,hf,ht⟩ := ih (fun z hz => hb z (subset_extend _ _ _ hz))
    have h₁ : (n:ℝ)*‖φ v‖ ≤ B := by
      have hn : (n:ℤ) ∈ interval n := by simp [interval]
      have hv := hb _ (mem_extend.mpr ⟨n,hn,0,hu.zero_mem,rfl⟩)
      simpa only [add_zero,map_zsmul,norm_zsmul ℝ,Int.cast_natCast,Real.norm_natCast] using hv
    have h₂ : 0 ≤ B := (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans h₁
    by_cases hn : N ≤ n
    · refine ⟨F,segment (φ v) n + K,lineBody D (φ v) m n A + T,hf.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),?_⟩
      have ht' := ht.long v n h (hN.trans (Nat.cast_le.mpr hn)) hd h₁
      convert ht' using 1
      push_cast
      ring
    refine ⟨extend F v n,K,T,?_,(ht.short v n).mono ?_⟩
    · have he : (extend F v n).card ≤ (2*n+1)*F.card :=
        card_image_le.trans_eq (by rw [card_product,interval_card])
      rw [pow_succ']
      exact he.trans (Nat.mul_le_mul (by omega) hf)
    push_cast
    gcongr
    linarith

end Erdos89.Digits

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Digits
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    {D : Module.End ℝ V} {A B : ℝ} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def factor (m : ℕ) (w : ℕ → ℂ) (a : ℂ) (j : ℕ) :=
  (if j ≤ m then w j else 0) - (if j = 0 then 0 else w (j-1) * a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factor_bound {w : ℕ → ℂ} {a : ℂ} (hw : ∀ j, ‖w j‖ ≤ B) (ha : ‖a‖ ≤ A)
    (j : ℕ) : ‖factor m w a j‖ ≤ B*(1+A) := by
  have h₁ : 0 ≤ B := (norm_nonneg _).trans (hw j)
  have h₂ : 0 ≤ A := (norm_nonneg _).trans ha
  rw [mul_add,mul_one]
  apply norm_sub_le_of_le
  · split_ifs
    · exact hw _
    simpa using h₁
  split_ifs
  · simpa using mul_nonneg h₁ h₂
  rw [norm_mul]
  exact mul_le_mul (hw _) ha (norm_nonneg _) h₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factor_eval (m : ℕ) (w : ℕ → ℂ) (a z : ℂ) :
    ∑ j ∈ range (m+1+1), factor m w a j * z^j =
      (∑ j ∈ range (m+1), w j * z^j) * (1-a*z) := by
  simp only [factor,sub_mul,sum_sub_distrib,mul_sub,mul_one]
  congr 1
  · rw [sum_range_succ,if_neg (by omega : ¬m+1 ≤ m),zero_mul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [sum_range_succ',if_pos rfl,zero_mul,add_zero,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem polynomial (F : Finset ℂ)
    (hf : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A) :
    ∃ w : ℕ → ℂ, w 0 = 1 ∧ (∀ j, ‖w j‖ ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range (F.card+1), w j * z^j) = 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,rfl,by simp,by simp⟩
  | @insert z F hz ih =>
    obtain ⟨w,h₀,hw,he⟩ := ih fun z hz => hf z (mem_insert_of_mem hz)
    obtain ⟨hne,hz'⟩ := hf _ (mem_insert_self _ _)
    rw [card_insert_of_notMem hz]
    refine ⟨factor F.card w z⁻¹,by simp [factor,h₀],?_,?_⟩
    · intro j
      rw [pow_succ]
      exact factor_bound hw hz' _
    intro u hu
    rw [factor_eval]
    rcases mem_insert.mp hu with rfl | hu
    · rw [inv_mul_cancel₀ hne,sub_self,mul_zero]
    rw [he u hu,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem real_root {w : ℕ → ℂ} {z : ℂ}
    (h : ∑ j ∈ range (m+1), w j * z^j = 0)
    (h' : ∑ j ∈ range (m+1), w j * (conj z)^j = 0) :
    ∑ j ∈ range (m+1), ((w j).re:ℂ) * z^j = 0 := by
  have hh := congrArg (starRingEnd ℂ) h'
  simp only [map_sum,map_mul,map_pow,Complex.conj_conj,map_zero] at hh
  have he := congrArg₂ (· + ·) h hh
  rw [← sum_add_distrib,zero_add] at he
  apply (mul_right_injective₀ (show (2:ℂ) ≠ 0 by norm_num))
  dsimp only
  rw [mul_zero,← he,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weights (F : Finset ℂ)
    (hf : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A)
    (hc : ∀ z ∈ F, conj z ∈ F) :
    ∃ w : ℕ → ℝ, (∀ j, |w j| ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range F.card, (w j:ℂ) * z^(j+1)) = 1 := by
  obtain ⟨v,hv,hb,he⟩ := polynomial F hf
  refine ⟨fun j => -(v (j+1)).re,fun j => ?_,fun z hz => ?_⟩
  · rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hb _)
  have hr := real_root (he z hz) (he _ (hc z hz))
  rw [sum_range_succ',hv] at hr
  simp only [Complex.one_re,Complex.ofReal_one,pow_zero,mul_one] at hr
  simp only [Complex.ofReal_neg,neg_mul,sum_neg_distrib]
  exact (neg_eq_iff_add_eq_zero.mpr hr)

structure Spectrum (D : Module.End ℝ V) (f : ι → V →ₗ[ℝ] ℂ) (e : ι → ℂ) : Prop where
  separates : ∀ x y, (∀ i, f i x = f i y) → x = y
  intertwine : ∀ i x, f i (D x) = e i * f i x

variable {f : ι → V →ₗ[ℝ] ℂ} {e : ι → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spectrum.power (h : Spectrum D f e) (i : ι) (j : ℕ) (x : V) :
    f i ((D^j) x) = e i ^ j * f i x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,h.intertwine,ih,pow_succ',mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spectrum.relation (h : Spectrum D f e) [Fintype ι] [Nonempty ι]
    (ha : 0 ≤ A) (he : ∀ i, (e i) ≠ 0 ∧ ‖(e i)⁻¹‖ ≤ A) :
    ∃ m ≤ 2*Fintype.card ι, ∃ w, Relation D m w ((1+A)^m) := by
  let S := univ.image e
  let F := S ∪ S.image (starRingEnd ℂ)
  have hn : S.Nonempty := univ_nonempty.image e
  have hm : F.card ≤ 2*Fintype.card ι := by
    have h₁ : S.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
    have h₂ : (S.image (starRingEnd ℂ)).card ≤ S.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  have hs : ∀ z ∈ S, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact he i
  have ht : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hs z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    simpa [norm_inv] using hs v hv
  have hc : ∀ z ∈ F, conj z ∈ F := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_union_right _ (mem_image_of_mem _ hz)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [Complex.conj_conj]
    exact mem_union_left _ hv
  obtain ⟨w,hw,hr⟩ := weights F ht hc
  refine ⟨F.card,hm,w,card_pos.mpr (hn.mono subset_union_left),by positivity,
    fun j _ => hw j,fun x => ?_⟩
  apply h.separates
  intro i
  have hi := hr (e i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  rw [map_sum]
  simp only [map_smul,Complex.real_smul,h.power,← mul_assoc,← sum_mul,hi,one_mul]

end Erdos89.Digits

end

noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G]
    {D : Module.End ℝ V} {m N k : ℕ} {A B r L : ℝ} {w : ℕ → ℝ}
    {X U F H : Finset G} {K T : Set V} {φ : G →+ V}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Wide (X : Finset G) (φ : G →+ V) (L r : ℝ) :=
  ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∀ C : Finset ℝ, (C.card:ℝ) ≤ L →
    ∃ x ∈ X, ∀ c ∈ C, r < |f (φ x) - c|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem separate {x : V} (hk : IsCompact K) (hc : Convex ℝ K)
    (hz : 0 ∈ K) (hn : ∀ y ∈ K, -y ∈ K) (hx : x ∉ K) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ K, |f y| ≤ ‖x‖ := by
  obtain ⟨g,a,hg,ha⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hx
  have he : g ≠ 0 := by
    intro he
    have := (hg 0 hz).trans ha
    simp [he] at this
  have hp := norm_pos_iff.mpr he
  let f : V →L[ℝ] ℝ := ‖g‖⁻¹ • g
  have hf : ‖f‖ = 1 := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have ht (y) (hy : y ∈ K) : f y ≤ ‖x‖ := by
    have hl : f y ≤ f x :=
      mul_le_mul_of_nonneg_left ((hg _ hy).trans ha).le (inv_nonneg.mpr hp.le)
    apply hl.trans
    simpa only [hf,one_mul] using (le_abs_self (f x)).trans (f.le_opNorm x)
  refine ⟨f,hf,fun y hy => abs_le.mpr ⟨?_,ht _ hy⟩⟩
  simpa using neg_le_neg (ht _ (hn _ hy))

variable [DecidableEq G]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Body.ball (h : Body D φ U F K T B) (hw : Wide X φ L (2*r))
    (hx : X ⊆ H + (U-U)) (hc : (H.card:ℝ) * F.card ^ 2 ≤ L) :
    Metric.closedBall 0 r ⊆ T := by
  intro x hxr
  have hx' : ‖x‖ ≤ r := by simpa using hxr
  apply h.sub
  by_contra he
  obtain ⟨f,hf,hk⟩ := separate h.compact h.convex h.zero h.neg he
  let C := (H + (F-F)).image (fun b => f (φ b))
  have hC : (C.card:ℝ) ≤ L := by
    have ht : C.card ≤ H.card * (F.card * F.card) := card_image_le.trans
      (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))
    exact (Nat.cast_le.mpr ht).trans (by push_cast;simpa only [sq] using hc)
  obtain ⟨z,hz,hh⟩ := hw f hf C hC
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hx hz)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hb
  obtain ⟨i,hi,he₁⟩ := h.cover u hu
  obtain ⟨j,hj,he₂⟩ := h.cover v hv
  have ht := hh _ (mem_image_of_mem (fun b => f (φ b)) (add_mem_add ha (sub_mem_sub hi hj)))
  have h₁ := (hk _ he₁).trans hx'
  have h₂ := (hk _ he₂).trans hx'
  simp only [map_add,map_sub,add_sub_add_left_eq_sub] at ht h₁ h₂
  rw [show f (φ u) - f (φ v) - (f (φ i) - f (φ j)) =
    (f (φ u)-f (φ i)) - (f (φ v)-f (φ j)) by ring] at ht
  exact ht.not_ge ((abs_sub _ _).trans (by linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Relation.from_small (h : Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G)
    (hs : Small X k) (hw : Wide X φ L (2*r))
    (hc : Real.exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B) :
    ∃ T : Set V, Metric.closedBall 0 r ⊆ T ∧
      (∀ x ∈ T, ‖x‖ ≤ (rankBound k:ℝ)*m*B) ∧
      ∀ x ∈ T, ∃ z ∈ 4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y := by
  obtain ⟨j,hj,U,hu,hU,_,H,_,hh,hx⟩ := hs.cover hg
  obtain ⟨F,K,T,hf,ht⟩ := h.body hd hN hg hU φ (fun z hz => hb z (hu hz))
  have hf' : (F.card:ℝ) ≤ (2*(N:ℝ)+1)^(rankBound k) := by
    exact_mod_cast hf.trans (Nat.pow_le_pow_right (by omega) hj)
  refine ⟨T,ht.ball hw hx (le_trans ?_ hc),fun x hxt => (ht.bounded _ hxt).trans ?_,?_⟩
  · gcongr
  · gcongr
  intro x hxt
  obtain ⟨z,hz,y,hy,he⟩ := ht.step _ hxt
  exact ⟨z,hu hz,y,hy,he⟩

end Erdos89.Digits

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D M M' : Module.End ℝ V} {k : ℕ} {r a b B δ : ℝ}
    {X Y : Finset G} {T : Set V} {φ : G →+ V}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Matched (X : Finset G) (φ : G →+ V) (M : Module.End ℝ V) (a δ : ℝ) :=
  ∃ Y ⊆ X, (X.card:ℝ) ≤ exp a * Y.card ∧
    ∀ u ∈ Y, ∀ v ∈ Y, ∃ d ∈ X-X, ‖M (φ (u-v)) - φ d‖ ≤ δ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Matched.cover (h : Matched X φ M a δ) (hs : Small X k) :
    ∃ F : Finset G, (F.card:ℝ) ≤ exp (3*k+a) ∧
      ∀ x ∈ X-X, ∃ f ∈ F, ∃ d ∈ X-X, ‖M (φ x) - (M (φ f) + φ d)‖ ≤ δ := by
  obtain ⟨Y,hy,hc,ht⟩ := h
  have hn : Y.Nonempty := by
    have h₀ : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at hc
    exact h₀.not_ge hc
  have he : ((X-X+Y).card:ℝ) ≤ exp (3*k+a) * Y.card := by
    have hi : X-X+Y ⊆ 2 • X - 1 • X := by
      intro x hx
      obtain ⟨y,hy',z,hz,rfl⟩ := mem_add.mp hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy'
      rw [sub_add_eq_add_sub,two_nsmul,one_nsmul]
      exact sub_mem_sub (add_mem_add hu (hy hz)) hv
    apply (Nat.cast_le.mpr (card_le_card hi)).trans
    apply (hs.growth 2 1).trans
    rw [exp_add,mul_assoc]
    have hh : (↑(2:ℕ) + ↑(1:ℕ) : ℝ) = 3 := by norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le
  obtain ⟨F,_,hf,hu⟩ := ruzsa_covering_add hn he
  refine ⟨F,hf,fun x hx => ?_⟩
  obtain ⟨f,hf',y,hy',rfl⟩ := mem_add.mp (hu hx)
  obtain ⟨u,h₁,v,h₂,rfl⟩ := mem_sub.mp hy'
  obtain ⟨d,hd,hh⟩ := ht u h₁ v h₂
  exact ⟨f,hf',d,hd,by rw [map_add,map_add,add_sub_add_left_eq_sub];exact hh⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_cover (hs : Small X k) :
    ∃ F : Finset G, (F.card:ℝ) ≤ exp (13*k) ∧ 6 • X - 6 • X ⊆ F + (X-X) := by
  have he : ((6 • X - 6 • X + X).card:ℝ) ≤ exp (13*k) * X.card := by
    have hh : 6 • X - 6 • X + X = 7 • X - 6 • X := by
      rw [sub_add_eq_add_sub,show (7:ℕ) = 6 + 1 by rfl,succ_nsmul X 6]
    rw [hh]
    convert hs.growth 7 6 using 2
    norm_num
  obtain ⟨F,_,hf,hc⟩ := ruzsa_covering_add hs.nonempty he
  exact ⟨F,hf,hc⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_mem {z d e : G} (hz : z ∈ 4 • X - 4 • X) (hd : d ∈ X-X) (he : e ∈ X-X) :
    z + (d-e) ∈ 6 • X - 6 • X := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp he
  rw [show (6:ℕ) = 4+2 by rfl,add_nsmul,two_nsmul,
    show p-q+(u-v-(s-t)) = p+(u+t) - (q+(v+s)) by abel]
  exact sub_mem_sub (add_mem_add hp (add_mem_add hu ht)) (add_mem_add hq (add_mem_add hv hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Transition (X : Finset G) (φ : G →+ V) (D : Module.End ℝ V) (b δ : ℝ) :=
  ∃ F : Finset V, (F.card:ℝ) ≤ exp b ∧
    ∀ z ∈ 4 • X - 4 • X, ∀ x ∈ X-X, ∃ f ∈ F, ∃ y ∈ X-X,
      ‖φ z + D (φ x) - (f + φ y)‖ ≤ δ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem transition (hs : Small X k) (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ) :
    Transition X φ (M-M') (19*k+2*a) (2*δ) := by
  obtain ⟨F,hf,hu⟩ := h₁.cover hs
  obtain ⟨H,hh,hv⟩ := h₂.cover hs
  obtain ⟨I,hi,hw⟩ := sum_cover hs
  let p := fun s : (G × G) × G => M (φ s.1.1) - M' (φ s.1.2) + φ s.2
  refine ⟨((F ×ˢ H) ×ˢ I).image p,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    have h := mul_le_mul (mul_le_mul hf hh (Nat.cast_nonneg _) (exp_pos _).le)
      hi (Nat.cast_nonneg _) (by positivity)
    rw [← exp_add,← exp_add] at h
    exact h.trans_eq (congrArg exp (by ring))
  intro z hz x hx
  obtain ⟨f,hf',d,hd,h₁'⟩ := hu _ hx
  obtain ⟨g,hg',e,he,h₂'⟩ := hv _ hx
  obtain ⟨i,hi',y,hy,hj⟩ := mem_add.mp (hw (sum_mem hz hd he))
  refine ⟨_,mem_image_of_mem p (a:=((f,g),i)) (mem_product.mpr ⟨mem_product.mpr ⟨hf',hg'⟩,hi'⟩),y,hy,?_⟩
  have hj' := congrArg φ hj
  simp only [map_add,map_sub] at hj'
  change ‖φ z + (M (φ x) - M' (φ x)) -
    (M (φ f) - M' (φ g) + φ i + φ y)‖ ≤ _
  rw [show φ z + (M (φ x) - M' (φ x)) - (M (φ f) - M' (φ g) + φ i + φ y) =
      (M (φ x) - (M (φ f) + φ d)) - (M' (φ x) - (M' (φ g) + φ e)) by
    rw [add_assoc (M (φ f) - M' (φ g)),hj']
    abel,two_mul]
  exact norm_sub_le_of_le h₁' h₂'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Transition.iterate (h : Transition X φ D b δ)
    (hn : X.Nonempty) (hd : ∀ x, ‖D x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hδ : 0 ≤ δ) (hb : ∀ x ∈ T, ‖x‖ ≤ B)
    (ht : ∀ x ∈ T, ∃ z ∈ 4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y) (n : ℕ) :
    ∃ E : Finset V, (E.card:ℝ) ≤ exp (n*b) ∧
      ∀ x ∈ T, ∃ f ∈ E, ∃ u ∈ X-X, ‖x - (f + φ u)‖ ≤ 2*δ + r^n*B := by
  obtain ⟨F,hf,hu⟩ := h
  induction n with
  | zero =>
    obtain ⟨z,hz⟩ := hn
    refine ⟨{0},by simp,fun x hx => ⟨0,mem_singleton_self _,_,sub_mem_sub hz hz,?_⟩⟩
    simp only [sub_self,map_zero,add_zero,sub_zero,pow_zero,one_mul]
    linarith [hb x hx]
  | succ n ih =>
    obtain ⟨E,he,hh⟩ := ih
    let p := fun s : V × V => s.1 + D s.2
    refine ⟨(F ×ˢ E).image p,?_,?_⟩
    · apply (Nat.cast_le.mpr card_image_le).trans
      rw [card_product,Nat.cast_mul]
      apply (mul_le_mul hf he (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := ht _ hx
    obtain ⟨e,he',u,h₁,h₂⟩ := hh _ hy
    obtain ⟨f,hf',v,h₃,h₄⟩ := hu _ hz _ h₁
    refine ⟨_,mem_image_of_mem p (a:=(f,e)) (mem_product.mpr ⟨hf',he'⟩),v,h₃,?_⟩
    change ‖φ z + D y - (f + D e + φ v)‖ ≤ _
    rw [show φ z + D y - (f + D e + φ v) =
      φ z + D (φ u) - (f + φ v) + D (y - (e + φ u)) by rw [map_sub,map_add];abel]
    apply (norm_add_le_of_le h₄ ((hd _).trans (mul_le_mul_of_nonneg_left h₂ hr))).trans
    rw [pow_succ']
    nlinarith only [mul_le_mul_of_nonneg_right hr' hδ]

end Erdos89.Digits

end

noncomputable section
open Finset Erdos89.Additive Real MeasureTheory Metric
open scoped Classical Pointwise

namespace Erdos89.Digits

variable {G ι κ : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    {X : Finset G} {φ : G →+ (ι → ℝ)}
    {D M M' : Module.End ℝ (ι → ℝ)} {k n m N : ℕ} {w : ℕ → ℝ}
    {r a t b B A R L δ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem volume_bound (C : Finset (ι → ℝ)) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hc : ∀ x ∈ closedBall (0:ι → ℝ) R, ∃ y ∈ C, ‖x-y‖ ≤ δ) :
    R^(Fintype.card ι) ≤ C.card * δ^(Fintype.card ι) := by
  have hs : closedBall (0:ι → ℝ) R ⊆ ⋃ y ∈ C, closedBall y δ := by
    intro x hx
    obtain ⟨y,hy,hh⟩ := hc _ hx
    exact Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by rw [dist_eq_norm];exact hh)⟩
  have hh := (measure_mono (μ:=volume) hs).trans
    (measure_biUnion_finset_le C fun y => closedBall y δ)
  simp only [Real.volume_pi_closedBall _ hR,Real.volume_pi_closedBall _ hδ,sum_const,
    nsmul_eq_mul] at hh
  have he : (2*R)^(Fintype.card ι) ≤ (C.card:ℝ)*(2*δ)^(Fintype.card ι) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (C.card:ℝ)*(2*δ)^(Fintype.card ι)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact hh
  rw [mul_pow,mul_pow,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Relation.volume (h : Relation (M-M') m w A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G) (hs : Small X k)
    (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ)
    (hw : Wide X φ L (2*R)) (hR : 0 ≤ R)
    (hc : exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hn : r^n * ((rankBound k:ℝ)*m*B) ≤ δ) :
    R^(Fintype.card ι) ≤ exp (n*(19*k+2*a)+k) * X.card * (5*δ)^(Fintype.card ι) := by
  obtain ⟨T,ht,hb',he⟩ := h.from_small (fun x =>
    (hd x).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))) hN hg hs hw hc hb hB
  obtain ⟨E,hE,hh⟩ := (transition hs h₁ h₂).iterate hs.nonempty hd hr hr'
    (by positivity) hb' he n
  let p := fun u : (ι → ℝ) × G => u.1 + φ u.2
  let C := (E ×ˢ (X-X)).image p
  have hc' : (C.card:ℝ) ≤ exp (n*(19*k+2*a)+k)*X.card := by
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,Nat.cast_mul,exp_add,mul_assoc]
    exact mul_le_mul hE hs.diff (Nat.cast_nonneg _) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (by positivity))
  apply volume_bound C hR (by positivity)
  intro x hx
  obtain ⟨f,hf,u,hu,hx'⟩ := hh _ (ht hx)
  exact ⟨_,mem_image_of_mem p (a:=(f,u)) (mem_product.mpr ⟨hf,hu⟩),hx'.trans (by linarith)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spectrum.density [Fintype κ] [Nonempty κ] {f : κ → (ι → ℝ) →ₗ[ℝ] ℂ}
    {e : κ → ℂ} (h : Spectrum (M-M') f e) (ha : 0 ≤ A)
    (he : ∀ i, e i ≠ 0 ∧ ‖(e i)⁻¹‖ ≤ A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hN : (2*(Fintype.card κ:ℝ))*(1+A)^(2*Fintype.card κ) ≤ N)
    (hg : Detects G) (hs : Small X k)
    (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ)
    (hw : Wide X φ L (2*R)) (hR : 0 ≤ R)
    (hc : exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hn : r^n * ((rankBound k:ℝ)*(2*Fintype.card κ)*B) ≤ δ)
    (ht : exp t*(5*δ) ≤ R) (hpos : 0 < δ) :
    Fintype.card ι * t ≤ log X.card + (n*(19*k+2*a)+k) := by
  obtain ⟨m,hm,w,hw'⟩ := h.relation ha he
  have hm' : (m:ℝ) ≤ 2*Fintype.card κ := by exact_mod_cast hm
  have h₃ : (m:ℝ)*(1+A)^m ≤ N := by
    apply le_trans _ hN
    exact mul_le_mul hm' (pow_le_pow_right₀ (by linarith : 1 ≤ 1+A) hm)
      (by positivity) (by positivity)
  have h₄ : r^n * ((rankBound k:ℝ)*m*B) ≤ δ := by
    apply le_trans _ hn
    gcongr
  have hh := hw'.volume hd hr hr' h₃ hg hs h₁ h₂ hw hR hc hb hB hδ h₄
  have hl := (pow_le_pow_left₀ (by positivity) ht (Fintype.card ι)).trans hh
  rw [mul_pow] at hl
  have hx : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
  rw [add_comm,← exp_le_exp,exp_add,exp_nat_mul,exp_log hx]
  exact le_of_mul_le_mul_right hl (by positivity)

end Erdos89.Digits

end
end


/- TerminalGrid -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

variable {α : Type*} [DecidableEq α] {F : ℂ → α} {R : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def terminalGap (q : ℝ) := exp (1000*level q 160)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : terminalGap q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 160)) (hy : ‖y-y'‖ ≤ 2*exp (level q 160))
    (h₃ : Band q z₂) :
    32*(precision (level q 160):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)

omit [DecidableEq α] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_delta {r s : Segment}
    (h : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hr : r ∈ S.offDiag) (hs : s ∈ S.offDiag)
    (he : (F r.1,F r.2) = (F s.1,F s.2)) :
    ‖delta z r - delta z s‖ ≤ 2*exp (level q 160) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hr
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hs
  rw [delta,delta,sub_sub_sub_comm,two_mul]
  exact norm_sub_le_of_le (h _ hx _ hu (Prod.mk.inj he).1)
    (h _ hy _ hv (Prod.mk.inj he).2)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.terminal_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, terminalGap q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 160
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    unfold y;linarith [h.level_mono (show (159:ℝ) ≤ 160 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),terminal_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (terminal_delta ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (terminal_delta ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.terminal_edges (ha : Family P q a S G) (h : Regime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 160))
    (hu : U ⊆ S) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (terminalGap q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  apply hs.small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.terminal_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def terminalDiameter (q : ℝ) (ι : Type*) [Fintype ι] :=
  (3:ℝ)^(Fintype.card ι)*2*terminalGap q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_diam_ge (q : ℝ) (ι : Type*) [Fintype ι] : 1 ≤ terminalDiameter q ι :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (level_pos ..).le))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.terminal_propagate (ha : Family P q a E G) (h : Regime P q C)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 159))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 160)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ terminalDiameter q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := terminalDiameter q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (terminal_diam_ge ..)
    have hm' : D ≤ exp (level q 160) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(terminalGap q*d)) f := by
      have hp : 0 < terminalGap q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      apply ha.terminal_edges h hs hv hc _ hu hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < terminalGap q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(terminalGap q*d)) =
      terminalDiameter q ι * terminalDiameter q ι ^ I.card by unfold d terminalDiameter;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.terminal_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    terminalDiameter q ι ^ I.card ≤ exp (level q 162) := by
  have h₁ : terminalDiameter q ι ≤ exp (level q 161) := by
    have h₂ := hs.pow h univ (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    rw [card_univ] at h₂
    unfold terminalDiameter terminalGap
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
      h.level_mono (show (2:ℝ) ≤ 160 by norm_num),
      h.step (show (160:ℝ)+1 ≤ 161 by norm_num)]
  exact (pow_le_pow_left₀ (zero_le_one.trans (terminal_diam_ge ..)) h₁ I.card).trans
    ((hs.power h I 161).out (h.level_mono (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem terminal_tracks (h : Large N q C) (hs : Size q ι) (hf : f ∈ rows I)
    (hh : ∀ b ∈ words a A f I.card, Cap (occupied E (along a b)) (level q 158)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 159) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  obtain ⟨B,hB,hk,ht⟩ := select_along a _ I (fun b hb => word_support hf
    (show b ∈ words a A f I.card from hb))
  let X := fun b : B => squares (along a b.val)
  let F := fun x b => X b x
  refine ⟨B,F,?_,?_⟩
  · have hu : E.image F ⊆ Fintype.piFinset (fun b : B => E.image (X b)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_card hu)).trans ?_⟩
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (b := ∏ _b : B, exp (level q 158))
    · exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun b _ => (hh _ (hB b.property)).le)
    rw [prod_const,card_univ,Fintype.card_coe]
    apply (pow_le_pow_right₀ (one_le_exp_iff.mpr (level_pos _ _).le) hk).trans
    exact (hs.power h I 158).out (h.level_mono (by norm_num))
  intro b hb x _ y _ he
  exact ht _ _ 2 (by norm_num) (fun u hu => Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb

end Erdos89.Scale

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def readRow (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) (x : κ → ℝ) :=
  b ⬝ᵥ fun i => e i x

structure Encoding (a : ι → Coordinate P) (I : Finset ι)
    (z : ℂ → κ → ℝ) (M : Motion → Module.End ℝ (κ → ℝ))
    (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (G : Motion → Prop) : Prop where
  complete : ∀ l : (κ → ℝ) →ₗ[ℝ] ℝ, ∃ b ∈ rows I, ∀ x, readRow e b x = (l x:ℂ)
  lifts : ∀ i ∈ I, ∀ x y, e i (z x-z y) = (a i).val x - (a i).val y
  linear : ∀ g, G g → ∀ i ∈ I, ∀ x, e i (M g x) = (a i).slope g * e i x

omit [Fintype κ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem read_sub (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) (x y : κ → ℝ) :
    readRow e b (x-y) = readRow e b x-readRow e b y := by
  simp only [readRow,dotProduct,map_sub,mul_sub,sum_sub_distrib]

omit [Fintype κ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Encoding.injective (h : Encoding a I z M e G) {x y : κ → ℝ}
    (he : ∀ i ∈ I, e i x = e i y) : x = y := by
  ext j
  obtain ⟨b,hb,ht⟩ := h.complete (LinearMap.proj j)
  apply Complex.ofReal_injective
  change ((LinearMap.proj (φ:=fun _ : κ => ℝ) (R:=ℝ) j x:ℝ):ℂ) = _
  have hv : readRow e b x = readRow e b y := by
    apply sum_congr rfl
    intro i _
    dsimp only
    by_cases hi : i ∈ I
    · rw [he i hi]
    rw [hb i hi,zero_mul,zero_mul]
  exact (ht x).symm.trans (hv.trans (ht y))

omit [Fintype κ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Encoding.along (h : Encoding a I z M e G) (hb : b ∈ rows I) (x y : ℂ) :
    readRow e b (z x-z y) = Scale.along a b x-Scale.along a b y := by
  rw [Scale.along,Scale.along,← dotProduct_sub]
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : i ∈ I
  · rw [h.lifts _ hi];rfl
  rw [hb i hi,zero_mul,zero_mul]

omit [Fintype κ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Encoding.move (h : Encoding a I z M e G) (hb : b ∈ rows I) (hg : G g)
    (x : κ → ℝ) : readRow e (moved a g b) x = readRow e b (M g x) := by
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : i ∈ I
  · rw [h.linear _ hg _ hi]
    exact mul_assoc ..
  simp only [moved,hb i hi,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Encoding.spectrum (h : Encoding a I z M e G) {g' : Motion} (hg : G g) (hg' : G g') :
    Digits.Spectrum (M g-M g') (fun i : I => e i.val)
      (fun i : I => (a i.val).slope g - (a i.val).slope g') where
  separates _ _ he := h.injective fun i hi => he ⟨i,hi⟩
  intertwine i x := by
    rw [LinearMap.sub_apply,map_sub,h.linear g hg _ i.property,
      h.linear g' hg' _ i.property,sub_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def dilate (z : ℂ → κ → ℝ) (T : ℝ) (x : ℂ) := exp T • z x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stamps (z : ℂ → κ → ℝ) (T : ℝ) := (Axes.realAxes κ).cell ∘ dilate z T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def distortion (q : ℝ) := 4*exp (level q 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem distortion_pos (q : ℝ) : 0 < distortion q := by unfold distortion;positivity

structure Chart (a : ι → Coordinate P) (I : Finset ι)
    (z : ℂ → κ → ℝ) (M : Motion → Module.End ℝ (κ → ℝ))
    (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (G : Motion → Prop)
    (q T : ℝ) (S : Finset ℂ) : Prop extends Encoding a I z M e G where
  size : Size q κ
  index : I.Nonempty
  low : level q 400 ≤ T
  high : T ≤ level q 9000
  bound : ∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ exp (T / level q 100)
  thick : ∀ l : (κ → ℝ) →L[ℝ] ℝ, ‖l‖ = 1 →
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (z x-z y)|
  upper : ∀ g, G g → ∀ x, ‖M g x‖ ≤ distortion q * ‖x‖
  lower : ∀ g, G g → ∀ x, ‖x‖ ≤ distortion q * ‖M g x‖
  close : ∀ g, G g → ∀ h, G h →
    (∀ i ∈ I, ‖(a i).slope g-(a i).slope h‖ ≤ exp (-level q 90)) →
    ∀ x, ‖(M g-M h) x‖ ≤ exp (-level q 89)*‖x‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.acts (h : Chart a I z M e G q T S) (hs : S ⊆ P) (hg : G g) :
    Axes.Acts S (dilate z T) (dilate z T) g (M g).toAddMonoidHom (distortion q) := by
  refine ⟨(distortion_pos _).le,h.upper _ hg,h.lower _ hg,?_⟩
  intro x hx y hy
  change exp T • z x.2 - exp T • z y.2 = M g (exp T • z x.1 - exp T • z y.1)
  rw [← smul_sub,← smul_sub,map_smul]
  congr 1
  apply h.injective
  intro i hi
  have hu : matchesOf (S ×ˢ S) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.opposite (h : Chart a I z M e G q T S) (hs : S ⊆ P)
    {p : Comparison} (hp : p ∈ all S) (hg : G (ofPair p)) :
    Axes.Acts S (dilate z T) (dilate z T) (ofPair (Erdos89.Motion.opposite p))
      (-(M (ofPair p)).toAddMonoidHom) (distortion q) := by
  refine ⟨(distortion_pos _).le,fun x => by
      rw [AddMonoidHom.neg_apply,norm_neg];exact h.upper _ hg _,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact h.lower _ hg _,?_⟩
  intro x hx y hy
  change exp T • z x.2 - exp T • z y.2 =
    -(M (ofPair p) (exp T • z x.1 - exp T • z y.1))
  rw [← smul_sub,← smul_sub,map_smul,← smul_neg]
  congr 1
  apply h.injective
  intro i hi
  have hu : matchesOf (S ×ˢ S) (ofPair (Erdos89.Motion.opposite p)) ⊆
      matchesOf (P ×ˢ P) (ofPair (Erdos89.Motion.opposite p)) :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,map_neg,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel _ _ (hu hx) _ (hu hy),
    (a i).opp (comparisons_mono (offDiag_mono hs) _ hp),neg_mul]

end Erdos89.Scale

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.real_count {N : ℕ} (hs : Size q κ) (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    Cap (gridCount κ ⌈exp (level q j)⌉₊) (level q (j+3/2)) := by
  refine ⟨zero_le_one.trans (gridCount_one _ _),
    le_trans ?_ (hs.grid_count h hj).le⟩
  unfold gridCount
  rw [Fintype.card_prod,Fintype.card_bool]
  exact pow_le_pow_right₀ (by simp) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.distortion {N : ℕ} (h : Large N q C) :
    2*Scale.distortion q + 4 ≤ exp (level q (3/2)) := by
  have ht : 1000*level q 1 ≤ level q (3/2) := by
    unfold level;((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  unfold Scale.distortion
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.pos (c : Chart a I z M e G q T S) : 0 < T := (level_pos ..).trans_le c.low

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.diam (c : Chart a I z M e G q T S) (h : Large P.card q C)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖dilate z T x - dilate z T y‖ ≤ exp (2*T) := by
  unfold dilate
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (c.bound _ hx _ hy) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,two_mul]
  exact add_le_add le_rfl (div_le_self c.pos.le
    (by linarith [h.level_ge (show (1:ℝ) ≤ 100 by norm_num),h.size]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.count (c : Chart a I z M e G q T S) (h : Large P.card q C) :
    Cap (S.image (stamps z T)).card (level q 9004) := by
  refine ⟨Nat.cast_nonneg _, le_trans (grid_card ?_)
    ((c.size.real_count h (show (1:ℝ) ≤ 9002 by norm_num)).out (h.level_mono (by norm_num)))⟩
  intro t ht u hu i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  apply ((Axes.realAxes κ).gap _ _ i).trans
  apply le_trans _ (Nat.le_ceil _)
  apply (add_le_add (c.diam h hx hy) le_rfl).trans
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [c.pos] : 0 ≤ 2*T)]
  linarith [h.step (show (9000:ℝ)+1 ≤ 9002 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 9000 by norm_num),h.size,c.high]

structure TerminalGrid (P S E : Finset ℂ) (G : Motion → Prop)
    (A : Finset Motion) (z : ℂ → κ → ℝ) (q T v : ℝ) : Prop where
  sub : E ⊆ S
  loss : ((S \ E).card:ℝ) ≤ exp (-10*q) * P.card
  many : 3*P.card ≤ 4*E.card
  uniform : Uniform P E (stamps z T) (growth q)
  good : ∀ g ∈ A, G g
  covers : ∀ g ∈ A, Covers P E (stamps z T) q (growth q) g
  visible : ∀ g ∈ A, Visible P E q g
  supply : Supply E (· ∈ A) (expense q P) v
  limit : Limit P q v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.grid (c : Chart a I z M e G q T S) (h : Regime P q C)
    (ha : Family P q a S G) (hn : 7*P.card ≤ 8*S.card)
    (hs : Supply S G (expense q P) v) (hv : Limit P q (v + 2*toll P)) :
    ∃ E A, TerminalGrid P S E G A z q T (v+2*toll P) := by
  let d := (Axes.realAxes κ).data S (dilate z T) (dilate z T)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount κ m
  have hb : Cap b (level q 3) := (c.size.real_count h.toLarge
    (show (1:ℝ) ≤ 3/2 by norm_num)).mono (h.level_mono (by norm_num))
  have he : Cap (d.rows.card:ℝ) (level q 9004) := c.count h.toLarge
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    have h₁ : level q 9004 * 100 ≤ exp (8*q) := by
      unfold level;((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 9004 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 9004 by norm_num),level_pos q 3]
  have hm : 2*distortion q+4 ≤ m := h.distortion.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (p) (_hp : p ∈ all S) (hg : G (ofPair p)) :
      d.Ready P b (growth q) (ofPair p) :=
    ⟨(c.acts ha.sub hg).valence (m:=m) (Axes.realAxes κ) (by linarith only [hm]),h₀ _ hg⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=dilate z T) (w:=dilate z T)
      (filter_subset _ _) (fun g => (M g).toAddMonoidHom)
      (fun p hp => ⟨c.acts ha.sub (mem_filter.mp hp).2.1,
        c.opposite ha.sub (mem_filter.mp hp).1 (mem_filter.mp hp).2.1⟩)
      (Axes.realAxes κ) hm ?_
    intro p hp g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  have hv' : Limit P q v :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ 2*toll P by unfold toll;positivity)) hv
  obtain ⟨E,he',hl,hu,H,hh,hf⟩ := hs.uniform (d:=d) h ha.sub hv' hb (gridCount_one _ _) hq
    (by change P.card ≤ 2*S.card;omega) hr
  let A := ((all E).image ofPair).filter H
  have hg (g) (hg : g ∈ A) := hh _ (mem_filter.mp hg).2
  refine ⟨E,A,he',hl,h.shrink he' hn hl,hu,fun g t => (hg _ t).1,
    fun g t => (hg _ t).2.1,fun g t => (hg _ t).2.2,?_,hv⟩
  obtain ⟨F,hF,hR⟩ := hf
  refine ⟨F,hF,fun R hR' hh' => hR _ hR' (fun p hp h₁ => hh' p hp ?_)⟩
  exact mem_filter.mpr ⟨mem_image_of_mem _ (comparisons_mono sdiff_subset _ (hR' hp)),h₁⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.nonempty (d : TerminalGrid P S E G A z q T v) (h : Large P.card q C) :
    E.Nonempty := card_pos.mp (by have := d.many; have := h.pos; omega)

end Erdos89.Scale

end
end


/- ChartDensity -/
section
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.distortion_le {N : ℕ} (h : Large N q C) :
    Scale.distortion q ≤ exp (level q 2) := by
  unfold Scale.distortion
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),h.size,h.level_ge (le_refl (1:ℝ))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.word (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I)
    (hl : ∀ x, ‖readRow e f x‖ ≤ exp (level q 190)*‖x‖)
    {j : ℕ} (hb : b ∈ words a A f j) (x : κ → ℝ) :
    ‖readRow e b x‖ ≤ exp (level q 2)^j * exp (level q 190)*‖x‖ := by
  induction j generalizing b x with
  | zero =>
    simp only [words,mem_singleton] at hb
    rw [hb,pow_zero,one_mul]
    exact hl x
  | succ j ih =>
    rcases word_step.mp hb with hb|⟨g,hg',t,ht,rfl⟩
    · apply (ih hb x).trans
      gcongr
      · exact one_le_exp_iff.mpr (level_pos ..).le
      · omega
    rw [c.move (word_support hf ht) (hg _ hg')]
    apply (ih ht (M g x)).trans
    have hm := (c.upper _ (hg _ hg') x).trans
      (mul_le_mul_of_nonneg_right h.distortion_le (norm_nonneg x))
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.accurate (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hd : Size q ι) (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I)
    (hl : ∀ x, ‖readRow e f x‖ ≤ exp (level q 190)*‖x‖)
    (hb : b ∈ words a A f I.card) :
    Accurate (stamps z T) (along a b) := by
  intro x y u t he
  have hh := cell_error (Axes.realAxes κ)
    (x:=dilate z T x) (y:=dilate z T y) (s:=dilate z T u) (t:=dilate z T t) he
  unfold dilate at hh
  rw [← smul_sub,← smul_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hh
  have hv := word_support hf hb
  rw [← c.along hv,← c.along hv,← read_sub]
  have hj : exp (level q 2)^I.card * exp (level q 190)*4 ≤ exp T := by
    have hp := hd.power h I 2
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (2:ℝ)+1 ≤ 190 by norm_num),h.size,
      h.level_ge (show (1:ℝ) ≤ 190 by norm_num),
      h.step (show (190:ℝ)+1 ≤ 400 by norm_num),c.low]
  apply (c.word h hg hf hl hb _).trans
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.occupied_word (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) (hs : S ⊆ P)
    (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    {j : ℕ} (hj : j ≤ I.card) (hb : b ∈ words a A f j) :
    occupied E (along a b) ≤ exp (level q 6)^j * occupied E (along a f) := by
  have hx (j k : ℕ) (hk : j ≤ k) : words a A f j ⊆ words a A f k := by
    induction k, hk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ _ _ ih => exact fun _ hu => word_step.mpr (Or.inl (ih hu))
  induction j generalizing b with
  | zero =>
    simp only [words,mem_singleton] at hb
    rw [hb,pow_zero,one_mul]
  | succ j ih =>
    have he := hw b (hx _ _ hj hb)
    have hj' := Nat.le_of_succ_le hj
    rw [pow_succ',mul_assoc]
    rcases word_step.mp hb with hb|⟨g,hg,u,hu,rfl⟩
    · apply (ih hj' hb).trans
      exact le_mul_of_one_le_left (by unfold occupied;positivity)
        (one_le_exp_iff.mpr (level_pos ..).le)
    have ht : 1 ≤ growth q := one_le_exp_iff.mpr (level_pos ..).le
    apply ((d.covers _ hg).step d.uniform (d.nonempty h) (d.sub.trans hs)
      ht he (d.visible _ hg)).trans
    exact mul_le_mul h.growth_cost (ih hj' hu) (Nat.cast_nonneg _) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.projected (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G)
    (hd : Size q ι) (he : Detect a univ q S G)
    (hf : f ∈ rows I) (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    (ho : occupied E (along a f) ≤ exp (level q 156)) :
    osc a S f ≤ exp (level q 163) := by
  have hx (b) (hb : b ∈ words a A f I.card) :
      Cap (occupied E (along a b)) (level q 158) := by
    refine ⟨Nat.cast_nonneg _,(d.occupied_word h.toLarge ha.sub hw le_rfl hb).trans ?_⟩
    have ht : Cap (occupied E (along a f)) (level q 156) := ⟨Nat.cast_nonneg _,ho⟩
    have hp := hd.power h.toLarge I 6
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (6:ℝ)+1 ≤ 156 by norm_num),
      h.step (show (156:ℝ)+1 ≤ 158 by norm_num),level_pos q 156]
  obtain ⟨B,F,hc,ht⟩ := terminal_tracks h.toLarge hd hf hx
  have ha' := ha.mono d.sub d.good
  have hm := (hd.tracking_cost h.toLarge I).trans (exp_le_exp.mpr
    (h.level_mono (show (10:ℝ) ≤ 160 by norm_num)))
  obtain ⟨U,hu,hU,hf'⟩ := ha'.terminal_propagate h d.supply d.limit hc
    (fun _ hg => hg) (by positivity) hm
  have hb := hU.trans (hd.crop_cost h.toLarge I)
  have hp : P.card ≤ 2*U.card := by
    have ht : 4*exp (-4*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    have hh : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast d.many
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [loss_card hu,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hv := he _ (hu.trans d.sub) (h.probe_half hp) _ (rows_mono (subset_univ _) hf)
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left ((hf' f hf ht).trans (hd.terminal_cost h.toLarge I))
    (show 0 ≤ detection q from (exp_pos _).le)).trans
  unfold detection
  rw [← exp_add,exp_le_exp]
  linarith [h.level_mono (show (14:ℝ) ≤ 162 by norm_num),
    h.step (show (162:ℝ)+1 ≤ 163 by norm_num),level_pos q 162]

end Erdos89.Scale

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def corner (κ : Type*) : (κ → ℤ) →+ (κ → ℝ) :=
  AddMonoidHom.mk' (fun x i => (x i:ℝ)) (by simp [funext_iff])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem corner_bound (z : ℂ → κ → ℝ) (T : ℝ) (x : ℂ) :
    ‖dilate z T x - corner κ (stamps z T x)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖dilate z T x i - (⌊dilate z T x i⌋:ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Int.floor_le (dilate z T x i),Int.lt_floor_add_one (dilate z T x i)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem corner_diff (z : ℂ → κ → ℝ) (T : ℝ) (x y : ℂ) :
    ‖dilate z T x - dilate z T y - corner κ (stamps z T x - stamps z T y)‖ ≤ 2 := by
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le_of_le (corner_bound z T x) (corner_bound z T y)).trans (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem occupied_intervals {α : Type*} {F : Finset α} {p : ℂ → α → Prop}
    (Z : ℂ → ℂ) (hc : ∀ x ∈ E, ∃ i ∈ F, p x i)
    (hp : ∀ i ∈ F, ∀ x ∈ E, p x i → ∀ y ∈ E, p y i → ‖Z x-Z y‖ ≤ 4) :
    occupied E Z ≤ F.card * (121:ℝ) := by
  let X (i : F) := (E.filter fun x => p x i.val).image (squares Z)
  have hs : E.image (squares Z) ⊆ univ.biUnion X := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,he⟩ := hc x hx
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hx,he⟩)⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [← Fintype.card_coe F]
  apply union_real X
  intro i
  apply planar_fiber
  intro x hx y hy
  exact hp i i.property x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1
    (mem_filter.mp hy).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.near_projection (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (l : (κ → ℝ) →L[ℝ] ℝ) (hl : ‖l‖ = 1) (x y : ℂ) (w : ℝ)
    (hx : |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200))
    (hy : |l (corner κ (stamps z T y)) - w| ≤ 2 * exp (T-level q 200)) :
    exp (level q 190) * |l (z x-z y)| ≤ 4 := by
  have he (x) : |l (dilate z T x)-l (corner κ (stamps z T x))| ≤ 1 := by
    rw [← map_sub,← Real.norm_eq_abs]
    apply (l.le_opNorm _).trans
    rw [hl,one_mul]
    exact corner_bound ..
  have hp : 1 ≤ exp (T-level q 200) := one_le_exp_iff.mpr
    (sub_nonneg.mpr ((h.level_mono (by norm_num)).trans c.low))
  have ht : |l (dilate z T x) - l (dilate z T y)| ≤ 6 * exp (T-level q 200) := by
    have h₁ := he x
    have h₂ := he y
    rw [abs_le] at hx hy h₁ h₂ ⊢
    constructor <;> linarith
  unfold dilate at ht
  rw [← map_sub,← smul_sub,map_smul,smul_eq_mul,abs_mul,abs_of_pos (exp_pos _)] at ht
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
  have hh : exp (level q 190) * (6 * exp (T-level q 200)) ≤ exp T := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_ge (show (1:ℝ) ≤ 190 by norm_num),h.size,
      h.step (show (190:ℝ)+1 ≤ 200 by norm_num)]
  exact hh.trans (le_mul_of_one_le_right (exp_pos _).le (by norm_num))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.wide (c : Chart a I z M e G q T S)
    (d : TerminalGrid P S E G A z q T v) (h : Regime P q C)
    (ha : Family P q a S G) (hd : Size q ι) (he : Detect a univ q S G) :
    Digits.Wide (E.image (stamps z T)) (corner κ) (exp (level q 155))
      (2 * exp (T-level q 200)) := by
  intro l hl F hF
  by_contra! hn
  let p := fun x w => |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200)
  have hp (x) (hx : x ∈ E) : ∃ i ∈ F, p x i := hn _ (mem_image_of_mem _ hx)
  obtain ⟨f,hf,ht⟩ := c.complete (exp (level q 190) • l.toLinearMap)
  have hu (x) : ‖readRow e f x‖ = exp (level q 190) * |l x| := by
    rw [ht,Complex.norm_real,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    rfl
  have hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b) := by
    intro b hb
    apply c.accurate h.toLarge hd d.good hf _ hb
    intro x
    rw [hu,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((l.le_opNorm _).trans_eq (by rw [hl,one_mul])) (exp_pos _).le
  have ho : occupied E (along a f) ≤ exp (level q 156) := by
    apply (occupied_intervals (along a f) hp ?_).trans
    · apply (mul_le_mul_of_nonneg_right hF (by norm_num : (0:ℝ) ≤ 121)).trans
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith [h.level_ge (show (1:ℝ) ≤ 155 by norm_num),h.size,
        h.step (show (155:ℝ)+1 ≤ 156 by norm_num)]
    intro i _ x _ hx y _ hy
    rw [← c.along hf,hu]
    exact c.near_projection h.toLarge l hl x y i hx hy
  obtain ⟨x,hx,y,hy,hh⟩ := c.thick l hl
  have hl' := (le_osc a f hx hy).trans (d.projected h ha hd he hf hw ho)
  rw [← c.along hf,hu] at hl'
  have h₁ := (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans hl'
  rw [← exp_add,exp_le_exp] at h₁
  linarith [h.level_mono (show (163:ℝ) ≤ 170 by norm_num),
    h.step (show (170:ℝ)+1 ≤ 190 by norm_num),level_pos q 170]

end Erdos89.Scale

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

open scoped Pointwise

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def terminalDoubling (q : ℝ) := ⌈level q 6⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.small (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) : Small (E.image (stamps z T)) (terminalDoubling q) := by
  refine ⟨Nat.ceil_pos.mpr (level_pos ..),(d.nonempty h).image _,?_⟩
  apply d.uniform.growth.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (exp_le_exp.mpr (Nat.le_ceil (level q 6)))
  unfold growth
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 5 by norm_num),
    h.step (show (5:ℝ)+1 ≤ 6 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_bound {V W : Type*} [AddCommGroup V] [DecidableEq V] [NormedAddCommGroup W]
    (φ : V →+ W) {X : Finset V} {B : ℝ} (h : ∀ x ∈ X, ∀ y ∈ X, ‖φ (x-y)‖ ≤ B)
    (n : ℕ) : ∀ x ∈ n • X - n • X, ‖φ x‖ ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hx
    obtain ⟨u,hu,a,ha,rfl⟩ := mem_add.mp hp
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_add.mp hq
    rw [add_sub_add_comm,map_add,Nat.cast_succ,add_mul,one_mul]
    exact norm_add_le_of_le (ih _ (sub_mem_sub hu hv)) (h a ha b hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.digit_bound (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hs : E ⊆ S) :
    let X := E.image (stamps z T)
    ∀ u ∈ 4 • X - 4 • X, ‖corner κ u‖ ≤ exp (3*T) := by
  intro X u hu
  have hb (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      ‖corner κ (x-y)‖ ≤ exp (2*T) + 2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨s,ht,rfl⟩ := mem_image.mp hy
    have hh := norm_sub_le_of_le (c.diam h (hs hp) (hs ht)) (corner_diff z T p s)
    simpa using hh
  apply (diff_bound (corner κ) hb 4 _ hu).trans
  push_cast
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [c.low,h.level_ge (show (1:ℝ) ≤ 400 by norm_num),h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.matched (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) (hs : S ⊆ P) (hg : g ∈ A) :
    Digits.Matched (E.image (stamps z T)) (corner κ) (M g) (level q 6) (exp (level q 2)) := by
  have hx := d.good g hg
  have hd := d.visible _ hg
  rw [Visible,← pop_full E] at hd
  have he : matchesOf (domain E g ×ˢ E) g = matchesOf (E ×ˢ E) g := by
    ext t
    simp only [mem_matchesOf,mem_product,domain,mem_filter]
    grind
  have hh : mass P g ≤ factor q * pop (domain E g ×ˢ E) g := by
    unfold pop;rw [he];exact hd
  have hu : domain E g ⊆ E := filter_subset _ _
  refine ⟨(domain E g).image (stamps z T),image_mono _ hu,?_,?_⟩
  · apply (d.covers _ hg _ hu hh).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (5:ℝ)+1 ≤ 6 by norm_num),level_pos q 5]
  intro u hu' t ht'
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hu'
  obtain ⟨y,hy',rfl⟩ := mem_image.mp ht'
  have ht (x) (h : x ∈ domain E g) : (x,g.act x) ∈ matchesOf (S ×ˢ S) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr ⟨d.sub (hu h),d.sub (mem_domain.mp h).2⟩,rfl⟩
  refine ⟨_,sub_mem_sub (mem_image_of_mem _ (mem_domain.mp hx').2)
    (mem_image_of_mem _ (mem_domain.mp hy').2),?_⟩
  have h₁ := (c.upper _ hx _).trans (mul_le_mul_of_nonneg_left (corner_diff z T x y)
    (distortion_pos q).le)
  have h₂ := corner_diff z T (g.act x) (g.act y)
  have heq : dilate z T (g.act x) - dilate z T (g.act y) =
      M g (dilate z T x - dilate z T y) := (c.acts hs hx).diff _ (ht _ hx') _ (ht _ hy')
  rw [map_sub] at h₁
  rw [heq] at h₂
  have hw := norm_sub_le_of_le h₂ h₁
  rw [sub_sub_sub_cancel_left] at hw
  have hm := exp_le_exp.mpr (h.level_mono (show (3:ℝ)/2 ≤ 2 by norm_num))
  exact hw.trans (by linarith [h.distortion])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem TerminalGrid.difference (d : TerminalGrid P S E G A z q T v) (h : Regime P q C)
    (ha : Family P q a S G) (hd : Size q ι) :
    ∃ g ∈ A, ∃ g' ∈ A, ∀ i,
      exp (-level q 94) < ‖(a i).slope g-(a i).slope g'‖ ∧
      ‖(a i).slope g-(a i).slope g'‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := d.supply.rich h d.limit (d.sub.trans ha.sub) (by have := d.many;omega)
  obtain ⟨x,hx,y,hy,hu⟩ := (ha.mono d.sub d.good).difference h.toLarge hd
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,hg _ hy,_,hg _ hx,fun i => ?_⟩
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) (hu i).1,(hu i).2⟩

end Erdos89.Scale

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

variable {N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sideCut (q : ℝ) := ⌈exp (level q 100)⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def repeats (q T : ℝ) := ⌈4*T/level q 89⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.tall (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) : 10^20 ≤ level q j := by
  linarith [h.level_ge hj,h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.terminal_k (h : Large N q C) : Cap (terminalDoubling q) (7*q/10000) := by
  exact ((Cap.unit _).ceil (show 0 ≤ 6*q/10000 by linarith [h.size])).mono
    (by linarith [h.size])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.terminal_rank (h : Large N q C) :
    Cap (rankBound (terminalDoubling q)) (30*q/10000) := by
  have := h.terminal_k
  unfold rankBound
  push_cast
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.terminal_loss (h : Large N q C) :
    9*(terminalDoubling q:ℝ) + loss (terminalDoubling q) ≤ level q 62 := by
  have := h.terminal_k
  have := h.terminal_rank
  unfold loss level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.side_budget (h : Large N q C) :
    exp (9*(terminalDoubling q:ℝ) + loss (terminalDoubling q)) *
    ((2*(sideCut q:ℝ)+1)^rankBound (terminalDoubling q))^2 ≤ exp (level q 155) := by
  have he : 2*(sideCut q:ℝ)+1 ≤ exp (level q 101) := by
    have hh : Cap (sideCut q:ℝ) (level q 100+1) := (Cap.unit _).ceil (level_pos ..).le
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num),h.step (show (100:ℝ)+1 ≤ 101 by norm_num)]
  have hr : Cap ((2*(sideCut q:ℝ)+1)^rankBound (terminalDoubling q)) (level q 132) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp]
    have := h.terminal_rank
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.terminal_loss,h.level_mono (show (62:ℝ) ≤ 132 by norm_num),
    h.step (show (132:ℝ)+1 ≤ 155 by norm_num), level_pos q 132]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.side_cut (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    2*(I.card:ℝ) * (1+exp (level q 94))^(2*I.card) ≤ sideCut q := by
  have he : 1+exp (level q 94) ≤ exp (level q 95) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_right (level_pos ..).le]
    linarith [h.tall (show (1:ℝ) ≤ 94 by norm_num),h.step (show (94:ℝ)+1 ≤ 95 by norm_num)]
  have hi := hs.sub I
  have hr : Cap ((1+exp (level q 94))^(2*I.card)) (level q 97) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  apply le_trans _ (Nat.le_ceil _)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ) ≤ 97 by norm_num),h.size,
    h.step (show (97:ℝ)+1 ≤ 100 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.rate_half (h : Large N q C) : exp (-level q 89) ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← exp_zero]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 89 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.final_error (hs : Size q ι) (h : Large N q C) (I : Finset ι)
    (ht : level q 400 ≤ T) :
    exp (-level q 89)^repeats q T *
      ((rankBound (terminalDoubling q):ℝ)*(2*I.card)*exp (3*T)) ≤ exp (level q 2) := by
  have he : 4*T ≤ (repeats q T:ℝ)*level q 89 :=
    (div_le_iff₀ (level_pos _ _)).mp (Nat.le_ceil _)
  have := h.terminal_rank
  have := hs.sub I
  rw [← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ) ≤ 400 by norm_num),h.size,level_pos q 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.resolution (h : Large N q C) (T : ℝ) :
    exp (T-level q 201)*(5*exp (level q 2)) ≤ exp (T-level q 200) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 200 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 200 by norm_num),h.step (show (200:ℝ)+1 ≤ 201 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.repeats_bound (h : Large N q C) (ht : level q 400 ≤ T) :
    (repeats q T:ℝ)*level q 89 ≤ 5*T := by
  have hp := (level_pos q 400).trans_le ht
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 4*T/level q 89 from
    div_nonneg (by positivity) (level_pos ..).le)
  have he := mul_lt_mul_of_pos_right hh (level_pos q 89)
  rw [add_mul,div_mul_cancel₀ _ (level_pos q 89).ne'] at he
  unfold repeats
  linarith [h.level_mono (show (89:ℝ) ≤ 400 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.deficit (hs : Size q κ) (h : Large N q C) (ht : level q 400 ≤ T) :
    Fintype.card κ * level q 201 + ((repeats q T:ℝ) *
      (19*terminalDoubling q + 2*level q 6) + terminalDoubling q) ≤ T / level q 60 := by
  have hc : Fintype.card κ * level q 201 * level q 60 ≤ level q 262 := by
    unfold Size at hs
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  have hu : (19*(terminalDoubling q:ℝ) + 2*level q 6)*level q 60 ≤ level q 68 := by
    have := h.terminal_k
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  have hb : (terminalDoubling q:ℝ)*level q 60 ≤ level q 68 := by
    have := h.terminal_k
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  have hd : 100*level q 68 ≤ level q 89 := by
    linarith [h.step (show (68:ℝ)+1 ≤ 89 by norm_num),level_pos q 68]
  rw [le_div_iff₀ (level_pos _ _),add_mul,add_mul,mul_assoc (repeats q T:ℝ)]
  apply le_trans (add_le_add hc (add_le_add
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hb))
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (repeats q T) : (0:ℝ) ≤ _)
  linarith [h.repeats_bound ht,h.step (show (262:ℝ)+1 ≤ 400 by norm_num),
    h.level_mono (show (68:ℝ) ≤ 262 by norm_num),level_pos q 262]

end Erdos89.Scale

end

noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

open Motion

variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.density (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) :
    Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card := by
  have : Nonempty I := c.index.to_subtype
  obtain ⟨g,hg,g',hg',hu⟩ := d.difference h ha hd
  have hm := c.spectrum (d.good g hg) (d.good g' hg')
  have hf (i : I) : (a i.val).slope g - (a i.val).slope g' ≠ 0 ∧
      ‖((a i.val).slope g - (a i.val).slope g')⁻¹‖ ≤ exp (level q 94) := by
    have hp := (exp_pos _).trans (hu i).1
    refine ⟨norm_pos_iff.mp hp,?_⟩
    rw [norm_inv,inv_le_iff_one_le_mul₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu i).1.le (exp_pos _).le)
    rw [← Real.exp_add,add_neg_cancel,exp_zero]
  have hx := c.close g (d.good _ hg) g' (d.good _ hg') (fun i _ => (hu i).2)
  have hc := hd.side_cut h.toLarge I
  have hn := hd.final_error h.toLarge I c.low
  rw [← Fintype.card_coe I] at hc hn
  have h₁ := c.matched d h.toLarge ha.sub hg
  have h₂ := c.matched d h.toLarge ha.sub hg'
  have hl := hm.density (exp_pos _).le hf hx (exp_pos _).le h.rate_half hc
    (detects_grid _) (d.small h.toLarge) h₁ h₂ (c.wide d h ha hd he)
    (exp_pos _).le h.side_budget (c.digit_bound h.toLarge d.sub)
    (exp_pos _).le (exp_pos _).le hn (h.resolution T) (exp_pos _)
  linarith only [hl,c.size.deficit h.toLarge c.low]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Chart.population (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) (t : κ → ℤ) :
    ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
      exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  by_cases ht : t ∈ E.image (stamps z T)
  · have h₁ := c.density d h ha hd he
    have h₂ : 0 < ((E.image (stamps z T)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨t,ht⟩)
    have h₃ : 16*level q 5 ≤ T/level q 60 := by
      rw [le_div_iff₀ (level_pos ..),mul_assoc,← level_add]
      linarith [h.step (show (5:ℝ)+60+1 ≤ 400 by norm_num),level_pos q (5+60),c.low]
    apply le_of_mul_le_mul_left _ h₂
    apply (d.uniform.flat _ ht).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    rw [← exp_nat_mul,← exp_log h₂,← exp_add,exp_le_exp]
    push_cast
    linarith
  have hz : E.filter (fun x => stamps z T x = t) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => ht (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [hz,card_empty,Nat.cast_zero]
  positivity

variable {K : Subfield ℂ} {B : Finset (K →+* ℂ)} {a' : B → Coordinate P}
    {J : Finset B} {e' : B → (κ → ℝ) →ₗ[ℝ] ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.terminal (s : Simultaneous P q B a' S G) (h : Regime P q C)
    (c : Chart a' J z M e' G q T S) :
    ∃ E A, TerminalGrid P S E G A z q T (totalCost P q B.card+2*toll P) ∧
      Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card ∧
      ∀ t : κ → ℤ, ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
        exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  have hv := h.total_cost s.size univ
  rw [card_univ,Fintype.card_coe] at hv
  have hv' : Limit P q (totalCost P q B.card + 2*toll P) := by
    apply le_trans _ hv
    gcongr
    · unfold toll;positivity
    · norm_num
  have ha := s.state.family
  have hn := h.retained ha.sub s.loss
  obtain ⟨E,A,d⟩ := c.grid h ha (by omega) s.state.supply hv'
  exact ⟨E,A,d,c.density d h ha s.size s.state.detect,
    c.population d h ha s.size s.state.detect⟩

end Erdos89.Scale

end
end
