import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ReturnsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TrimsCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SparseOuter in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Bilinear estimates with arbitrary sets of rows and columns. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace NineCM.Sparse
open Edge Supply Fejer Band

variable {N : ℕ} [NeZero N] {α : Type*}

def line (ξ : Freq N) (x : Triple) : AddChar Triple ℂ where
  toFun y := ξ (reduce N (prod x y))
  map_zero_eq_one' := by rw [show prod x 0 = 0 by apply Field.ofTriple_inj; simp [Field.ofTriple_mul],map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' y z := by rw [triple_add,map_add,AddChar.map_add_eq_mul]

omit [NeZero N] in
lemma line_eval (ξ : Freq N) (x y : Triple) : line ξ x y = ξ (reduce N (prod x y)) := rfl

def window (ξ : Freq N) (A : Finset Triple) (y : Triple) : ℂ :=
  ∑ x ∈ A, line ξ x y

def kernel (ξ : Freq N) (Y : Finset α) (f : α → Triple) (x : Triple) : ℂ :=
  ∑ y ∈ Y, line ξ x (f y)

lemma line_norm (ξ : Freq N) (x y : Triple) : ‖line ξ x y‖ = 1 :=
  AddChar.norm_apply ξ _

lemma kernel_norm (ξ : Freq N) (Y : Finset α) (f : α → Triple) (x : Triple) :
    ‖kernel ξ Y f x‖ ≤ Y.card := by
  apply (norm_sum_le _ _).trans
  simp [line_norm]

lemma line_diff (ξ : Freq N) (x z y : Triple) :
    line ξ x y * conj (line ξ z y) = line ξ (x-z) y := by
  simp only [line_eval]
  rw [prod_comm (x-z),prod_sub,prod_comm y x,prod_comm y z,map_sub,
    AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]

lemma row_estimate (ξ : Freq N) (A : Finset Triple) (Y : Finset α)
    (f : α → Triple) {C : ℝ}
    (h : ∀ x ∈ A, ∑ z ∈ A, ‖kernel ξ Y f (x-z)‖ ≤ C) :
    (∑ y ∈ Y, ‖window ξ A (f y)‖^2) ≤ A.card * C := by
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ x ∈ A, ∑ z ∈ A, (kernel ξ Y f (x-z)).re := by
      simp only [he,window,map_sum,sum_mul]
      simp only [mul_sum,line_diff,Complex.re_sum,kernel]
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      rw [sum_comm]
    _ ≤ ∑ _x ∈ A, C := sum_le_sum fun x hx =>
      (sum_le_sum fun _ _ => Complex.re_le_norm _).trans (h x hx)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

omit [NeZero N] in
lemma bilinear_sq (ξ : Freq N) (A B : Finset Triple) :
    ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖^2 ≤
      B.card * ∑ y ∈ B, ‖window ξ A y‖^2 := by
  rw [sum_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (f:=fun y => ‖window ξ A y‖))

def signal (A B : Finset Triple) (ξ : Freq N) : ℂ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, ξ (reduce N (prod x y))

omit [NeZero N] in
lemma signal_sum (ξ : Freq N) (A B : Finset Triple) :
    (A.card:ℝ)*B.card*‖signal A B ξ‖ =
      ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖ := by
  have he : (A.card:ℂ)*B.card*signal A B ξ =
      ∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y)) := by
    have hcard (S : Finset Triple) (g : Triple → ℂ) :
        (S.card:ℂ) * (𝔼 x ∈ S, g x) = ∑ x ∈ S, g x := by
      exact card_mul_expect S g
    rw [signal,mul_comm (A.card:ℂ),mul_assoc,hcard,mul_sum]
    exact sum_congr rfl (fun _ _ => hcard _ _)
  rw [← he, norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]

variable {a b : ℕ} {D : ℝ} {ξ : Freq N}

lemma kernel_small {x : Triple} (hx : x ∈ box3 (2*(a:ℝ))) (h : x ∉ bad a b D ξ)
    (hb : 0 < (b:ℝ)) :
    D * ‖kernel ξ (box3 b) id x‖ ≤ 24 * (2*(b:ℝ)+1)^6 := by
  have hn : ¬∀ i, ‖line ξ x (axisVec i) - 1‖ ≤ D/b :=
    fun h' => h (mem_filter.mpr ⟨hx,h'⟩)
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have hs := Fock.sum_shift (box3 b) (axisVec i) (fun y => (line_norm ξ x y).le)
  simp_rw [AddChar.map_add_eq_mul] at hs
  rw [← sum_mul,← mul_sub_one,norm_mul] at hs
  have hh : ‖∑ y ∈ box3 b, line ξ x y‖ * ‖line ξ x (axisVec i)-1‖ ≤ 24*(2*(b:ℝ)+1)^5 := by
    linarith only [hs,Fock.overlap_le b (small_axis i)]
  calc
    _ ≤ (‖line ξ x (axisVec i)-1‖*b) * ‖kernel ξ (box3 b) id x‖ :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp hi).le (norm_nonneg _)
    _ = ‖∑ y ∈ box3 b, line ξ x y‖ * ‖line ξ x (axisVec i)-1‖ * b := by
      unfold kernel
      simp only [id_eq]
      ring
    _ ≤ 24*(2*(b:ℝ)+1)^5 * b := mul_le_mul_of_nonneg_right hh hb.le
    _ ≤ _ := by
      rw [show (2*(b:ℝ)+1)^6 = (2*(b:ℝ)+1)^5 * (2*(b:ℝ)+1) by ring,← mul_assoc]
      gcongr
      linarith

end NineCM.Sparse

end
end

section

/-! The minor arcs for independent semiprime windows. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Supply

variable {N : ℕ} [NeZero N] {a b T : ℕ} {D s : ℝ} {ξ : Freq N} {A B : Finset Triple}

lemma minor_row (hA : A ⊆ box3 a) (hb : 0 < (b:ℝ)) (hD : 0 < D)
    (hs : (bad a b D ξ).card * D ≤ 117649*(a:ℝ)^6) (x : Triple) (hx : x ∈ A) :
    ∑ z ∈ A, ‖kernel ξ (box3 b) id (x-z)‖ ≤
      (117673*(2*(a:ℝ)+1)^6 * (2*(b:ℝ)+1)^6)/D := by
  let W := bad a b D ξ
  have hw : #{z ∈ A | x-z ∈ W} ≤ W.card := by
    refine card_le_card_of_injOn (fun z => x-z)
      (fun _ hz => (mem_filter.mp hz).2) ?_
    exact fun y _ z _ h => sub_right_injective h
  have h1 : (#{z ∈ A | x-z ∈ W} : ℝ)*D ≤ 117649*(a:ℝ)^6 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hD.le).trans hs
  have ha : (A.card:ℝ) ≤ (2*(a:ℝ)+1)^6 :=
    (Nat.cast_le.mpr (card_le_card hA)).trans_eq (Fock.box_card_nat a)
  have hc : (a:ℝ)^6 ≤ (2*(a:ℝ)+1)^6 := by gcongr; linarith
  rw [le_div_iff₀ hD,mul_comm _ D,mul_sum]
  calc
    _ ≤ ∑ z ∈ A, ((if x-z ∈ W then D else 0)+24) * (2*(b:ℝ)+1)^6 := by
      refine sum_le_sum fun z hz => ?_
      by_cases he : x-z ∈ W
      · rw [ite_eq_left he]
        have hh := kernel_norm ξ (box3 b) id (x-z)
        rw [Fock.box_card_nat] at hh
        gcongr
        linarith
      · rw [ite_eq_right he,zero_add]
        apply kernel_small (a:=a) _ he hb
        exact box_mem.mpr ((norm_sub_le x z).trans (by
          linarith [box_mem.mp (hA hx),box_mem.mp (hA hz)]))
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
        sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [h1,ha,hc]

omit [NeZero N] in
lemma normalized_square {Z : ℝ}
    (h : ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖^2 ≤
      B.card * (A.card * Z)) (hZ : 0 ≤ Z) :
    (A.card:ℝ) * B.card * ‖signal A B ξ‖^2 ≤ Z := by
  by_cases hz : (A.card:ℝ) * B.card = 0
  · simpa only [hz,zero_mul] using hZ
  rw [← signal_sum] at h
  refine (mul_le_mul_iff_right₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mp ?_
  convert h using 1 <;> ring

lemma minor_signal (hA : A ⊆ box3 a) (hB : B ⊆ box3 b)
    (ha : 4*D ≤ a) (hD : 1 ≤ D) (hb : 0 < (b:ℝ))
    (hsize : 8*a*D ≤ (b:ℝ)) (hd : T.factorial ∣ N) (hk : 2*D ≤ (T:ℝ))
    (hord : 2*D ≤ (T:ℝ)^s) (hgap : 64*D^3/(a*(b:ℝ)) ≤ (T:ℝ)^s/T)
    (hξ : ¬ major T s ⌊(T:ℝ)^s⌋₊ ξ) :
    (A.card:ℝ) * B.card * ‖signal A B ξ‖^2 ≤
      117673*(2*(a:ℝ)+1)^6 * (2*(b:ℝ)+1)^6 / D := by
  have hs : (bad a b D ξ).card * D ≤ 117649*(a:ℝ)^6 :=
    le_of_not_gt (fun h => hξ (inverse ha hD hb hsize hd hk hord hgap h))
  have hD' : 0 < D := by linarith
  refine normalized_square ((bilinear_sq ..).trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _)).trans
    (row_estimate ξ A (box3 b) id (minor_row hA hb hD' hs))

end NineCM.Sparse

end
end

section

/-! The powers used in the two bilinear ranges. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace NineCM.Sparse
open Edge Supply

variable {t C s v : ℝ} {T : ℕ} {A B : Finset Triple}

lemma later_power (K : ℝ) {p q : ℝ} (hp : p < q) :
    ∀ᶠ T : ℕ in atTop, K*(T:ℝ)^p ≤ (T:ℝ)^q := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop K)
  filter_upwards [hh,eventually_gt_atTop 0] with T h ht
  change K ≤ (T:ℝ)^(q-p) at h
  rw [rpow_sub (by positivity : 0 < (T:ℝ))] at h
  exact (le_div_iff₀ (by positivity)).mp h

lemma eventually_log_sq {p : ℝ} (K : ℝ) (hp : 0 < p) (hv : 0 < v) :
    ∀ᶠ T : ℕ in atTop, K * (log T)^2 ≤ v*(T:ℝ)^p := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) hp).const_mul_left K).bound hv
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh] with T h
  change ‖K * (log T)^(2:ℝ)‖ ≤ v*‖(T:ℝ)^p‖ at h
  rw [rpow_two,Real.norm_of_nonneg (by positivity : 0 ≤ (T:ℝ)^p),Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

lemma mass_scale (hT : 0 < T) (p : ℝ) :
    (T:ℝ)^6 * (T:ℝ)^(-6+p) = (T:ℝ)^p := by
  rw [← rpow_natCast,← rpow_add (by positivity : 0 < (T:ℝ))]
  congr 1
  norm_num

structure Sample (T : ℕ) (C d : ℝ) (P : Finset Triple) : Prop where
  small : ∀ x ∈ P, ‖x‖ ≤ C*d
  prime : ∀ x ∈ P, good x ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm x).natAbs
  dense : d^6 ≤ C*log T*P.card
  large : (T:ℝ) ^ (0.405:ℝ) ≤ d

lemma Pair.unpack (hT : 1 ≤ (T:ℝ)) (h : Pair t C T A B) :
    ∃ a b : ℝ, a*b=T ∧ a ≤ (T:ℝ)^(0.435:ℝ) ∧ (T:ℝ)^(0.565:ℝ) ≤ b ∧
      Sample T C a A ∧ Sample T C b B ∧ (∀ x∈A, ∀ i : Semi.Places, 0.9*a ≤ ‖Semi.ev (Semi.coeff x) i‖) := by
  obtain ⟨a,b,ha,hb,he,hl,hu,hA,hB,hc,hd⟩ := h
  have hb' : (T:ℝ)^(0.565:ℝ) ≤ b := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      _ ≤ (T:ℝ)^(0.435:ℝ)*(T:ℝ)^(0.565:ℝ) := by gcongr
      _ = a*b := by
        rw [← rpow_add (by linarith : 0 < (T:ℝ)),he]
        norm_num
  exact ⟨a,b,he,hu,hb',⟨fun x hx => (hA x hx).1,fun x hx =>
    ⟨(hA x hx).2.1,(hA x hx).2.2.1⟩,hc,hl⟩,⟨fun y hy => (hB y hy).1,
      fun y hy => (hB y hy).2,hd,(rpow_le_rpow_of_exponent_le hT (by norm_num :
        (0.405:ℝ) ≤ 0.565)).trans hb'⟩,fun x hx => (hA x hx).2.2.2⟩

variable {d : ℝ} {P : Finset Triple}

lemma Sample.one_le (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : 1 ≤ d :=
  (one_le_rpow hT (by norm_num : (0:ℝ) ≤ 0.405)).trans h.large

lemma Sample.pos (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : 0 < d :=
  zero_lt_one.trans_le (h.one_le hT)

lemma Sample.card_pos (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : (0:ℝ) < P.card := by
  have hp := (pow_pos (h.pos hT) 6).trans_le h.dense
  by_contra! he
  rw [le_antisymm he (Nat.cast_nonneg _),mul_zero] at hp
  exact lt_irrefl _ hp

def rad (C d : ℝ) : ℕ := ⌈(C+1)*d⌉₊

lemma Sample.rad_bounds (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) (hC : 0 < C) :
    d ≤ (rad C d:ℝ) ∧ (rad C d:ℝ) ≤ (C+2)*d ∧ P ⊆ box3 (rad C d) := by
  have hd := h.one_le hT
  have hp : 0 < d := by linarith
  have hc := Nat.le_ceil ((C+1)*d)
  have he := Nat.ceil_lt_add_one (show 0 ≤ (C+1)*d by positivity)
  unfold rad
  refine ⟨by nlinarith,by linarith,fun x hx => box_mem.mpr ((h.small x hx).trans ?_)⟩
  linarith

def densityCost (C : ℝ) := (2*C+5)^6 * C

lemma Sample.rad_volume (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) (hC : 0 < C) :
    (2*(rad C d:ℝ)+1)^6 ≤ densityCost C * log T * P.card := by
  have hh := (h.rad_bounds hT hC).2.1
  calc
    _ ≤ ((2*C+5)*d)^6 := by gcongr; linarith [h.one_le hT]
    _ = (2*C+5)^6*d^6 := mul_pow _ _ _
    _ ≤ (2*C+5)^6 * (C*log T*P.card) := by have := h.dense; gcongr
    _ = _ := by unfold densityCost; ring

def minorCost (C : ℝ) := 117673*(densityCost C)^2

lemma minor_parameters (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100) :
    ∀ᶠ T : ℕ in atTop, ∀ a b : ℝ, a*b=T →
    a ≤ (T:ℝ)^(0.435:ℝ) → (T:ℝ)^(0.565:ℝ) ≤ b →
    (T:ℝ)^(0.405:ℝ) ≤ a → ∀ m n : ℕ, a ≤ m → (m:ℝ) ≤ (C+2)*a → b ≤ n →
    let D := (T:ℝ)^(s/10)
    4*D ≤ m ∧ 1 ≤ D ∧ (0:ℝ) < n ∧ 8*m*D ≤ (n:ℝ) ∧ 2*D ≤ (T:ℝ) ∧
      2*D ≤ (T:ℝ)^s ∧ 64*D^3/(m*(n:ℝ)) ≤ (T:ℝ)^s/T := by
  filter_upwards [eventually_gt_atTop 1,
    later_power 4 (show s/10 < 0.405 by linarith),
    later_power 2 (show s/10 < s by linarith),
    later_power 64 (show s/10 * (3:ℝ) < s by linarith),
    later_power (8*(C+2)) (show 0.435 + s/10 < 0.565 by linarith)] with T ht h₁ h₂ h₃ h₄
  intro a b hab haa hbb hla m n ham hma hbn D
  have ht' : (1:ℝ) < T := by exact_mod_cast ht
  have ht₀ : (0:ℝ) < T := by linarith
  have ha : 0 < a := (rpow_pos_of_pos ht₀ _).trans_le hla
  have hb : 0 < b := (rpow_pos_of_pos ht₀ _).trans_le hbb
  have hmn : (T:ℝ) ≤ m*(n:ℝ) := hab ▸ mul_le_mul ham hbn hb.le (by positivity)
  refine ⟨h₁.trans (hla.trans ham),one_le_rpow ht'.le (by positivity),hb.trans_le hbn,
    ?_,h₂.trans ((rpow_le_rpow_of_exponent_le ht'.le (show s ≤ 1 by linarith)).trans_eq
      (rpow_one _)),h₂,?_⟩
  · rw [rpow_add ht₀] at h₄
    calc
      _ ≤ 8*((C+2)*(T:ℝ)^(0.435:ℝ))*D := by unfold D; gcongr; exact hma.trans (by gcongr)
      _ = 8*(C+2)*((T:ℝ)^(0.435:ℝ)*D) := by ring
      _ ≤ _ := h₄.trans (hbb.trans hbn)
  · rw [rpow_mul ht₀.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at h₃
    exact div_le_div₀ (by positivity) h₃ ht₀ hmn

end NineCM.Sparse

end
end

section

/-! Uniform power saving on the complement of the arcs of denominator at most T^s. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Supply

variable {t C s v : ℝ} {T N : ℕ} [NeZero N] {A B : Finset Triple}

theorem off_arcs (t : ℝ) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N →
      ∀ A B, Pair t C T A B → ∀ ξ : Freq N, ¬ major T s ⌊(T:ℝ)^s⌋₊ ξ →
        ‖signal A B ξ‖^2 ≤ minorCost C * (log T)^2 / (T:ℝ)^(s/10) := by
  filter_upwards [minor_parameters hC hs hs',eventually_gt_atTop 1] with T hm ht
  intro N hn hd A B hAB ξ hξ
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast ht.le
  have hlog : 0 < log T := log_pos (by exact_mod_cast ht)
  obtain ⟨a,b,he,haa,hbb,hA,hB,_⟩ := hAB.unpack hT
  obtain ⟨ha,hma,hxa⟩ := hA.rad_bounds hT hC
  obtain ⟨hb,_,hxb⟩ := hB.rad_bounds hT hC
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hm a b he haa hbb hA.large _ _ ha hma hb
  have hu := minor_signal hxa hxb h₁ h₂ h₃ h₄ hd h₅ h₆ h₇ hξ
  refine (mul_le_mul_iff_right₀ (mul_pos (hA.card_pos hT) (hB.card_pos hT))).mp ?_
  refine hu.trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ 117673*(densityCost C * log T * A.card) * (densityCost C * log T * B.card) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA.rad_volume hT hC) (by norm_num))
        (hB.rad_volume hT hC) (by positivity) (by unfold densityCost; positivity)
    _ = _ := by unfold minorCost; ring

def volume (E : Finset (Freq N)) : ℝ := 𝔼 ξ : Freq N, if ξ ∈ E then (1:ℝ) else 0

def energy (T : ℕ) (U : Finset (Freq N)) (f : Freq N → ℂ) : ℝ :=
  (T:ℝ)^6 * (𝔼 ξ : Freq N, if ξ ∈ U then ‖f ξ‖^2 else 0)

def tail (E : Finset (Freq N)) (T : ℕ) (s : ℝ) (Q : ℕ) :=
  E.filter (fun ξ => ¬ major T s Q ξ)

lemma energy_sup (T : ℕ) {E U : Finset (Freq N)} (hsub : U ⊆ E) {K : ℝ}
    (hK : 0 ≤ K) {f : Freq N → ℂ} (hf : ∀ ξ ∈ U, ‖f ξ‖^2 ≤ K) :
    energy T U f ≤ (T:ℝ)^6 * volume E * K := by
  rw [energy,volume,mul_assoc,expect_mul]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  by_cases hξ : ξ ∈ U
  · simp only [ite_eq_left hξ,ite_eq_left (hsub hξ),one_mul,hf ξ hξ]
  · by_cases he : ξ ∈ E <;> simp [hξ,he,hK]

theorem minor_limit (t : ℝ) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100)
    (hv : 0 < v) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N →
      ∀ E : Finset (Freq N), volume E ≤ (T:ℝ)^(-6+s/100) →
      ∀ A B, Pair t C T A B →
        energy T (tail E T s ⌊(T:ℝ)^s⌋₊) (signal A B) ≤ v := by
  filter_upwards [off_arcs t hC hs hs',
    eventually_log_sq (minorCost C) (show 0 < s/10-s/100 by linarith) hv,
    eventually_gt_atTop 1] with T hu hlog ht
  intro N hn hd E hE A B hAB
  have ht' : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hK : 0 ≤ minorCost C * (log T)^2 / (T:ℝ)^(s/10) := by unfold minorCost; positivity
  refine (energy_sup T (filter_subset _ _) hK (f:=signal A B)
    (fun ξ hξ => hu N hd A B hAB ξ (mem_filter.mp hξ).2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hK).trans ?_
  rw [mass_scale (by omega)]
  rw [rpow_sub ht'] at hlog
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ (T:ℝ)^(s/10))) (by positivity))
  exact le_of_eq (by field_simp)

end NineCM.Sparse

end
end
