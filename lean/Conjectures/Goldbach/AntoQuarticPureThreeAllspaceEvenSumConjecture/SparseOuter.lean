import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SparseGrid

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SparseOuter, revision 2e79e8c715 (Apache-2.0).

-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.TestProbability, revision 2e79e8c715 (Apache-2.0).
section

/-! Geometry and cardinal lower bounds for one pair of semiprime windows. -/

noncomputable section
namespace Quartic3.Sparse

def Pair (t C : ℝ) (T : ℕ) (A B : Finset Quad) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = T ∧
    (T:ℝ) ^ (0.405:ℝ) ≤ a ∧ a ≤ (T:ℝ) ^ (0.435:ℝ) ∧
    (∀ x ∈ A, ‖x‖ ≤ C*a ∧ good x ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm x).natAbs ∧
      ∀ i, a ≤ ‖arch t i x‖) ∧
    (∀ y ∈ B, ‖y‖ ≤ C*b ∧ good y ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm y).natAbs) ∧
    a^4 ≤ C * Real.log T * A.card ∧ b^4 ≤ C * Real.log T * B.card

end Quartic3.Sparse

end
end

section

/-! The powers used in the two bilinear ranges. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace Quartic3.Sparse
open Edge Supply

variable {t C s v : ℝ} {T : ℕ} {A B : Finset Quad}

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
    (T:ℝ)^4 * (T:ℝ)^(-4+p) = (T:ℝ)^p := by
  rw [← rpow_natCast,← rpow_add (by positivity : 0 < (T:ℝ))]
  congr 1
  norm_num

structure Sample (T : ℕ) (C d : ℝ) (P : Finset Quad) : Prop where
  small : ∀ x ∈ P, ‖x‖ ≤ C*d
  prime : ∀ x ∈ P, good x ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm x).natAbs
  dense : d^4 ≤ C*log T*P.card
  large : (T:ℝ) ^ (0.405:ℝ) ≤ d

lemma Pair.unpack (hT : 1 ≤ (T:ℝ)) (h : Pair t C T A B) :
    ∃ a b : ℝ, a*b=T ∧ a ≤ (T:ℝ)^(0.435:ℝ) ∧ (T:ℝ)^(0.565:ℝ) ≤ b ∧
      Sample T C a A ∧ Sample T C b B ∧ (∀ x∈A, ∀ i, a ≤ ‖arch t i x‖) := by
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

variable {d : ℝ} {P : Finset Quad}

lemma Sample.one_le (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : 1 ≤ d :=
  (one_le_rpow hT (by norm_num : (0:ℝ) ≤ 0.405)).trans h.large

lemma Sample.pos (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : 0 < d :=
  zero_lt_one.trans_le (h.one_le hT)

lemma Sample.card_pos (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : (0:ℝ) < P.card := by
  have hp := (pow_pos (h.pos hT) 4).trans_le h.dense
  by_contra! he
  rw [le_antisymm he (Nat.cast_nonneg _),mul_zero] at hp
  exact lt_irrefl _ hp

def rad (C d : ℝ) : ℕ := ⌈(C+1)*d⌉₊

lemma Sample.rad_bounds (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) (hC : 0 < C) :
    d ≤ (rad C d:ℝ) ∧ (rad C d:ℝ) ≤ (C+2)*d ∧ P ⊆ box4 (rad C d) := by
  have hd := h.one_le hT
  have hp : 0 < d := by linarith
  have hc := Nat.le_ceil ((C+1)*d)
  have he := Nat.ceil_lt_add_one (show 0 ≤ (C+1)*d by positivity)
  unfold rad
  refine ⟨by nlinarith,by linarith,fun x hx => box_mem.mpr ((h.small x hx).trans ?_)⟩
  linarith

def densityCost (C : ℝ) := (2*C+5)^4 * C

lemma Sample.rad_volume (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) (hC : 0 < C) :
    (2*(rad C d:ℝ)+1)^4 ≤ densityCost C * log T * P.card := by
  have hh := (h.rad_bounds hT hC).2.1
  calc
    _ ≤ ((2*C+5)*d)^4 := by gcongr; linarith [h.one_le hT]
    _ = (2*C+5)^4*d^4 := mul_pow _ _ _
    _ ≤ (2*C+5)^4 * (C*log T*P.card) := by have := h.dense; gcongr
    _ = _ := by unfold densityCost; ring

def minorCost (C : ℝ) := 2417*(densityCost C)^2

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

end Quartic3.Sparse

end
end

section

/-! Uniform power saving on the complement of the arcs of denominator at most T^s. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic3.Sparse
open Edge Supply

variable {t C s v : ℝ} {T N : ℕ} [NeZero N] {A B : Finset Quad}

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
    _ ≤ 2417*(densityCost C * log T * A.card) * (densityCost C * log T * B.card) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA.rad_volume hT hC) (by norm_num))
        (hB.rad_volume hT hC) (by positivity) (by unfold densityCost; positivity)
    _ = _ := by unfold minorCost; ring

def volume (E : Finset (Freq N)) : ℝ := 𝔼 ξ : Freq N, if ξ ∈ E then (1:ℝ) else 0

def energy (T : ℕ) (U : Finset (Freq N)) (f : Freq N → ℂ) : ℝ :=
  (T:ℝ)^4 * (𝔼 ξ : Freq N, if ξ ∈ U then ‖f ξ‖^2 else 0)

def tail (E : Finset (Freq N)) (T : ℕ) (s : ℝ) (Q : ℕ) :=
  E.filter (fun ξ => ¬ major T s Q ξ)

lemma energy_sup (T : ℕ) {E U : Finset (Freq N)} (hsub : U ⊆ E) {K : ℝ}
    (hK : 0 ≤ K) {f : Freq N → ℂ} (hf : ∀ ξ ∈ U, ‖f ξ‖^2 ≤ K) :
    energy T U f ≤ (T:ℝ)^4 * volume E * K := by
  rw [energy,volume,mul_assoc,expect_mul]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  by_cases hξ : ξ ∈ U
  · simp only [ite_eq_left hξ,ite_eq_left (hsub hξ),one_mul,hf ξ hξ]
  · by_cases he : ξ ∈ E <;> simp [hξ,he,hK]

theorem minor_limit (t : ℝ) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100)
    (hv : 0 < v) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N →
      ∀ E : Finset (Freq N), volume E ≤ (T:ℝ)^(-4+s/100) →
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

end Quartic3.Sparse

end
end

section

/-! The contribution of all frequencies outside the bounded-denominator arcs. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Quartic3.Sparse
open Edge Fejer

def Saturated (t η τ : ℝ) (z : Quad) {m N T : ℕ} [NeZero m] [NeZero N]
    (j : Orders.Label m) (E : Finset (Freq N)) : Prop :=
  ∀ ξ ∈ E, 1-2*τ ≤ ‖Cell.adjusted z (poolLabel (Orders.labelMap m)) (pool3 t η T) ξ j‖

def Goal (t : ℝ) : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {s τ η C δ : ℝ} {z : Quad} {m : ℕ} [NeZero m],
    0 < s → s ≤ 1/10^6 → 0 < τ → τ ≤ τ₀ → regular η → η ≤ τ/100 →
    0 < C → 0 < δ → z ≠ 0 →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ (j : Orders.Label m) (E : Finset (Freq N)),
        volume E ≤ (T:ℝ)^(-4+s/100) → Saturated (T:=T) t η τ z j E →
        ∀ A B : Finset Quad, Pair t C T A B →
          energy T (tail E T s Q) (signal A B) ≤ δ

end Quartic3.Sparse

end
end

section

/-!
The uniform class measure has negligible energy off the small-denominator arcs.
Average along each of the four coordinate lines, with step M. Away from
these arcs one of the four averages has small absolute value, and the
physical costs of all four translations are controlled by the box boundary.
-/
open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Sparse
open Edge Supply Fejer

variable {N M T Q L : ℕ} [NeZero N] {b : ℝ}

private def pointsOn (M L : ℕ) (i : Fin 4) :=
  (range L).image fun j => j • (M • axisVec i)

private lemma axis_length (i : Fin 4) : ‖axisVec i‖ = 1 := by
  fin_cases i <;> norm_num [axisVec,Prod.norm_def]

private lemma points_average [NeZero M] (i : Fin 4) (L : ℕ) (ξ : Freq N)
    (hh : 4 ≤ (L:ℝ) * ‖ξ (reduce N (M • axisVec i))-1‖) :
    averaging (pointsOn M L i) ξ ≤ 1/4 := by
  let z := ξ (reduce N (M • axisVec i))
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hi : Function.Injective (fun j : ℕ => j • (M • axisVec i)) := by
    intro j k he
    have h := congrArg norm he
    simp only [nsmul_norm,axis_length,mul_one] at h
    exact_mod_cast mul_right_cancel₀ hM.ne' h
  have hz : ‖z‖ = 1 := AddChar.norm_apply _ _
  have hp : 0 < ‖z-1‖ := by
    by_contra! h
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) L) h]
  have hL : 0 < L := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hh
  have hb : ‖∑ j ∈ range L, z^j‖ ≤ (1/2:ℝ)*L := by
    apply le_of_mul_le_mul_right _ hp
    rw [← norm_mul,geom_sum_mul]
    have hu := norm_sub_le (z^L) 1
    rw [norm_pow,hz,one_pow,show ‖(1:ℂ)‖ = 1 by simp] at hu
    change 4 ≤ (L:ℝ)*‖z-1‖ at hh
    linarith only [hh,hu]
  rw [averaging,pointsOn,expect_image hi.injOn,expect_eq_sum_div_card,card_range,norm_div,
    Complex.norm_natCast]
  have he (j : ℕ) : ξ (reduce N (j • M • axisVec i)) = z^j := by
    rw [map_nsmul,AddChar.map_nsmul_eq_pow]
  simp only [he]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr hb) 2) ?_
  norm_num

private def axisLength (T : ℕ) (b : ℝ) := ⌈8*(T:ℝ)/(T:ℝ)^b⌉₊

private lemma points_some (hT : 0 < T) (M : ℕ) (b : ℝ) (i : Fin 4) :
    (pointsOn M (axisLength T b) i).Nonempty :=
  (nonempty_range_iff.mpr (Nat.ceil_pos.mpr (by positivity)).ne').image _

private lemma points_common (M : Level) (L : ℕ) (i : Fin 4) {x : Quad} (hx : x ∈ pointsOn (idx M) L i) :
    Residue.res M x = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rw [map_nsmul,map_nsmul,res_period,smul_zero]

private lemma points_radius (hT : 0 < T) (hM : 16*(M:ℝ) ≤ (T:ℝ)^(b/2))
    (i : Fin 4) {x : Quad} (hx : x ∈ pointsOn M (axisLength T b) i) :
    ‖x‖ ≤ (Supply.pad (b/4) T:ℝ)/2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hs := (Nat.lt_ceil.mp (mem_range.mp hj)).le
  have ht : 0 < (T:ℝ) := by positivity
  rw [nsmul_norm,nsmul_norm,axis_length,mul_one]
  refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
  rw [Supply.pad]
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num))
  rw [show (1:ℝ)-2*(b/4)=1-b/2 by ring, rpow_sub ht, rpow_one]
  have he : (T:ℝ)^b = (T:ℝ)^(b/2) * (T:ℝ)^(b/2) := by
    rw [← rpow_add ht,add_halves]
  rw [he]
  field_simp
  linarith

private lemma outside_average [NeZero M] (hT : 0 < T) (hd : M ∣ N) (hQ : M ≤ Q)
    {ξ : Freq N} (hξ : ¬ major T b Q ξ) :
    ∃ i : Fin 4, averaging (pointsOn M (axisLength T b) i) ξ ≤ 1/4 := by
  have hh : ∃ i, ((T:ℝ)^b/T)/2 < ‖ξ (reduce N (M • axisVec i))-1‖ := by
    by_contra! h
    obtain ⟨ρ,hρ,hn⟩ := approximate_order (NeZero.pos M) hd (power_near h)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hn
    exact hξ ⟨ρ,hρ.trans hQ,hn⟩
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,points_average i _ ξ ?_⟩
  have hL : 8*(T:ℝ)/(T:ℝ)^b ≤ (axisLength T b:ℝ) := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul hL hi.le (by positivity) (by positivity))
  field_simp
  norm_num


private lemma axis_tail [NeZero M] (hT : 0 < T) (hd : M ∣ N) (hQ : M ≤ Q)
    (J : Freq N → ℂ) :
    (𝔼 ξ, if major T b Q ξ then (0:ℝ) else ‖J ξ‖^2) ≤
      ∑ i : Fin 4, 2 * Balance.miss (averaging (pointsOn M (axisLength T b) i)) J := by
  simp only [Balance.miss,mul_expect,← expect_sum_comm]
  refine expect_le_expect fun ξ _ => ?_
  split
  · exact sum_nonneg fun _ _ => by positivity
  rename_i hξ
  obtain ⟨i,hi⟩ := outside_average hT hd hQ hξ
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (by nlinarith only [hi,sq_nonneg (1/4 - averaging (pointsOn M (axisLength T b) i) ξ)])

theorem box_tail (M : Level) [NeZero M] {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (Q : ℕ) (hQ : idx M ≤ Q) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T<N → T.factorial ∣ N →
      ∀ x : Residue.Ring M,
      (𝔼 ξ : Freq N, if major T b Q ξ then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
        δ * share M T := by
  have htend := (tendsto_rpow_atTop (half_pos hb)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hη : 0 < b/4 := by positivity
  filter_upwards [htend.eventually (eventually_ge_atTop (16*(idx M:ℝ))),
    pad_relative hη M (show 0 < δ/8 by positivity),eventually_ge_atTop (idx M)] with T hM hpad hT
  intro N _ hN hd x
  have ht := (NeZero.pos (idx M)).trans_le hT
  have hv := (Nat.dvd_factorial (NeZero.pos (idx M)) hT).trans hd
  refine (axis_tail ht hv hQ (Edge.wave (N:=N) (bulk M T x))).trans ?_
  have hcost (i : Fin 4) : Balance.miss
      (averaging (N:=N) (pointsOn (idx M) (axisLength T b) i)) (Edge.wave (bulk M T x)) ≤
      δ/8 * share M T := by
    refine le_trans (adjust_miss (points_some ht (idx M) b i) hN x ht (pad_le hη ht) ?_ ?_) hpad
    · intro v hv w hw
      exact (norm_sub_le v w).trans
        (by linarith only [points_radius ht hM i hv,points_radius ht hM i hw])
    · intro v hv w hw
      rw [points_common M _ _ hv,points_common M _ _ hw]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcost i) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring)

end Quartic3.Sparse

end
end
