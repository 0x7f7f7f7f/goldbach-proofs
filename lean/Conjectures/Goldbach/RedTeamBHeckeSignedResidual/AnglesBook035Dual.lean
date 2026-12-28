import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook034Trim
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book035Dual, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Dual.Short
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped Classical ComplexConjugate
noncomputable section
open Select (mu mu_small sum_shared)
variable {f : Frame} {m n g v : ℕ}
theorem basic_zero (f : Frame) : AP.basic f.data 0 = 0 := by simp [AP.basic]
theorem model_zero (f : Frame) (y : ℝ) (m n : ℕ) (he : m = 0 ∨ n = 0) :
    f.model y (m,n) = 0 := by
  rcases he with rfl|rfl <;> simp [model_eq,basic_zero]
def piece (f : Frame) (Q : ℝ) (v m n g : ℕ) :=
  mu g * (f.factor (f.delta m n/v) m n g v * f.model (f.s.pt Q v) (m,n))
theorem cell_expand (hd : (v:ℤ) ∣ f.delta m n) (Q : ℝ) :
    f.cell Q v (m,n) = ∑ g ∈ m.divisors, f.piece Q v m n g := by
  by_cases hm : m = 0
  · simp only [hm,cell,model_zero f _ _ _ (Or.inl rfl),mul_zero,ite_self,Nat.divisors_zero,
      sum_empty]
  have ha : active f.s f.neg v (m,n) ↔
      ((f.s.l*m).Coprime f.s.b ∧ (f.s.i*n).Coprime f.s.b ∧
        v.Coprime f.s.i ∧ v.Coprime f.s.l) ∧ m.Coprime v := by
    change matchAt _ _ _ _ _ ↔ _
    constructor
    · intro h
      have hi := (Nat.coprime_mul_iff_left.mp (match_coprime h)).1.symm
      obtain ⟨hl,hc⟩ := Nat.coprime_mul_iff_left.mp h.2.2.1
      exact ⟨⟨h.1,h.2.1,hi,hl.symm⟩,hc⟩
    exact fun ⟨⟨h₁,h₂,_,h₃⟩,h₄⟩ =>
      ⟨h₁,h₂,Nat.coprime_mul_iff_left.mpr ⟨h₃.symm,h₄⟩,hd⟩
  rw [cell]
  simp only [ha,piece,factor,ink]
  by_cases ht : (f.s.l*m).Coprime f.s.b ∧ (f.s.i*n).Coprime f.s.b ∧
      v.Coprime f.s.i ∧ v.Coprime f.s.l
  · have hx (g : ℕ) : f.admissible m n g v ↔ g ∣ v :=
      ⟨fun he => he.2.2.2.2,fun he => ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,he⟩⟩
    simp only [(and_iff_right ht),hx,ite_mul,zero_mul,
      mul_ite,mul_zero]
    have hh := congrArg (fun c => c * (f.ink m n v * f.model (f.s.pt Q v) (m,n))) (sum_shared (Nat.pos_of_ne_zero hm) v)
    simpa only [sum_mul,ite_mul,zero_mul,one_mul,ink] using hh.symm
  have he (g : ℕ) : ¬ ((f.s.l*m).Coprime f.s.b ∧ (f.s.i*n).Coprime f.s.b ∧
      v.Coprime f.s.i ∧ v.Coprime f.s.l ∧ g ∣ v) :=
    fun h => ht ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  simp [ht,admissible,he]
theorem admissible.common (ha : f.admissible m n g v) (hm : g ∣ m)
    (hd : (v:ℤ) ∣ f.delta m n) : g ∣ n := by
  have hv := ha.2.2.2.2
  have hi : g.Coprime f.s.i := ha.2.2.1.of_dvd_left hv
  apply hi.dvd_of_dvd_mul_left
  have h₁ := (Int.ofNat_dvd.mpr hv).trans hd
  have h₂ := Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hm f.s.l)
  have h₃ := dvd_sub h₂ h₁
  rw [delta,diff,sub_sub_cancel] at h₃
  apply Int.ofNat_dvd.mp
  cases hn : f.neg <;> simpa [hn,sign] using h₃
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped Classical ComplexConjugate
noncomputable section
open Select (mu mu_small sum_shared)
def shifts (R : ℕ) := (Icc (-(R:ℤ)^2) ((R:ℤ)^2)).erase 0
def shortDiv (R m : ℕ) := m.divisors.filter (· ≤ R)
def fits (R v : ℕ) (d : ℤ) := ∃ z ∈ shifts R, d = z*v
theorem shift_mem {R : ℕ} {z : ℤ} : z ∈ shifts R ↔ z ≠ 0 ∧ z.natAbs ≤ R^2 := by
  rw [shifts,mem_erase,mem_Icc,← abs_le,← Int.natCast_natAbs,← Nat.cast_pow,Int.ofNat_le]
theorem fits_dvd {R v : ℕ} {d : ℤ} (hf : fits R v d) : (v:ℤ) ∣ d := by
  obtain ⟨z,_,he⟩ := hf
  exact ⟨z,he.trans (mul_comm _ _)⟩
theorem fits_ne {R v : ℕ} {d : ℤ} (hf : fits R v d) (hv : 0 < v) : d ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := hf
  exact mul_ne_zero (shift_mem.mp hz).1 (Int.natCast_ne_zero.mpr hv.ne')
variable (f : Frame)
def narrow (Q : ℝ) (R v m n : ℕ) :=
  if fits R v (f.delta m n) then ∑ g ∈ shortDiv R m, f.piece Q v m n g else 0
def short (Q : ℝ) (R m n : ℕ) :=
  ∑ v ∈ f.s.box f.L Q, f.narrow Q R v m n
theorem narrow_eq {v : ℕ} (hv : 0 < v) (Q : ℝ) (R m n : ℕ) :
    f.narrow Q R v m n = ∑ z ∈ shifts R, ∑ g ∈ shortDiv R m,
      if f.delta m n = z*v then f.piece Q v m n g else 0 := by
  rw [narrow]
  split
  · next he =>
      obtain ⟨z,hz,hd⟩ := he
      rw [sum_eq_single_of_mem z hz]
      · simp only [ite_eq_left hd]
      intro k _ hk
      have hn : f.delta m n ≠ k*v :=
        fun he => hk (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hv.ne') (he.symm.trans hd))
      simp only [ite_eq_right hn,sum_const_zero]
  next hn =>
    symm
    apply sum_eq_zero
    intro z hz
    exact sum_eq_zero (fun _ _ => ite_eq_right (fun h => hn ⟨z,hz,h⟩))
variable {f} {B Q : ℝ}
theorem Scale.short_eq (h : f.Scale B Q) (R m n : ℕ) :
    f.short Q R m n = ∑ z ∈ shifts R, ∑ g ∈ shortDiv R m,
      mu g * (conj (AP.basic f.data m) * f.strip Q z m g n) := by
  unfold short
  have he (v : ℕ) (hv : v ∈ f.s.box f.L Q) :=
    f.narrow_eq ((h.valid.mem_box h.L_pos.le h.Q_pos).mp hv).1 Q R m n
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [h.strip_eq (shift_mem.mp hz).1,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [piece,mul_ite,mul_zero]
def cut (f : Frame) (Q : ℝ) (R F : ℕ) :=
  ∑ m ∈ range F, ∑ n ∈ range F, f.short Q R m n
theorem Scale.cut_eq (h : f.Scale B Q) (R F : ℕ) :
    f.cut Q R F = ∑ m ∈ range F, ∑ z ∈ shifts R, ∑ g ∈ shortDiv R m,
      mu g * (conj (AP.basic f.data m) * ∑ n ∈ range F, f.strip Q z m g n) := by
  unfold cut
  simp_rw [h.short_eq]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  simp only [mul_sum]
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Prices
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset Filter
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def ε : ℝ := 1/1000000
def ρ : ℝ := 1/2000
theorem ε_pos : 0 < ε := by norm_num [ε]
theorem ρ_pos : 0 < ρ := by norm_num [ρ]
lemma decay_fin {α : ℝ} (ha : 0 < α) (S : Finset ℕ) :
    ∑ n ∈ S, Band.decay α n ≤ Band.decayCost α :=
  (decay_sum ha).sum_le_tsum _ (fun _ _ => decay_nn _ _)
structure Prices (m₀ : Datum) (B : ℝ) : Prop where
  tall : 1000000 ≤ B
  divisor : ∀ n : ℕ, tauD n ≤ B * (n:ℝ)^ε
  ap : AP.APBound m₀ B
  sum : Band.decayCost ε ≤ B
  term : ∀ p : Bool, ∀ x t : ℝ, ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ‖terms m₀ (arch m₀ p) x t n‖ ≤ B * dualLength x t ^ δ * (n:ℝ)^(2*ε-1/2-δ)
theorem prices_eventually (m₀ : Datum) : ∀ᶠ B : ℝ in atTop, Prices m₀ B := by
  obtain ⟨C,_,hC⟩ := div_price ε_pos
  obtain ⟨D,_,hD⟩ := AP.power_progression m₀
  obtain ⟨E,_,hE⟩ := terms_price m₀ (arch_bound m₀ false) ε_pos
  obtain ⟨F,_,hF⟩ := terms_price m₀ (arch_bound m₀ true) ε_pos
  filter_upwards [eventually_ge_atTop 1000000,eventually_ge_atTop C,eventually_ge_atTop D,
    eventually_ge_atTop (Band.decayCost ε),eventually_ge_atTop E,eventually_ge_atTop F]
    with B hb hc hd hs he hf
  refine ⟨hb,fun n => (hC n).trans ?_,fun q r hq hr N => (hD q r hq hr N).trans ?_,hs,?_⟩
  · exact mul_le_mul_of_nonneg_right hc (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
  intro p x t n hn δ hδ hδ'
  have := length_pos x t
  cases p
  · exact (hE x t n hn δ hδ hδ').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))
  exact (hF x t n hn δ hδ hδ').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity))
def price (B M : ℝ) (a : ℕ) (t : ℝ) := B^a * M^t
def radius (f : Frame) := ⌈f.M^ρ⌉₊
def width (f : Frame) := ⌊f.M * f.radius⌋₊ + 1
variable {f : Frame} {B M Q t u : ℝ} {a b : ℕ}
theorem Sized.price_pos (h : f.Sized B) (a : ℕ) (t : ℝ) : 0 < price B f.M a t :=
  mul_pos (pow_pos h.pos _) (Real.rpow_pos_of_pos h.M_pos _)
theorem Sized.price_mono (h : f.Sized B) (ha : a ≤ b) (ht : t ≤ u) :
    price B f.M a t ≤ price B f.M b u :=
  mul_le_mul (pow_le_pow_right₀ h.one ha) (Real.rpow_le_rpow_of_exponent_le h.length ht)
    (Real.rpow_nonneg h.M_pos.le _) (pow_nonneg h.pos.le _)
theorem Sized.price_mul (h : f.Sized B) (a : ℕ) (t : ℝ) (b : ℕ) (u : ℝ) :
    price B f.M a t * price B f.M b u = price B f.M (a+b) (t+u) := by
  rw [price,price,price,pow_add,Real.rpow_add h.M_pos]
  ring
theorem Sized.price_pow (h : f.Sized B) (a : ℕ) (t : ℝ) (k : ℕ) :
    price B f.M a t ^ k = price B f.M (a*k) (t*k) := by
  rw [price,price,mul_pow,pow_mul,Real.rpow_mul h.M_pos.le,Real.rpow_natCast]
theorem Sized.price_small (h : f.Sized B) (a : ℕ) (t : ℝ) (_hu : 0 ≤ u) (hv : u ≤ 1) :
    price B f.M a t ^ u ≤ price B f.M a (t*u) := by
  rw [price,price,Real.mul_rpow (pow_nonneg h.pos.le _) (Real.rpow_nonneg h.M_pos.le _),
    ← Real.rpow_mul h.M_pos.le]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.M_pos.le _)
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h.one) hv).trans_eq (Real.rpow_one _)
theorem price_zero (B M : ℝ) (a : ℕ) : price B M a 0 = B^a := by simp [price]
theorem Sized.radius_lb (h : f.Sized B) : 1 ≤ f.radius := by
  have he := (Real.one_le_rpow h.length ρ_pos.le).trans (Nat.le_ceil (f.M^ρ))
  exact_mod_cast he
theorem Sized.radius_bound (h : f.Sized B) :
    (f.radius:ℝ) ≤ price B f.M 1 ρ := by
  have hp := Real.one_le_rpow h.length ρ_pos.le
  rw [price,pow_one]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by
    linarith only [hp,mul_le_mul_of_nonneg_right h.large (zero_le_one.trans hp)])
theorem Sized.width_bound (h : f.Sized B) :
    (f.width:ℝ) ≤ price B f.M 2 (1+ρ) := by
  have hr : (1:ℝ) ≤ f.radius := by exact_mod_cast h.radius_lb
  have hp := one_le_mul_of_one_le_of_one_le h.length hr
  have he := mul_le_mul_of_nonneg_right h.large (zero_le_one.trans hp)
  rw [width,Nat.cast_add,Nat.cast_one]
  apply le_trans (b := B * (f.M*f.radius))
  · linarith only [hp,he,Nat.floor_le (zero_le_one.trans hp)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.radius_bound h.M_pos.le) h.pos.le).trans_eq
  rw [price,price,Real.rpow_add h.M_pos,Real.rpow_one]
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q : ℝ} {z : ℤ} {m g : ℕ}
theorem Sized.period_pos (h : f.Sized B) (hz : z ∈ shifts f.radius)
    (hg : g ∈ shortDiv f.radius m) : 0 < f.period z g := by
  have := Int.natAbs_pos.mpr (shift_mem.mp hz).1
  have := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
  obtain ⟨_,hr,hb,hi,hl⟩ := h.valid
  unfold period base; positivity
theorem Sized.period_price (h : f.Sized B) (hz : z ∈ shifts f.radius)
    (hg : g ∈ shortDiv f.radius m) :
    (f.period z g : ℝ) ≤ price B f.M 8 (3*ρ) := by
  have hp := h.pos
  have he : (z.natAbs:ℝ) ≤ (f.radius:ℝ)^2 := by exact_mod_cast (shift_mem.mp hz).2
  have hd : (g:ℝ) ≤ f.radius := Nat.cast_le.mpr (mem_filter.mp hg).2
  apply le_trans (b := (f.radius:ℝ)^3 * B^5)
  · rw [period,base]
    push_cast
    apply le_trans (b := (f.radius:ℝ)^2 * (f.radius * (B*B) * (B*B)) * B)
    · gcongr
      · exact h.i
      · exact h.l
      · exact h.b
      · exact h.r
      · exact h.b
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h.radius_bound 3)
    (by positivity : 0 ≤ B^5)).trans_eq
  rw [h.price_pow,price,price,mul_comm (3:ℝ) ρ]
  norm_num
  ring
theorem Sized.width_price (h : f.Sized B) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (f.width:ℝ)^t ≤ price B f.M 2 ((1+ρ)*t) :=
  (Real.rpow_le_rpow (Nat.cast_nonneg _) h.width_bound ht).trans (h.price_small _ _ ht ht')
theorem Sized.log_price (h : f.Sized B) (hp : Prices f.data B) :
    1 + Real.log f.width ≤ price B f.M 3 ((1+ρ)*ε) := by
  have hn : 1 ≤ f.width := Nat.succ_pos _
  have hw : (1:ℝ) ≤ f.width := by exact_mod_cast hn
  have hw' := zero_lt_one.trans_le hw
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hw' ε)
  rw [Real.log_rpow hw'] at hl
  have hu := mul_le_mul_of_nonneg_right hp.tall (Real.rpow_nonneg hw'.le ε)
  apply le_trans (b := B*(f.width:ℝ)^ε)
  · unfold ε at *
    linarith only [hl,hu]
  apply (mul_le_mul_of_nonneg_left (h.width_price ε_pos.le (by norm_num [ε])) h.pos.le).trans_eq
  rw [price,price]
  ring
def stripRate := 12*ρ+(1+ρ)*(AP.rate+ε)
theorem Scale.strip_price (h : f.Scale B Q) (hp : Prices f.data B) (hz : z ∈ shifts f.radius)
    (hg : g ∈ shortDiv f.radius m) :
    ‖∑ n ∈ range f.width, f.strip Q z m g n‖ ≤ price B f.M 49 stripRate := by
  have hb := h.pos
  have hv := h.line_var (f.line_mono Q z m) m f.width
  have he := h.period_price hz hg
  have hh := h.width_price AP.rate_pos.le (by norm_num [AP.rate] : AP.rate ≤ 1)
  have hq := h.period_pos hz hg
  apply (AP.weighted_sum f.data hp.ap hb.le hq (mask_period (shift_mem.mp hz).1 f m g)
    (f.mask_norm z m g) (fun n => f.clip (f.line Q z m n) m n) f.width).trans
  rw [mul_one]
  have hl := h.log_price hp
  have ha := mul_le_mul_of_nonneg_left hl (pow_nonneg hb.le 11)
  apply (mul_le_mul_of_nonneg_left (hv.trans ha) (by positivity :
    0 ≤ B * (f.period z g:ℝ)^4 * (f.width:ℝ)^AP.rate)).trans
  apply le_trans (b := B * price B f.M 8 (3*ρ)^4 * price B f.M 2 ((1+ρ)*AP.rate) *
    (B^11 * price B f.M 3 ((1+ρ)*ε)))
  · have := h.price_pos 8 (3*ρ)
    have := h.price_pos 2 ((1+ρ)*AP.rate)
    have := h.price_pos 3 ((1+ρ)*ε)
    gcongr
  rw [h.toSized.price_pow,price,price,price,price]
  rw [show stripRate = 3*ρ*(4:ℕ)+(1+ρ)*AP.rate+(1+ρ)*ε from by unfold stripRate; push_cast; ring,
    Real.rpow_add h.M_pos,Real.rpow_add h.M_pos]
  norm_num
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B : ℝ} {m n : ℕ}
theorem shifts_count (R : ℕ) : (shifts R).card = 2*R^2 := by
  have hp : 0 ≤ (R:ℤ)^2 := sq_nonneg _
  have he : 0 ∈ Icc (-(R:ℤ)^2) ((R:ℤ)^2) := mem_Icc.mpr ⟨neg_nonpos.mpr hp,hp⟩
  rw [shifts,card_erase_of_mem he,Int.card_Icc,← Nat.cast_pow]
  omega
theorem Sized.shift_price (h : f.Sized B) :
    ((shifts f.radius).card:ℝ) ≤ price B f.M 3 (2*ρ) := by
  rw [shifts_count,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply (mul_le_mul h.large (pow_le_pow_left₀ (Nat.cast_nonneg _) h.radius_bound 2)
    (by positivity) h.pos.le).trans_eq
  rw [h.price_pow,price,price,mul_comm (2:ℝ) ρ]
  norm_num
  ring
theorem Prices.basic {m₀ : Datum} (hp : Prices m₀ B) (hn : 0 < n) :
    ‖AP.basic m₀ n‖ ≤ B^2 * (n:ℝ)^(2*ε-1/2) := by
  have ht : 0 < (n:ℝ) := by positivity
  rw [AP.basic,norm_mul,norm_raw hn]
  apply (mul_le_mul_of_nonneg_right ((coeff_bound m₀ n).trans
    (pow_le_pow_left₀ (tauD_nn n) (hp.divisor n) 2)) (by positivity :
      0 ≤ (n:ℝ)^(-(1/2):ℝ))).trans_eq
  rw [Real.rpow_sub ht,mul_comm (2:ℝ) ε,Real.rpow_mul ht.le,Real.rpow_two,
    Real.rpow_neg ht.le]
  ring
def rowRate := (1+ρ)*(1/2+4*ε)
theorem Sized.row_price (h : f.Sized B) (hp : Prices f.data B) (hm : m ∈ range f.width) :
    ((shortDiv f.radius m).card:ℝ) * ‖AP.basic f.data m‖ ≤
      price B f.M 5 rowRate * Band.decay ε m := by
  have hb := h.pos
  have hr := h.price_pos 5 rowRate
  rcases Nat.eq_zero_or_pos m with he|he
  · rw [he,basic_zero,norm_zero,mul_zero]
    exact mul_nonneg hr.le (decay_nn _ _)
  have hm' : 0 < (m:ℝ) := by positivity
  have hc : ((shortDiv f.radius m).card:ℝ) ≤ tauD m := Nat.cast_le.mpr (card_filter_le _ _)
  have hh : (m:ℝ)^(1/2+4*ε) ≤ price B f.M 2 rowRate :=
    (Real.rpow_le_rpow hm'.le (Nat.cast_le.mpr (mem_range.mp hm).le)
      (by norm_num [ε] : (0:ℝ) ≤ 1/2+4*ε)).trans
      (h.width_price (by norm_num [ε]) (by norm_num [ε]))
  apply (mul_le_mul (hc.trans (hp.divisor m)) (hp.basic he) (norm_nonneg _) (by positivity)).trans
  apply le_trans (b := B^3 * (m:ℝ)^(1/2+4*ε) * Band.decay ε m)
  · rw [Band.decay,mul_assoc (B^3),← Real.rpow_add hm',
      mul_mul_mul_comm,← Real.rpow_add hm',show ε+(2*ε-1/2)=1/2+4*ε+(-1-ε) by ring]
    exact le_of_eq (by ring)
  apply mul_le_mul_of_nonneg_right _ (decay_nn _ _)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B^3)).trans_eq
  rw [price,price]
  ring
theorem Sized.row_total (h : f.Sized B) (hp : Prices f.data B) :
    ∑ m ∈ range f.width, ((shortDiv f.radius m).card:ℝ) * ‖AP.basic f.data m‖ ≤
      price B f.M 6 rowRate := by
  apply (sum_le_sum (fun _ hm => h.row_price hp hm)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ((decay_fin ε_pos _).trans hp.sum)
    (h.price_pos 5 rowRate).le).trans_eq
  rw [price,price]
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped ComplexConjugate
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q : ℝ}
theorem Scale.cut_price (h : f.Scale B Q) (hp : Prices f.data B) :
    ‖f.cut Q f.radius f.width‖ ≤ price B f.M 58 (99/100) := by
  let T := price B f.M 49 stripRate
  have ht : 0 < T := h.price_pos _ _
  rw [h.cut_eq]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ m ∈ range f.width,
    ((shifts f.radius).card:ℝ) * (((shortDiv f.radius m).card:ℝ) * ‖AP.basic f.data m‖) * T)
  · apply sum_le_sum
    intro m _
    apply (norm_sum_le _ _).trans
    rw [mul_assoc ((shifts f.radius).card:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    apply (norm_sum_le _ _).trans
    rw [mul_assoc ((shortDiv f.radius m).card:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro g hg
    rw [norm_mul,norm_mul,norm_conj]
    apply (mul_le_of_le_one_left (by positivity) (mu_small _)).trans
    exact mul_le_mul_of_nonneg_left (h.strip_price hp hz hg) (norm_nonneg _)
  rw [← sum_mul,← mul_sum]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h.shift_price (h.row_total hp)
    (sum_nonneg (fun _ _ => by positivity)) (h.price_pos _ _).le) ht.le).trans
  unfold T
  rw [h.price_mul,h.price_mul]
  exact h.price_mono (by decide) (by norm_num [rowRate,stripRate,ε,ρ,AP.rate])
def main (f : Frame) (Q : ℝ) := f.cut Q f.radius f.width
theorem Scale.scaled_price (h : f.Scale B Q) (a : ℕ) (t : ℝ) :
    price B f.M a t ≤ Q * price B f.M (a+1) (t-1) := by
  have hp := h.price_pos a (t-1)
  apply le_trans (b := f.M * price B f.M a (t-1))
  · rw [price,price,mul_left_comm,mul_comm f.M,← Real.rpow_add_one h.M_pos.ne',sub_add_cancel]
  apply (mul_le_mul_of_nonneg_right h.ratio hp.le).trans_eq
  rw [price,price,pow_succ]
  ring
theorem Scale.main_price (h : f.Scale B Q) (hp : Prices f.data B) :
    ‖f.main Q‖ ≤ Q * price B f.M 59 (-1/100) := by
  rw [show (-1/100:ℝ)=99/100-1 by norm_num]
  exact (h.cut_price hp).trans (h.scaled_price 58 _)
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Amp
section
namespace GLPrime.Eisen.Quartic.Dual
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed Finset
open scoped Classical ComplexConjugate
noncomputable section
theorem amp_norm (ω y : ℝ) : ‖amp ω y‖ = y^2 := by
  rw [amp,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,sq_abs,wave_norm,mul_one]
end
end GLPrime.Eisen.Quartic.Dual
end

-- Dual.Weights
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B y t δ : ℝ} {j m n : ℕ}
theorem Sized.focal_bound (h : f.Sized B) (hy : 0 < y) (hy' : y ≤ f.L)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ B) :
    Real.exp (focal f.s j f.M y) ≤ B^5 * f.M := by
  have hd : (1:ℝ) ≤ f.s.d := by exact_mod_cast h.valid.1
  have hr : (1:ℝ) ≤ f.s.r := by exact_mod_cast h.valid.2.1
  have he := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd hr)
  have hb := h.pos
  have hd' := zero_lt_one.trans_le hd
  apply le_trans (b := Real.exp (Real.log f.M + 3*Real.log y + Real.log ((f.s.d:ℝ)*j)))
  · rw [Real.exp_le_exp]
    unfold focal
    linarith only [he]
  rw [Real.exp_add,Real.exp_add,Real.exp_log h.M_pos,Real.exp_log (by positivity :
    0 < (f.s.d:ℝ)*j),show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hy]
  apply le_trans (b := f.M*B^3*(B*B))
  · have := hy'.trans h.high
    have := h.M_pos
    gcongr
    exact h.d
  exact le_of_eq (by ring)
theorem Sized.dual_bound (h : f.Sized B) (hy : 0 < y) (hy' : y ≤ f.L)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ B) (ht : 1+|t| ≤ B) :
    dualLength (focal f.s j f.M y) (-t) ≤ price B f.M 8 1 := by
  rw [dualLength,abs_neg,price,Real.rpow_one]
  have := h.pos
  have := h.M_pos
  apply (mul_le_mul (h.focal_bound hy hy' hj hj') (pow_le_pow_left₀ (by positivity) ht 3)
    (by positivity) (by positivity)).trans_eq
  ring
theorem Sized.term_bound (h : f.Sized B) (p : Bool) (hp : Prices f.data B) (hy : 0 < y) (hy' : y ≤ f.L)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ B) (ht : 1+|t| ≤ B) (hn : 0 < n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ‖dualTerm f.data f.s p j f.M y t n‖ ≤ price B f.M 9 δ * (n:ℝ)^(2*ε-1/2-δ) := by
  have hh := (Real.rpow_le_rpow (length_pos _ _).le
    (h.dual_bound hy hy' hj hj' ht) hδ).trans (h.price_small _ _ hδ hδ')
  rw [one_mul] at hh
  apply (hp.term p _ _ n hn _ hδ hδ').trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hh h.pos.le).trans_eq
  rw [price,price]
  ring
def massRate := 1/2 + 6*ε
def weight (m n : ℕ) := Band.decay (4*ε) m * Band.decay (4*ε) n
theorem weight_nn (m n : ℕ) : 0 ≤ weight m n := mul_nonneg (decay_nn _ _) (decay_nn _ _)
theorem Sized.source_bound (h : f.Sized B) (hp : Prices f.data B) (hy : 0 < y) (hy' : y ≤ f.L)
    (hm : 0 < m) (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (hb : 0 ≤ b) (hb' : b ≤ 1/4) :
    ‖f.source y (m,n)‖ ≤ price B f.M 18 (2*massRate) * weight m n *
      ((f.M/m)^a * (f.M/n)^b) := by
  rw [source,product,norm_mul,norm_conj]
  have hl : 0 < massRate := by norm_num [massRate,ε]
  have hu : massRate ≤ 3/4 := by norm_num [massRate,ε]
  have hm' : 0 < (m:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  apply (mul_le_mul
    (h.term_bound f.p hp hy hy' h.valid.2.2.2.1 h.i h.t hm (add_nonneg hl.le ha)
      (show massRate+a ≤ 1 by linarith only [hu,ha']))
    (h.term_bound f.p' hp hy hy' h.valid.2.2.2.2 h.l h.u hn (add_nonneg hl.le hb)
      (show massRate+b ≤ 1 by linarith only [hu,hb']))
    (norm_nonneg _) (mul_nonneg (h.price_pos _ _).le (by positivity))).trans_eq
  have eq (c : ℝ) : 2*ε-1/2-(massRate+c) = -1-4*ε-c := by unfold massRate; ring
  rw [eq,eq,weight,Band.decay,Band.decay,Real.rpow_sub hm',Real.rpow_sub hn',
    Real.div_rpow h.M_pos.le hm'.le,Real.div_rpow h.M_pos.le hn'.le,price,price,price,
    Real.rpow_add h.M_pos,Real.rpow_add h.M_pos,two_mul,Real.rpow_add h.M_pos]
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q : ℝ} {m n v : ℕ}
theorem delta_abs (f : Frame) (m n : ℕ) :
    (f.delta m n).natAbs ≤ f.s.l*m + f.s.i*n := by
  apply le_trans (Int.natAbs_sub_le _ _)
  simp only [Int.natAbs_natCast,Int.natAbs_mul,show (sign f.neg).natAbs=1 from by
    cases f.neg <;> simp [sign],one_mul]
  exact le_rfl
theorem Sized.lt_width (h : f.Sized B) (m : ℕ) :
    m < f.width ↔ (m:ℝ) ≤ f.M*f.radius := by
  rw [width,Nat.lt_succ_iff,Nat.le_floor_iff]
  exact mul_nonneg h.M_pos.le (Nat.cast_nonneg _)
theorem Sized.large_shift (h : f.Sized B) (hm : m < f.width) (hn : n < f.width)
    (hd : f.delta m n ≠ 0) (hv : (v:ℤ) ∣ f.delta m n)
    (hf : ¬ fits f.radius v (f.delta m n)) :
    (v:ℝ) * f.M^ρ ≤ B^2 * f.M := by
  obtain ⟨z,hz⟩ := hv
  have hz' : f.delta m n = z*v := hz.trans (mul_comm _ _)
  have ht : f.radius^2 < z.natAbs := by
    by_contra! hle
    have hu : z ≠ 0 := by intro h; simp [hz,h] at hd
    exact hf ⟨z,shift_mem.mpr ⟨hu,hle⟩,hz'⟩
  have he := delta_abs f m n
  rw [hz,Int.natAbs_mul,Int.natAbs_natCast] at he
  have hd' : (v:ℝ)*f.radius^2 ≤ (f.s.l:ℝ)*m + (f.s.i:ℝ)*n := by
    exact_mod_cast (Nat.mul_le_mul_left v ht.le).trans he
  have hr : (0:ℝ) < f.radius := by exact_mod_cast h.radius_lb
  have hb := h.pos
  have hM := h.M_pos
  apply (mul_le_mul_of_nonneg_left (Nat.le_ceil (f.M^ρ)) (Nat.cast_nonneg v)).trans
  apply le_of_mul_le_mul_right _ hr
  change (v:ℝ)*f.radius*f.radius ≤ _
  rw [mul_assoc (v:ℝ),← sq]
  apply hd'.trans
  have he' := add_le_add
    (mul_le_mul h.l ((h.lt_width _).mp hm) (Nat.cast_nonneg _) hb.le)
    (mul_le_mul h.i ((h.lt_width _).mp hn) (Nat.cast_nonneg _) hb.le)
  apply he'.trans
  linarith only [mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ B*f.M*f.radius)]
theorem Scale.small_y (h : f.Scale B Q) (hm : m < f.width) (hn : n < f.width)
    (hd : f.delta m n ≠ 0) (hv : (v:ℤ) ∣ f.delta m n)
    (hf : ¬ fits f.radius v (f.delta m n)) :
    f.s.pt Q v ≤ price B f.M 6 (-ρ) := by
  have h₁ := h.large_shift hm hn hd hv hf
  have hb := h.pos
  have hq := h.Q_pos
  have hM := h.M_pos
  rw [Slot.pt,price,Real.rpow_neg hM.le,← div_eq_mul_inv,div_le_div_iff₀ hq (by positivity),
    mul_assoc]
  apply (mul_le_mul h.step h₁ (by positivity) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.ratio (by positivity : 0 ≤ B^2))
    (by positivity : 0 ≤ B^3)).trans_eq
  ring
theorem Sized.large_index (h : f.Sized B) (hn : f.width ≤ n) :
    (f.M/n)^(1/4:ℝ) ≤ f.M^(-ρ/4) := by
  have ht : f.M * f.M^ρ ≤ n :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) h.M_pos.le).trans
      (le_of_not_ge (mt (h.lt_width n).mpr (not_lt_of_ge hn)))
  have hM := h.M_pos
  have he : f.M/n ≤ f.M^(-ρ) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (show 0 < f.width from Nat.succ_pos _) hn)
    rw [Real.rpow_neg hM.le,div_le_iff₀ hn',le_inv_mul_iff₀ (by positivity),
      mul_comm]
    exact ht
  apply (Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def inner (f : Frame) (m n v : ℕ) :=
  m < f.width ∧ n < f.width ∧ fits f.radius v (f.delta m n)
def missRate := 2*massRate + (-ρ/4)
variable {f : Frame} {B Q y : ℝ} {m n v : ℕ}
theorem Sized.model_bound (h : f.Sized B) (hp : Prices f.data B) (hy : 0 < y) (hy' : y ≤ f.L)
    (hm : 0 < m) (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (hb : 0 ≤ b) (hb' : b ≤ 1/4) :
    ‖f.model y (m,n)‖ ≤ price B f.M 20 (2*massRate) * weight m n *
      ((f.M/m)^a * (f.M/n)^b) := by
  have ht := h.source_bound hp hy hy' hm hn ha ha' hb hb'
  rw [model,norm_mul,amp_norm]
  apply (mul_le_mul (pow_le_pow_left₀ hy.le (hy'.trans h.high) 2) ht
    (norm_nonneg _) (sq_nonneg B)).trans_eq
  rw [price,price]
  ring
theorem Sized.model_all (h : f.Sized B) (hp : Prices f.data B) (hy : 0 < y) (hy' : y ≤ f.L)
    (m n : ℕ) :
    ‖f.model y (m,n)‖ ≤ price B f.M 20 (2*massRate) * weight m n := by
  by_cases he : m = 0 ∨ n = 0
  · rw [model_zero _ _ _ _ he,norm_zero]
    exact mul_nonneg (h.price_pos _ _).le (weight_nn _ _)
  push Not at he
  simpa only [Real.rpow_zero,mul_one] using h.model_bound hp hy hy'
    (Nat.pos_of_ne_zero he.1) (Nat.pos_of_ne_zero he.2) le_rfl (by norm_num) le_rfl (by norm_num)
theorem Sized.model_far (h : f.Sized B) (hp : Prices f.data B) (hy : 0 < y) (hy' : y ≤ f.L)
    (hm : 0 < m) (hn : 0 < n) (he : f.width ≤ m ∨ f.width ≤ n) :
    ‖f.model y (m,n)‖ ≤ price B f.M 20 missRate * weight m n := by
  apply le_trans (b := price B f.M 20 (2*massRate) * weight m n * f.M^(-ρ/4))
  · have hp' := mul_nonneg (h.price_pos 20 (2*massRate)).le (weight_nn m n)
    rcases he with he|he
    · have hh := h.model_bound hp hy hy' hm hn (by norm_num) (le_rfl : (1:ℝ)/4 ≤ 1/4)
        le_rfl (by norm_num)
      rw [Real.rpow_zero,mul_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (h.large_index he) hp')
    have hh := h.model_bound hp hy hy' hm hn le_rfl (by norm_num)
      (by norm_num) (le_rfl : (1:ℝ)/4 ≤ 1/4)
    rw [Real.rpow_zero,one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (h.large_index he) hp')
  rw [price,price,missRate,Real.rpow_add h.M_pos]
  exact le_of_eq (by ring)
theorem Scale.model_tail (h : f.Scale B Q) (hp : Prices f.data B) (hv : v ∈ f.s.box f.L Q)
    (hm : 0 < m) (hn : 0 < n) (hd : f.delta m n ≠ 0) (hdv : (v:ℤ) ∣ f.delta m n)
    (he : ¬ f.inner m n v) :
    ‖f.model (f.s.pt Q v) (m,n)‖ ≤ price B f.M 30 missRate * weight m n := by
  obtain ⟨hv',hy'⟩ := (h.valid.mem_box h.L_pos.le h.Q_pos).mp hv
  have hy := h.valid.pt_pos h.Q_pos hv'
  by_cases ht : f.width ≤ m ∨ f.width ≤ n
  · exact (h.model_far hp hy hy' hm hn ht).trans
      (mul_le_mul_of_nonneg_right (h.price_mono (by decide) le_rfl) (weight_nn _ _))
  push Not at ht
  have hs := h.small_y ht.1 ht.2 hd hdv (fun hi => he ⟨ht.1,ht.2,hi⟩)
  have hu := h.source_bound hp hy hy' hm hn le_rfl (by norm_num) le_rfl (by norm_num)
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one] at hu
  rw [model,norm_mul,amp_norm]
  apply (mul_le_mul (pow_le_pow_left₀ hy.le hs 2) hu (norm_nonneg _) (sq_nonneg _)).trans
  rw [← mul_assoc,h.price_pow,h.price_mul]
  exact mul_le_mul_of_nonneg_right
    (h.price_mono le_rfl (by norm_num [missRate,ρ,massRate,ε])) (weight_nn _ _)
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Errors
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped Classical
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def extra (R m n : ℕ) := ∑ g ∈ m.divisors with ¬ g ≤ R, if g ∣ n then (1:ℝ) else 0
theorem extra_nn (R m n : ℕ) : 0 ≤ extra R m n := sum_nonneg (fun _ _ => by split <;> simp)
def outer (f : Frame) (Q : ℝ) (v m n : ℕ) :=
  if f.delta m n = 0 then 0 else f.cell Q v (m,n)
def entry (f : Frame) (Q : ℝ) (v m n : ℕ) :=
  if f.inner m n v then ∑ g ∈ shortDiv f.radius m, f.piece Q v m n g else 0
variable {f : Frame} {B Q : ℝ} {m n v : ℕ}
theorem cell_price (f : Frame) (Q : ℝ) (v m n : ℕ) :
    ‖f.cell Q v (m,n)‖ ≤ ‖f.model (f.s.pt Q v) (m,n)‖ := by
  rw [cell]
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (f.ink_norm _ _ _)
  exact norm_zero.trans_le (norm_nonneg _)
theorem entry_miss (hv : 0 < v) (he : f.inner m n v) (Q : ℝ) :
    ‖f.outer Q v m n - f.entry Q v m n‖ ≤
    extra f.radius m n * ‖f.model (f.s.pt Q v) (m,n)‖ := by
  have hd := fits_ne he.2.2 hv
  have hdv := fits_dvd he.2.2
  rw [outer,ite_eq_right hd,entry,ite_eq_left he,cell_expand hdv,shortDiv,
    ← sum_filter_add_sum_filter_not m.divisors (· ≤ f.radius),add_sub_cancel_left,extra,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro g hg
  rw [piece]
  split
  · rw [one_mul,norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (mu_small _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (f.factor_norm _ _ _ _ _))
  next hh =>
    have hu : ¬ f.admissible m n g v := fun ha =>
      hh (ha.common (Nat.dvd_of_mem_divisors (mem_filter.mp hg).1) hdv)
    rw [factor,ite_eq_right hu,zero_mul,mul_zero,norm_zero,zero_mul]
theorem entry_zero (f : Frame) (Q : ℝ) (hv : 0 < v) (m n : ℕ)
    (he : m = 0 ∨ n = 0 ∨ f.delta m n = 0 ∨ ¬ (v:ℤ) ∣ f.delta m n) :
    f.outer Q v m n - f.entry Q v m n = 0 := by
  rcases he with he|he|he|he
  · simp [outer,entry,piece,cell,model_zero f _ _ _ (Or.inl he)]
  · simp [outer,entry,piece,cell,model_zero f _ _ _ (Or.inr he)]
  · have hn : ¬ f.inner m n v := fun hi => fits_ne hi.2.2 hv he
    rw [outer,ite_eq_left he,entry,ite_eq_right hn,sub_self]
  have hn : ¬ f.inner m n v := fun hi => he (fits_dvd hi.2.2)
  have ha : ¬ active f.s f.neg v (m,n) := fun hi => he hi.2.2.2
  simp [outer,cell,ha,entry,hn]
def penalty (f : Frame) (B : ℝ) (m n : ℕ) :=
  price B f.M 30 missRate + extra f.radius m n * price B f.M 20 (2*massRate)
theorem Sized.penalty_nn (h : f.Sized B) (m n : ℕ) :
    0 ≤ f.penalty B m n := add_nonneg (h.price_pos _ _).le (mul_nonneg (extra_nn _ _ _) (h.price_pos _ _).le)
theorem Scale.entry_bound (h : f.Scale B Q) (hp : Prices f.data B) (hv : v ∈ f.s.box f.L Q)
    (m n : ℕ) :
    ‖f.outer Q v m n - f.entry Q v m n‖ ≤ f.penalty B m n * weight m n := by
  obtain ⟨hv',hy'⟩ := (h.valid.mem_box h.L_pos.le h.Q_pos).mp hv
  by_cases he : m = 0 ∨ n = 0 ∨ f.delta m n = 0 ∨ ¬ (v:ℤ) ∣ f.delta m n
  · rw [f.entry_zero Q hv' m n he,norm_zero]
    exact mul_nonneg (h.penalty_nn _ _) (weight_nn _ _)
  push Not at he
  obtain ⟨hm,hn,hd,hdv⟩ := he
  rw [penalty,add_mul]
  by_cases ht : f.inner m n v
  · apply le_add_of_nonneg_of_le (by exact mul_nonneg (h.price_pos _ _).le (weight_nn _ _))
    rw [mul_assoc]
    exact (entry_miss hv' ht Q).trans (mul_le_mul_of_nonneg_left
      (h.model_all hp (h.valid.pt_pos h.Q_pos hv') hy' m n) (extra_nn _ _ _))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (extra_nn _ _ _) (h.price_pos _ _).le)
    (weight_nn _ _))
  rw [outer,ite_eq_right hd,entry,ite_eq_right ht,sub_zero]
  exact (f.cell_price _ _ _ _).trans (h.model_tail hp hv
    (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hd hdv ht)
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B : ℝ} {m n g : ℕ}
theorem decay_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    Band.decay b n ≤ Band.decay a n := by
  unfold Band.decay
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [Nat.cast_zero,Real.zero_rpow (by linarith : -1-b ≠ 0),
      Real.zero_rpow (by linarith : -1-a ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
theorem Prices.sum_decay {m₀ : Datum} (hp : Prices m₀ B) {a : ℝ} (ha : ε ≤ a) (S : Finset ℕ) :
    ∑ n ∈ S, Band.decay a n ≤ B :=
  (sum_le_sum (fun n _ => decay_le ε_pos ha n)).trans ((decay_fin ε_pos S).trans hp.sum)
theorem decay_mul (a : ℝ) (m n : ℕ) :
    Band.decay a (m*n) = Band.decay a m * Band.decay a n := by
  rw [Band.decay,Band.decay,Band.decay,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
theorem sum_multiples (hp : Prices f.data B) {a : ℝ} (ha : ε ≤ a) (g : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S with g ∣ n, Band.decay a n ≤ Band.decay a g * B := by
  let T := S.filter (g ∣ ·)
  have hi : Set.InjOn (fun n => n/g) T := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact (Nat.mul_div_cancel' hx').symm.trans
      ((congrArg (g * ·) he).trans (Nat.mul_div_cancel' hy'))
  apply le_trans (b := Band.decay a g * ∑ k ∈ T.image (· / g), Band.decay a k)
  · rw [sum_image hi,mul_sum]
    exact le_of_eq (sum_congr rfl (fun n hn => by
      rw [← decay_mul,Nat.mul_div_cancel' (mem_filter.mp hn).2]))
  exact mul_le_mul_of_nonneg_left (hp.sum_decay ha _) (decay_nn _ _)
theorem Sized.large_div (h : f.Sized B) (hg : f.radius < g) :
    Band.decay (3*ε) g ≤ f.M^(-ρ) := by
  have ht := (Nat.le_ceil (f.M^ρ)).trans (Nat.cast_le.mpr hg.le)
  have hm := Real.rpow_pos_of_pos h.M_pos ρ
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast (h.radius_lb.trans hg.le)
  apply (Real.rpow_le_rpow_of_exponent_le hg'
    (show -1-3*ε ≤ -1 from by norm_num [ε])).trans
  rw [Real.rpow_neg (zero_le_one.trans hg'),Real.rpow_one,Real.rpow_neg h.M_pos.le]
  exact (inv_anti₀ hm ht)
theorem Sized.extra_sum (h : f.Sized B) (hp : Prices f.data B) (m : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, extra f.radius m n * Band.decay (3*ε) n ≤
      price B f.M 2 (-ρ) * (m:ℝ)^ε := by
  have hb := h.pos
  have hm := h.M_pos
  let T := m.divisors.filter (fun g => ¬ g ≤ f.radius)
  simp only [extra,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply le_trans (b := ∑ _ ∈ T, f.M^(-ρ)*B)
  · apply sum_le_sum
    intro g hg
    rw [← sum_filter]
    exact (sum_multiples hp (show ε ≤ 3*ε by norm_num [ε]) g S).trans
      (mul_le_mul_of_nonneg_right (h.large_div (lt_of_not_ge (mem_filter.mp hg).2)) hb.le)
  rw [sum_const,nsmul_eq_mul]
  have ht : (T.card:ℝ) ≤ tauD m := Nat.cast_le.mpr (card_filter_le _ _)
  apply (mul_le_mul_of_nonneg_right (ht.trans (hp.divisor m))
    (show 0 ≤ f.M^(-ρ)*B by positivity)).trans_eq
  rw [price]
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped Classical
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable (f : Frame)
def off (Q : ℝ) (a : ℕ × ℕ) := ∑ v ∈ f.s.box f.L Q, f.outer Q v a.1 a.2
def approx (Q : ℝ) (a : ℕ × ℕ) := ∑ v ∈ f.s.box f.L Q, f.entry Q v a.1 a.2
def residual (Q : ℝ) (a : ℕ × ℕ) := f.off Q a - f.approx Q a
theorem off_eq (Q : ℝ) (a : ℕ × ℕ) :
    f.off Q a = if f.delta a.1 a.2 = 0 then 0 else f.sumV Q a := by
  unfold off outer
  split <;> simp [*,sumV]
theorem approx_eq (Q : ℝ) (m n : ℕ) :
    f.approx Q (m,n) =
      if m < f.width ∧ n < f.width then f.short Q f.radius m n else 0 := by
  by_cases hm : m < f.width
  · by_cases hn : n < f.width
    · simp [approx,entry,inner,hm,hn,short,narrow]
    simp [approx,entry,inner,hm,hn]
  simp [approx,entry,inner,hm]
variable {f} {B Q : ℝ} {m n : ℕ}
theorem Sized.delta_div (h : f.Sized B) (hp : Prices f.data B) (hm : 0 < m) (hn : 0 < n) :
    tauD (f.delta m n).natAbs ≤ B^3 * ((m:ℝ)^ε * (n:ℝ)^ε) := by
  have hb := h.pos
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : ((f.delta m n).natAbs:ℝ) ≤ B^2 * ((m:ℝ)*n) := by
    have ht := Nat.cast_le (α:=ℝ) |>.mpr (f.delta_abs m n)
    push_cast at ht
    apply ht.trans
    have h₁ := mul_le_mul h.l (le_mul_of_one_le_right (Nat.cast_nonneg m) hn')
      (Nat.cast_nonneg _) hb.le
    have h₂ := mul_le_mul h.i (le_mul_of_one_le_left (Nat.cast_nonneg n) hm')
      (Nat.cast_nonneg _) hb.le
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ B*m*n)]
  apply (hp.divisor _).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he ε_pos.le) hb.le).trans
  rw [Real.mul_rpow (sq_nonneg _) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h.one (n:=2))
    (by norm_num [ε] : ε ≤ 1)
  rw [Real.rpow_one] at hh
  apply (mul_le_mul_of_nonneg_left hh hb.le).trans_eq
  ring
theorem Scale.residual_div (h : f.Scale B Q) (hp : Prices f.data B) (m n : ℕ) :
    ‖f.residual Q (m,n)‖ ≤
      tauD (f.delta m n).natAbs * (f.penalty B m n * weight m n) := by
  have hn := mul_nonneg (h.penalty_nn m n) (weight_nn m n)
  let T := (f.s.box f.L Q).filter (fun v => v ∈ (f.delta m n).natAbs.divisors)
  rw [residual,off,approx,← sum_sub_distrib]
  apply le_trans (b := ∑ _ ∈ T, f.penalty B m n * weight m n)
  · rw [← sum_subset (filter_subset (fun v => v ∈ (f.delta m n).natAbs.divisors) _)]
    · exact (norm_sum_le _ _).trans (sum_le_sum fun _ hv =>
        h.entry_bound hp (mem_filter.mp hv).1 _ _)
    intro v hv hne
    have he : ¬ (v ∣ (f.delta m n).natAbs ∧ (f.delta m n).natAbs ≠ 0) :=
      fun hh => hne (mem_filter.mpr ⟨hv,Nat.mem_divisors.mpr hh⟩)
    rw [← Int.natCast_dvd,Int.natAbs_ne_zero] at he
    exact f.entry_zero Q ((h.valid.mem_box h.L_pos.le h.Q_pos).mp hv).1 m n
      (by tauto)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hn
  exact Nat.cast_le.mpr (card_le_card (fun _ hv => (mem_filter.mp hv).2))
theorem decay_shift (hm : 0 < m) (k : ℝ) :
    (m:ℝ)^ε * Band.decay ((k+1)*ε) m = Band.decay (k*ε) m := by
  rw [Band.decay,Band.decay,← Real.rpow_add (by positivity : 0 < (m:ℝ))]
  congr 1
  ring
theorem Scale.residual_bound (h : f.Scale B Q) (hp : Prices f.data B) (m n : ℕ) :
    ‖f.residual Q (m,n)‖ ≤ B^3 * f.penalty B m n *
      (Band.decay (3*ε) m * Band.decay (3*ε) n) := by
  have hb := h.pos
  by_cases he : m = 0 ∨ n = 0
  · rw [residual,off,approx,← sum_sub_distrib,sum_eq_zero,norm_zero]
    · exact mul_nonneg (mul_nonneg (by positivity) (h.penalty_nn _ _))
        (mul_nonneg (decay_nn _ _) (decay_nn _ _))
    exact fun v hv => f.entry_zero Q ((h.valid.mem_box h.L_pos.le h.Q_pos).mp hv).1
      m n (by tauto)
  push Not at he
  have hm := Nat.pos_of_ne_zero he.1
  have hn := Nat.pos_of_ne_zero he.2
  apply (h.residual_div hp m n).trans
  apply (mul_le_mul_of_nonneg_right (h.delta_div hp hm hn)
    (mul_nonneg (h.penalty_nn _ _) (weight_nn _ _))).trans_eq
  rw [weight,mul_mul_mul_comm,mul_mul_mul_comm ((m:ℝ)^ε),show (4:ℝ) = 3+1 by norm_num,
    decay_shift hm 3,decay_shift hn 3]
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Off
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q t u : ℝ} {m n a b : ℕ}
theorem Sized.price_double (h : f.Sized B) (a : ℕ) (t : ℝ) :
    price B f.M a t + price B f.M a t ≤ price B f.M (a+1) t := by
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h.large (h.price_pos a t).le).trans_eq
  rw [price,price,pow_succ]
  ring
theorem Sized.penalty_row (h : f.Sized B) (hp : Prices f.data B) (hm : 0 < m) (S : Finset ℕ) :
    ∑ n ∈ S, f.penalty B m n * Band.decay (3*ε) n ≤
      price B f.M 32 missRate * (m:ℝ)^ε := by
  have hb := h.pos
  have hh := hp.sum_decay (show ε ≤ 3*ε by norm_num [ε]) S
  have he : (1:ℝ) ≤ (m:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hm) ε_pos.le
  have h₁ : price B f.M 30 missRate * (∑ n ∈ S, Band.decay (3*ε) n) ≤
      price B f.M 31 missRate * (m:ℝ)^ε := by
    apply le_trans _ (le_mul_of_one_le_right (h.price_pos _ _).le he)
    apply (mul_le_mul_of_nonneg_left hh (h.price_pos _ _).le).trans_eq
    rw [price,price]
    ring
  have h₂ : price B f.M 20 (2*massRate) * (∑ n ∈ S, extra f.radius m n * Band.decay (3*ε) n) ≤
      price B f.M 31 missRate * (m:ℝ)^ε := by
    apply (mul_le_mul_of_nonneg_left (h.extra_sum hp m S) (h.price_pos _ _).le).trans
    rw [← mul_assoc,h.price_mul]
    exact mul_le_mul_of_nonneg_right (h.price_mono (by decide)
      (by norm_num [missRate,massRate,ε,ρ])) (by positivity)
  simp only [penalty,add_mul,sum_add_distrib]
  simp_rw [mul_comm (extra _ _ _) (price _ _ _ _),mul_assoc (price B f.M 20 _),← mul_sum]
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h.price_double 31 _) (by positivity)
theorem Scale.residual_row (h : f.Scale B Q) (hp : Prices f.data B) (m : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, ‖f.residual Q (m,n)‖ ≤ price B f.M 35 missRate * Band.decay ε m := by
  have hb := h.pos
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · have he (n : ℕ) : f.residual Q (0,n) = 0 := by
      rw [residual,off,approx,← sum_sub_distrib]
      exact sum_eq_zero (fun v hv =>
        f.entry_zero Q ((h.valid.mem_box h.L_pos.le h.Q_pos).mp hv).1 0 n (Or.inl rfl))
    simp only [he,norm_zero,sum_const_zero]
    exact mul_nonneg (h.price_pos _ _).le (decay_nn _ _)
  apply (sum_le_sum (fun n _ => h.residual_bound hp m n)).trans
  have he (n : ℕ) : B^3 * f.penalty B m n *
      (Band.decay (3*ε) m * Band.decay (3*ε) n) =
      B^3 * Band.decay (3*ε) m * (f.penalty B m n * Band.decay (3*ε) n) :=
    mul_mul_mul_comm _ _ _ _
  simp_rw [he,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (h.penalty_row hp hm S)
    (mul_nonneg (by positivity) (decay_nn _ _))).trans
  rw [mul_mul_mul_comm,mul_comm (Band.decay (3*ε) m),show (3:ℝ)=2+1 by norm_num,
    decay_shift hm 2]
  apply le_trans (b := price B f.M 35 missRate * Band.decay (2*ε) m)
  · rw [price,price]
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_left (decay_le ε_pos (by norm_num [ε]) _) (h.price_pos _ _).le
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def saving : ℝ := 1/10000
theorem saving_pos : 0 < saving := by norm_num [saving]
variable (f : Frame) (Q : ℝ)
theorem off_sum : Summable (f.off Q) := by
  apply Summable.of_norm_bounded (f.sumV_sum Q).norm
  intro a
  rw [off_eq]
  split
  · rw [norm_zero]
    exact norm_nonneg _
  exact le_rfl
theorem approx_vanish (a : ℕ × ℕ) (ha : a ∉ range f.width ×ˢ range f.width) :
    f.approx Q a = 0 := by
  rw [mem_product,mem_range,mem_range] at ha
  exact (f.approx_eq Q _ _).trans (ite_eq_right ha)
theorem approx_sum : Summable (f.approx Q) := summable_of_ne_finset_zero (f.approx_vanish Q)
theorem approx_value : ∑' a, f.approx Q a = f.main Q := by
  rw [tsum_eq_sum (f.approx_vanish Q),sum_product,main,cut]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  rw [approx_eq,ite_eq_left (And.intro (mem_range.mp hm) (mem_range.mp hn))]
theorem residual_sum : Summable (f.residual Q) := (f.off_sum Q).sub (f.approx_sum Q)
theorem residual_eq : ∑' a, f.residual Q a = (∑' a, f.off Q a) - f.main Q := by
  rw [← approx_value,← (f.off_sum Q).tsum_sub (f.approx_sum Q)]; rfl
variable {f Q} {B : ℝ}
theorem Scale.residual_total (h : f.Scale B Q) (hp : Prices f.data B) :
    ‖∑' a, f.residual Q a‖ ≤ price B f.M 36 missRate := by
  apply (norm_tsum_le_tsum_norm (f.residual_sum Q).norm).trans
  rw [(f.residual_sum Q).norm.tsum_prod]
  apply le_trans (b := ∑' m, price B f.M 35 missRate * Band.decay ε m)
  · exact ((f.residual_sum Q).norm.prod).tsum_le_tsum
      (fun m => ((f.residual_sum Q).norm.prod_factor m).tsum_le_of_sum_le (h.residual_row hp m))
      ((Band.decay_sum ε_pos).mul_left _)
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hp.sum (h.price_pos 35 missRate).le).trans_eq
  rw [price,price]
  ring
theorem Scale.off_bound (h : f.Scale B Q) (hp : Prices f.data B) :
    ‖∑' a, f.off Q a‖ ≤ Q * price B f.M 60 (-saving) := by
  have he := (h.residual_total hp).trans (h.scaled_price _ _)
  rw [f.residual_eq] at he
  have h₁ : ‖(∑' a, f.off Q a) - f.main Q‖ ≤ Q * price B f.M 59 (-saving) :=
    he.trans (mul_le_mul_of_nonneg_left (h.price_mono (by decide)
      (by norm_num [missRate,massRate,saving,ρ,ε])) h.Q_pos.le)
  have h₂ : ‖f.main Q‖ ≤ Q * price B f.M 59 (-saving) :=
    (h.main_price hp).trans (mul_le_mul_of_nonneg_left (h.price_mono le_rfl
      (by norm_num [saving])) h.Q_pos.le)
  apply (norm_le_norm_sub_add _ (f.main Q)).trans
  apply (add_le_add h₁ h₂).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.price_double _ _) h.Q_pos.le
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Compare
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {ι : Type*} {L C A : ℝ} {F : ℝ → ℂ} {x : ι → ℝ} {c : ι → ℂ} {s : Finset ι}
def initial (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ) (y : ℝ) :=
  ∑ i ∈ s, if x i ≤ y then c i else 0
theorem centered_bound (hC : 0 ≤ C) (ha : 0 ≤ A)
    (hf : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → ‖F u - F v‖ ≤ C * (v-u))
    (hinit : ∀ i ∈ s, ‖initial s x c (x i)‖ ≤ A)
    {y : ℝ} (hy : 0 ≤ y) (hl : y ≤ L) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ y) :
    ‖∑ i ∈ s, c i * (F (x i) - F y)‖ ≤ A*C*y := by
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty,norm_zero]; positivity
    obtain ⟨j,hj,hj'⟩ := exists_max_image s x hs
    let t := s.filter (fun i => x i < x j)
    have ht : t ⊂ s := ⟨filter_subset _ _,fun h => (lt_irrefl (x j)) (mem_filter.mp (h hj)).2⟩
    have hm := hx j hj
    have h₀ : ‖∑ i ∈ s, c i‖ ≤ A := by
      have he := hinit j hj
      rw [initial,sum_congr rfl (fun i hi => ite_eq_left (hj' i hi))] at he
      exact he
    have h₁ : ∀ i ∈ t, ‖initial t x c (x i)‖ ≤ A := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      apply le_trans _ (hinit i h₁)
      unfold initial
      rw [sum_subset ht.1]
      intro k hk hk'
      exact ite_eq_right (fun h => hk' (mem_filter.mpr ⟨hk,h.trans_lt h₂⟩))
    have h₂ := ih t ht h₁ hm.1 (hm.2.trans hl)
      (fun i hi => ⟨(hx i (ht.1 hi)).1,(mem_filter.mp hi).2.le⟩)
    have he : ∑ i ∈ s, c i * (F (x i) - F y) =
        (∑ i ∈ t, c i * (F (x i) - F (x j))) + (∑ i ∈ s, c i) * (F (x j) - F y) := by
      rw [sum_subset (f:=fun i => c i * (F (x i) - F (x j))) ht.1,sum_mul,← sum_add_distrib]
      · exact sum_congr rfl fun _ _ => by ring
      intro k hk hk'
      have he : x k = x j := (hj' _ hk).eq_of_not_lt (fun h => hk' (mem_filter.mpr ⟨hk,h⟩))
      simp [he]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add h₂ (mul_le_mul h₀ (hf _ _ hm.1 hm.2 hl) (norm_nonneg _) ha)).trans_eq
    ring
theorem finite_abel (hL : 0 ≤ L) (hC : 0 ≤ C) (ha : 0 ≤ A)
    (hf : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → ‖F u - F v‖ ≤ C * (v-u))
    (hinit : ∀ y, 0 ≤ y → y ≤ L → ‖initial s x c y‖ ≤ A)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ L) :
    ‖∑ i ∈ s, c i * F (x i)‖ ≤ A * (C*L+‖F L‖) := by
  have hs := centered_bound hC ha hf (fun i hi => hinit _ (hx i hi).1 (hx i hi).2)
    hL le_rfl hx
  have ht := hinit L hL le_rfl
  rw [initial,sum_congr rfl (fun i hi => ite_eq_left (hx i hi).2)] at ht
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hs
  apply (norm_le_norm_sub_add _ ((∑ i ∈ s, c i)*F L)).trans
  rw [norm_mul,mul_add,← mul_assoc]
  exact add_le_add hs (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {ι : Type*} {L C A Q P : ℝ} {F : ℝ → ℂ}
  {x z : ι → ℝ} {a b : ι → ℂ} {s t : Finset ι}
theorem finite_compare (hL : 0 ≤ L) (hC : 0 ≤ C) (ha : 0 ≤ A)
    (hf : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → ‖F u - F v‖ ≤ C * (v-u))
    (hinit : ∀ y, 0 ≤ y → y ≤ L →
      ‖initial s x a y / Q - initial t z b y / P‖ ≤ A)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ L) (hz : ∀ i ∈ t, 0 ≤ z i ∧ z i ≤ L) :
    ‖(∑ i ∈ s, a i * F (x i)) / Q - (∑ i ∈ t, b i * F (z i)) / P‖ ≤
      A * (C*L+‖F L‖) := by
  let w := Sum.elim x z
  let c := Sum.elim (fun i => a i / Q) (fun i => -(b i / P))
  have hw : ∀ i ∈ s.disjSum t, 0 ≤ w i ∧ w i ≤ L := by
    rintro (i|i) hi
    · exact hx _ (inl_mem_disjSum.mp hi)
    exact hz _ (inr_mem_disjSum.mp hi)
  have hc : ∀ y, 0 ≤ y → y ≤ L → ‖initial (s.disjSum t) w c y‖ ≤ A := by
    intro y hy hl
    apply le_trans _ (hinit y hy hl)
    simp only [initial,sum_disjSum,w,c,Sum.elim_inl,Sum.elim_inr,sum_div,ite_div,zero_div,
      sub_eq_add_neg,← sum_neg_distrib,neg_ite,neg_zero]
    exact le_rfl
  have he := finite_abel hL hC ha hf hc hw
  simp only [sum_disjSum,w,c,Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,div_mul_eq_mul_div,
    ← sum_div,← sub_eq_add_neg] at he
  exact he
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def periodMean (q : ℕ) (a : ℕ → ℂ) := (∑ j ∈ range q, a j) / q
variable {q : ℕ} {a : ℕ → ℂ} {x Q P : ℝ}
theorem sum_unit (ha : ∀ j, ‖a j‖ ≤ 1) (n : ℕ) : ‖∑ j ∈ range n, a j‖ ≤ n := by
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s:=range n) (fun j _ => ha j))
theorem mean_unit (hq : 0 < q) (ha : ∀ j, ‖a j‖ ≤ 1) :
    ‖periodMean q a‖ ≤ 1 := by
  rw [periodMean,norm_div,norm_natCast,div_le_iff₀ (by positivity),one_mul]
  exact sum_unit ha q
theorem periodic_discrepancy (hq : 0 < q) (hp : AP.Period q a) (ha : ∀ j, ‖a j‖ ≤ 1)
    (n : ℕ) (hn : (n:ℝ) ≤ x) (hn' : x < n+1) :
    ‖(∑ j ∈ range n, a j) - x * periodMean q a‖ ≤ 2*q := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases lt_or_ge n q with ht|ht
    · have ht' : (n:ℝ)+1 ≤ q := by exact_mod_cast ht
      have hx := (Nat.cast_nonneg n).trans hn
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
      apply (add_le_add (sum_unit ha n) (mul_le_of_le_one_right hx (mean_unit hq ha))).trans
      linarith
    have he : ∑ j ∈ range n, a j =
        (∑ j ∈ range q, a j) + ∑ j ∈ range (n-q), a j := by
      conv_lhs => rw [← Nat.add_sub_of_le ht,sum_range_add]
      congr 1
      apply sum_congr rfl
      intro j _
      exact hp (by simp [Nat.ModEq])
    have hm : (q:ℂ)*periodMean q a = ∑ j ∈ range q, a j := by
      rw [periodMean,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    have hi := ih (n-q) (by omega) (x:=x-q) (by rw [Nat.cast_sub ht]; linarith)
      (by rw [Nat.cast_sub ht]; linarith)
    rw [he,← hm]
    rw [ofReal_sub,ofReal_natCast] at hi
    convert hi using 2
    ring
def periodSample (a : ℕ → ℂ) (x Q : ℝ) := (∑ j ∈ range ⌊x*Q⌋₊, a j) / (Q:ℂ)
theorem sample_discrepancy (hq : 0 < q) (hp : AP.Period q a) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hx : 0 ≤ x) (hQ : 0 < Q) :
    ‖periodSample a x Q - x * periodMean q a‖ ≤ 2*q / Q := by
  have hd := periodic_discrepancy hq hp ha _ (Nat.floor_le (mul_nonneg hx hQ.le))
    (Nat.lt_floor_add_one _)
  have hu : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [periodSample,div_sub' hu,show (Q:ℂ)*((x:ℂ)*periodMean q a) = (↑(x*Q):ℂ)*periodMean q a by
    rw [ofReal_mul]; ring,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hQ]
  exact div_le_div_of_nonneg_right hd hQ.le
theorem sample_compare (hq : 0 < q) (hp : AP.Period q a) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hx : 0 ≤ x) (hQ : 0 < Q) (hP : 0 < P) :
    ‖periodSample a x Q - periodSample a x P‖ ≤ 2*q/Q + 2*q/P := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (x*periodMean q a) _).trans
  rw [norm_sub_rev ((x:ℂ)*periodMean q a)]
  exact add_le_add (sample_discrepancy hq hp ha hx hQ) (sample_discrepancy hq hp ha hx hP)
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Grid
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable (f : Frame)
def stride (g : ℕ) (y : ℝ) := y / (f.s.step*g)
def tile (n g j : ℕ) := f.color.val 0 n (g*(j+1))
def marker (n g v : ℕ) := if g ∣ v then f.color.val 0 n v else 0
theorem tile_period (n g : ℕ) : AP.Period (f.s.b*f.s.r) (f.tile n g) := by
  intro i j he
  exact f.color.change 0 (Nat.ModEq.refl _) ((he.add_right 1).mul_left g)
variable {f} {B Q y : ℝ} {g j : ℕ}
theorem Scale.tile_mem (h : f.Scale B Q) (hg : 0 < g) (hy : 0 ≤ y) (hl : y ≤ f.L) :
    j ∈ range ⌊f.stride g y * Q⌋₊ ↔
    g*(j+1) ∈ f.s.box f.L Q ∧ f.s.pt Q (g*(j+1)) ≤ y := by
  have hs := h.valid.step_pos
  have hq := h.Q_pos
  have hp : 0 < g*(j+1) := by positivity
  rw [mem_range,h.valid.mem_box h.L_pos.le h.Q_pos]
  have he : (j+1:ℕ) ≤ ⌊f.stride g y * Q⌋₊ ↔ f.s.pt Q (g*(j+1)) ≤ y := by
    rw [stride,Nat.le_floor_iff (by positivity),div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),Slot.pt,div_le_iff₀ hq,Nat.cast_mul]
    ring_nf
  change (j+1:ℕ) ≤ _ ↔ _
  rw [he]
  exact ⟨fun hv => ⟨⟨hp,hv.trans hl⟩,hv⟩,fun h' => h'.2⟩
theorem Scale.initial_eq (h : f.Scale B Q) (n : ℕ) (hg : 0 < g) (hy : 0 ≤ y) (hl : y ≤ f.L) :
    initial (f.s.box f.L Q) (f.s.pt Q) (f.marker n g) y / (Q:ℂ) =
    periodSample (f.tile n g) (f.stride g y) Q := by
  rw [initial,periodSample]
  congr 1
  simp only [marker,← sum_filter]
  symm
  apply sum_bij (fun j _ => g*(j+1))
  · intro j hj
    exact mem_filter.mpr ⟨mem_filter.mpr ((h.tile_mem hg hy hl).mp hj),dvd_mul_right _ _⟩
  · intro i _ j _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hg he)
  · intro v hv
    obtain ⟨hv,hg'⟩ := mem_filter.mp hv
    obtain ⟨hv,hu⟩ := mem_filter.mp hv
    have hv' := ((h.valid.mem_box h.L_pos.le h.Q_pos).mp hv).1
    obtain ⟨k,rfl⟩ := hg'
    cases k with
    | zero => simp at hv'
    | succ k => exact ⟨k,(h.tile_mem hg hy hl).mpr ⟨hv,hu⟩,rfl⟩
  intro _ _
  rfl
theorem Scale.initial_bound {P : ℝ} (h : f.Scale B Q) (h' : f.Scale B P) (n : ℕ) (hg : 0 < g)
    (hy : 0 ≤ y) (hl : y ≤ f.L) :
    ‖initial (f.s.box f.L Q) (f.s.pt Q) (f.marker n g) y / (Q:ℂ) -
      initial (f.s.box f.L P) (f.s.pt P) (f.marker n g) y / (P:ℂ)‖ ≤
      2*((f.s.b*f.s.r:ℕ):ℝ)/Q + 2*((f.s.b*f.s.r:ℕ):ℝ)/P := by
  rw [h.initial_eq n hg hy hl,h'.initial_eq n hg hy hl]
  exact sample_compare (Nat.mul_pos h.valid.2.2.1 h.valid.2.1) (f.tile_period n g)
    (fun _ => f.color.norm _ _ _) (by unfold stride; positivity) h.Q_pos h'.Q_pos
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def grid (f : Frame) (Q : ℝ) (g m n : ℕ) :=
  ∑ v ∈ f.s.box f.L Q, f.marker n g v * f.surface (f.s.pt Q v) m n
variable {f : Frame} {B Q P : ℝ} {v g : ℕ}
theorem Scale.pt_mem (h : f.Scale B Q) (hv : v ∈ f.s.box f.L Q) :
    0 ≤ f.s.pt Q v ∧ f.s.pt Q v ≤ f.L := by
  have he := (h.valid.mem_box h.L_pos.le h.Q_pos).mp hv
  exact ⟨(h.valid.pt_pos h.Q_pos he.1).le,he.2⟩
theorem Scale.discrepancy (h : f.Scale B Q) :
    2*((f.s.b*f.s.r:ℕ):ℝ)/Q ≤ price B f.M 4 (-1) := by
  have hb := h.pos
  rw [div_le_iff₀ h.Q_pos,mul_comm _ Q,Nat.cast_mul]
  have he := h.scaled_price 3 0
  rw [zero_sub] at he
  apply le_trans _ he
  rw [price_zero]
  apply le_trans (b := B*(B*B))
  · gcongr
    · exact h.large
    · exact h.b
    exact h.r
  exact le_of_eq (by ring)
theorem Sized.surface_cost (h : f.Sized B) (m n : ℕ) :
    B^8*f.L + ‖f.surface f.L m n‖ ≤ B^10 := by
  have hb := h.pos
  have h₁ := mul_le_mul_of_nonneg_left h.high (show 0 ≤ B^8 by positivity)
  have h₂ := (h.surface_bound h.L_pos.le le_rfl m n).trans
    (pow_le_pow_right₀ h.one (by decide : 4 ≤ 9))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.large (show 0 ≤ B^9 by positivity)]
theorem Scale.grid_bound (h : f.Scale B Q) (h' : f.Scale B P) (hg : 0 < g) (m n : ℕ) :
    ‖f.grid Q g m n / Q - f.grid P g m n / P‖ ≤ price B f.M 15 (-1) := by
  have hb := h.pos
  have hq := h.Q_pos
  have hp := h'.Q_pos
  let F := fun y => f.surface y m n
  have hf : ∀ u v, 0 ≤ u → u ≤ v → v ≤ f.L → ‖F u - F v‖ ≤ B^8*(v-u) := by
    intro u v hu huv hv
    simpa only [F,abs_of_nonpos (sub_nonpos.mpr huv),neg_sub]
      using h.surface_change_le m n hu huv hv
  apply (finite_compare h.L_pos.le (by positivity) (by positivity) hf
    (fun _ hy hl => h.initial_bound h' n hg hy hl)
    (fun _ hv => h.pt_mem hv) (fun _ hv => h'.pt_mem hv)).trans
  have hh := (add_le_add h.discrepancy h'.discrepancy).trans (h.price_double _ _)
  have := h.L_pos
  apply (mul_le_mul hh (h.surface_cost m n) (by positivity) (h.price_pos _ _).le).trans_eq
  rw [price,price]
  ring
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
open scoped Classical ComplexConjugate
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
def diag (f : Frame) (Q : ℝ) (a : ℕ × ℕ) :=
  if f.delta a.1 a.2 = 0 then f.sumV Q a else 0
def allowed (f : Frame) (m n : ℕ) :=
  (f.s.l*m).Coprime f.s.b ∧ (f.s.i*n).Coprime f.s.b
variable {f : Frame} {B Q P : ℝ} {m n : ℕ}
theorem diag_sum (f : Frame) (Q : ℝ) : Summable (f.diag Q) := by
  apply Summable.of_norm_bounded (f.sumV_sum Q).norm
  intro a
  rw [diag]
  split
  · exact le_rfl
  exact norm_zero.trans_le (norm_nonneg _)
theorem value_eq (f : Frame) (Q : ℝ) :
    f.value Q = (∑' a, f.diag Q a) + ∑' a, f.off Q a := by
  rw [value,← (f.diag_sum Q).tsum_add (f.off_sum Q)]
  apply tsum_congr
  intro a
  rw [diag,off_eq]
  split <;> simp
theorem diag_zero (f : Frame) (Q : ℝ) (m n : ℕ)
    (he : m = 0 ∨ n = 0 ∨ f.delta m n ≠ 0 ∨ ¬ f.allowed m n) : f.diag Q (m,n) = 0 := by
  rcases he with he|he|he|he
  · simp [diag,sumV,cell,model_zero f _ _ _ (Or.inl he)]
  · simp [diag,sumV,cell,model_zero f _ _ _ (Or.inr he)]
  · simp [diag,he]
  have hn (v : ℕ) : ¬ active f.s f.neg v (m,n) := fun h => he ⟨h.1,h.2.1⟩
  simp [diag,sumV,cell,hn]
theorem Sized.diag_cell (h : f.Sized B) (hm : 0 < m) (ha : f.allowed m n)
    (hd : f.delta m n = 0) (Q : ℝ) (v : ℕ) :
    f.cell Q v (m,n) =
    ∑ g ∈ (f.s.l*m).divisors, mu g * (conj (AP.basic f.data m) * AP.basic f.data n) *
        (f.marker n g v * f.surface (f.s.pt Q v) m n) := by
  have he : active f.s f.neg v (m,n) ↔ (f.s.l*m).Coprime v :=
    ⟨fun h' => h'.2.2.1,fun h' => ⟨ha.1,ha.2,h',show (v:ℤ) ∣ f.delta m n by rw [hd]; simp⟩⟩
  have hv := sum_shared (Nat.mul_pos h.valid.2.2.2.2 hm) v
  rw [cell,model_eq]
  simp only [he,ink,hd,Int.zero_ediv]
  let c := f.color.val 0 n v * (conj (AP.basic f.data m) * AP.basic f.data n * f.surface (f.s.pt Q v) m n)
  apply Eq.trans (b := (∑ g ∈ (f.s.l*m).divisors, if g ∣ v then mu g else 0) * c)
  · rw [hv,ite_mul,one_mul,zero_mul]
  rw [sum_mul]
  apply sum_congr rfl
  intro g _
  unfold marker c
  split <;> ring
theorem Sized.diag_eq (h : f.Sized B) (hm : 0 < m) (ha : f.allowed m n)
    (hd : f.delta m n = 0) (Q : ℝ) :
    f.diag Q (m,n) = ∑ g ∈ (f.s.l*m).divisors,
      mu g * (conj (AP.basic f.data m) * AP.basic f.data n) * f.grid Q g m n := by
  rw [diag,ite_eq_left hd,sumV]
  simp_rw [h.diag_cell hm ha hd]
  rw [sum_comm]
  simp only [grid,mul_sum]
theorem Scale.diag_bound (h : f.Scale B Q) (h' : f.Scale B P) (hm : 0 < m)
    (ha : f.allowed m n) (hd : f.delta m n = 0) :
    ‖f.diag Q (m,n)/Q - f.diag P (m,n)/P‖ ≤
    tauD (f.s.l*m) * (‖AP.basic f.data m‖ * ‖AP.basic f.data n‖ * price B f.M 15 (-1)) := by
  rw [h.diag_eq hm ha hd,h.diag_eq hm ha hd,sum_div,sum_div,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [tauD,Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro g hg
  rw [mul_div_assoc,mul_div_assoc,← mul_sub,norm_mul,norm_mul,norm_mul,norm_conj]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (mu_small g))
    (h.grid_bound h' (Nat.pos_of_mem_divisors hg) m n) (norm_nonneg _) (by positivity)
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Comparison
section
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q P : ℝ} {m n k : ℕ}
theorem Sized.diag_indices (_h : f.Sized B) (hd : f.delta m n = 0) :
    f.s.l*m = f.s.i*n := by
  have ht := sub_eq_zero.mp hd
  have he := congrArg Int.natAbs ht
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,
    show (sign f.neg).natAbs=1 from by cases f.neg <;> simp [sign],one_mul] using he
theorem Sized.diag_unique (h : f.Sized B) (hd : f.delta m n = 0) (he : f.delta m k = 0) :
    n = k :=
  Nat.eq_of_mul_eq_mul_left h.valid.2.2.2.1 ((h.diag_indices hd).symm.trans (h.diag_indices he))
theorem Sized.diag_ratio (h : f.Sized B) (hd : f.delta m n = 0) :
    (m:ℝ) ≤ B*n := by
  have ht := (Nat.le_mul_of_pos_left m h.valid.2.2.2.2).trans_eq (h.diag_indices hd)
  apply le_trans _ (mul_le_mul_of_nonneg_right h.i (Nat.cast_nonneg n))
  exact_mod_cast ht
theorem Sized.diag_pow (h : f.Sized B) (hm : 0 < m) (hn : 0 < n)
    (hd : f.delta m n = 0) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 0) :
    (n:ℝ)^t ≤ B * (m:ℝ)^t := by
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (h.diag_ratio hd) (neg_nonneg.mpr ht')
  rw [Real.mul_rpow h.pos.le (Nat.cast_nonneg _)] at hh
  have ht'' := (Real.rpow_le_rpow_of_exponent_le h.one (show -t ≤ 1 by linarith)).trans_eq
    (Real.rpow_one B)
  have he := hh.trans (mul_le_mul_of_nonneg_right ht'' (by positivity))
  rw [← neg_neg t,Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_neg (Nat.cast_nonneg m),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
  exact he
theorem Sized.diag_divisors (h : f.Sized B) (hp : Prices f.data B) (m : ℕ) :
    tauD (f.s.l*m) ≤ B^2 * (m:ℝ)^ε := by
  have hb := h.pos
  have he := (Real.rpow_le_rpow (Nat.cast_nonneg _) h.l ε_pos.le).trans
    ((Real.rpow_le_rpow_of_exponent_le h.one (by norm_num [ε] : ε ≤ 1)).trans_eq (Real.rpow_one B))
  apply (hp.divisor _).trans
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hb.le) (by positivity)
theorem Sized.diag_coeff (h : f.Sized B) (hp : Prices f.data B) (hm : 0 < m) (hn : 0 < n)
    (hd : f.delta m n = 0) :
    ‖AP.basic f.data m‖ * ‖AP.basic f.data n‖ ≤ B^5 * (m:ℝ)^(-1+4*ε) := by
  have hb := h.pos
  have he := h.diag_pow hm hn hd (by norm_num [ε] : -1 ≤ 2*ε-1/2) (by norm_num [ε])
  have ht := (hp.basic hn).trans (mul_le_mul_of_nonneg_left he (sq_nonneg B))
  apply (mul_le_mul (hp.basic hm) ht (norm_nonneg _) (by positivity)).trans
  rw [show -1+4*ε=2*ε-1/2+(2*ε-1/2) by ring,
    Real.rpow_add (by positivity : 0 < (m:ℝ))]
  exact le_of_eq (by ring)
theorem Sized.diag_weight (h : f.Sized B) (hm : 0 < m) (hn : 0 < n)
    (hd : f.delta m n = 0) :
    weight m n ≤ B * (m:ℝ)^(-1:ℝ) * Band.decay ε m := by
  rw [weight,mul_comm]
  apply mul_le_mul _ (decay_le ε_pos (by norm_num [ε]) _) (decay_nn _ _)
    (mul_nonneg h.pos.le (by positivity))
  apply le_trans _ (h.diag_pow hm hn hd le_rfl (by norm_num))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num [ε])
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q P : ℝ} {m n : ℕ}
theorem Scale.box_size (h : f.Scale B Q) : ((f.s.box f.L Q).card:ℝ) ≤ B*Q := by
  have hs : (1:ℝ) ≤ f.s.step := by exact_mod_cast h.valid.step_pos
  have hl := h.L_pos
  have hq := h.Q_pos
  have hs' := zero_lt_one.trans_le hs
  rw [Slot.box,Nat.card_Icc,Nat.add_sub_cancel]
  exact (Nat.floor_le (by positivity)).trans
    ((div_le_self (by positivity) hs).trans (mul_le_mul_of_nonneg_right h.high hq.le))
theorem Scale.diag_far (h : f.Scale B Q) (hp : Prices f.data B) (hm : 0 < m) (hn : 0 < n)
    (hd : f.delta m n = 0) (ht : f.M^2 ≤ m) :
    ‖f.diag Q (m,n)/Q‖ ≤ price B f.M 22 (-saving) * Band.decay ε m := by
  have hb := h.pos
  have hq := h.Q_pos
  have hM := h.M_pos
  have hh : (m:ℝ)^(-1:ℝ) ≤ f.M^(-2:ℝ) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_one,Real.rpow_neg hM.le,Real.rpow_two]
    exact inv_anti₀ (by positivity) ht
  have he : weight m n ≤ B * f.M^(-2:ℝ) * Band.decay ε m :=
    (h.diag_weight hm hn hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hb.le) (decay_nn _ _))
  have ht' : ‖f.diag Q (m,n)‖ ≤
      B*Q * (price B f.M 20 (2*massRate) * weight m n) := by
    rw [diag,ite_eq_left hd,sumV]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h.box_size
      (mul_nonneg (h.price_pos 20 (2*massRate)).le (weight_nn m n)))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    have hv' := (h.valid.mem_box h.L_pos.le h.Q_pos).mp hv
    exact (f.cell_price _ _ _ _).trans (h.model_all hp (h.valid.pt_pos h.Q_pos hv'.1) hv'.2 _ _)
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hq,div_le_iff₀ hq]
  apply ht'.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (h.price_pos _ _).le)
    (by positivity : 0 ≤ B*Q)).trans
  apply le_trans (b := price B f.M 22 (2*massRate+(-2)) * Band.decay ε m * Q)
  · rw [price,price,Real.rpow_add hM]
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.price_mono le_rfl (by norm_num [massRate,ε,saving])) (decay_nn _ _)) hq.le
theorem Scale.diag_near (h : f.Scale B Q) (h' : f.Scale B P) (hp : Prices f.data B)
    (hm : 0 < m) (hn : 0 < n) (ha : f.allowed m n) (hd : f.delta m n = 0)
    (ht : (m:ℝ) ≤ f.M^2) :
    ‖f.diag Q (m,n)/Q - f.diag P (m,n)/P‖ ≤
    price B f.M 22 (-saving) * Band.decay ε m := by
  have hb := h.pos
  have hM := h.M_pos
  have hm' : 0 < (m:ℝ) := by positivity
  have hh : (m:ℝ)^ε * (m:ℝ)^(-1+4*ε) ≤ f.M^(12*ε) * Band.decay ε m := by
    rw [Band.decay,← Real.rpow_add hm',
      show ε+(-1+4*ε)=6*ε+(-1-ε) by ring,Real.rpow_add hm']
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (Real.rpow_le_rpow hm'.le ht (by norm_num [ε] : 0 ≤ 6*ε)).trans_eq
    rw [← Real.rpow_natCast_mul hM.le]
    congr 1
    push_cast
    ring
  apply (h.diag_bound h' hm ha hd).trans
  apply (mul_le_mul (h.diag_divisors hp m)
    (mul_le_mul_of_nonneg_right (h.diag_coeff hp hm hn hd) (h.price_pos _ _).le)
    (mul_nonneg (by positivity) (h.price_pos _ _).le) (by positivity)).trans
  apply le_trans (b := price B f.M 22 (-1) * ((m:ℝ)^ε * (m:ℝ)^(-1+4*ε)))
  · rw [price,price]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left hh (h.price_pos _ _).le).trans
  rw [← mul_assoc,show price B f.M 22 (-1) * f.M^(12*ε) = price B f.M 22 (-1+12*ε) from by
    rw [price,price,Real.rpow_add hM]; ring]
  exact mul_le_mul_of_nonneg_right (h.price_mono le_rfl (by norm_num [ε,saving])) (decay_nn _ _)
end
end GLPrime.Eisen.Quartic.Dual.Frame
namespace GLPrime.Eisen.Quartic.Dual.Frame
open Complex Finset
noncomputable section
open Select (mu mu_small sum_shared)
open Band (decay_nn decay_sum)
variable {f : Frame} {B Q P : ℝ}
def diagDiff (f : Frame) (Q P : ℝ) (a : ℕ × ℕ) := f.diag Q a / Q - f.diag P a / P
theorem Scale.diag_row (h : f.Scale B Q) (h' : f.Scale B P) (hp : Prices f.data B) (m : ℕ) :
    ‖∑' n, f.diagDiff Q P (m,n)‖ ≤ price B f.M 23 (-saving) * Band.decay ε m := by
  have hz : 0 ≤ price B f.M 23 (-saving) * Band.decay ε m :=
    mul_nonneg (h.price_pos _ _).le (decay_nn _ _)
  have he (n : ℕ) (hd : f.delta m n ≠ 0) : f.diagDiff Q P (m,n) = 0 := by
    simp [diagDiff,diag,hd]
  by_cases hh : ∃ n, f.delta m n = 0
  · obtain ⟨n,hd⟩ := hh
    rw [tsum_eq_single n (fun k hk => he k (fun ht => hk (h.diag_unique ht hd))),diagDiff]
    by_cases ha : m = 0 ∨ n = 0 ∨ f.delta m n ≠ 0 ∨ ¬ f.allowed m n
    · rw [f.diag_zero Q m n ha,f.diag_zero P m n ha,zero_div,zero_div,sub_zero,norm_zero]
      exact hz
    push Not at ha
    obtain ⟨hm,hn,_,ha⟩ := ha
    have hm' := Nat.pos_of_ne_zero hm
    have hn' := Nat.pos_of_ne_zero hn
    rcases le_total (m:ℝ) (f.M^2) with ht|ht
    · exact (h.diag_near h' hp hm' hn' ha hd ht).trans (mul_le_mul_of_nonneg_right
        (h.price_mono (by decide) le_rfl) (decay_nn _ _))
    apply (norm_sub_le _ _).trans
    apply (add_le_add (h.diag_far hp hm' hn' hd ht) (h'.diag_far hp hm' hn' hd ht)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h.price_double _ _) (decay_nn _ _)
  push Not at hh
  simp only [fun n => he n (hh n),tsum_zero,norm_zero]
  exact hz
theorem Scale.diag_total (h : f.Scale B Q) (h' : f.Scale B P) (hp : Prices f.data B) :
    ‖(∑' a, f.diag Q a)/Q - (∑' a, f.diag P a)/P‖ ≤ price B f.M 24 (-saving) := by
  have hs : Summable (f.diagDiff Q P) :=
    ((f.diag_sum Q).div_const _).sub ((f.diag_sum P).div_const _)
  rw [← tsum_div_const,← tsum_div_const,← ((f.diag_sum Q).div_const _).tsum_sub
    ((f.diag_sum P).div_const _)]
  change ‖∑' a, f.diagDiff Q P a‖ ≤ _
  rw [hs.tsum_prod]
  apply (norm_tsum_le_tsum_norm hs.prod.norm).trans
  apply (hs.prod.norm.tsum_le_tsum (h.diag_row h' hp) ((Band.decay_sum ε_pos).mul_left _)).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hp.sum (h.price_pos _ _).le).trans_eq
  rw [price,price]
  ring
theorem Scale.off_total (h : f.Scale B Q) (hp : Prices f.data B) :
    ‖(∑' a, f.off Q a)/Q‖ ≤ price B f.M 60 (-saving) := by
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos h.Q_pos,div_le_iff₀' h.Q_pos]
  exact h.off_bound hp
theorem Scale.compare (h : f.Scale B Q) (h' : f.Scale B P) (hp : Prices f.data B) :
    ‖f.value Q / Q - f.value P / P‖ ≤ price B f.M 62 (-saving) := by
  rw [value_eq,value_eq,add_div,add_div,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  have hd := (h.diag_total h' hp).trans (h.price_mono (by decide : 24 ≤ 61) le_rfl)
  have ho := (norm_sub_le _ _).trans (add_le_add (h.off_total hp) (h'.off_total hp))
  exact (add_le_add hd (ho.trans (h.price_double _ _))).trans (h.price_double _ _)
end
end GLPrime.Eisen.Quartic.Dual.Frame
end

-- Dual.Signed
section
namespace GLPrime.Eisen.Quartic.Dual
open Complex Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
open Select (lift)
def allowed (b v : ℕ) (neg : Bool) (A B : ℕ) : ℂ :=
  if matchAt b v neg A B then (v.totient:ℂ) else 0
variable {v : ℕ} (χ : DirichletCharacter ℂ v)
def odd := if χ.Even then false else true
def spin (neg : Bool) := if neg then χ (-1) else 1
def orbit (b A B : ℕ) := conj (Select.lift b χ B) * Select.lift b χ A
theorem spin_value (neg : Bool) : spin χ neg = if neg && odd χ then -1 else 1 := by
  cases neg
  · rfl
  rcases χ.even_or_odd with h|h
  · rw [spin,odd,ite_eq_left h,ite_eq_left rfl,show χ (-1) = 1 from h]; rfl
  rw [spin,odd,ite_eq_right h.not_even,ite_eq_left rfl,show χ (-1) = -1 from h]; rfl
theorem spin_indicator (p : Bool) :
    (if odd χ = p then (1:ℂ) else 0) =
      (spin χ false + (sign p:ℂ)*spin χ true)/2 := by
  rw [spin_value,spin_value]
  cases p <;> cases odd χ <;> norm_num [sign]
variable [NeZero v]
omit [NeZero v] in
theorem spin_product (neg : Bool) (A B : ℕ) :
    spin χ neg * (conj (χ B) * χ A) =
    conj (conj (χ A) * χ (((sign neg:ℤ):ZMod v)*B)) := by
  rw [map_mul,starRingEnd_self_apply,map_mul,map_mul]
  have he : conj (χ (↑(sign neg):ZMod v)) = spin χ neg := by
    cases neg
    · simp [spin,sign]
    have h : χ (-1) = spin χ true := rfl
    simp only [sign,ite_true,Int.cast_neg,Int.cast_one,h,spin_value]
    split <;> simp
  rw [he]; ring
theorem spin_sum (b : ℕ) (neg : Bool) (A B : ℕ) :
    (∑ χ : DirichletCharacter ℂ v, spin χ neg * orbit χ b A B) = allowed b v neg A B := by
  simp only [orbit,Select.lift,lifted_apply _ _ (rfl : v*b = v*b)]
  by_cases hb : A.Coprime b ∧ B.Coprime b
  · simp only [ite_eq_left hb.1,ite_eq_left hb.2,spin_product]
    by_cases hv : A.Coprime v
    · have hu := (ZMod.isUnit_iff_coprime A v).mpr hv
      have he (χ : DirichletCharacter ℂ v) : conj (χ A) = χ (A:ZMod v)⁻¹ := by
        rw [Rankin.char_conj,MulChar.inv_apply]
        congr 1
        exact (ZMod.inv_eq_of_mul_eq_one v _ _ (Ring.mul_inverse_cancel _ hu)).symm
      simp_rw [he]
      rw [← map_sum,sum_char_inv_mul_char_eq ℂ hu,allowed]
      by_cases hc : (v:ℤ) ∣ diff neg A B
      · rw [ite_eq_left ((match_cast v neg A B).mpr hc).symm,
          ite_eq_left (show matchAt b v neg A B from ⟨hb.1,hb.2,hv,hc⟩)]
        simp
      rw [ite_eq_right (fun he => hc ((match_cast v neg A B).mp he.symm)),
        ite_eq_right (show ¬ matchAt b v neg A B from fun hm => hc hm.2.2.2),map_zero]
    have hn : ¬ IsUnit (A:ZMod v) := mt (ZMod.isUnit_iff_coprime A v).mp hv
    simp [allowed,matchAt,hv,MulChar.map_nonunit _ hn]
  rcases not_and_or.mp hb with h|h <;> simp [allowed,matchAt,h]
omit [NeZero v] in
theorem odd_lift (b : ℕ) : odd (Select.lift b χ) = odd χ := by
  have he : Select.lift b χ (-1) = χ (-1) := by
    simpa [Select.lift] using changeLevel_eq_cast_of_dvd' χ (dvd_mul_right v b) (a:=(-1:ℤ)) ⟨-1,0,by ring⟩
  by_cases hh : χ.Even
  · have h : (Select.lift b χ).Even := he.trans hh
    rw [odd,odd,ite_eq_left h,ite_eq_left hh]
  have h : ¬(Select.lift b χ).Even := fun e => hh (he.symm.trans e)
  rw [odd,odd,ite_eq_right h,ite_eq_right hh]
theorem parity_sum (p : Bool) (b A B : ℕ) :
    (∑ χ : DirichletCharacter ℂ v, if odd χ = p then orbit χ b A B else 0) =
    (allowed b v false A B + (sign p:ℂ)*allowed b v true A B)/2 := by
  rw [← spin_sum,← spin_sum,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro χ _
  rw [show (if odd χ = p then orbit χ b A B else 0) =
    (if odd χ = p then (1:ℂ) else 0)*orbit χ b A B by split <;> simp,spin_indicator]
  ring
end
end GLPrime.Eisen.Quartic.Dual
end

-- Dual.Ratio
section
namespace GLPrime.Eisen.Quartic.Dual
open Finset Complex
noncomputable section
def ratio (B v : ℕ) : ℂ := (v.gcd B).totient / ((B.totient:ℂ) * v.gcd B)
theorem ratio_period (B : ℕ) : AP.Period B (ratio B) := by
  intro m n h
  rw [ratio,ratio,h.gcd_eq]
theorem ratio_norm (B v : ℕ) : ‖ratio B v‖ ≤ 1 := by
  by_cases hb : B = 0
  · simp [hb,ratio]
  have hc := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)
  have hg := Nat.gcd_pos_of_pos_right v (Nat.pos_of_ne_zero hb)
  rw [ratio,norm_div,norm_mul,norm_natCast,norm_natCast,norm_natCast,div_le_iff₀ (by positivity),one_mul]
  exact (Nat.cast_le.mpr (Nat.totient_le _)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hc))
theorem ratio_eq {v b r : ℕ} (hv : 0 < v) (hb : 0 < b) (hr : 0 < r) :
    ratio (b*r) v = (v.totient:ℂ) / (v*b*r).totient := by
  have hB := Nat.mul_pos hb hr
  have he := Nat.totient_pos.mpr hB
  have hf := Nat.totient_pos.mpr (Nat.mul_pos hv hB)
  have hg := Nat.gcd_pos_of_pos_right v hB
  rw [ratio,Nat.mul_assoc,div_eq_div_iff
    (mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') (Nat.cast_ne_zero.mpr hg.ne'))
    (Nat.cast_ne_zero.mpr hf.ne'),← mul_assoc (v.totient:ℂ)]
  exact_mod_cast Nat.totient_gcd_mul_totient_mul v (b*r)
end
end GLPrime.Eisen.Quartic.Dual
end

-- Dual.Compatible
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
def holds (b e j : ℕ) (neg : Bool) (B : ℕ) (z : ℤ) : Prop :=
  (b:ℤ) ∣ z-sign neg*B*e*j
lemma shift_diff (hb : 0 < b) (A B v e j : ℕ) (neg : Bool) :
    diff neg A (B * Select.shift b (b*v*e) j) = diff neg A B -
      (v:ℤ) * (sign neg*B*e*j) := by
  rw [diff,diff,Select.shift,mul_assoc b v e,Nat.mul_div_cancel_left _ hb]
  push_cast
  ring
lemma divisor_test (hb : 0 < b) (hv : 0 < v) (A B e j : ℕ) (neg : Bool) :
    (↑(b*v:ℕ):ℤ) ∣ diff neg A (B * Select.shift b (b*v*e) j) ↔
      (v:ℤ) ∣ diff neg A B ∧ holds b e j neg B (diff neg A B/v) := by
  have hh : (v:ℤ) ≠ 0 := by positivity
  rw [shift_diff hb,Nat.cast_mul,mul_comm (b:ℤ),holds]
  by_cases h : (v:ℤ) ∣ diff neg A B
  · have he := Int.mul_ediv_cancel_of_dvd h
    rw [and_iff_right h]
    symm
    rw [← mul_dvd_mul_iff_left hh,mul_sub,he]
  exact iff_of_false (fun h₁ => h ((dvd_sub_left (dvd_mul_right _ _)).mp
    ((dvd_mul_right _ _).trans h₁))) (fun h₁ => h h₁.1)
lemma compatible (hb : 0 < b) (hv : 0 < v) (he : 0 < e)
    (h : b^2 ∣ b*v*e) (A B j : ℕ) (neg : Bool) :
    matchAt e (b*v) neg A (B * Select.shift b (b*v*e) j) ↔
      matchAt (b*e) v neg A B ∧ holds b e j neg B (diff neg A B/v) := by
  let _ : NeZero (b*v*e) := ⟨by positivity⟩
  have hs := (ZMod.isUnit_iff_coprime _ _).mp (Select.shift_unit h j)
  have hs' := hs.of_dvd_right (dvd_mul_left e (b*v))
  constructor
  · intro hm
    have ht := (Nat.coprime_mul_iff_left.mp (match_coprime hm)).1
    obtain ⟨ha,hv'⟩ := Nat.coprime_mul_iff_right.mp hm.2.2.1
    obtain ⟨hd,h₁⟩ := (divisor_test hb hv A B e j neg).mp hm.2.2.2
    exact ⟨⟨ha.mul_right hm.1,(Nat.coprime_mul_iff_right.mp ht).1.mul_right
      (Nat.coprime_mul_iff_left.mp hm.2.1).1,hv',hd⟩,h₁⟩
  rintro ⟨hm,h₁⟩
  obtain ⟨ha,h₀⟩ := Nat.coprime_mul_iff_right.mp hm.1
  exact ⟨h₀,(Nat.coprime_mul_iff_right.mp hm.2.1).2.mul_left hs',ha.mul_right hm.2.2.1,
    (divisor_test hb hv _ _ _ _ _).mpr ⟨hm.2.2.2,h₁⟩⟩
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Color
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
def index (b d r e i l : ℕ) : Slot := ⟨d,r,b*e,i,l⟩
lemma holds_period {k : ℕ} (hn : n ≡ k [MOD b]) (z : ℤ) :
    holds b e j neg (i*n) z ↔ holds b e j neg (i*k) z := by
  have hh := Int.natCast_modEq_iff.mpr (hn.mul_left i)
  exact ((((hh.mul_left (sign neg)).mul_right e).mul_right j).sub_left z).dvd_iff
def ink (e r i j : ℕ) (neg : Bool) (z : ℤ) (n v : ℕ) :=
  if b ∣ v*e ∧ holds b e j neg (i*n) z then
    ratio (e*r) (b*v) * conj (ψ n) else 0
lemma ink_norm (e r i j : ℕ) (neg : Bool) (z : ℤ) (n v : ℕ) :
    ‖ink ψ e r i j neg z n v‖ ≤ 1 := by
  rw [ink]
  split
  · rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_norm _ _)).trans (ψ.norm_le_one _)
  simp
lemma ink_period {k : ℕ} (hn : n ≡ k [MOD b*e]) (hv : v ≡ w [MOD b*e*r])
    (i j : ℕ) (neg : Bool) (z : ℤ) :
    ink ψ e r i j neg z n v = ink ψ e r i j neg z k w := by
  have h₀ := hn.of_dvd (dvd_mul_right b e)
  have hv' := hv.of_dvd ((dvd_mul_right b e).trans (dvd_mul_right _ r))
  have h₁ : b ∣ v*e ↔ b ∣ w*e := (hv'.mul_right e).dvd_iff dvd_rfl
  have ht := ratio_period (e*r) ((hv.of_dvd
    (show e*r ∣ b*e*r from mul_dvd_mul_right (dvd_mul_left _ _) _)).mul_left b)
  have hh : (n:ZMod b) = (k:ZMod b) := by rwa [ZMod.natCast_eq_natCast_iff]
  simp only [ink,h₁,holds_period h₀,ht,hh]
def color (d r e i l j : ℕ) (neg : Bool) : Mark (index b d r e i l) :=
  ⟨ink ψ e r i j neg,ink_norm ψ e r i j neg,
    fun z _ _ _ _ hn hv => ink_period ψ hn hv i j neg z⟩
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Leg
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
def coeffAt (d r i : ℕ) := remove m₀ d r i * raw (d*i)
def fixed (d r i l : ℕ) := conj (coeffAt m₀ d r i) * coeffAt m₀ d r l
def seq (d q i : ℕ) (p : Bool) (x t : ℝ) :=
  Select.dualTerm m₀ p (Select.center d q i x) (-t)
def body (d q i l : ℕ) (p : Bool) (x t u : ℝ) :=
  product (seq m₀ d q i p x t) (seq m₀ d q l (tag ψ p) x u)
lemma seq_sum (d q i : ℕ) (p : Bool) (x t : ℝ) : Summable (seq m₀ d q i p x t) :=
  Select.dual_sum _ _ _ _
lemma body_sum (d q i l : ℕ) (p : Bool) (x t u : ℝ) :
    Summable (body m₀ ψ d q i l p x t u) :=
  product_sum (seq_sum _ _ _ _ _ _ _) (seq_sum _ _ _ _ _ _ _)
def oneLeg (χ : DirichletCharacter ℂ q) (d r i : ℕ) (p : Bool) (x t : ℝ) (n : ℕ) :=
  multiplier m₀ χ d r i * (χ⁻¹ n * seq m₀ d q i p x t n)
lemma leg_sum (χ : DirichletCharacter ℂ q) (d r i : ℕ) (p : Bool) (x t : ℝ) :
    HasSum (oneLeg m₀ χ d r i p x t)
      (multiplier m₀ χ d r i * chord m₀ χ p (Select.center d q i x) (-t)) :=
  (marked_sum χ⁻¹ (seq_sum m₀ d q i p x t)).hasSum.mul_left _
def pairLeg (χ : DirichletCharacter ℂ q) (d r i l : ℕ) (p : Bool) (x t u : ℝ) :=
  product (oneLeg m₀ χ d r i p x t) (oneLeg m₀ (χ * Select.raised ψ q) d r l (tag ψ p) x u)
lemma packet_pair (χ : DirichletCharacter ℂ q) (d r : ℕ) (p : Bool) (x t u : ℝ) :
    conj (Select.packet m₀ χ p d r x t) * Select.packet m₀ (χ * Select.raised ψ q) (tag ψ p) d r x u =
    ∑ i ∈ support d r, ∑ l ∈ support d r, ∑' a, pairLeg m₀ ψ χ d r i l p x t u a := by
  rw [Select.packet,Select.packet,map_sum,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [pairLeg,product_tsum (leg_sum _ _ _ _ _ _ _ _).summable (leg_sum _ _ _ _ _ _ _ _).summable,
    (leg_sum _ _ _ _ _ _ _ _).tsum_eq,(leg_sum _ _ _ _ _ _ _ _).tsum_eq]
lemma parity_odd (χ : DirichletCharacter ℂ w) : parity χ = !(odd χ) := by
  by_cases h : χ.Even <;> simp [parity,odd,h]
lemma inverse_conj (χ : DirichletCharacter ℂ w) (n : ℕ) : χ⁻¹ n = conj (χ n) :=
  (MulChar.star_apply' χ n).symm
def parcel (χ : DirichletCharacter ℂ w) (e d i l j : ℕ) (p : Bool)
    (x t u : ℝ) (a : ℕ × ℕ) :=
  orbit χ e (l*a.1) (i*a.2*shift b (w*e) j) *
    (conj (ψ a.2) * body m₀ ψ d (w*e) i l p x t u a)
lemma pairLeg_eq [NeZero (w*e)] (h : b^2 ∣ w*e)
    (χ : DirichletCharacter ℂ w) (d r i l j : ℕ) (p : Bool) (x t u : ℝ) (a : ℕ × ℕ) :
    (Select.lift e χ)⁻¹ (shift b (w*e) j) * pairLeg m₀ ψ (Select.lift e χ) d r i l p x t u a =
    (fixed m₀ d r i l * ψ l) * parcel m₀ ψ χ e d i l j p x t u a := by
  have ht : Select.lift e χ * Select.raised ψ (w*e) = Select.twist h ψ (Select.lift e χ) := by
    rw [Select.raised_eq ψ (Select.extendBase h),Select.twist]
  simp only [pairLeg,product,oneLeg,ht,fixed,coeffAt,parcel,orbit,body,multiplier,inverse_conj,
    Select.twist_nat ψ h,Nat.cast_mul,map_mul,starRingEnd_self_apply]
  ring
lemma parcel_sum (χ : DirichletCharacter ℂ w) (e d i l j : ℕ) (p : Bool) (x t u : ℝ) :
    Summable (parcel m₀ ψ χ e d i l j p x t u) := by
  refine Summable.of_norm_bounded (body_sum m₀ ψ d (w*e) i l p x t u).norm fun a => ?_
  simp only [parcel,orbit,norm_mul,RCLike.norm_conj]
  apply le_trans (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left
    (norm_nonneg _) ((Select.lift e χ).norm_le_one _)).trans ((Select.lift e χ).norm_le_one _)))
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)
end GLPrime.Eisen.Quartic.Dual
end
end

end Ogp01AnglesFixedProof
end SignedDelta
