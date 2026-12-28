import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkGap

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

/-- A signed interval of representatives for the finite Fourier transform. -/
def centered (q : ℕ) := Ioc (-(((q+1)/2:ℕ):ℤ)) ((q/2:ℕ):ℤ)

lemma centered_card (q : ℕ) : (centered q).card = q := by
  rw [centered,Int.card_Ioc]
  omega

lemma centered_size {q : ℕ} {j : ℤ} (hj : j ∈ centered q) : 2 * |j| ≤ (q:ℤ) := by
  rw [centered,mem_Ioc] at hj
  rw [abs_eq_max_neg]
  omega

lemma mem_centered {q : ℕ} {j : ℤ} (hj : 2 * |j| < (q:ℤ)) : j ∈ centered q := by
  rw [centered,mem_Ioc]
  rw [abs_eq_max_neg] at hj
  omega

lemma band_sub_centered {q : ℕ} {J : ℝ} (hJ : 0 ≤ J) (hj : 2 * J < q) :
    band J ⊆ centered q := by
  intro j hm
  apply mem_centered
  have h := (mem_band hJ).mp hm
  exact_mod_cast (show 2 * |(j:ℝ)| < q by linarith)

lemma sum_centered (q : ℕ) [NeZero q] (g : ZMod q → ℂ) :
    ∑ j ∈ centered q, g j = ∑ a : ZMod q, g a := by
  have hi : Set.InjOn (fun j : ℤ => (j:ZMod q)) (centered q) := by
    intro i hi j hj hij
    rw [mem_coe,centered,mem_Ioc] at hi hj
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hij
    symm
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd hij
    rw [abs_lt];constructor <;> omega
  have hs : (centered q).image (fun j : ℤ => (j:ZMod q)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hi,centered_card,ZMod.card]
  rw [← hs,sum_image hi]

def phase (q : ℕ) (n : ℤ) (d : ℕ) :=
  wave ((n:ℝ) * ((d:ZMod q)⁻¹).val/q)

@[simp] lemma phase_zero (q d : ℕ) : phase q 0 d = 1 := by simp [phase]
@[simp] lemma phase_norm (q d : ℕ) (n : ℤ) : ‖phase q n d‖ = 1 := wave_norm _

lemma phase_char (q : ℕ) [NeZero q] (n : ℤ) (d : ℕ) :
    phase q n d = ZMod.stdAddChar ((n:ZMod q)*(d:ZMod q)⁻¹) := by
  simpa [phase] using wave_residue q (n * ((d:ZMod q)⁻¹).val)


lemma sum_wave (q : ℕ) [NeZero q] (n : ℤ) :
    ∑ j ∈ centered q, wave ((n:ℝ) * j / q) =
      if (q:ℤ) ∣ n then (q:ℂ) else 0 := by
  have h := sum_centered q (fun a => ZMod.stdAddChar ((n:ZMod q) * a))
  simp only [Kl.char_sum,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [← h]
  exact sum_congr rfl fun j _ => by simpa using wave_residue q (n*j)


lemma crt_pair {d e : ℕ} [NeZero e] (h : d.Coprime e) (f n : ℤ) :
    ((↑(d*e : ℕ) : ℤ) ∣ (d:ℤ) * ((d:ZMod e)⁻¹).val * f - n) ↔
      (d:ℤ) ∣ n ∧ (e:ℤ) ∣ n-f := by
  let k : ℤ := d * ((d:ZMod e)⁻¹).val * f
  have hk1 : (d:ℤ) ∣ k := by unfold k;rw [mul_assoc];exact dvd_mul_right _ _
  have hk2 : (e:ℤ) ∣ k-f := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    unfold k
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr h),one_mul]
  rw [Nat.cast_mul]
  constructor
  · intro ha
    have hd : (d:ℤ) ∣ k-n := (dvd_mul_right _ (e:ℤ)).trans ha
    have he : (e:ℤ) ∣ k-n := (dvd_mul_left _ (d:ℤ)).trans ha
    exact ⟨(dvd_sub_right hk1).mp hd,by simpa using dvd_sub hk2 he⟩
  rintro ⟨hd,he⟩
  change ((d:ℤ)*e) ∣ k-n
  exact h.isCoprime.mul_dvd (dvd_sub hk1 hd) (by simpa using dvd_sub hk2 he)

lemma crt_transform {d e : ℕ} [NeZero d] [NeZero e] (h : d.Coprime e) (f n : ℤ) :
    ∑ j ∈ centered (d*e), wave ((n:ℝ)*(-j/((d:ℝ)*e))) * phase e (f*j) d =
      ((↑(d*e:ℕ):ℂ) * (step n d:ℂ) * (step (n-f) e:ℂ)) := by
  have hh := sum_wave (d*e) ((d:ℤ) * ((d:ZMod e)⁻¹).val * f - n)
  simp only [crt_pair h] at hh
  have ht : (↑(d*e:ℕ):ℂ) * (step n d:ℂ) * (step (n-f) e:ℂ) =
      if (d:ℤ) ∣ n ∧ (e:ℤ) ∣ n-f then (↑(d*e:ℕ):ℂ) else 0 := by
    by_cases hd : (d:ℤ) ∣ n <;> by_cases he : (e:ℤ) ∣ n-f <;> simp [step,hd,he]
  rw [ht,← hh]
  apply sum_congr rfl
  intro j _
  rw [phase,← wave_add]
  congr 1
  push_cast
  field_simp [NeZero.ne d,NeZero.ne e]
  ring

lemma phase_scale {q d : ℕ} [NeZero q] (hd : d.Coprime q) {r : ℕ} [NeZero r]
    (hr : r ∣ q) (n : ℤ) :
    phase r n d = wave ((n:ℝ) * ((d:ZMod q)⁻¹).val/r) := by
  have he : (((d:ZMod q)⁻¹).val:ZMod r) = (d:ZMod r)⁻¹ := by
    have ha : (d:ZMod r) * ((d:ZMod q)⁻¹).val = 1 := by
      have ha' : (d:ZMod q) * ((d:ZMod q)⁻¹).val = 1 := by
        rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hd)]
      simpa only [map_mul,map_natCast,map_one] using congrArg (ZMod.castHom hr (ZMod r)) ha'
    have hb := ((ZMod.isUnit_iff_coprime _ _).mpr (hd.of_dvd_right hr))
    exact hb.mul_right_inj.mp (ha.trans (ZMod.mul_inv_of_unit _ hb).symm)
  rw [phase_char,← he]
  simpa using (wave_residue r (n*((d:ZMod q)⁻¹).val)).symm

lemma phase_join {d r l l' : ℕ} [NeZero r] [NeZero l] [NeZero l']
    (h : d.Coprime (r*(l*l'))) (f i j : ℤ) :
    phase (r*l) (f*i) d * star (phase (r*l') (f*j) d) =
      phase (r*(l*l')) (f * det l l' i j) d := by
  rw [phase_scale h (show r*l ∣ r*(l*l') by rw [← mul_assoc];exact dvd_mul_right _ _),
    phase_scale h (show r*l' ∣ r*(l*l') by rw [mul_comm l,← mul_assoc];exact dvd_mul_right _ _),
    wave_star,← wave_add,phase,det]
  congr 1
  push_cast
  field_simp [NeZero.ne r,NeZero.ne l,NeZero.ne l']
  ring

lemma kl_dual (q d : ℕ) [NeZero q] (n : ℤ) :
    ∑ m ∈ centered q, kl q m n / (q:ℂ) * wave (-(d:ℝ)*(m/q)) =
      if d.Coprime q then phase q n d else 0 := by
  have hi (u : (ZMod q)ˣ) :
      ∑ m ∈ centered q,
        ZMod.stdAddChar ((m:ZMod q)*(u:ZMod q) + (n:ZMod q)*(↑u⁻¹:ZMod q)) / (q:ℂ) *
          wave (-(d:ℝ)*(m/q)) =
      if (u:ZMod q) = d then ZMod.stdAddChar ((n:ZMod q)*(↑u⁻¹:ZMod q)) else 0 := by
    have h := sum_centered q (fun a => ZMod.stdAddChar (((u:ZMod q)-(d:ZMod q)) * a))
    rw [Kl.char_sum] at h
    have hs : (∑ m ∈ centered q,
        ZMod.stdAddChar ((m:ZMod q)*(u:ZMod q) + (n:ZMod q)*(↑u⁻¹:ZMod q)) / (q:ℂ) *
          wave (-(d:ℝ)*(m/q))) =
        (∑ m ∈ centered q, ZMod.stdAddChar (((u:ZMod q)-(d:ZMod q)) * (m:ZMod q))) *
          ZMod.stdAddChar ((n:ZMod q)*(↑u⁻¹:ZMod q)) / q := by
      rw [sum_mul,sum_div]
      apply sum_congr rfl
      intro m _
      rw [show -(d:ℝ)*(m/q) = ((-(d:ℤ)*m:ℤ):ℝ)/q by push_cast;ring,wave_residue,
        div_mul_eq_mul_div,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      push_cast
      ring_nf
    rw [hs,h]
    by_cases hu : (u:ZMod q) = d
    · rw [ite_eq_left (sub_eq_zero.mpr hu),ite_eq_left hu,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q)]
    · rw [ite_eq_right (mt sub_eq_zero.mp hu),ite_eq_right hu,zero_mul,zero_div]
  simp_rw [kl_units,sum_div,sum_mul]
  rw [sum_comm]
  simp_rw [hi]
  by_cases hd : d.Coprime q
  · rw [ite_eq_left hd,phase_char,sum_eq_single (ZMod.unitOfCoprime d hd)]
    · rw [← ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime,ite_eq_left rfl]
    · intro u _ hu
      exact ite_eq_right (fun he => hu (Units.ext he))
    · simp
  · rw [ite_eq_right hd]
    apply sum_eq_zero
    intro u _
    refine ite_eq_right (fun hu => hd ((ZMod.isUnit_iff_coprime _ _).mp ?_))
    exact hu ▸ u.isUnit

/-- The exact completion in the divisor variable. -/
lemma kl_poisson (q : ℕ) [NeZero q] (n : ℤ) (D : Finset ℕ) (g : ℕ → ℂ) :
    (∑ d ∈ D with d.Coprime q, g d * phase q n d) =
      ∑ m ∈ centered q, kl q m n / (q:ℂ) *
        ∑ d ∈ D, g d * wave (-(d:ℝ)*(m/q)) := by
  rw [sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [mul_left_comm (_ / (q:ℂ)) (g d)]
  rw [← mul_sum,kl_dual,mul_ite,mul_zero]

namespace Pane

def paired (P : Pane) (d e f : ℕ) : ℝ :=
  ∑ n ∈ P.span, P.w n * step n d * step (n-f) e

def missing (P : Pane) (d e f : ℕ) : ℝ :=
  P.paired d e f - (∑ n ∈ P.span, P.w n)/((d:ℝ)*e)

def spectrum (P : Pane) (d e f : ℕ) (j : ℤ) : ℂ :=
  P.emit (-j / ((d:ℝ)*e)) * phase e (f*j) d

lemma spectrum_sum (P : Pane) {d e : ℕ} [NeZero d] [NeZero e] (h : d.Coprime e) (f : ℕ) :
    ∑ j ∈ centered (d*e), P.spectrum d e f j =
      ((d:ℂ)*e) * (P.paired d e f:ℂ) := by
  unfold spectrum emit paired
  simp_rw [sum_mul]
  rw [sum_comm,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro n _
  simp_rw [mul_assoc,← mul_sum]
  rw [crt_transform h]
  push_cast
  ring

lemma spectrum_off (P : Pane) {d e : ℕ} [NeZero d] [NeZero e] (h : d.Coprime e) (f : ℕ) :
    ∑ j ∈ centered (d*e) with j ≠ 0, P.spectrum d e f j =
      ((d:ℂ)*e) * (P.missing d e f:ℂ) := by
  have h0 : (0:ℤ) ∈ centered (d*e) := mem_centered (by
    simp only [abs_zero,mul_zero];exact_mod_cast NeZero.pos (d*e))
  have he : P.spectrum d e f 0 = (↑(∑ n ∈ P.span, P.w n):ℂ) := by
    simp [spectrum,emit]
  rw [show (centered (d*e)).filter (· ≠ 0) = (centered (d*e)).erase 0 by ext j;simp [and_comm],sum_erase_eq_sub h0,spectrum_sum P h,he,missing]
  push_cast
  field_simp [NeZero.ne d,NeZero.ne e]

end Pane

end
end AdjacentPair.Long
