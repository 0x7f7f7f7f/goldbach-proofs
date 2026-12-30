import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Bridge

-- Uses allezgavin's segmented rectangles in Sun24ExceptionalSet11Part16.
open Finset S24
open scoped Classical
namespace HalfSun
open Filter

private lemma many_large {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop,
      (L:ℝ) * ((R:ℝ) / (R:ℝ)^ε) ≤ ((R.primesLE \ Icc 1 L).card:ℝ) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := (isLittleO_log_rpow_atTop hδ).bound
    (show 0 < Real.log 2 / (2*(L:ℝ)) by positivity)
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb] with R hR hr
  have hr1 : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hr0 : 0 < (R:ℝ) := by linarith
  have hl := Real.log_pos hr1
  have hpow : 0 < (R:ℝ)^δ := by positivity
  rw [Real.norm_eq_abs,abs_of_pos hl,Real.norm_eq_abs,abs_of_pos hpow] at hr
  have hp : (2*(L:ℝ)) * ((R:ℝ)/(R:ℝ)^δ) ≤ (R.primesLE.card:ℝ) := by
    rw [Nat.primesLE_card_eq_primeCounting]
    refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hR)
    rw [le_div_iff₀ hl]
    calc
      _ ≤ 2*(L:ℝ) * ((R:ℝ)/(R:ℝ)^δ) * (Real.log 2 / (2*L) * (R:ℝ)^δ) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by field_simp
  have he : (L:ℝ) * ((R:ℝ)/(R:ℝ)^ε) ≤ (L:ℝ) * ((R:ℝ)/(R:ℝ)^δ) := by
    apply mul_le_mul_of_nonneg_left _ hL'.le
    exact div_le_div_of_nonneg_left hr0.le hpow
      (Real.rpow_le_rpow_of_exponent_le hr1.le (min_le_left ..))
  have h1 : (L:ℝ) ≤ (L:ℝ) * ((R:ℝ)/(R:ℝ)^δ) := by
    apply le_mul_of_one_le_right hL'.le
    rw [one_le_div hpow]
    simpa using Real.rpow_le_rpow_of_exponent_le hr1.le (min_le_right ε 1)
  have hs : R.primesLE.card ≤ (R.primesLE \ Icc 1 L).card + L := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
      (card_le_card_sdiff_add_card (s := R.primesLE) (t := Icc 1 L))
  have hs' : (R.primesLE.card:ℝ) ≤ ((R.primesLE \ Icc 1 L).card:ℝ) + L := by
    exact_mod_cast hs
  linarith only [he,h1,hp,hs']

private lemma zoom_seg {L u R Y P t : ℕ} [NeZero L] (x : ℕ)
    (hc : u.Coprime L) (hu : u ≤ R) (hP : R*Y ≤ P)
    (ht : t ∈ seg L (((u:ZMod L)⁻¹ * x).val) Y) :
    u*t ∈ seg L x P := by
  obtain ⟨htY,htm⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.mul_le_mul hu (Nat.le_of_lt_succ (mem_range.mp htY))).trans hP)),?_⟩
  have hz := (ZMod.natCast_eq_natCast_iff' ..).mpr htm
  rw [ZMod.natCast_zmod_val] at hz
  rw [← ZMod.natCast_eq_natCast_iff',Nat.cast_mul,hz,← mul_assoc,
    ZMod.coe_mul_inv_eq_one u hc,one_mul]

theorem primes (L : ℕ) (hL : 1 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ x y : ℕ, ∃ (S : Finset ℕ) (a b : ℕ),
    S ⊆ Icc 1 R ∧ (∀ u ∈ S, u.Prime) ∧
    (R:ℝ) / (R:ℝ)^ε ≤ S.card ∧
    ∀ u ∈ S, ∀ Y P : ℕ, R*Y ≤ P →
      zoom u (rect L a b Y Y) ⊆ rect L x y P P := by
  let : NeZero L := ⟨by omega⟩
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 (many_large hL hε)
  refine ⟨R₀,fun R hR x y => ?_⟩
  let T := R.primesLE \ Icc 1 L
  have hb : (Finset.univ : Finset (ZMod L)).card • ((R:ℝ)/(R:ℝ)^ε) ≤ (T.card:ℝ) := by
    rw [nsmul_eq_mul,card_univ,ZMod.card]
    exact hR₀ R hR
  obtain ⟨r,_,hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun u : ℕ => (u:ZMod L)) (fun _ _ => mem_univ _) univ_nonempty hb
  let S := T.filter (fun u : ℕ => (u:ZMod L) = r)
  have hs : ∀ u ∈ S, u ≤ R ∧ u.Prime ∧ u.Coprime L ∧ (u:ZMod L) = r := by
    intro u hu
    obtain ⟨hT,hur⟩ := mem_filter.mp hu
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hT
    obtain ⟨huR,hp⟩ := Nat.mem_primesLE.mp hp
    exact ⟨huR,hp,hp.coprime_iff_not_dvd.mpr
      (fun hd => hn (mem_Icc.mpr ⟨hp.pos,Nat.le_of_dvd hL hd⟩)),hur⟩
  refine ⟨S,(r⁻¹*x).val,(r⁻¹*y).val,?_,fun u hu => (hs u hu).2.1,hr,?_⟩
  · exact fun u hu => mem_Icc.mpr ⟨(hs u hu).2.1.pos,(hs u hu).1⟩
  · intro u hu Y P hP z hz
    obtain ⟨huR,_,hc,hur⟩ := hs u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← hur] at hw
    obtain ⟨ha,hb'⟩ := mem_product.mp hw
    exact mem_product.mpr ⟨zoom_seg x hc huR hP ha,zoom_seg y hc huR hP hb'⟩

end HalfSun
