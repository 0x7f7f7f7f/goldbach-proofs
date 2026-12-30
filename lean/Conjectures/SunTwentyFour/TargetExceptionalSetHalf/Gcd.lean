import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- Uses allezgavin's Sun24ExceptionalSet11Part16 quartic, prime power
-- constants, univariate root count, and divisor estimate.
open Finset S24
open scoped Classical
namespace HalfSun
open S24Cone

private def univF {R : Type} [CommRing R] (x : R) := x^4 + (x+6)^2

private lemma univF_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    univF (f x) = f (univF x) := by simp [univF,map_ofNat]

private noncomputable def rootsF (n : ℕ) [NeZero n] :=
  Finset.univ.filter (fun x : ZMod n => univF x = 0)

private lemma rootsF_mem {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ rootsF n ↔ univF x = 0 := by simp [rootsF]

private lemma simpleF {p : ℕ} [Fact p.Prime] (hc : p.Coprime (6*577)) {x : ZMod p}
    (hx : univF x = 0) : 4*x^3 + 2*x + 12 ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    exact hp.coprime_iff_not_dvd.mp hc
      (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff 6 p).mp h) 577)
  obtain ⟨h2,_,_,h577⟩ := xvGoodConsts hc
  intro hd
  have he : 2 * ((x+6)*(x+12)) = 0 := by
    unfold univF at hx
    linear_combination 4 * hx - x * hd
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h2) with h|h
  · have hz : x^4 = 0 := by simpa [univF,h] using hx
    rw [eq_zero_of_pow_eq_zero hz, zero_add] at h
    exact h6 h
  · have hz : x = -12 := eq_neg_of_add_eq_zero_left h
    rw [hz] at hx
    exact mul_ne_zero (pow_ne_zero 2 h6) h577 (by unfold univF at hx; linear_combination hx)

private lemma unitF {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (z : ZMod (p^k)) (hz : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) z ≠ 0) :
    IsUnit z := by
  have hp : p.Prime := Fact.out
  have hn : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  intro hd
  apply hz
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

private lemma rootsF_power {p k : ℕ} [Fact p.Prime] [NeZero (p^k)]
    (hk : 0 < k) (hc : p.Coprime (6*577)) : (rootsF (p^k)).card ≤ 4 := by
  let f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  obtain ⟨s,hs,hs'⟩ := small_roots (four (1 : ZMod p) 0 1 12 36)
    (four_monic ..).ne_zero (four_le ..)
  refine le_trans (card_le_card_of_injOn f ?_ ?_) hs
  · intro x hx
    have hf : univF (f x) = 0 := by rw [univF_map,rootsF_mem.mp hx,map_zero]
    apply hs'
    rw [four_eval]
    unfold univF at hf
    linear_combination hf
  · intro x hx y hy hxy
    have hf : univF (f x) = 0 := by rw [univF_map,rootsF_mem.mp hx,map_zero]
    let z := x^3+x^2*y+x*y^2+y^3+x+y+12
    have hu : IsUnit z := by
      apply unitF hk
      change f z ≠ 0
      have he : f z = 4*(f x)^3+2*f x+12 := by
        simp only [z,map_add,map_pow,map_mul,map_ofNat,← hxy]
        ring
      rw [he]
      exact simpleF hc hf
    have hz : (x-y) * z = 0 := by
      rw [show (x-y)*z = univF x - univF y by unfold z univF; ring,
        rootsF_mem.mp hx,rootsF_mem.mp hy,sub_self]
    exact sub_eq_zero.mp (hu.mul_right_cancel (hz.trans (zero_mul z).symm))

private lemma rootsF_all (n : ℕ) [h : NeZero n] (hc : n.Coprime (6*577)) :
    (rootsF n).card ≤ n.divisors.card^2 := by
  revert h hc
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h _; exact False.elim (NeZero.ne 0 rfl)
  | one =>
    intro _ _
    have he := card_le_univ (rootsF 1)
    simpa [ZMod.card] using he
  | prime_pow p k hp hk =>
    intro _ hc
    let : Fact p.Prime := ⟨hp⟩
    rw [xvDivisors_pow hp]
    refine (rootsF_power hk ((Nat.coprime_pow_left_iff hk p _).mp hc)).trans ?_
    exact Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 2
  | coprime m n hm hn hmn ihm ihn =>
    intro _ hc
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    rw [hmn.card_divisors_mul,mul_pow]
    refine le_trans ?_ (Nat.mul_le_mul (ihm (hc.of_dvd_left (dvd_mul_right m n)))
      (ihn (hc.of_dvd_left (dvd_mul_left n m))))
    rw [← card_product]
    refine card_le_card_of_injOn (ZMod.chineseRemainder hmn) ?_
      (ZMod.chineseRemainder hmn).injective.injOn
    intro x hx
    have he := univF_map (ZMod.chineseRemainder hmn).toRingHom x
    rw [rootsF_mem.mp hx,map_zero] at he
    exact mem_product.mpr ⟨rootsF_mem.mpr (congrArg Prod.fst he),
      rootsF_mem.mpr (congrArg Prod.snd he)⟩

private def reducedF (h g : ℕ) := h / h.gcd (g^4)

private lemma reduced_dvd (h g : ℕ) : reducedF h g ∣ h :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private lemma cancel_dvdF {h g m : ℕ} (hh : 0 < h) (hm : h ∣ g^4*m) :
    reducedF h g ∣ m := by
  have hp := Nat.gcd_pos_of_pos_left (g^4) hh
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hm

private lemma normF {a t h g : ℕ} (hh : 0 < h) (hf : h ∣ F0 a t)
    (he : h.gcd (a.gcd t) = g) :
    g ∣ a ∧ g ∣ t ∧ reducedF h g ∣ F0 (a/g) (t/g) ∧
      (t/g).Coprime (reducedF h g) := by
  have hg : 0 < g := he ▸ Nat.gcd_pos_of_pos_left _ hh
  have hgh : g ∣ h := he ▸ Nat.gcd_dvd_left _ _
  have hga : g ∣ a := he ▸ (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left a t)
  have hgt : g ∣ t := he ▸ (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right a t)
  have hnorm : reducedF h g ∣ F0 (a/g) (t/g) := by
    apply cancel_dvdF hh
    rw [show g^4 * F0 (a/g) (t/g) = F0 (g*(a/g)) (g*(t/g)) by unfold F0; ring,
      Nat.mul_div_cancel' hga,Nat.mul_div_cancel' hgt]
    exact hf
  refine ⟨hga,hgt,hnorm,Nat.coprime_of_dvd' fun p hp ht hd => ?_⟩
  have ha : p ∣ a/g := by
    have hz := hd.trans hnorm
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (dvd_pow (dvd_mul_of_dvd_left ht _) (by decide : 2 ≠ 0))).mpr hz)
  have hpd : g * p ∣ h := by
    have hgg : g ∣ h.gcd (g^4) := Nat.dvd_gcd hgh (dvd_pow_self _ (by decide))
    exact (Nat.mul_dvd_mul_right hgg p).trans
      (Nat.mul_dvd_of_dvd_div (Nat.gcd_dvd_left ..) hd)
  have heq := Nat.dvd_gcd hpd (Nat.dvd_gcd (Nat.mul_dvd_of_dvd_div hga ha)
    (Nat.mul_dvd_of_dvd_div hgt ht))
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [mul_one]
  rw [he] at heq
  exact heq

private lemma slopeF {d a t : ℕ} [NeZero d] (hf : d ∣ F0 a t) (hc : t.Coprime d) :
    (a : ZMod d) * (t:ZMod d)⁻¹ ∈ rootsF d := by
  rw [rootsF_mem]
  have hz := (ZMod.natCast_eq_zero_iff (F0 a t) d).mpr hf
  rw [xvF_natCast] at hz
  have he : ∀ u : ZMod d, xvF (a*u) (t*u) = xvF (a:ZMod d) (t:ZMod d) * u^4 := by
    intro u
    unfold xvF
    ring
  specialize he (t:ZMod d)⁻¹
  rw [ZMod.coe_mul_inv_eq_one t hc,hz,zero_mul] at he
  simpa [univF,xvF] using he

private lemma recoverF {d a b t : ℕ} (hc : t.Coprime d) (he : a/d = b/d)
    (hz : (a : ZMod d) * (t:ZMod d)⁻¹ = (b : ZMod d) * (t:ZMod d)⁻¹) : a = b := by
  have h := congrArg (fun x : ZMod d => x * t) hz
  rw [mul_assoc,mul_assoc (b : ZMod d),mul_comm (t:ZMod d)⁻¹,
    ZMod.coe_mul_inv_eq_one t hc,mul_one,mul_one] at h
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  calc
    a = a % d + d*(a/d) := (Nat.mod_add_div a d).symm
    _ = b := by rw [hm,he,Nat.mod_add_div]

private lemma blockF {h g Y : ℕ} (hh : 0 < h) (hc : h.Coprime (6*577))
    (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 ≤ Y ∧ z.2 ≤ Y ∧ h ∣ F0 z.1 z.2 ∧ h.gcd (z.1.gcd z.2) = g) :
    s.card ≤ ((Y/g+1)*(Y/g/reducedF h g+1)) * h.divisors.card^2 := by
  let d := reducedF h g
  have hd : d ∣ h := reduced_dvd _ _
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hh).ne'⟩
  let f (z : ℕ × ℕ) := ((z.2/g,z.1/g/d),((z.1/g : ℕ) : ZMod d) * ((z.2/g : ℕ) : ZMod d)⁻¹)
  have hr := (rootsF_all d (hc.of_dvd_left hd)).trans
    (Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hh.ne' hd)) 2)
  change s.card ≤ ((Y/g+1)*(Y/g/d+1)) * h.divisors.card^2
  refine le_trans ?_ (Nat.mul_le_mul_left _ hr)
  rw [← card_range (Y/g+1),← card_range (Y/g/d+1),← card_product,← card_product]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨ha,ht,hf,he⟩ := hs z hz
    obtain ⟨_,_,hdiv,htc⟩ := normF hh hf he
    refine mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,slopeF hdiv htc⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right ha)))
  · intro x hx y hy hxy
    obtain ⟨_,_,hfx,hex⟩ := hs x hx
    obtain ⟨_,_,hfy,hey⟩ := hs y hy
    obtain ⟨hax,htx,_,hcx⟩ := normF hh hfx hex
    obtain ⟨hay,hty,_,_⟩ := normF hh hfy hey
    obtain ⟨⟨ht,ha⟩,hz⟩ := (show (x.2/g = y.2/g ∧ x.1/g/d = y.1/g/d) ∧
        ((x.1/g : ℕ) : ZMod d) * ((x.2/g : ℕ) : ZMod d)⁻¹ =
        ((y.1/g : ℕ) : ZMod d) * ((y.2/g : ℕ) : ZMod d)⁻¹ from by
      simpa only [f,Prod.mk.injEq] using hxy)
    rw [← ht] at hz
    have haa := recoverF hcx ha hz
    apply Prod.ext
    · rw [← Nat.mul_div_cancel' hax,← Nat.mul_div_cancel' hay,haa]
    · rw [← Nat.mul_div_cancel' htx,← Nat.mul_div_cancel' hty,ht]

private lemma block_cost {h Y : ℕ} (hh : 0 < h) (hY : 1 ≤ Y) (hmax : h ≤ Y^2)
    (g : ℕ) (hg : 0 < g) :
    Real.sqrt h * (((Y/g+1)*(Y/g/reducedF h g+1) : ℕ) : ℝ) ≤ 4*(Y:ℝ)^2 := by
  let d := reducedF h g
  let X := Y/g
  let Z := X/d
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (reduced_dvd _ _) hh
  have hX : X ≤ Y := Nat.div_le_self ..
  have hZ : Z ≤ Y := (Nat.div_le_self ..).trans hX
  have hs : Real.sqrt h ≤ Y := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hmax⟩
  have hcost : h ≤ (g^2*d)^2 := by
    calc
      h = h.gcd (g^4) * d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
      _ ≤ g^4 * d^2 := Nat.mul_le_mul (Nat.gcd_le_right h (pow_pos hg 4))
        (by nlinarith)
      _ = _ := by ring
  have hvol : g^2*d * (X*Z) ≤ Y^2 := by
    calc
      _ = (g*X)*(g*(d*Z)) := by ring
      _ ≤ (g*X)*(g*X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
      _ ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul (Nat.mul_div_le ..) (Nat.mul_div_le ..)
  have hmain : Real.sqrt h * (X:ℝ) * Z ≤ (Y:ℝ)^2 := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show Real.sqrt h ≤ ((g^2*d : ℕ) : ℝ) from
        Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hcost⟩) (by positivity)) ?_
    exact_mod_cast hvol
  have hlin (a : ℕ) (ha : a ≤ Y) : Real.sqrt h * a ≤ (Y:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hs (by exact_mod_cast ha) (by positivity) (by positivity)
  change Real.sqrt h * (((X+1)*(Z+1) : ℕ) : ℝ) ≤ _
  push_cast
  linarith only [hmain,hlin X hX,hlin Z hZ,show Real.sqrt h ≤ (Y:ℝ)^2 by
    simpa using hlin 1 hY]

private lemma levelF {h Y : ℕ} (hh : 0 < h) (hY : 1 ≤ Y) (hmax : h ≤ Y^2)
    (hc : h.Coprime (6*577)) (s : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ s, z.1 ≤ Y ∧ z.2 ≤ Y ∧ h ∣ F0 z.1 z.2) :
    Real.sqrt h * s.card ≤ 4*(Y:ℝ)^2*(h.divisors.card:ℝ)^3 := by
  let f (z : ℕ × ℕ) := h.gcd (z.1.gcd z.2)
  have hm : (s : Set (ℕ × ℕ)).MapsTo f h.divisors :=
    fun z _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hh.ne'⟩
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => 4*(Y:ℝ)^2*(h.divisors.card:ℝ)^2) ?_) ?_
  · intro g hg
    have hg0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hh
    have hb := blockF (Y := Y) (g := g) hh hc (s.filter (fun z => f z = g)) (by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨ha,ht,hf⟩ := hs z hz
      exact ⟨ha,ht,hf,he⟩)
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hb)
      (Real.sqrt_nonneg _)) ?_
    rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (block_cost hh hY hmax g hg0) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

private lemma raw_weight {Y q : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q) (hqY : q ≤ Y^2)
    (hc : q.Coprime (6*577)) :
    (∑ z ∈ range (Y+1) ×ˢ range (Y+1), Real.sqrt (Nat.gcd (F0 z.1 z.2) q)) ≤
      4 * (q.divisors.card:ℝ)^4 * (Y:ℝ)^2 := by
  let s := range (Y+1) ×ˢ range (Y+1)
  let f (z : ℕ × ℕ) := Nat.gcd (F0 z.1 z.2) q
  have hq0 : 0 < q := hq
  have hm : (s : Set (ℕ × ℕ)).MapsTo f q.divisors :=
    fun z _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hq0.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_sum (g := fun _ => 4*(Y:ℝ)^2*(q.divisors.card:ℝ)^3) ?_) ?_
  · intro h hh
    have hd := (Nat.mem_divisors.mp hh).1
    have hh0 := Nat.pos_of_dvd_of_pos hd hq0
    let B := s.filter (fun z => f z = h)
    have hB : ∀ z ∈ B, z.1 ≤ Y ∧ z.2 ≤ Y ∧ h ∣ F0 z.1 z.2 := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨ha,ht⟩ := mem_product.mp hz
      exact ⟨Nat.le_of_lt_succ (mem_range.mp ha),Nat.le_of_lt_succ (mem_range.mp ht),
        he ▸ Nat.gcd_dvd_left _ _⟩
    calc
      _ = ∑ _z ∈ B, Real.sqrt h := by
        apply sum_congr rfl
        intro z hz
        change Real.sqrt (f z) = _
        rw [(mem_filter.mp hz).2]
      _ = Real.sqrt h * B.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ 4*(Y:ℝ)^2*(h.divisors.card:ℝ)^3 :=
        levelF hh0 hY ((Nat.le_of_dvd hq0 hd).trans hqY) (hc.of_dvd_left hd) B hB
      _ ≤ _ := by
        have hle := card_le_card (Nat.divisors_subset_of_dvd hq0.ne' hd)
        gcongr
  · rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem gcd_weight (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q Y : ℕ), 1 ≤ Y → 1 ≤ q → q ≤ Y^2 →
      q.Coprime (6*577) →
      (∑ z ∈ range (Y+1) ×ˢ range (Y+1), Real.sqrt (Nat.gcd (F0 z.1 z.2) q)) ≤
        C * (q:ℝ)^ε * (Y:ℝ)^2 := by
  obtain ⟨C,hC,hb⟩ := bxDivisorBound (show 0 < ε/4 by positivity)
  refine ⟨4*C^4,by positivity,fun q Y hY hq hqY hc => ?_⟩
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ (q.divisors.card:ℝ))
    (hb q (by omega)) 4
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at hd
  norm_num at hd
  refine (raw_weight hY hq hqY hc).trans ?_
  rw [mul_assoc 4 (C^4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)

end HalfSun
