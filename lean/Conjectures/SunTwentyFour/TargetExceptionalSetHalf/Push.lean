import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- Uses the Sun24ExceptionalSet11Part16 polynomial, counting and completion
-- results of allezgavin, including the digit equivalence and divisor bound.
open Finset S24
open scoped Classical
namespace HalfSun
open S24Cone

private theorem prime_count (p n : ℕ) [Fact p.Prime] : rho p n ≤ p * 4 := by
  rw [MT.rho_mod]
  refine le_trans (b := tally (fun z : XVPair p => MT.form z.1 z.2 = (n : ZMod p))) ?_ ?_
  · apply card_le_card
    intro z hz
    simp only [mem_filter,mem_univ,true_and]
    exact MT.mem_res.mp hz
  rw [tally_swap]
  refine (tally_fibre (m := 4) ?_).trans_eq (by rw [ZMod.card])
  intro t
  let P := four 1 0 (t^2) (12*t^3) (36*t^4)
  have hd : P.natDegree = 4 := four_deg _ _ _ _ _ one_ne_zero
  refine (tally_mono ?_).trans (pol_fibre P (by omega) hd.le (n : ZMod p))
  intro a ha
  change MT.form a t = (n : ZMod p) at ha
  rw [← ha]
  dsimp [P]
  rw [four_eval]
  unfold MT.form
  ring

private theorem lift_count (p m n : ℕ) [NeZero p] [NeZero m] :
    rho (p*m) n ≤ rho p n * m^2 := by
  let e := xvDigitEquiv p m
  let f := ZMod.castHom (dvd_mul_right p m) (ZMod p)
  have red (x : ZMod (p*m)) : f x = (e.symm x).1 := by
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    change f ((↑(a.val+p*b.val) : ZMod (p*m))) = a
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  let g (z : XVPair (p*m)) : XVPair p × XVPair m :=
    (((e.symm z.1).1,(e.symm z.2).1), ((e.symm z.1).2,(e.symm z.2).2))
  rw [MT.rho_mod, MT.rho_mod]
  have hg : Set.InjOn g (MT.residues (p*m) n) := by
    intro z _ y _ h
    simp only [g,Prod.mk.injEq] at h
    exact Prod.ext (e.symm.injective (Prod.ext h.1.1 h.2.1))
      (e.symm.injective (Prod.ext h.1.2 h.2.2))
  have hs : Set.MapsTo g (MT.residues (p*m) n)
      ((MT.residues p n ×ˢ univ) : Finset (XVPair p × XVPair m)) := by
    intro z hz
    have h := congrArg f (MT.mem_res.mp hz)
    rw [MT.form_map, map_natCast, red, red] at h
    apply mem_product.mpr
    exact ⟨MT.mem_res.mpr h,mem_univ _⟩
  simpa only [card_product,card_univ,Fintype.card_prod,ZMod.card,sq] using
    card_le_card_of_injOn g hs hg

private theorem rho_bound (q n : ℕ) (hq : q ≠ 0) :
    rho q n * xvRad q ≤ q.divisors.card ^ 2 * q ^ 2 := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun hn => (hn rfl).elim
  | one => simp [MT.rho_one, xvRad]
  | prime_pow p k hp hk =>
    intro _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let : Fact p.Prime := ⟨hp⟩
    rw [xvDivisors_pow hp, xvRad, Nat.primeFactors_pow_succ, hp.primeFactors, prod_singleton,
      pow_succ']
    calc
      _ ≤ (p * 4 * (p ^ j)^2) * p :=
        Nat.mul_le_mul_right _ ((lift_count p (p^j) n).trans
          (Nat.mul_le_mul_right _ (prime_count p n)))
      _ = 2^2 * (p * p^j)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  | coprime a b ha hb hc ihA ihB =>
    intro _
    have hr : xvRad (a*b) = xvRad a * xvRad b := by
      simp [xvRad,hc.primeFactors_mul,prod_union hc.disjoint_primeFactors]
    have hA : a ≠ 0 := by omega
    have hB : b ≠ 0 := by omega
    rw [MT.rho_mul hA hB hc, hr, hc.card_divisors_mul]
    calc
      _ = (rho a n * xvRad a) * (rho b n * xvRad b) := by ring
      _ ≤ (a.divisors.card^2 * a^2) * (b.divisors.card^2 * b^2) :=
        Nat.mul_le_mul (ihA hA) (ihB hB)
      _ = _ := by ring

section
variable {q : ℕ} [NeZero q]
open scoped ComplexConjugate

private noncomputable def wave (h z : XVPair q) : ℂ :=
  ZMod.stdAddChar (h.1*z.1+h.2*z.2)

private theorem orth (h k : XVPair q) :
    (∑ z : XVPair q, wave h z * conj (wave k z)) =
      if h = k then (q : ℂ)^2 else 0 := by
  have step (x y : ZMod q) : wave h (x,y) * conj (wave k (x,y)) =
      ZMod.stdAddChar (x*(h.1-k.1)) * ZMod.stdAddChar (y*(h.2-k.2)) := by
    unfold wave
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [step, ← mul_sum, ← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    ZMod.card, sub_eq_zero]
  by_cases h₁ : h.1 = k.1 <;> by_cases h₂ : h.2 = k.2 <;>
    simp [Prod.ext_iff,h₁,h₂,sq]

private theorem parseval (a : XVPair q → ℂ) :
    (∑ z : XVPair q, ‖∑ h : XVPair q, a h * wave h z‖^2) =
      (q : ℝ)^2 * ∑ h : XVPair q, ‖a h‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    ← Complex.mul_conj',map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  have step (k z : XVPair q) :
      (a k * wave k z) * (conj (a h) * conj (wave h z)) =
      (a k * conj (a h)) * (wave k z * conj (wave h z)) := by ring
  simp_rw [step, ← mul_sum, orth]
  simp [mul_comm]

private def rot (c : (ZMod q)ˣ) : Equiv.Perm (XVPair q) :=
  Equiv.prodCongr c.mulLeft c.mulLeft

private noncomputable def plane (w : ZMod q → ℂ) (B D : Finset ℕ) (z : XVPair q) : ℂ :=
  ∑ c : (ZMod q)ˣ, w c * xvCentered q B D (rot c⁻¹ z)

private theorem plane_exp (w : ZMod q → ℂ) (B D : Finset ℕ) (z : XVPair q) :
    plane w B D z = ∑ h : XVPair q,
      (∑ c : (ZMod q)ˣ, w c * xvPairCoeff q B D (rot c h)) * wave h z := by
  unfold plane
  simp_rw [xvCentered_inv, mul_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset (XVPair q))) (t := (univ : Finset (ZMod q)ˣ))]
  apply sum_congr rfl
  intro c _
  rw [← Equiv.sum_comp (rot c)]
  apply sum_congr rfl
  intro h _
  rw [mul_assoc]
  congr 2
  change ZMod.stdAddChar ((c.val*h.1)*((c⁻¹).val*z.1)+(c.val*h.2)*((c⁻¹).val*z.2)) = _
  unfold wave
  rw [mul_mul_mul_comm c.val h.1, mul_mul_mul_comm c.val h.2, Units.mul_inv, one_mul, one_mul]

private theorem pushed (w : ZMod q → ℂ) (B D : Finset ℕ) (x : ZMod q) :
    mix w (raw q (B ×ˢ D)) x =
      ∑ z ∈ univ.filter (fun z : XVPair q => xvPairForm z = x), plane w B D z := by
  unfold mix plane raw
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [xvV_center,ZMod.natCast_zmod_val,← Equiv.sum_comp (rot c⁻¹), sum_filter, mul_sum]
  apply sum_congr rfl
  intro z _
  have hom : xvF (rot c⁻¹ z).1 (rot c⁻¹ z).2 =
      ((c⁻¹ : (ZMod q)ˣ) : ZMod q)^4 * xvPairForm z := by
    change xvF (↑(c⁻¹) * z.1) (↑(c⁻¹) * z.2) = _
    unfold xvPairForm xvF
    ring
  rw [hom]
  have he : ∀ y : ZMod q, ((c⁻¹ : (ZMod q)ˣ) : ZMod q)^4 * y =
      ((c⁻¹ : (ZMod q)ˣ) : ZMod q)^4 * x ↔ y = x :=
    fun _ => ((c⁻¹).isUnit.pow 4).mul_right_inj
  simp [he]

private theorem plane_bound (w : ZMod q → ℂ) (B D : Finset ℕ) (hw : ∀ t, ‖w t‖ ≤ 1) :
    (∑ z : XVPair q, ‖plane w B D z‖^2) ≤
      (q:ℝ)^2 * ∑ h : XVPair q, (∑ c : (ZMod q)ˣ, ‖xvPairCoeff q B D (rot c h)‖)^2 := by
  simp_rw [plane_exp]
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun h _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw c)

private theorem mass_bound (w : ZMod q → ℂ) (B D : Finset ℕ)
    {K : ℝ} (hb : ∀ n : ℕ, (rho q n : ℝ) ≤ K) :
    mass (mix w (raw q (B ×ˢ D))) ≤ K * ∑ z : XVPair q, ‖plane w B D z‖^2 := by
  unfold mass
  have hm : ∀ z ∈ (univ : Finset (XVPair q)), xvPairForm z ∈ (univ : Finset (ZMod q)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm (fun z => ‖plane w B D z‖^2), mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : (univ.filter (fun z : XVPair q => xvPairForm z = x)) = MT.residues q x.val := by
    ext z
    rw [mem_filter,MT.mem_res,ZMod.natCast_zmod_val]
    exact and_iff_right (mem_univ _)
  have hk := hb x.val
  rw [MT.rho_mod] at hk
  rw [pushed,he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right hk (by positivity))

end

theorem push (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], q.Coprime (6*577) →
      (∀ x : ℕ, (rho q x:ℝ) ≤ C * (q:ℝ)^ε * q^2 / xvRad q) ∧
      (∀ (B D : Finset ℕ) (w : ZMod q → ℂ), (∀ t, ‖w t‖ ≤ 1) →
        mass (mix w (raw q (B ×ˢ D))) ≤
        (C * (q:ℝ)^ε * q^2 / xvRad q) * (q:ℝ)^2 *
          ∑ h : XVPair q, (∑ c : (ZMod q)ˣ, ‖xvPairCoeff q B D
            ((c:ZMod q)*h.1,(c:ZMod q)*h.2)‖)^2) := by
  obtain ⟨C,hC,ht⟩ := bxDivisorBound (show 0 < ε / 2 by positivity)
  refine ⟨C^2,by positivity,fun q _ _ => ?_⟩
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ (q.divisors.card : ℝ))
    (ht q (NeZero.ne q)) 2
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at hd
  norm_num at hd
  have hr : (0 : ℝ) < xvRad q := by exact_mod_cast xvRad_pos q
  have hb (n : ℕ) : (rho q n : ℝ) ≤ C^2 * (q : ℝ)^ε * q^2 / xvRad q := by
    apply (le_div_iff₀ hr).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ (q:ℝ)^2 by positivity))
    exact_mod_cast rho_bound q n (NeZero.ne q)
  refine ⟨hb,fun B D w hw => ?_⟩
  rw [mul_assoc]
  exact (mass_bound w B D hb).trans
    (mul_le_mul_of_nonneg_left (plane_bound w B D hw) (by positivity))

end HalfSun
