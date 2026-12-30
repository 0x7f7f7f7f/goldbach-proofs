import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Gcd

-- The prime power and CRT estimates use allezgavin's Sun24ExceptionalSet11Part16
-- prime constants, quartic tools and divisor identities.
open Finset S24 S24Cone
open scoped Classical
namespace HalfSun

private noncomputable def unityF (n : ℕ) [NeZero n] :=
  Finset.univ.filter (fun x : ZMod n => x^4 = 1)

private lemma unityF_mem {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ unityF n ↔ x^4 = 1 := by simp [unityF]

private lemma unityF_power {p k : ℕ} [Fact p.Prime] [NeZero (p^k)]
    (hk : 0 < k) (hc : p.Coprime (6*577)) : (unityF (p^k)).card ≤ 4 := by
  let f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  obtain ⟨s,hs,hs'⟩ := small_roots (four (1 : ZMod p) 0 0 0 (-1))
    (four_monic ..).ne_zero (four_le ..)
  refine le_trans (card_le_card_of_injOn f ?_ ?_) hs
  · intro x hx
    have hf : f x ^ 4 = 1 := by rw [← map_pow,unityF_mem.mp hx,map_one]
    apply hs'
    rw [four_eval,hf]
    ring
  · intro x hx y hy hxy
    have hf : f x ^ 4 = 1 := by rw [← map_pow,unityF_mem.mp hx,map_one]
    have hn : f x ≠ 0 := by intro h; simp [h] at hf
    let z := x^3+x^2*y+x*y^2+y^3
    have he : f z = 4*(f x)^3 := by
      simp only [z,map_add,map_pow,map_mul,← hxy]
      ring
    have hne : f z ≠ 0 := by
      rw [he]
      exact mul_ne_zero (xvGoodConsts hc).2.1 (pow_ne_zero _ hn)
    have hu : IsUnit z := by
      rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_natCast_iff_not_dvd_pow
        (Fact.out : p.Prime) hk]
      intro hd
      apply hne
      rw [← ZMod.natCast_zmod_val z,map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hz : (x-y) * z = 0 := by
      rw [show (x-y)*z = x^4-y^4 by unfold z; ring,unityF_mem.mp hx,unityF_mem.mp hy,sub_self]
    exact sub_eq_zero.mp (hu.mul_right_cancel (hz.trans (zero_mul z).symm))

private lemma unityF_all (n : ℕ) [h : NeZero n] (hc : n.Coprime (6*577)) :
    (unityF n).card ≤ n.divisors.card^2 := by
  revert h hc
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h _; exact False.elim (NeZero.ne 0 rfl)
  | one =>
    intro _ _
    have he := card_le_univ (unityF 1)
    simpa [ZMod.card] using he
  | prime_pow p k hp hk =>
    intro _ hc
    let : Fact p.Prime := ⟨hp⟩
    rw [xvDivisors_pow hp]
    refine (unityF_power hk ((Nat.coprime_pow_left_iff hk p _).mp hc)).trans ?_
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
    have he : (ZMod.chineseRemainder hmn x)^4 = 1 := by
      rw [← map_pow,unityF_mem.mp hx,map_one]
    exact mem_product.mpr ⟨unityF_mem.mpr (congrArg Prod.fst he),
      unityF_mem.mpr (congrArg Prod.snd he)⟩

private lemma reduce_zero {q : ℕ} [NeZero q] (x w : ZMod q) (hw : w*x = 0) :
    q / Nat.gcd x.val q ∣ w.val := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hg := Nat.gcd_pos_of_pos_right x.val hq
  have hd : q ∣ w.val * x.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact hw
  apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  exact hd

private lemma ratio_fourth {q : ℕ} (x : ZMod q) (c b : (ZMod q)ˣ)
    (he : (c:ZMod q)^4 * x = (b:ZMod q)^4 * x) :
    (((↑(c*b⁻¹) : ZMod q)^4 - 1)*x) = 0 := by
  apply (b.isUnit.pow 4).mul_left_cancel
  rw [mul_zero,← mul_assoc,mul_sub,mul_one,← mul_pow,Units.val_mul,
    mul_left_comm,Units.mul_inv, mul_one, sub_mul,he,sub_self]

private lemma recover_unit {q d : ℕ} [NeZero q] (hd : d ∣ q) (b c a : (ZMod q)ˣ)
    (he : (↑(c*b⁻¹) : ZMod q).val/d = (↑(a*b⁻¹) : ZMod q).val/d)
    (hr : ZMod.castHom hd (ZMod d) (↑(c*b⁻¹) : ZMod q) =
      ZMod.castHom hd (ZMod d) (↑(a*b⁻¹) : ZMod q)) : c = a := by
  apply mul_right_cancel (b := b⁻¹)
  apply Units.ext
  apply ZMod.val_injective q
  rw [← ZMod.natCast_zmod_val (↑(c*b⁻¹) : ZMod q),
    ← ZMod.natCast_zmod_val (↑(a*b⁻¹) : ZMod q),map_natCast,map_natCast] at hr
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hr
  exact (Nat.mod_add_div _ d).symm.trans (by rw [he,hm,Nat.mod_add_div])

theorem fiber_units (q : ℕ) [NeZero q] (hc : q.Coprime (6*577)) (x y : ZMod q) :
    ((Finset.univ : Finset (ZMod q)ˣ).filter (fun c : (ZMod q)ˣ => (c : ZMod q)^4 * x = y)).card ≤
      Nat.gcd x.val q * q.divisors.card ^ 2 := by
  let S := (Finset.univ : Finset (ZMod q)ˣ).filter (fun c : (ZMod q)ˣ => (c : ZMod q)^4 * x = y)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h0|⟨b,hb⟩
  · rw [h0,card_empty]
    exact Nat.zero_le _
  let g := Nat.gcd x.val q
  let d := q/g
  have hg : g ∣ q := Nat.gcd_dvd_right ..
  have hd : d ∣ q := Nat.div_dvd_of_dvd hg
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne q))
  let : NeZero d := ⟨hd0.ne'⟩
  let π := ZMod.castHom hd (ZMod d)
  let z (c : (ZMod q)ˣ) := (↑(c*b⁻¹) : ZMod q)
  let f (c : (ZMod q)ˣ) := ((z c).val / d,π (z c))
  have hbound := (unityF_all d (hc.of_dvd_left hd)).trans
    (Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hd)) 2)
  refine le_trans ?_ (Nat.mul_le_mul_left g hbound)
  rw [← card_range g, ← card_product]
  apply card_le_card_of_injOn f
  · intro c hc'
    refine mem_product.mpr ⟨mem_range.mpr ?_,unityF_mem.mpr ?_⟩
    · change (z c).val/d < g
      rw [Nat.div_lt_iff_lt_mul hd0,show g*d = q from Nat.mul_div_cancel' hg]
      exact ZMod.val_lt _
    · have he : (z c ^ 4 - 1) * x = 0 :=
        ratio_fourth x c b ((mem_filter.mp hc').2.trans (mem_filter.mp hb).2.symm)
      have hw : π (z c ^ 4 - 1) = 0 := by
        rw [← ZMod.natCast_zmod_val (z c ^ 4 - 1),map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (reduce_zero x _ he)
      rw [map_sub,map_pow,map_one] at hw
      exact sub_eq_zero.mp hw
  · intro c _ a _ he
    exact recover_unit hd b c a (congrArg Prod.fst he) (congrArg Prod.snd he)


theorem fiber (q : ℕ) [NeZero q] (hc : q.Coprime (6*577)) (x y : ZMod q) :
    ((Finset.univ : Finset (ZMod q)ˣ).filter (fun c => (c : ZMod q)^4 * x = y)).card ≤
      Nat.gcd x.val q * q.divisors.card ^ 2 := by
  refine le_trans ?_ (fiber_units q hc x y)
  refine le_trans (card_le_card ?_) (card_image_le (f := fun u : (ZMod q)ˣ => (u:ZMod q)))
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  simp only [Finset.bind_def, Finset.pure_def, mem_sup, mem_singleton] at ha
  obtain ⟨u,hu,ha⟩ := ha
  subst a
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,he⟩,rfl⟩

end HalfSun
