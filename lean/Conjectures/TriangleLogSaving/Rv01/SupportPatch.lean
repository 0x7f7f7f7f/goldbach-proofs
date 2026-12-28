import Conjectures.TriangleLogSaving.Rv01.SupportField
import Conjectures.TriangleLogSaving.Br01.Z13Odds

/-! Each rough integer in the upper half has a coordinate of its own.
Neither the clipping nor the p-weight changes its coefficient. -/
noncomputable section
namespace TriangleRv01.Support
open Filter Finset MeasureTheory
open scoped Classical
open PrimeRows (X μ P free smooth rough coord angle)
open TriangleRv03 (ix ix_inj)

variable {c : Case} {q n r : ℕ} {b : ℕ → ℝ}

lemma adjacent_le (hq : c.adjacent q) : q ≤ c.p := by
  rcases hq with rfl | rfl <;> omega

lemma prime_le (hc : c.Legal) : 2*c.p ≤ c.K :=
  le_trans (by nlinarith [hc.prime.two_le] : 2*c.p ≤ c.p^2) hc.sq

private lemma high_lt (hc : c.Legal) (hr : r ∈ c.high) : c.p < r := by
  have := (mem_filter.mp hr).2.1
  have := prime_le hc
  omega

private lemma high_mem (hr : r ∈ c.high) : r ∈ Icc 1 c.K := (mem_filter.mp hr).1

private lemma high_val (hr : r ∈ c.high) (hl : n.Prime) (hn : n ≤ c.p) :
    r.factorization n = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun hd => ((mem_filter.mp hr).2.2 n hl hd).not_ge hn)

lemma high_scale (hc : c.Legal) (a : ℝ) (r : ℕ) (hr : r ∈ c.high) : c.scaleAt a r = 1 := by
  have hp := high_val hr hc.prime le_rfl
  have hs : smooth (c.p-1) r = 1 := by
    refine prod_eq_one fun l hl => ?_
    obtain ⟨hl,hm⟩ := PrimeRows.mem.mp hl
    rw [high_val hr hl (hm.trans (Nat.sub_le ..)),pow_zero]
  have hH : 100 ≤ c.H := hc.time.log
  have hz : 0 ≤ c.Z := pow_nonneg (Real.log_nonneg (by linarith : 1 ≤ c.H)) _
  have hk : c.keep r := by
    simp only [Case.keep,hs,Nat.cast_one,Real.log_one,hp,Nat.cast_zero,zero_mul,and_self]
    exact hz
  rw [Case.scaleAt,ite_eq_left hk,hp,pow_zero]

private lemma high_angle (hc : c.Legal) (hq : c.adjacent q) (hr : r ∈ c.high)
    (x : X c.K) (t : ℝ) :
    angle q (Function.update x (ix c.K r) t) r = 2 * Real.pi * t := by
  have hqr := adjacent_le hq
  have hr1 : r ≠ 1 := by have := high_lt hc hr; have := hc.prime.two_le; omega
  have hf : free q r := fun m hm hd => lt_of_le_of_lt hqr ((mem_filter.mp hr).2.2 m hm hd)
  have hs (u : X c.K) : (∑ l ∈ P q, (r.factorization l:ℝ)*coord u l) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    obtain ⟨hl,hm⟩ := PrimeRows.mem.mp hl
    rw [high_val hr hl (hm.trans hqr),Nat.cast_zero,zero_mul]
  rw [angle,hs,zero_add,PrimeRows.r_fixed hf,ite_eq_right hr1]
  simp only [coord,ix,Function.update_self]

private lemma high_alone (hr : r ∈ c.high) (hn : n ∈ Icc 1 c.K) (hd : r ∣ n) : n = r := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have hs := (mem_filter.mp hr).2.1
  obtain ⟨m,rfl⟩ := hd
  rcases m with _|_|m
  · simp at ha
  · exact mul_one _
  have hw := Nat.mul_le_mul_left r (show 2 ≤ m+1+1 by omega)
  omega

private lemma high_else (hc : c.Legal) (hq : c.adjacent q) (hr : r ∈ c.high)
    (hn : n ∈ Icc 1 c.K) (hne : n ≠ r) (x : X c.K) (t : ℝ) :
    angle q (Function.update x (ix c.K r) t) n = angle q x n := by
  have hr' := (mem_Icc.mp (high_mem hr)).2
  have aux (l : ℕ) (hl : l ≤ c.K) (he : l ≠ r) :
      coord (Function.update x (ix c.K r) t) l = coord x l :=
    Function.update_of_ne (fun e => he (ix_inj hl hr' e)) _ _
  have hq' := (adjacent_le hq).trans_lt (high_lt hc hr)
  have hl (l : ℕ) (h : l ∈ P q) : l < r := lt_of_le_of_lt (PrimeRows.mem.mp h).2 hq'
  have he := sum_congr (s₁ := P q)
    (f := fun l => (n.factorization l:ℝ)*coord (Function.update x (ix c.K r) t) l)
    (g := fun l => (n.factorization l:ℝ)*coord x l) rfl
    (fun l h => by rw [aux l ((hl l h).le.trans hr') (hl l h).ne])
  have hd : rough q n ≠ r := fun h => hne (high_alone hr hn
    (h ▸ PrimeRows.r_dvd q (mem_Icc.mp hn).1))
  rw [angle,angle,he,aux _ ((PrimeRows.r_le q n).trans (mem_Icc.mp hn).2) hd]

lemma project (hc : c.Legal) (hq : c.adjacent q)
    (hb : ∀ n ∈ c.high, b n = 1) (d : Many.Tune) (z : ℂ) (hr : r ∈ c.high) (x : X c.K) :
    ∃ u, ∀ t, (model c q d b (Function.update x (ix c.K r) t) z).re =
      u + Osc.level c.G (Many.correction c.S d) z r *
        Osc.Tiny.cwave (Osc.offset c.G (Many.correction c.S d) z r).re t := by
  let F (x : X c.K) (n : ℕ) := ((b n:ℂ) * Osc.term c.G (c.phase q d x) z n).re
  refine ⟨(Osc.remTerm c.K z).re + ∑ n ∈ (Icc 1 c.K).erase r, F x n,?_⟩
  intro t
  let y := Function.update x (ix c.K r) t
  have he : (∑ n ∈ (Icc 1 c.K).erase r, F y n) = ∑ n ∈ (Icc 1 c.K).erase r, F x n := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hne,hn⟩ := mem_erase.mp hn
    have ha : angle q y n = angle q x n := high_else hc hq hr hn hne x t
    simp only [F,Osc.term,Case.phase,Pi.add_apply,ha]
  rw [model,part,Complex.add_re,Complex.re_sum]
  change (Osc.remTerm c.K z).re + ∑ n ∈ Icc 1 c.K, F y n = _
  rw [← sum_erase_add _ _ (high_mem hr),← add_assoc,he]
  congr 1
  unfold F
  rw [hb r hr,Complex.ofReal_one,one_mul,Case.phase,Osc.term_real]
  rw [show angle q y r = _ from high_angle hc hq hr x t]
  rfl

private lemma high_nonempty (hc : c.Legal) (hs : c.SieveLaw) : c.high.Nonempty := by
  apply card_pos.mp
  by_contra! hh
  have hu := hs.upper
  rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at hu
  exact hc.time.kp.not_ge hu

private lemma high_count (hc : c.Legal) (hs : c.SieveLaw) :
    (c.K:ℝ) ≤ 10*c.H^2*((c.high.image (ix c.K)).card:ℝ) := by
  have hi : Set.InjOn (ix c.K) ↑c.high := fun _ hn _ hm =>
    ix_inj (mem_Icc.mp (high_mem hn)).2 (mem_Icc.mp (high_mem hm)).2
  have hx : c.b.x ≤ c.H := by
    rw [hc.scale,← c.b.w1]
    exact c.b.le (by decide)
  have hh : 1 ≤ c.H := c.b.one.trans hx
  rw [card_image_of_injOn hi]
  exact hs.upper.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hx.trans (le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0)))
      (by norm_num)) (Nat.cast_nonneg _))

private lemma ix_val (hr : r ∈ c.high) : (ix c.K r).val = r := by
  change r % (c.K+1) = r
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_Icc.mp (high_mem hr)).2)

private def patch (hc : c.Legal) (hs : c.SieveLaw) (hq : c.adjacent q)
    (hb : ∀ n ∈ c.high, b n = 1) (d : Many.Tune) (z : ℂ) :
    Osc.Tiny.Patch (fun x => ((c.H:ℂ) * model c q d b x z).re) where
  ids := c.high.image (ix c.K)
  ne := (high_nonempty hc hs).image _
  f := Complex.continuous_re.comp (continuous_const.mul (model_ct c q d b z))
  c := fun i => c.H * Osc.level c.G (Many.correction c.S d) z i.val
  a := fun i => (Osc.offset c.G (Many.correction c.S d) z i.val).re
  pos i hi := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    rw [ix_val hr]
    exact mul_ne_zero hc.time.hp.ne' (Osc.level_pos (mem_Icc.mp (high_mem hr)).1 z).ne'
  size i hi := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp (high_mem hr)
    have hh : 0 < c.H := hc.time.hp
    have he := Osc.level_bound (G := c.G) (d := Many.correction c.S d) hl z
    have hr' : (r:ℝ) ≤ c.K := by exact_mod_cast hu
    rw [ix_val hr,mul_inv,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
    linarith only [he,hr',high_count hc hs,Nat.cast_nonneg (α:=ℝ) c.K]
  wave i hi x := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu⟩ := project hc hq hb d z hr x
    refine ⟨c.H*u,fun t => ?_⟩
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hu,ix_val hr]
    ring

lemma inverse_moment (hc : c.Legal) (hs : c.SieveLaw) (hq : c.adjacent q)
    (hb : ∀ n ∈ c.high, b n = 1) (d : Many.Tune) (z : ℂ) :
    (∀ᵐ x ∂μ c.K, model c q d b x z ≠ 0) ∧
    Integrable (fun x => ‖model c q d b x z‖ ^ (-(1/12) : ℝ)) (μ c.K) ∧
    (∫ x, ‖model c q d b x z‖ ^ (-(1/12) : ℝ) ∂μ c.K) ≤ c.H^4 := by
  rw [TriangleRv03.cube_law]
  obtain ⟨hne,hi,hu⟩ := (patch hc hs hq hb d z).negative
    (G := fun x => (c.H:ℂ) * model c q d b x z)
    (continuous_const.mul (model_ct c q d b z)) (fun _ => rfl)
  have hh : 100 ≤ c.H := hc.time.log
  have hp : 0 < c.H := hc.time.hp
  have h₁ : 1 ≤ c.H := by linarith
  have he (x : X c.K) :
      ‖model c q d b x z‖ ^ (-(1/12) : ℝ) = c.H ^ ((1/12):ℝ) *
        ‖(c.H:ℂ) * model c q d b x z‖ ^ (-(1/12) : ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      Real.mul_rpow hp.le (norm_nonneg _),← mul_assoc,← Real.rpow_add hp,
      show (1/12:ℝ) + -(1/12) = 0 by ring,Real.rpow_zero,one_mul]
  refine ⟨hne.mono fun _ hx hz => hx (by rw [hz,mul_zero]),?_,?_⟩
  · simp_rw [he]
    exact hi.const_mul _
  simp_rw [he]
  rw [integral_const_mul]
  have hr : c.H ^ ((1/12):ℝ) ≤ c.H :=
    (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1/12:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c.H ^ ((1/12):ℝ))).trans ?_
  have h₂ : 130 ≤ c.H^2 := by nlinarith
  exact (mul_le_mul hr h₂ (by norm_num) hp.le).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ h₁ (by decide))

end TriangleRv01.Support
