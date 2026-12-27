import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Witness
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Dilate
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Uniform

/- Adapted from allezgavin’s S24 Counting (charge_count, covering and shells).
   Separate signs before summing, so that each leaf uses one rectangular estimate. -/
open Finset S24
open scoped Classical
noncomputable section
namespace OP

private def signedPart (s : Bool) (z : ℂ) : ℝ := if s then z.re else -z.re

private lemma signed_total {E : Finset ℕ} {f : ℕ → ℂ} {s : Bool} {w : ℝ}
    (h : ∀ n ∈ E, w ≤ signedPart s (f n)) :
    (E.card : ℝ) * w ≤ ‖∑ n ∈ E, f n‖ := by
  calc
    _ = ∑ _n ∈ E, w := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, signedPart s (f n) := sum_le_sum h
    _ = signedPart s (∑ n ∈ E, f n) := by
      cases s <;> simp [signedPart,Complex.re_sum,sum_neg_distrib]
    _ ≤ _ := by
      unfold signedPart
      split
      · exact Complex.re_le_norm _
      · exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)

private abbrev Pick := ℕ × ℕ × ℕ × ℕ × ℕ × Bool

private def picks (L Y : ℕ) : Finset Pick :=
  range (L*Y) ×ˢ range (L*Y) ×ˢ Icc 1 4 ×ˢ Icc 1 Y ×ˢ range 4 ×ˢ univ

private def piece (P L : ℕ) (w : ℝ) (t : Pick) : Finset ℕ :=
  let (x,y,r,p,j,s) := t
  (band P).filter fun n => (P:ℝ)^2 * w ≤ signedPart s (err P L r n x y p j)

private lemma covered {P L Y : ℕ} {w : ℝ} (hw : ∀ n ∈ band P, Win P L Y n w) :
    band P ⊆ (picks L Y).biUnion (piece P L w) := by
  intro n hn
  obtain ⟨x,y,r,p,j,hx,hy,hr,hr',hp,hp',hj,hh⟩ := hw n hn
  have hs : ∃ s : Bool, |(err P L r n x y p j).re| =
      signedPart s (err P L r n x y p j) := by
    rcases le_total 0 (err P L r n x y p j).re with h|h
    · exact ⟨true,abs_of_nonneg h⟩
    · exact ⟨false,abs_of_nonpos h⟩
  obtain ⟨s,hs⟩ := hs
  refine mem_biUnion.mpr ⟨(x,y,r,p,j,s),?_,mem_filter.mpr ⟨hn,hh.trans_eq hs⟩⟩
  simp only [picks,mem_product,mem_range,mem_Icc,mem_univ]
  exact ⟨hx,hy,⟨hr,hr'⟩,⟨hp,hp'⟩,hj,trivial⟩

private lemma picks_count (L Y : ℕ) :
    ((picks L Y).card:ℝ) = 32 * (L:ℝ)^2 * (Y:ℝ)^3 := by
  simp [picks,card_product,Nat.card_Icc]
  ring

private lemma piece_bound {P L Y : ℕ} {V₀ c η : ℝ} (hL : 1 ≤ L) (hl : 6*577 ∣ L)
    (hP : 1 ≤ P) (hη : 0 < η) (hv : 0 < V₀) (hc : 0 < c)
    (hD : ∀ M : ℕ, 1 ≤ M → 6*577 ∣ M → ∀ x y : ℕ,
      RectBound P M x y (V₀ * (P:ℝ)^powErr η))
    {t : Pick} (ht : t ∈ picks L Y) :
    ((piece P L (c/(P:ℝ)^η) t).card:ℝ) ≤ price (fullCost/c) V₀ η * (P:ℝ)^powTotal η := by
  rcases t with ⟨x,y,r,p,j,s⟩
  simp only [picks,mem_product,mem_range,mem_Icc] at ht
  obtain ⟨_,_,⟨hr,hr'⟩,⟨hp,_⟩,_,_⟩ := ht
  let E := piece P L (c/(P:ℝ)^η) (x,y,r,p,j,s)
  have he : ∀ n ∈ E, slab P n := by
    intro n hn
    obtain ⟨hm,hlo⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact ⟨hlo,(mem_Icc.mp (mem_filter.mp hm).1).2⟩
  have hs : ∀ n ∈ E, (P:ℝ)^2 * (c/(P:ℝ)^η) ≤ signedPart s (err P L r n x y p j) :=
    fun _ hn => (mem_filter.mp hn).2
  have hM := hD (L*p) (Nat.mul_pos hL hp) (hl.trans (dvd_mul_right L p)) x y
  have h := (signed_total (f := fun n => err P L r n x y p j) hs).trans
    (dil_error_bound hP hr hr' (b := p^j) (L := L) (show 0 < p^j from pow_pos (show 0 < p from hp) j) he hM)
  apply charge_count hP hη hv
  have hp' : (0:ℝ) < P := by exact_mod_cast hP
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  apply (le_div_iff₀ hc).mpr at h
  exact h.trans_eq (by ring)

private lemma band_budget (hw : HasWitness) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ) (p : ℕ), 0 < K ∧ ∀ P : ℕ, p ≤ P →
      ((band P).card:ℝ) ≤ K * (P:ℝ)^powTotal (4*ε/5) := by
  let δ := min (4*ε/29) (1/24)
  have hδ : 0 < δ := by unfold δ; positivity
  have hη : 0 < 4*δ := by positivity
  obtain ⟨L,c,P₀,hL,hl,hc,hW⟩ := hw δ hδ (min_le_right ..)
  obtain ⟨V₀,hv,hD⟩ := uniform (4*δ) hη
  let T := price (fullCost/c) V₀ (4*δ)
  have ht : 0 < T := price_pos (div_pos fullCost_pos hc) hv hη
  refine ⟨32 * (L:ℝ)^2 * T, max 1 P₀, by positivity, ?_⟩
  intro P hp
  obtain ⟨hP,hP₀⟩ := max_le_iff.mp hp
  have hp1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hp0 : (0:ℝ) < P := lt_of_lt_of_le one_pos hp1
  obtain ⟨Y,_,hy,hw'⟩ := hW P hP₀ hP
  have hh := covered hw'
  refine (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hi => piece_bound hL hl hP hη hv hc
    (fun M hm hd x y => hD M hm hd P x y hP) hi)).trans ?_
  rw [sum_const,nsmul_eq_mul,picks_count]
  calc
    _ ≤ 32 * (L:ℝ)^2 * ((P:ℝ)^(3*δ))^3 * (T * (P:ℝ)^powTotal (4*δ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hy 3) (by positivity))
          (mul_nonneg ht.le (by positivity))
    _ = 32 * (L:ℝ)^2 * T * (P:ℝ)^(3*δ*(↑(3:ℕ):ℝ) + powTotal (4*δ)) := by
      rw [Real.rpow_add hp0,Real.rpow_mul_natCast hp0.le]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hp1
      have hd : δ ≤ 4*ε/29 := min_le_left ..
      unfold powTotal
      push_cast
      linarith

private lemma missing_split {P X : ℕ} (hl : 512*P^4 ≤ X) (hu : X ≤ top P) :
    (missing X).card ≤ (missing (X/4)).card + (band P).card := by
  have hs : missing X ⊆ missing (X/4) ∪ band P := by
    intro n hn
    obtain ⟨h,hno⟩ := mem_filter.mp hn
    obtain ⟨h1,hX⟩ := mem_Icc.mp h
    by_cases he : n ≤ X/4
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,he⟩,hno⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hX.trans hu⟩,hno⟩,by omega⟩)
  exact (card_le_card hs).trans (card_union_le ..)

private lemma missing_small (X : ℕ) : (missing X).card ≤ X := by
  unfold missing
  exact (card_filter_le ..).trans (by simp)

private lemma finish_shells {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (p : ℕ) (hp : 6 ≤ p)
    (hh : ∀ P : ℕ, p ≤ P → ((band P).card:ℝ) ≤ K * (P:ℝ)^powTotal (4*ε/5))
    {C : ℝ} (h1 : 2*K ≤ C) (h2 : ((512*p^4:ℕ):ℝ) ≤ C) (X : ℕ) :
    ((missing X).card:ℝ) ≤ C * (X:ℝ)^expo ε := by
  have hC : 0 ≤ C := by linarith
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hz : X = 0
    · rw [show (missing X).card = 0 by have := missing_small X; omega,Nat.cast_zero]
      positivity
    have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hz
    by_cases hx : 512 * p^4 ≤ X
    · obtain ⟨P,hp',hlo,hhi⟩ := chooseScale hp hx
      have he := (hh P hp').trans (mul_le_mul_of_nonneg_left (pow_budget hlo hε) hK.le)
      have h4 := ih (X/4) (by omega)
      have hh4 := mul_le_mul_of_nonneg_left (split_power hε X).1 hC
      have hhC := mul_le_mul_of_nonneg_right h1
        (show (0:ℝ) ≤ (X:ℝ)^expo ε by positivity)
      have hb := Nat.cast_le (α:=ℝ) |>.mpr (missing_split hlo hhi)
      push_cast at hb
      linarith only [h4,hh4,hhC,he,hb]
    refine (Nat.cast_le.mpr ((missing_small X).trans (le_of_not_ge hx))).trans (h2.trans ?_)
    exact le_mul_of_one_le_right hC
      (Real.one_le_rpow (by exact_mod_cast hX) (by unfold expo; positivity))


theorem finish_bound (hw : HasWitness) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((missing X).card:ℝ) ≤ C * (X:ℝ)^((11:ℝ)/16+ε) := by
  intro ε hε
  obtain ⟨K,p,hK,hh⟩ := band_budget hw hε
  let M := max 6 p
  let C : ℝ := max (2*K) ((512*M^4:ℕ):ℝ)
  refine ⟨C,lt_of_lt_of_le (by positivity : (0:ℝ) < 2*K) (le_max_left ..), fun X _ => ?_⟩
  exact finish_shells hε hK M (le_max_left ..)
    (fun P hp => hh P (le_trans (le_max_right ..) hp)) (le_max_left ..) (le_max_right ..) X

end OP
end
