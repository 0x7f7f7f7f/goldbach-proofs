import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup047

-- SPDX-License-Identifier: Apache-2.0

section
-- ToneSum
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}

lemma when_used {u : Tune A} (hd : d ⊆ A) :
    d = used u ↔ ∀ p : A, p.val ∈ d ↔ u p ≠ 1 := by
  constructor
  · rintro rfl p
    exact mem_used _ _
  intro h
  ext p
  by_cases hp : p ∈ A
  · exact (h ⟨p,hp⟩).trans (mem_used u ⟨p,hp⟩).symm
  exact iff_of_false (mt (@hd p) hp) (mt (@used_sub A u p) hp)

lemma play_prod (hd : d ⊆ A) (y : O) (u : Tune A) :
    (∏ p : A, play d y p.val (u p)) =
      if d = used u then (fare u:ℂ) * tone u y else 0 := by
  split
  · rename_i he
    rw [fare,Complex.ofReal_prod,tone_apply,← prod_mul_distrib]
    exact prod_congr rfl fun p _ => ite_eq_left ((when_used hd).mp he p)
  rename_i hh
  rw [when_used hd] at hh
  obtain ⟨p,hp⟩ := not_forall.mp hh
  exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

lemma ram_play (hp : ∀ p ∈ A, Prime p) (hd : d ⊆ A) (y : O) :
    (ram d (divisors A y):ℂ) = ∑ u : Tune A,
      if d = used u then (fare u:ℂ) * tone u y else 0 := by
  rw [score_on hp hd,Fintype.prod_sum]
  exact sum_congr rfl fun u _ => play_prod hd y u

theorem blend_tone (hp : ∀ p ∈ A, Prime p) (c : Row → ℝ) (y : O) :
    (blend A c ram (divisors A y):ℂ) = ∑ u : Tune A,
      (c (used u):ℂ) * ((fare u:ℂ) * tone u y) := by
  simp only [blend,Complex.ofReal_sum,Complex.ofReal_mul]
  have hs (d : Row) (hd : d ∈ A.powerset) :
      (c d:ℂ)*(ram d (divisors A y):ℂ) = ∑ u : Tune A,
        if d = used u then (c d:ℂ) * ((fare u:ℂ) * tone u y) else 0 := by
    simp only [ram_play hp (mem_powerset.mp hd),mul_sum,mul_ite,mul_zero]
  rw [sum_congr rfl hs,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [sum_ite_eq',mem_powerset,used_sub,ite_true]

end
end Sixteen.Front.High

end

section
-- NotePair
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}

lemma pitch_le {p : Ideal O} (v : Note p) :
    pitch v ≤ prob p + (if v=1 then 1 else 0) := by
  unfold pitch
  split
  · exact le_add_of_nonneg_left (prob_nn _)
  rw [add_zero]

lemma pitch_move {p : Ideal O} (u v : Note p) :
    pitch (v⁻¹ * u) ≤ prob p + (if v=u then 1 else 0) := by
  simpa only [inv_mul_eq_one,eq_comm (a:=u) (b:=v)] using pitch_le (v⁻¹*u)

lemma atom_price {p : Ideal O} (hp : Prime p) (u : Note p) :
    (∑ v : Note p, pitch v * pitch (v⁻¹ * u)) ≤
      (if u=1 then (1:ℝ) else 0) + 3*prob p := by
  have he (v : Note p) :
      pitch v * pitch (v⁻¹*u) ≤
        prob p * prob p + (if v=u then prob p else 0) +
        (if v=1 then prob p + (if u=1 then 1 else 0) else 0) := by
    refine (mul_le_mul (pitch_le v) (pitch_move u v) (pitch_nn _)
      ((pitch_nn _).trans (pitch_le v))).trans_eq ?_
    by_cases h : v=1
    · subst v; by_cases hu : u=1 <;> simp [hu,Ne.symm,eq_comm] <;> ring
    simp only [ite_eq_right h]
    split <;> ring
  refine (sum_le_sum fun v _ => he v).trans ?_
  have ht : (p.absNorm:ℝ)*prob p = 1 := by
    have hp' := Nat.cast_pos (α:=ℝ) |>.mpr (absNorm_pos hp.ne_zero)
    rw [prob,mul_one_div,div_self hp'.ne']
  simp only [sum_add_distrib,sum_const,card_univ,Note,AddChar.card_eq,resField_card hp,
    nsmul_eq_mul,← mul_assoc,ht,one_mul,sum_ite_eq',mem_univ,ite_true]
  linarith

lemma pitch_cover {p : Ideal O} (hp : Prime p) (u : Note p) :
    (∑ v : Note p, pitch v * pitch (v⁻¹ * u)) ≤
      (1+3*prob p) * ((if u=1 then 1 else 3)*pitch u) := by
  refine (atom_price hp u).trans ?_
  unfold pitch
  split
  · simp
  nlinarith only [sq_nonneg (prob p)]

end
end Sixteen.Front.High

end

section
-- TonePair
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}

lemma pitch_duty (h : RangeInfo A L) :
    ∏ p : A, (1+3*prob p.val) ≤ L^32 := by
  have hx := duty h
  rw [← prod_add_one,← prod_attach A] at hx
  refine le_trans (prod_le_prod₀ ?_ ?_) hx
  · exact fun p _ => add_nonneg zero_le_one (mul_nonneg (by norm_num) (prob_nn _))
  exact fun p _ => by linarith only [prob_nn p.val]

lemma pitch_size (u : Tune A) :
    ∏ p : A, (if u p = 1 then (1:ℝ) else 3) = 3^(used u).card := by
  rw [← prod_const,used,prod_filter,← prod_attach A]
  refine prod_congr rfl fun p _ => ?_
  by_cases h : u p=1 <;> simp [h]

theorem fare_pair (h : RangeInfo A L) (u : Tune A) :
    (∑ v : Tune A, fare v * fare (v⁻¹*u)) ≤ L^32 * (3^(used u).card * fare u) := by
  have he (v : Tune A) :
      fare v * fare (v⁻¹*u) = ∏ p : A, pitch (v p) * pitch ((v p)⁻¹*u p) := by
    rw [prod_mul_distrib]; rfl
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (p : A) (v : Note p.val) => pitch v * pitch (v⁻¹*u p))]
  refine (prod_le_prod₀
    (fun p _ => sum_nonneg fun v _ => mul_nonneg (pitch_nn _) (pitch_nn _))
    (fun p _ => pitch_cover (h.prime _ p.property) (u p))).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,pitch_size]
  exact mul_le_mul_of_nonneg_right (pitch_duty h)
    (mul_nonneg (by positivity) (fare_nn u))

lemma fare_sq (h : RangeInfo A L) : ∑ u : Tune A, fare u ^ 2 ≤ L^32 := by
  have he (v : Tune A) : fare (v⁻¹) = fare v := by
    rw [fare,fare]
    exact prod_congr rfl fun p _ => by simp [pitch]
  have hf : used (1 : Tune A) = ∅ := by simp [used]
  have hg : fare (1 : Tune A) = 1 := by simp [fare,pitch]
  simpa only [he,hf,card_empty,pow_zero,hg,mul_one,sq] using fare_pair h 1

end
end Sixteen.Front.High

end

section
-- TonePrice
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {A J d e : Row} {n H Q : ℕ} {x y : O} {L M : ℝ} {ρ : Freq}
variable {s : Finset (Tune A)} {D : ℝ}

lemma fare_upper {v : Tune A} (hv : M ≤ rank v) (hm : 0 < M) : fare v ≤ 1/M := by
  rw [fare_eq]
  exact one_div_le_one_div_of_le hm hv

lemma fare_lower (hp : ∀ p ∈ A, Prime p) {v : Tune A} (hv : rank v ≤ M) :
    1 ≤ M * fare v := by
  rw [fare_eq,mul_one_div]
  exact (one_le_div (Nat.cast_pos.mpr (rank_pos hp _))).mpr hv

lemma tone_count (h : RangeInfo A L) (hs : ∀ v ∈ s, rank v ≤ M) :
    (s.card:ℝ) ≤ M^2 * L^32 := by
  have he : (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun _ _ _ => sq_nonneg _)).trans (fare_sq h)) (sq_nonneg M))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_pow]
  exact one_le_pow₀ (fare_lower h.prime (hs v hv))

lemma tone_mass (h : RangeInfo A L) (hm : 0 ≤ M) (hs : ∀ v ∈ s, rank v ≤ M) :
    (∑ v ∈ s, fare v) ≤ M * L^32 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun _ _ _ => sq_nonneg _)).trans (fare_sq h)) hm)
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [sq,← mul_assoc]
  exact le_mul_of_one_le_left (fare_nn _) (fare_lower h.prime (hs v hv))

lemma tone_short {j Y : ℕ} (hY : 1 < Y) (ha : ∀ p ∈ A, Y ≤ Ideal.absNorm p)
    {v : Tune A} (hu : rank v ≤ Y^j) : (used v).card ≤ j := by
  apply (Nat.pow_le_pow_iff_right hY).mp
  refine le_trans ?_ hu
  rw [← prod_const]
  exact prod_le_prod' fun p h => ha p (used_sub _ h)

lemma fare_flip (v : Tune A) : fare (v⁻¹) = fare v := by
  rw [fare,fare]
  exact prod_congr rfl fun p _ => by simp [pitch]

lemma fare_path (h : RangeInfo A L) (u : Tune A) :
    (∑ v : Tune A, fare v * fare (v/u)) ≤ L^32 * (3^(used u).card * fare u) := by
  have he (v : Tune A) : fare (v/u) = fare (v⁻¹*u) := by
    rw [← fare_flip (v/u),inv_div,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  exact fare_pair h u

end
end Sixteen.Front.High

end

section
-- PhaseLinks
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}

def Near (φ : O →+ G) (H : ℕ) (ξ η : Dual G) (ρ : Freq) (δ : ℝ) :=
  Local H (pull φ 1 (η-ξ)) ρ δ

omit [Fintype G] in
lemma Near.flip (h : Near φ H ξ η ρ δ) : Near φ H η ξ ρ⁻¹ δ := by
  intro x hx
  have he := h (-x) (by rwa [ht_neg])
  rw [show ξ - η = -(η - ξ) by abel, pull_eval, AddChar.neg_apply,AddChar.inv_apply]
  simpa only [pull_eval,mul_neg,map_neg] using he

lemma char_ratio (a b c d : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1) :
    ‖a/b-c/d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  have hb' := norm_ne_zero_iff.mp (by rw [hb]; norm_num : ‖b‖ ≠ 0)
  have hd' := norm_ne_zero_iff.mp (by rw [hd]; norm_num : ‖d‖ ≠ 0)
  have he : a/b-c/d = (a-c)/b + c * (d-b)/(b*d) := by field_simp; ring
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_div,norm_div,norm_mul,norm_mul,hb,hc,hd,norm_sub_rev d b]
  ring

lemma Near.bridge (h : Near φ H ξ η (θ*ρ) (1/16))
    (h' : Near φ H ζ η (θ*σ) (1/16))
    (ht : ∀ x, ‖θ x‖ = 1) (hr : ∀ x, ‖ρ x‖ = 1) (hs : ∀ x, ‖σ x‖ = 1) :
    Near φ H ξ ζ (ρ/σ) (1/8) := by
  intro x hx
  have he := char_ratio (pull φ 1 (η-ξ) x) (pull φ 1 (η-ζ) x)
    ((θ*ρ) x) ((θ*σ) x) (pull_unit _ _ _ _) (by simp [ht,hr]) (by simp [ht,hs])
  have h₁ : pull φ 1 (η-ξ) x / pull φ 1 (η-ζ) x = pull φ 1 (ζ-ξ) x := by
    rw [show ζ - ξ = (η - ξ) - (η - ζ) by abel]
    simp only [pull_eval,AddChar.sub_apply,AddChar.map_neg_eq_inv,div_eq_mul_inv]
  have h₂ : ((θ*ρ) x) / ((θ*σ) x) = (ρ/σ) x := by
    rw [mul_apply,mul_apply,AddChar.div_apply']
    exact mul_div_mul_left _ _ (norm_ne_zero_iff.mp (by rw [ht]; norm_num))
  rw [h₁,h₂] at he
  linarith only [he,h x hx,h' x hx]

end
end Sixteen.Front.High

end

section
-- Thin
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {t : Finset (Dual G)}

def tuneBy (z : O) (ρ : Freq) := ρ.compAddMonoidHom (AddMonoidHom.mulLeft z)

lemma tune_finite (h : FinitePhase Q ρ) (z : O) : FinitePhase Q (tuneBy z ρ) := by
  obtain ⟨p,hp,hq,h⟩ := h
  exact ⟨p,hp,hq,fun x y he => h _ _ (show z*x - z*y ∈ p by
    rw [← mul_sub]; exact p.mul_mem_left z he)⟩

lemma pull_link (φ : O →+ G) (ξ η : Dual G) (z y : O) :
    pull φ 1 (η-ξ) (z*y) * pull φ z ξ y = pull φ z η y := by
  simp only [pull_eval,one_mul,AddChar.sub_apply,AddChar.map_neg_eq_inv,
    mul_assoc,inv_mul_cancel₀ (show ξ (φ (z*y)) ≠ 0 from norm_pos_iff.mp
      (by rw [AddChar.norm_apply]; exact zero_lt_one)),mul_one]

lemma Near.transfer (h : Near φ H ξ η (θ*ρ) δ)
    (hz : geoConst K*ht z*B ≤ H) :
    Local B (pull φ z η) ((pull φ z ξ * tuneBy z θ) * tuneBy z ρ) δ := by
  intro y hy
  have he := h (z*y) ((ht_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left hy (mul_nonneg (geoConst_pos K).le (ht_nonneg _))).trans hz))
  rw [← pull_link φ ξ η z y,mul_apply,mul_apply]
  change ‖_ - pull φ z ξ y * θ (z*y) * ρ (z*y)‖ ≤ _
  rw [mul_assoc (pull φ z ξ y),mul_comm (pull φ z ξ y),← sub_mul,norm_mul,pull_unit,mul_one]
  exact he

def Thin (φ : O →+ G) (H Q : ℕ) (s : Finset (Dual G)) (M : ℝ) :=
  ∀ (ξ : Dual G) (θ : Freq) (t : Finset (Dual G)),
    (∀ x, ‖θ x‖ = 1) → t ⊆ s →
    (∀ η ∈ t, ∃ ρ, FinitePhase Q ρ ∧ Near φ H ξ η (θ*ρ) (1/8)) → t.card ≤ M

def Spread (φ : O →+ G) (z : O) (B : ℕ) (D : ℝ) :=
  ∀ (θ : Freq) (s : Finset (Dual G)), (∀ x, ‖θ x‖ = 1) →
    (∀ η ∈ s, Local B (pull φ z η) θ (1/2)) → s.card ≤ D

lemma spread (hB : 0 < B) (hi : Set.InjOn (fun x => φ (z*x)) (↑(cubeBase B):Set O))
    (hd : 4*Fintype.card (Dual G) ≤ D * B^8) :
    Spread φ z B D := by
  intro θ s ht hs
  exact le_of_mul_le_mul_right ((local_grid hB ht hi hs).trans hd) (by positivity)

end
end Sixteen.Front.High

end

section
-- ThinCount
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}

lemma thin_intro (hz : geoConst K*ht z*B ≤ H) (hs : Spread φ z B D)
    (hc : ∀ (θ : Freq) (f : Dual G → Freq) (t : Finset (Dual G)), (∀ x, ‖θ x‖ = 1) →
      t ⊆ s → Approx B Q θ f (pull φ z) t D → t.card ≤ M) :
    Thin φ H Q s M := by
  intro ξ θ t ht hh hρ
  choose! f hf hg using hρ
  let w := pull φ z ξ * tuneBy z θ
  have hw (x) : ‖w x‖ = 1 := by
    change ‖pull φ z ξ x * θ (z*x)‖ = _
    rw [norm_mul,pull_unit,ht,mul_one]
  refine hc w (fun η => tuneBy z (f η)) t hw hh ?_
  intro η hη
  have hp := tune_finite (hf η hη) z
  refine ⟨hp,fun x hx => ((hg η hη).transfer hz x hx).trans (by norm_num),?_⟩
  refine hs (w * tuneBy z (f η)) _ (fun x => ?_) ?_
  · rw [mul_apply,norm_mul,hw,hp.norm,mul_one]
  intro ν hν x hx
  obtain ⟨hν,he⟩ := mem_filter.mp hν
  change tuneBy z (f ν) = tuneBy z (f η) at he
  rw [← he]
  exact ((hg ν hν).transfer hz x hx).trans (by norm_num)

lemma thin_card (h : (s.card:ℝ) ≤ M) :
    Thin φ H Q s M := fun _ _ _ _ hs _ => (Nat.cast_le.mpr (card_le_card hs)).trans h

lemma thin_whole (hd : Spread φ 1 H D) (h : ∀ x, ‖ρ x‖ = 1)
    (hs : ∀ η ∈ s, Near φ H ξ η ρ (1/8)) : (s.card:ℝ) ≤ D := by
  refine hd (pull φ 1 ξ * ρ) s (fun x => ?_) ?_
  · rw [mul_apply,norm_mul,h,pull_unit,mul_one]
  intro η hη x hx
  rw [← pull_link φ ξ η 1 x,mul_apply,mul_comm (pull φ 1 ξ x),
    ← sub_mul,norm_mul,pull_unit,mul_one]
  rw [one_mul]
  exact (hs η hη x hx).trans (by norm_num)

end
end Sixteen.Front.High

end

section
-- Flow
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}

def Arrival (H Q : ℕ) (D : ℝ) :=
  ∀ (s : Finset Freq) (θ : Freq), (∀ x, ‖θ x‖ = 1) →
    (∀ ρ ∈ s, FinitePhase Q ρ) → (∀ ρ ∈ s, Local H ρ θ (1/4)) → s.card ≤ D

lemma arrival_one (hq : Q^2 < B^8) (hb : geoConst K * B ≤ H) :
    Arrival H Q 1 := by
  intro s θ _ hs hl
  have hc : s.card ≤ 1 := by
    rw [card_le_one]
    intro ρ hρ σ hσ
    by_contra hn
    obtain ⟨x,hx,hg⟩ := (hs ρ hρ).gap (hs σ hσ) hq hb hn
    have he := norm_add_le (ρ x - θ x) (θ x - σ x)
    rw [sub_add_sub_cancel] at he
    linarith only [hg,hl ρ hρ x hx,hl σ hσ x hx,he,norm_sub_rev (θ x) (σ x)]
  exact_mod_cast hc

def path (φ : O →+ G) (H : ℕ) (θ : Freq) (δ : ℝ)
    (ξ η : Dual G) (u : Tune A) :=
  Near φ H ξ η (θ * tone u) δ

def flow (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq) (δ : ℝ)
    (ξ η : Dual G) : ℝ := (U.filter (path φ H θ δ ξ η)).card

lemma flow_sum (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq) (δ : ℝ)
    (ξ η : Dual G) :
    flow U φ H θ δ ξ η =
      ∑ u ∈ U, if path φ H θ δ ξ η u then (1:ℝ) else 0 := by
  rw [flow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma flow_nn (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq) (δ : ℝ)
    (ξ η : Dual G) : 0 ≤ flow U φ H θ δ ξ η := Nat.cast_nonneg _

lemma path.shift (h : path φ H θ δ ξ η u) (ht : ∀ x, ‖θ x‖ = 1) :
    Local H (tone u) (pull φ 1 (η-ξ) / θ) δ := by
  intro x hx
  have he := sub_ratio x (ht x) (pull φ 1 (η-ξ)) (θ * tone u)
  rw [mul_div_cancel_left] at he
  rw [norm_sub_rev,he]
  exact h x hx

lemma flow_le (ha : Arrival H Q D) (hp : ∀ p ∈ A, Prime p)
    (hu : ∀ u ∈ U, rank u ≤ Q) (ht : ∀ x, ‖θ x‖ = 1) (hd : δ ≤ 1/8) (ξ η : Dual G) :
    flow U φ H θ δ ξ η ≤ D := by
  let s := U.filter (path φ H θ δ ξ η)
  change (s.card:ℝ) ≤ D
  rw [← card_image_of_injective s (tone_inj hp)]
  refine ha _ (pull φ 1 (η-ξ) / θ) ?_ ?_ ?_
  · intro x
    rw [AddChar.div_apply',norm_div,pull_unit,ht,div_one]
  · intro ρ hρ
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hρ
    exact tone_finite hp (hu u (mem_filter.mp hu').1)
  intro ρ hρ x hx
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hρ
  exact ((mem_filter.mp hu').2.shift ht x hx).trans (by linarith only [hd])

end
end Sixteen.Front.High

end

section
-- RouteCost
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}

lemma phase_inv (h : FinitePhase Q ρ) : FinitePhase Q (ρ⁻¹) := by
  obtain ⟨I,hi,hq,h⟩ := h
  refine ⟨I,hi,hq,?_⟩
  intro x y hy
  rw [AddChar.inv_apply,AddChar.inv_apply]
  exact h _ _ (by rw [neg_sub_neg,← neg_sub]; exact I.neg_mem hy)

lemma near_mono (h : Near φ H ξ η ρ δ) (hd : δ ≤ 1/8) :
    Near φ H ξ η ρ (1/8) := fun x hx => (h x hx).trans hd

lemma Thin.charge (h : Thin φ H Q s M)
    (ht : ∀ x, ‖θ x‖ = 1) (hd : 0 ≤ D)
    {f : Dual G → ℝ} (hf : ∀ η, f η ≤ D)
    (hi : ∀ η, 0 < f η → ∃ ρ, FinitePhase Q ρ ∧ Near φ H ξ η (θ*ρ) (1/8)) :
    ∑ η ∈ s, f η ≤ M*D := by
  let t := s.filter fun η => 0 < f η
  have he := h ξ θ t ht (filter_subset _ _) (fun η hh => hi η (mem_filter.mp hh).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hd)
  rw [← nsmul_eq_mul,← sum_const]
  unfold t
  rw [sum_filter]
  refine sum_le_sum fun η _ => ?_
  split
  · exact hf _
  exact le_of_not_gt ‹_›

lemma flow_pos (h : 0 < flow U φ H θ δ ξ η) :
    ∃ u ∈ U, path φ H θ δ ξ η u := by
  have hh := card_pos.mp (Nat.cast_pos.mp h)
  obtain ⟨u,hu⟩ := hh
  exact ⟨u,mem_filter.mp hu⟩

lemma flow_rows (h : Thin φ H Q s M) (ha : Arrival H Q D) (hp : ∀ p ∈ A, Prime p)
    (hu : ∀ u ∈ U, rank u ≤ Q) (ht : ∀ x, ‖θ x‖ = 1) (hd : δ ≤ 1/8) (hD : 0 ≤ D)
    (ξ : Dual G) : ∑ η ∈ s, flow U φ H θ δ ξ η ≤ M*D := by
  refine h.charge (ξ:=ξ) ht hD (flow_le ha hp hu ht hd ξ) ?_
  intro η he
  obtain ⟨u,hu',hh⟩ := flow_pos he
  exact ⟨_,tone_finite hp (hu _ hu'),near_mono hh hd⟩

lemma flow_cols (h : Thin φ H Q s M) (ha : Arrival H Q D) (hp : ∀ p ∈ A, Prime p)
    (hu : ∀ u ∈ U, rank u ≤ Q) (ht : ∀ x, ‖θ x‖ = 1) (hd : δ ≤ 1/8) (hD : 0 ≤ D)
    (η : Dual G) : ∑ ξ ∈ s, flow U φ H θ δ ξ η ≤ M*D := by
  have h₀ (x : O) : ‖θ⁻¹ x‖ = 1 := ht _
  refine h.charge (ξ:=η) h₀ hD (fun ξ => flow_le ha hp hu ht hd ξ η) ?_
  intro ξ he
  obtain ⟨u,hu',hh⟩ := flow_pos he
  refine ⟨_,phase_inv (tone_finite hp (hu _ hu')),?_⟩
  rw [← mul_inv]
  exact (near_mono hh hd).flip

end
end Sixteen.Front.High

end

section
-- ReturnMass
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

variable {I J : Type} {s : Finset I} {t : Finset J} {K : I → J → ℝ}
  {a c R M N : ℝ}

def twoStep (t : Finset J) (K : I → J → ℝ) (i j : I) :=
  ∑ l ∈ t, K i l * K j l

def Returns (s : Finset I) (t : Finset J) (K : I → J → ℝ) (R : ℝ) :=
  ∀ i ∈ s, ∑ j ∈ s, twoStep t K i j ≤ R^2

lemma twoStep_symm (t : Finset J) (K : I → J → ℝ) (i j : I) :
    twoStep t K i j = twoStep t K j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma twoStep_nn (hk : ∀ i j, 0 ≤ K i j) (t : Finset J) (i j : I) :
    0 ≤ twoStep t K i j :=
  sum_nonneg fun l _ => mul_nonneg (hk i l) (hk j l)

lemma Returns.direct (hk : ∀ i j, 0 ≤ K i j) (hn : 0 ≤ N)
    (hm : ∀ i ∈ s, ∑ j ∈ t, K i j ≤ M) (hn' : ∀ j ∈ t, ∑ i ∈ s, K i j ≤ N)
    (h : M * N ≤ R^2) : Returns s t K R := by
  intro i hi
  unfold twoStep
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hm _ hi) hn).trans h)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hn' j hj) (hk _ _)

lemma twoStep_energy (s : Finset I) (t : Finset J) (K : I → J → ℝ) (x : I → ℝ) :
    ∑ l ∈ t, (∑ i ∈ s, x i * K i l)^2 =
      ∑ i ∈ s, ∑ j ∈ s, x i * x j * twoStep t K i j := by
  simp only [sq,twoStep,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

theorem Returns.energy (h : Returns s t K R) (hk : ∀ i j, 0 ≤ K i j) (x : I → ℝ) :
    ∑ l ∈ t, (∑ i ∈ s, x i * K i l)^2 ≤ R^2 * ∑ i ∈ s, (x i)^2 := by
  let p i j := x i ^ 2 * twoStep t K i j
  have hp : (∑ i ∈ s, ∑ j ∈ s, p i j) ≤ R^2 * ∑ i ∈ s, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold p
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  have he (i j : I) : x i*x j*twoStep t K i j ≤ (p i j+p j i)/2 := by
    unfold p
    rw [twoStep_symm t K j i]
    linarith only [mul_nonneg (sq_nonneg (x i-x j)) (twoStep_nn hk t i j)]
  rw [twoStep_energy]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp only [← sum_div,sum_add_distrib]
  have hs : ∑ i ∈ s, ∑ j ∈ s, p j i = ∑ i ∈ s, ∑ j ∈ s, p i j := sum_comm
  linarith only [hp,hs]

end
end Sixteen.Front.High

end

section
-- ReturnBound
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

variable {I J : Type} {s : Finset I} {t : Finset J} {K : I → J → ℝ}
  {a c R M N : ℝ}

theorem Returns.sum_bound (h : Returns s t K R) (hk : ∀ i j, 0 ≤ K i j) (hr : 0 < R)
    (x : I → ℝ) (y : J → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, x i * (y j * K i j)) ≤
      (R/2)*((∑ i ∈ s, (x i)^2) + ∑ j ∈ t, (y j)^2) := by
  have he (j : J) :
      2*R*(∑ i ∈ s, x i * (y j * K i j)) ≤
      (∑ i ∈ s, x i * K i j)^2 + R^2*(y j)^2 := by
    have hx : ∑ i ∈ s, x i * (y j * K i j) = y j * ∑ i ∈ s, x i * K i j := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hx]
    linarith only [sq_nonneg ((∑ i ∈ s, x i * K i j) - R*y j)]
  have ht := sum_le_sum (s:=t) (fun j _ => he j)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ht
  rw [sum_comm]
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [h.energy hk x,ht]

open Project
open Seven (fiberFourier fiber_fourier_parseval)
variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℂ}
  {A B : Finset (Dual G)} {P : Dual G → Dual G → ℝ}

def Limits (s : Finset (Dual G)) (f : G → ℂ) :=
  ∀ ξ ∉ s, fiberFourier f ξ = 0

lemma Limits.eq (hf : Limits A f) :
    (∑ ξ ∈ A, ‖fiberFourier f ξ‖^2) = Fintype.card (Dual G) * sqVol f := by
  rw [sqVol,← fiber_fourier_parseval,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _
    (show (Fintype.card (Dual G):ℝ) ≠ 0 by positivity)]
  exact sum_subset (subset_univ _) fun ξ _ h => by simp [hf ξ h]

lemma Returns.bill_bound (h : Returns A B P R) (hp : ∀ i j, 0 ≤ P i j) (hr : 0 < R)
    (hf : Limits A f) (hg : Limits B g) :
    bill P f g ≤ R/2 * (sqVol f + sqVol g) := by
  let W ξ η := ‖fiberFourier f ξ‖ * (‖fiberFourier g η‖ * P ξ η)
  have he : (∑ ξ ∈ A, ∑ η ∈ B, W ξ η) = ∑ ξ, ∑ η, W ξ η := by
    refine Eq.trans (b:=∑ ξ ∈ A, ∑ η, W ξ η) ?_ ?_
    · exact sum_congr rfl fun ξ _ => sum_subset (subset_univ _) fun η _ hη => by simp [W,hg η hη]
    exact sum_subset (subset_univ _) fun ξ _ hξ => by simp [W,hf ξ hξ]
  have hh := h.sum_bound hp hr (fun ξ => ‖fiberFourier f ξ‖) (fun η => ‖fiberFourier g η‖)
  rw [hf.eq,hg.eq] at hh
  rw [bill,Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
  exact he.symm.le.trans (hh.trans_eq (by ring))

end
end Sixteen.Front.High

end

section
-- RoutesTwo
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

def spot (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (ξ η : Dual G) (v : Tune A) := v ∈ U ∧ path φ H θ (1/16) ξ η v

def via (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (ξ ζ : Dual G) (u v : Tune A) (η : Dual G) : ℝ :=
  if spot U φ H θ ξ η v ∧ spot U φ H θ ζ η (v/u) then 1 else 0

def route (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (t : Finset (Dual G)) (ξ ζ : Dual G) (u : Tune A) :=
  ∑ v, ∑ η ∈ t, via U φ H θ ξ ζ u v η

lemma route_nn (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (t : Finset (Dual G)) (ξ ζ : Dual G) (u : Tune A) :
    0 ≤ route U φ H θ t ξ ζ u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold via; split <;> simp

lemma spot_sum (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (ξ η : Dual G) :
    flow U φ H θ (1/16) ξ η =
      ∑ v, if spot U φ H θ ξ η v then (1:ℝ) else 0 := by
  rw [flow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext v
  simp [spot]

lemma via_sum (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (ξ ζ η : Dual G) :
    (∑ u, ∑ v, via U φ H θ ξ ζ u v η) =
      flow U φ H θ (1/16) ξ η * flow U φ H θ (1/16) ζ η := by
  rw [spot_sum,spot_sum,sum_mul,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.divLeft v) _ _ fun u => ?_
  change via _ _ _ _ _ _ _ _ _ = _ * (if spot U φ H θ ζ η (v/u) then (1:ℝ) else 0)
  unfold via
  split_ifs <;> simp_all

lemma route_sum (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (t : Finset (Dual G)) (ξ ζ : Dual G) :
    twoStep t (flow U φ H θ (1/16)) ξ ζ = ∑ u, route U φ H θ t ξ ζ u := by
  unfold twoStep route
  simp_rw [← via_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

lemma route_le (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (t : Finset (Dual G)) (ξ ζ : Dual G) (u : Tune A) :
    route U φ H θ t ξ ζ u ≤ ∑ η ∈ t, flow U φ H θ (1/16) ξ η := by
  unfold route
  rw [sum_comm]
  refine sum_le_sum fun η hη => ?_
  rw [spot_sum]
  refine sum_le_sum fun v _ => ?_
  unfold via
  split_ifs <;> simp_all

end
end Sixteen.Front.High

end

section
-- ViaSupport
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

lemma rank_inv (u : Tune A) : rank (u⁻¹) = rank u := by
  have he : used (u⁻¹) = used u := by simp [used]
  rw [rank,rank,he]

lemma tone_div (u v : Tune A) : tone (u/v) = tone u / tone v := by
  have he : tone v * tone (v⁻¹) = 1 := by rw [← tone_mul,mul_inv_cancel,tone_one]
  rw [div_eq_mul_inv,tone_mul,eq_inv_of_mul_eq_one_right he,div_eq_mul_inv]

lemma tone_norm (hp : ∀ p ∈ A, Prime p) (u : Tune A) (x : O) :
    ‖tone u x‖ = 1 := (tone_finite hp le_rfl).norm x

lemma via_support (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (h : via U φ H θ ξ ζ u v η ≠ 0) :
    rank u ≤ Q^2 ∧ path φ H 1 (1/8) ξ ζ u := by
  have h' : spot U φ H θ ξ η v ∧ spot U φ H θ ζ η (v/u) :=
    of_not_not fun hh => h (ite_eq_right hh)
  have he : v/(v/u) = u := div_div_cancel _ _
  constructor
  · have hd := (tone_rank_mul hp v ((v/u)⁻¹)).trans
      (Nat.mul_le_mul (hu _ h'.1.1) ((rank_inv _).trans_le (hu _ h'.2.1)))
    rwa [← div_eq_mul_inv,he,← sq] at hd
  have hb := Near.bridge h'.1.2 h'.2.2 ht (tone_norm hp _) (tone_norm hp _)
  rw [← tone_div,he] at hb
  simpa only [path,one_mul] using hb

lemma route_support (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (h : route U φ H θ t ξ ζ u ≠ 0) :
    rank u ≤ Q^2 ∧ path φ H 1 (1/8) ξ ζ u := by
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨η,_,he⟩ := exists_ne_zero_of_sum_ne_zero hv
  exact via_support hp hu ht he

lemma route_symm (U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (t : Finset (Dual G)) (ξ ζ : Dual G) :
    ∑ u, route U φ H θ t ξ ζ u = ∑ u, route U φ H θ t ζ ξ u := by
  rw [← route_sum,← route_sum,twoStep_symm]

end
end Sixteen.Front.High

end

section
-- ViaPrice
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

lemma via_limit (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (hs : Spread φ 1 H D) (hd : 0 ≤ D)
    (t : Finset (Dual G)) (ξ ζ : Dual G) (u v : Tune A) :
    ∑ η ∈ t, via U φ H θ ξ ζ u v η ≤ (D*Q^2)*(fare v * fare (v/u)) := by
  let f η := spot U φ H θ ξ η v ∧ spot U φ H θ ζ η (v/u)
  have he : ∑ η ∈ t, via U φ H θ ξ ζ u v η = ((t.filter f).card:ℝ) := by
    rw [← mul_one ((t.filter f).card:ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
    rfl
  rw [he]
  by_cases h : (t.filter f).Nonempty
  · obtain ⟨η,hη⟩ := h
    have ⟨⟨hv,_⟩,hv',_⟩ := (mem_filter.mp hη).2
    have ht' (x) : ‖(θ*tone v) x‖ = 1 := by rw [mul_apply,norm_mul,ht,tone_norm hp,one_mul]
    refine (thin_whole (ξ:=ξ) (s:=t.filter f) hs ht'
      (fun η he => near_mono (mem_filter.mp he).2.1.2 (by norm_num))).trans ?_
    have h₁ := fare_lower hp (v:=v) (M:=(Q:ℝ)) (Nat.cast_le.mpr (hu v hv))
    have h₂ := fare_lower hp (v:=v/u) (M:=(Q:ℝ)) (Nat.cast_le.mpr (hu _ hv'))
    exact (le_mul_of_one_le_right hd (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (fare_nn _) (fare_nn _))

lemma route_price (h : RangeInfo A L) (hu : ∀ u ∈ U, rank u ≤ Q) (ht : ∀ x, ‖θ x‖ = 1)
    (hs : Spread φ 1 H D) (hd : 0 ≤ D) (t : Finset (Dual G)) (ξ ζ : Dual G) (u : Tune A) :
    route U φ H θ t ξ ζ u ≤ (D*Q^2)*(L^32 * (3^(used u).card * fare u)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fare_path h u) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun v _ => via_limit h.prime hu ht hs hd t ξ ζ u v

end
end Sixteen.Front.High

end

section
-- ViaSum
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

def routes (V U : Finset (Tune A)) (φ : O →+ G) (H : ℕ) (θ : Freq)
    (s t : Finset (Dual G)) (ξ : Dual G) :=
  ∑ ζ ∈ s, ∑ u ∈ V, route U φ H θ t ξ ζ u

lemma via_rows (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (hn : 0 ≤ R)
    (hb : ∀ u ∈ V, ∀ ζ, path φ H 1 (1/8) ξ ζ u → route U φ H θ t ξ ζ u ≤ R)
    (s : Finset (Dual G)) :
    routes V U φ H θ s t ξ ≤ R * ∑ ζ ∈ s, flow V φ H 1 (1/8) ξ ζ := by
  unfold routes
  rw [mul_sum]
  refine sum_le_sum fun ζ _ => ?_
  rw [flow_sum,mul_sum]
  refine sum_le_sum fun u hv => ?_
  split
  · rw [mul_one]; exact hb _ hv _ ‹_›
  rename_i hh
  have he : route U φ H θ t ξ ζ u = 0 :=
    by_contra fun he => hh (route_support hp hu ht he).2
  simp [he]

lemma fixed_rows (hp : ∀ p ∈ A, Prime p) (hs : Spread φ 1 H D)
    (V : Finset (Tune A)) (s : Finset (Dual G)) (ξ : Dual G) :
    ∑ ζ ∈ s, flow V φ H 1 (1/8) ξ ζ ≤ V.card*D := by
  simp_rw [flow_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine thin_whole (ξ:=ξ) hs (tone_norm hp u) (fun ζ hζ => ?_)
  simpa only [path,one_mul] using (mem_filter.mp hζ).2

lemma cheap_rows {Z : ℝ} (h : RangeInfo A L) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (hs : Spread φ 1 H D) (hd : 0 ≤ D)
    (hV : ∀ u ∈ V, rank u ≤ Z) (hr : 0 ≤ R)
    (hb : ∑ η ∈ t, flow U φ H θ (1/16) ξ η ≤ R)
    (s : Finset (Dual G)) :
    routes V U φ H θ s t ξ ≤ R * ((Z^2*L^32)*D) := by
  refine (via_rows h.prime hu ht hr (fun _ _ _ _ => (route_le ..).trans hb) s).trans ?_
  exact mul_le_mul_of_nonneg_left ((fixed_rows h.prime hs V s ξ).trans
    (mul_le_mul_of_nonneg_right (tone_count h hV) hd)) hr

end
end Sixteen.Front.High

end

section
-- PathBill
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

lemma hard_rows {Z : ℝ} (h : RangeInfo A L) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (hs : Spread φ 1 H D) (hd : 0 ≤ D)
    (hV : ∀ u ∈ V, Z ≤ rank u ∧ (used u).card ≤ j) (hz : 0 < Z)
    (hb : ∑ ζ ∈ s, flow V φ H 1 (1/8) ξ ζ ≤ R*Z)
    (t : Finset (Dual G)) :
    routes V U φ H θ s t ξ ≤ (D*Q^2)*(L^32 * (3^j * R)) := by
  refine le_trans (via_rows (Q:=Q) (R:=(D*Q^2)*(L^32 * (3^j * (1/Z))))
    h.prime hu ht (by positivity) ?_ s) ?_
  · intro u hv ζ _
    refine (route_price h hu ht hs hd t ξ ζ u).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (hV u hv).2)
      (fare_upper (hV _ hv).1 hz) (fare_nn _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (D*Q^2)*(L^32 * (3^j * (1/Z))))).trans_eq ?_
  field_simp

lemma route_cover {I : Type} (J : Finset I) (V : I → Finset (Tune A))
    (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ U, rank u ≤ Q) (ht : ∀ x, ‖θ x‖ = 1)
    (hv : ∀ u : Tune A, rank u ≤ Q^2 → ∃ i ∈ J, u ∈ V i)
    (s t : Finset (Dual G)) (ξ : Dual G) :
    ∑ ζ ∈ s, twoStep t (flow U φ H θ (1/16)) ξ ζ ≤
      ∑ i ∈ J, routes (V i) U φ H θ s t ξ := by
  unfold routes
  rw [sum_comm (s:=J) (t:=s)]
  refine sum_le_sum fun ζ _ => ?_
  rw [route_sum]
  have hh (i : I) : ∑ u ∈ V i, route U φ H θ t ξ ζ u =
      ∑ u, if u ∈ V i then route U φ H θ t ξ ζ u else 0 := by rw [← sum_filter]; simp
  simp_rw [hh]
  rw [sum_comm (s:=J)]
  refine sum_le_sum fun u _ => ?_
  by_cases he : route U φ H θ t ξ ζ u = 0
  · simp [he]
  obtain ⟨i,hi,hi'⟩ := hv u (route_support hp hu ht he).1
  refine le_trans ?_ (single_le_sum (f:=fun i => if u ∈ V i then route U φ H θ t ξ ζ u else 0)
    (fun i _ => by split; exact route_nn ..; exact le_rfl) hi)
  simp [hi']

end
end Sixteen.Front.High

end
