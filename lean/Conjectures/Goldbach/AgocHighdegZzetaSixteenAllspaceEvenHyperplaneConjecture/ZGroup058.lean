import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup057

-- SPDX-License-Identifier: Apache-2.0

section
-- Aligned
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}

structure FixedData (φ : O →+ G) (J : Ideal O) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (Z : ℝ) : Prop where
  nonzero : J ≠ 0
  closed : Closed φ J s
  period : ∀ ξ ∈ s, Period J (p ξ)
  calm : ∀ ξ ∈ s, Calm (pull φ 1 ξ) (p ξ) Z
  align : ∀ ξ ∈ s, ∀ η, parallel φ J ξ η → pull φ 1 ξ / p ξ = pull φ 1 η / p η

lemma shifted (hi : J ≠ 0) (hJ : J.absNorm ≤ Q^8) (hn : Narrow X Q)
    (hs : ξ ∈ short φ J X Q) (hp : parallel φ J ξ η) :
    η ∈ short φ J X Q ∧ pull φ 1 ξ / tune φ X Q ξ = pull φ 1 η / tune φ X Q η := by
  let r := (pull φ 1 η / pull φ 1 ξ) * tune φ X Q ξ
  have hρ : Period J r := by
    intro a b hab
    unfold r
    rw [mul_apply,mul_apply,pull_period hp _ _ hab,
      (short_mem hs).2 _ _ hab]
  have he : pull φ 1 η / r = pull φ 1 ξ / tune φ X Q ξ := by
    unfold r
    rw [div_eq_iff_eq_mul,←mul_assoc,mul_right_comm,div_mul_cancel, mul_comm,div_mul_cancel]
  have hw : slow X Q (pull φ 1 η) r := by
    refine ⟨⟨J,hi,hJ,hρ⟩,?_⟩
    have hu := (short_mem hs).1.2
    exact ⟨by rw [he]; exact hu.unit,by rw [he]; exact hu.lipschitz⟩
  have ha : arc X Q (pull φ 1 η) := ⟨r,hw⟩
  have hr : tune φ X Q η = r := hn _ _ _ (chosen ha) hw
  exact ⟨mem_filter.mpr ⟨mem_univ _,ha,hr.symm ▸ hρ⟩,by rw [hr,he]⟩

theorem fixed_data (φ : O →+ G) (hi : J ≠ 0) (hJ : J.absNorm ≤ Q^8) (hn : Narrow X Q) :
    FixedData φ J (short φ J X Q) (tune φ X Q) (64*((Q:ℝ)/X)) :=
  ⟨hi,fun _ hs _ hp => (shifted hi hJ hn hs hp).1,fun _ hs => (short_mem hs).2,
    fun _ hs => (short_mem hs).1.2,fun _ hs _ hp => (shifted hi hJ hn hs hp).2⟩

end
end Sixteen.Front.Fixed

end

section
-- FullHall
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}

structure Chart (φ : O →+ G) (π₀ : G →+ (O ⧸ J)) : Prop where
  onto : Function.Surjective φ
  exact' : ∀ y, π₀ (φ y) = Ideal.Quotient.mk J y

def part (π₀ : G →+ (O ⧸ J)) (p : AddChar G ℂ → Freq) (ξ : AddChar G ℂ) (v : G) :=
  ξ v / p ξ (rep J (π₀ v))

def hall (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) (v : G) :=
  ∑ ξ ∈ s, c ξ * p ξ (rep J l) * part π₀ p ξ v

lemma FixedData.eval (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hξ : ξ ∈ s) (x : O) :
    part π₀ p ξ (φ x) = (pull φ 1 ξ / p ξ) x := by
  rw [part,h.exact',rep_eval (hd.period ξ hξ),AddChar.div_apply',pull_eval,one_mul]

lemma FixedData.unit (hd : FixedData φ J s p Z) (h : Chart φ π₀) (v : G) (ξ) (hξ : ξ ∈ s) :
    ‖part π₀ p ξ v‖ = 1 := by
  obtain ⟨x,rfl⟩ := h.onto v
  rw [hd.eval h hξ]
  exact (hd.calm ξ hξ).unit _

lemma FixedData.coincide (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (v : G) (ξ) (hξ : ξ ∈ s) (η) (hη : η ∈ s) (hp : parallel φ J ξ η) :
    part π₀ p ξ v = part π₀ p η v := by
  obtain ⟨x,rfl⟩ := h.onto v
  rw [hd.eval h hξ,hd.eval h hη,hd.align _ hξ _ hp]

lemma FixedData.realize (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (v t : G) (c : AddChar G ℂ → ℂ) :
    hall π₀ s p c (π₀ v) (v+t) = sectionSum s (fun ξ => c ξ * part π₀ p ξ t) v := by
  obtain ⟨x,rfl⟩ := h.onto v
  obtain ⟨y,rfl⟩ := h.onto t
  rw [hall,sectionSum,←map_add,h.exact']
  refine sum_congr rfl fun ξ hξ => ?_
  rw [hd.eval h hξ,hd.eval h hξ,rep_eval (hd.period ξ hξ),AddChar.map_add_eq_mul,
      AddChar.div_apply',pull_eval,one_mul]
  have hh : p ξ x ≠ 0 := norm_ne_zero_iff.mp (by rw [(hd.period _ hξ).norm hd.nonzero];norm_num)
  field_simp

end
end Sixteen.Front.Fixed

end

section
-- ResidueSquare
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}

lemma Chart.surj (h : Chart φ π₀) : Function.Surjective π₀ := by
  intro v
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨φ x,h.exact' x⟩

lemma Chart.invariant (h : Chart φ π₀) (w : O ⧸ J → ℝ) : stable φ J (w ∘ π₀) := by
  intro y hy v
  simp only [Function.comp_apply,map_add,h.exact',Ideal.Quotient.eq_zero_iff_mem.mpr hy,add_zero]

lemma Chart.average [Fintype (O ⧸ J)] (h : Chart φ π₀) (f : O ⧸ J → ℝ) :
    (𝔼 x, f (π₀ x)) = 𝔼 v, f v := by
  have he (v : O ⧸ J) : (𝔼 x, f (π₀ x)) = 𝔼 x, f (v + π₀ x) := by
    obtain ⟨x,rfl⟩ := h.surj v
    symm
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun t => congrArg f (map_add π₀ x t).symm
  have hh (x) : (𝔼 v, f (v + π₀ x)) = 𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addRight (π₀ x)) _ _ fun _ => rfl
  calc
    _ = 𝔼 v, 𝔼 x, f (v + π₀ x) := by simp_rw [←he];rw [Fintype.expect_const]
    _ = _ := by rw [expect_comm];simp_rw [hh];rw [Fintype.expect_const]

lemma FixedData.square (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (w : O ⧸ J → ℝ) (hw : ∀ l, 0 ≤ w l) (t : G) :
    ∑ v, w (π₀ v) * ‖hall π₀ s p c (π₀ v) (v+t)‖^2 ≤ energy (w ∘ π₀) univ c := by
  simp_rw [hd.realize h]
  exact (energy_turn (h.invariant w) (hd.unit h t) (hd.coincide h t) c).le.trans
    (energy_under (h.invariant w) (fun _ => hw _) hd.closed c)

end
end Sixteen.Front.Fixed

end

section
-- Limited
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}

def moment (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :=
    ∑ v, ‖hall π₀ s p c l v‖^2

theorem FixedData.limited [Fintype (O ⧸ J)] (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (w : O ⧸ J → ℝ) (hw : ∀ l, 0 ≤ w l) :
    (𝔼 l, w l * moment π₀ s p c l) ≤ energy (w ∘ π₀) univ c := by
  rw [←h.average (fun l => w l * moment π₀ s p c l)]
  have hh := expect_le univ_nonempty fun t _ => hd.square h c w hw t
  have he (v) : (𝔼 t, ‖hall π₀ s p c (π₀ v) (v+t)‖^2) =
      moment π₀ s p c (π₀ v) / Fintype.card G := by
    rw [Fintype.expect_eq_sum_div_card,moment]
    exact congrArg (· / (Fintype.card G:ℝ))
      (Equiv.sum_comp (Equiv.addLeft v) (fun t => ‖hall π₀ s p c (π₀ v) t‖^2))
  rw [expect_sum_comm] at hh
  simp only [←mul_expect,he,←mul_div_assoc,←sum_div] at hh
  rwa [Fintype.expect_eq_sum_div_card]

lemma only_lifts [Fintype (O ⧸ J)] (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (W : Finset (O ⧸ J)) :
    ∑ l ∈ W, moment π₀ s p c l ≤
      J.absNorm * ∑ v, if π₀ v ∈ W then ‖sectionSum univ c v‖^2 else 0 := by
  have hh := hd.limited h c (fun l => if l ∈ W then 1 else 0) (fun _ => by split <;>norm_num)
  simp only [Fintype.expect_eq_sum_div_card,ite_mul,one_mul,zero_mul,←sum_filter,
    filter_mem_eq_inter,univ_inter,energy,Function.comp_apply,cardinal] at hh
  rw [div_le_iff₀ (Nat.cast_pos.mpr (absNorm_pos hd.nonzero)),mul_comm] at hh
  simpa [sum_filter] using hh

end
end Sixteen.Front.Fixed

end

section
-- BaseValue
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}
variable {H : O → ℝ} {S : Finset O} {r c e : ℝ}
open Sign
variable {A D₀ : Finset O} {P Q : O → ℝ}
variable {d : ℝ}

def twin (U V : Finset O) (F : O → O → ℝ) := 𝔼 u ∈ U, 𝔼 v ∈ V, F u v

def bill (U V : Finset O) (H P Q : O → ℝ) :=
  twin U V (fun u v => H (u*v)^2) + 2*twin U V (fun u v => P u*Q v*H (u*v))

lemma product_means (hp : |(𝔼 u ∈ U, P u)-1| ≤ 1/1000)
    (hq : |(𝔼 v ∈ V, Q v)-1| ≤ 1/1000) :
    |twin U V (fun u v => P u*Q v)-1| ≤ 1/200 := by
  simp only [twin,←mul_expect,←expect_mul]
  rw [abs_le] at hp hq ⊢
  have hx : 0 ≤ 𝔼 u ∈ U, P u := by linarith only [hp]
  have hy : 0 ≤ 𝔼 v ∈ V, Q v := by linarith only [hq]
  constructor
  · linarith only [mul_le_mul (show 999/1000 ≤ 𝔼 u ∈ U, P u by linarith only [hp])
      (show 999/1000 ≤ 𝔼 v ∈ V, Q v by linarith only [hq]) (by norm_num) hx]
  linarith only [mul_le_mul (show (𝔼 u ∈ U, P u) ≤ 1001/1000 by linarith only [hp])
    (show (𝔼 v ∈ V, Q v) ≤ 1001/1000 by linarith only [hq]) hy (by norm_num)]

lemma reposition (hu : U.Nonempty) (hv : V.Nonempty) (H P Q : O → ℝ) (d : ℝ) :
    bill U V (fun x => H x-d) P Q =
      bill U V H P Q - 4*d - d^2 - 2*d*
        (twin U V (fun u v => H (u*v)-d-1) + (twin U V (fun u v => P u*Q v)-1)) := by
  have h (u v) : (H (u*v)-d)^2 + 2*(P u*Q v*(H (u*v)-d)) =
      H (u*v)^2 + 2*(P u*Q v*H (u*v)) - 4*d - d^2 - 2*d*
        ((H (u*v)-d-1) + (P u*Q v-1)) := by ring
  have hh := expect_congr (s:=U) rfl fun u _ => expect_congr (s:=V) rfl fun v _ => h u v
  simpa only [bill,twin,expect_add_distrib,expect_sub_distrib,←mul_expect,
    expect_const hu,expect_const hv] using hh

end
end Sixteen.Front.Linear

end

section
-- PrimePair
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}
variable {H : O → ℝ} {S : Finset O} {r c e : ℝ}
open Sign
variable {A D₀ : Finset O} {P Q : O → ℝ}
variable {d : ℝ}

structure FullInput (U : Finset O) (P : O → ℝ) : Prop extends ProductInput U P where
  equalized : |(𝔼 u ∈ U, P u)-1| ≤ 1/1000

lemma adjusted (h : FitsPair U V A N)
    (hv : Averages U V A N (fun x => H x-d))
    (hp : FullInput U P) (hq : FullInput V Q) :
    2019/1000 + 4*d ≤ bill U V H P Q := by
  have hs := sharp h hv hp.toProductInput hq.toProductInput
  change 202/100 ≤ bill U V (fun x => H x-d) P Q at hs
  rw [reposition h.left h.right H P Q d] at hs
  let e := twin U V (fun u v => H (u*v)-d-1) + (twin U V (fun u v => P u*Q v)-1)
  have he : |e| ≤ 1/100 := by
    have hu : |twin U V (fun u v => H (u*v)-d-1)| ≤ 1/1000 := by
      rw [twin,abs_le]
      exact ⟨le_expect h.left fun u hu => (abs_le.mp (hv.left u hu)).1,
        expect_le h.left fun u hu => (abs_le.mp (hv.left u hu)).2⟩
    exact (abs_add_le _ _).trans ((add_le_add hu
      (product_means hp.equalized hq.equalized)).trans (by norm_num))
  have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at he'
  have hh := sq_nonneg (d+e)
  unfold e at hh he'
  linarith only [hs,hh,he']

end
end Sixteen.Front.Linear

end

section
-- HallBound
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}

def profile (φ : O →+ G) (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) (x : O) :=
  (hall π₀ s p c l (φ x)).re

def offset (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :=
  (𝔼 x, (hall π₀ s p c l x).re) - 1

lemma FixedData.variation (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (l : O ⧸ J) (x y : O) :
    |profile φ π₀ s p c l x - profile φ π₀ s p c l y| ≤ ampSum s c * (Z*ht (x-y)) := by
  rw [profile,profile,←Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hall,hall,←sum_sub_distrib,ampSum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ξ hξ => ?_)
  rw [←mul_sub,norm_mul,norm_mul,(hd.period _ hξ).norm hd.nonzero,
    mul_one,hd.eval h hξ,hd.eval h hξ]
  exact mul_le_mul_of_nonneg_left ((hd.calm ξ hξ).lipschitz _ _) (norm_nonneg _)

lemma local_square (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hv : Packed φ V N u)
    (hz : 0 ≤ Z) (he : 0 < E) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :
    (N:ℝ)^8 * ∑ v ∈ V, profile φ π₀ s p c l (u*v)^2 ≤
      (1+E)*moment π₀ s p c l + V.card * ((N:ℝ)^8 * air E Z N s c) := by
  let a := profile φ π₀ s p c l
  have h₁ (v : O) (r : O) (hr : r ∈ cubeBase N) :
      a (u*v)^2 ≤ (1+E)*‖hall π₀ s p c l (φ (u*v+r))‖^2 + air E Z N s c := by
    rw [←sq_abs]
    refine inflate he (abs_nonneg _) (norm_nonneg _) ?_
    have hh := hd.variation h c l (u*v) (u*v+r)
    rw [show u*v-(u*v+r) = -r by abel,ht_neg] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cube_ht hr) hz)
      (amp_nonneg _ _))
    exact ((show |a (u*v)| ≤ |a (u*v)-a (u*v+r)| + |a (u*v+r)| by simpa using abs_add_le (a (u*v)-a (u*v+r)) (a (u*v+r)))).trans
      (by rw [add_comm];exact add_le_add (Complex.abs_re_le_norm _) hh')
  have hh := sum_le_sum (s:=V) fun v _ => sum_le_sum (s:=cubeBase N) fun r hr => h₁ v r hr
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,←mul_sum] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  have hm := sum_image (f:=fun x => ‖hall π₀ s p c l x‖^2) hv
  rw [sum_product] at hm
  rw [←hm,moment]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end
end Sixteen.Front.Fixed

end

section
-- HallBill
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}

def relative (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :=
  moment π₀ s p c l / Fintype.card G

lemma local_average (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hv : FitGrid φ U V N E)
    (hu : U.Nonempty) (hv' : V.Nonempty) (hz : 0 ≤ Z) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :
    twin U V (fun u v => profile φ π₀ s p c l (u*v)^2) ≤
      (1+E)^2 * relative π₀ s p c l + air E Z N s c := by
  have hn := hv.pos
  have he := hv.tol
  have hw : 0 ≤ moment π₀ s p c l := by unfold moment;positivity
  refine expect_le hu fun u hu' => ?_
  rw [expect_eq_sum_div_card,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hv'))]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^8 by positivity)
  refine (local_square hd h (hv.pack u hu') hz he c l).trans ?_
  have hc := mul_le_mul_of_nonneg_right hv.size
    (show 0 ≤ (1+E)*relative π₀ s p c l from
      mul_nonneg (by positivity) (div_nonneg hw (Nat.cast_nonneg _)))
  rw [mul_left_comm,relative,mul_div_cancel₀ _ (by positivity)] at hc
  unfold relative
  linarith only [hc]

def adjust (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (E Z : ℝ) (N : ℕ) (l : O ⧸ J) :=
  2019/1000 + 4*offset π₀ s p c l -
    ((1+E)^2 * relative π₀ s p c l + air E Z N s c)

end
end Sixteen.Front.Fixed

end

section
-- OffsetGain
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}

def weighted (U V : Finset O) (f g H : O → ℝ) := twin U V fun x y => f x*g y*H (x*y)

theorem FixedData.adjusted (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hv : FitGrid φ U V N E) (hu : FitsPair U V A k) (hz : 0 ≤ Z)
    (hw : Averages U V A k (fun x => profile φ π₀ s p c l x - offset π₀ s p c l))
    (hf : FullInput U f) (hg : FullInput V g) :
    adjust π₀ s p c E Z N l ≤ 2*weighted U V f g (profile φ π₀ s p c l) := by
  have h₁ := Linear.adjusted hu hw hf hg
  have h₂ := local_average hd h hv hu.left hu.right hz c l
  unfold adjust weighted
  unfold bill at h₁
  linarith only [h₁,h₂]

structure Budget (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (E Z : ℝ) (N : ℕ)
    (D : Finset (O ⧸ J)) : Prop where
  nonempty : D.Nonempty
  variance : (𝔼 l ∈ D, relative π₀ s p c l) ≤ 2005/1000
  base : -(1/1000) ≤ 𝔼 l ∈ D, offset π₀ s p c l
  loss : air E Z N s c ≤ 1/1000
  pos : 0 < E
  small : E ≤ 1/1000

lemma Budget.adjust (h : Budget π₀ s p c E Z N D) :
    1/250 ≤ 𝔼 l ∈ D, Fixed.adjust π₀ s p c E Z N l := by
  simp only [Fixed.adjust,expect_sub_distrib,expect_add_distrib,expect_const h.nonempty,
    ←mul_expect]
  have hh : (1+E)^2 ≤ (1+1/1000:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith only [h.pos]) (by linarith only [h.small]) 2
  linarith only [h.base,h.loss,mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2005/1000),
    mul_le_mul_of_nonneg_left h.variance (sq_nonneg (1+E))]

end
end Sixteen.Front.Fixed

end

section
-- UnitBags
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun

def normalized (J : Ideal O) (n : ℕ) (f : O → ℝ) (j : O ⧸ J) (u : O) :=
  phi J * boxavg J n f u j

structure Spread (J : Ideal O) (U : Finset O) (A : Finset (O ⧸ J))
    (n : ℕ) (f : O → ℝ) : Prop where
  prime : ∀ j ∈ A, FullInput U (normalized J n f j)
  outside : ∀ j ∉ A, ∀ u ∈ U, smooth J n f u j = 0

structure Paired (A₁ A₂ D : Finset (O ⧸ J)) : Prop where
  into : ∀ j ∈ A₁, A₂.image (j*·) = D
  unit : ∀ j ∈ A₁, IsUnit j
  nonempty : A₁.Nonempty

lemma Paired.mean (hp : Paired A₁ A₂ D) {j : O ⧸ J} (hj : j ∈ A₁)
    (F : (O ⧸ J) → ℝ) :
    (𝔼 k ∈ A₂, F (j*k)) = 𝔼 l ∈ D, F l := by
  have hi : Function.Injective (j*·) := fun _ _ h => (hp.unit _ hj).mul_right_inj.mp h
  rw [←hp.into j hj,expect_eq_sum_div_card,expect_eq_sum_div_card,sum_image hi.injOn,
    card_image_of_injective _ hi]

lemma Paired.output (hp : Paired A₁ A₂ D) {j l : O ⧸ J} (hj : j ∈ A₁) (hl : l ∈ A₂) : j*l ∈ D :=
  hp.into j hj ▸ (show j*l ∈ A₂.image (j*·) from mem_image_of_mem _ hl)

lemma Paired.input (hp : Paired A₁ A₂ D) (hD : D.Nonempty) : A₂.Nonempty := by
  obtain ⟨j,hj⟩ := hp.nonempty
  rw [←hp.into j hj] at hD
  exact image_nonempty.mp hD

end
end Sixteen.Front.Fixed

end

section
-- LargeRelative
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ} {k : ℕ}

lemma big_product {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2+1/10000)
    (hy : 0 ≤ y) (hy' : y ≤ 2+1/10000) :
    -162 ≤ z^2/2 + 2*(x*y*z) := by
  have hh := mul_le_mul hx' hy' hy (by norm_num)
  have hm := pow_le_pow_left₀ (mul_nonneg hx hy) hh 2
  linarith only [hm,sq_nonneg (z+2*(x*y))]

lemma big_twin (hu : U.Nonempty) (hv : V.Nonempty) (hf : FullInput U f)
    (hg : FullInput V g) (H : O → ℝ) :
    -162 ≤ twin U V (fun u v => H (u*v)^2)/2 + 2*weighted U V f g H := by
  have hh := le_expect hu fun u hu' => le_expect hv fun v hv' =>
    big_product (hf.lo u hu') (hf.hi u hu') (hg.lo v hv') (hg.hi v hv') (z:=H (u*v))
  simpa only [twin,weighted,expect_add_distrib,←expect_div,←mul_expect] using hh

lemma offset_upper (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :
    4*offset π₀ s p c l ≤ relative π₀ s p c l / 4 + 12 := by
  have hh (v : G) (_ : v ∈ univ) : 4*(hall π₀ s p c l v).re ≤ ‖hall π₀ s p c l v‖^2/4 + 16 := by
    let z := hall π₀ s p c l v
    change 4*z.re ≤ ‖z‖^2/4 + 16
    have he := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
    rw [sq_abs] at he
    linarith only [he,sq_nonneg (z.re-8)]
  have ht := expect_le_expect hh
  rw [←mul_expect,expect_add_distrib,←expect_div,Fintype.expect_const] at ht
  have he : (𝔼 v, ‖hall π₀ s p c l v‖^2) = relative π₀ s p c l := by
    rw [relative,moment,Fintype.expect_eq_sum_div_card]
  rw [he] at ht
  unfold offset
  linarith only [ht]


lemma FixedData.reserved (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hv : FitGrid φ U V N E) (hu : FitsPair U V A k) (hz : 0 ≤ Z)
    (hw : relative π₀ s p c l ≤ 1024 →
      Averages U V A k (fun x => profile φ π₀ s p c l x - offset π₀ s p c l))
    (hf : FullInput U f) (hg : FullInput V g) :
    adjust π₀ s p c E Z N l ≤ 2*weighted U V f g (profile φ π₀ s p c l) := by
  by_cases hl : relative π₀ s p c l ≤ 1024
  · exact hd.adjusted h hv hu hz (hw hl) hf hg
  have hE := hv.tol
  have h₁ := big_twin hu.left hu.right hf hg (profile φ π₀ s p c l)
  have h₂ := local_average hd h hv hu.left hu.right hz c l
  have h₃ := offset_upper π₀ s p c l
  have h₄ : 0 ≤ air E Z N s c := by unfold air; positivity
  have h₅ := mul_le_mul_of_nonneg_right
    (show 1 ≤ (1+E)^2 by nlinarith) (show 0 ≤ relative π₀ s p c l by linarith)
  unfold adjust
  linarith only [h₁,h₂,h₃,h₄,h₅,hl]

end
end Sixteen.Front.Fixed

end

section
-- PairedGain
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun

def pairValue (φ : O →+ G) (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (U V : Finset O) (n m : ℕ)
    (f g : O → ℝ) (j l : O ⧸ J) :=
  weighted U V (normalized J n f j) (normalized J m g l) (profile φ π₀ s p c (j*l))

theorem paired_gain (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hv : FitGrid φ U V N E) (hu : FitsPair U V A k) (hz : 0 ≤ Z)
    (hw : ∀ l ∈ D, relative π₀ s p c l ≤ 1024 → Averages U V A k (fun x => profile φ π₀ s p c l x - offset π₀ s p c l))
    (hf : Spread J U A₁ n f) (hg : Spread J V A₂ m g) (hp : Paired A₁ A₂ D)
    (hb : Budget π₀ s p c E Z N D) :
    1/500 ≤ 𝔼 j ∈ A₁, 𝔼 l ∈ A₂, pairValue φ π₀ s p c U V n m f g j l := by
  refine le_expect hp.nonempty fun j hj => ?_
  have hl := (hp.mean hj (adjust π₀ s p c E Z N)).symm
  have he (l) (hl : l ∈ A₂) :
      adjust π₀ s p c E Z N (j*l) ≤ 2*pairValue φ π₀ s p c U V n m f g j l :=
    hd.reserved h hv hu hz (hw _ (hp.output hj hl)) (hf.prime _ hj) (hg.prime _ hl)
  have ht := (hb.adjust.trans_eq hl).trans (expect_le_expect he)
  rw [←mul_expect] at ht
  linarith only [ht]

lemma FixedData.restart (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (l : O ⧸ J) (x : O) :
    hall π₀ s p c l (φ x) =
    ∑ ρ ∈ s.image p, ρ (rep J l) * packet φ s c p ρ x := by
  rw [hall,←sum_fiberwise_of_maps_to (fun ξ hξ => mem_image_of_mem p hξ)]
  refine sum_congr rfl fun ρ _ => ?_
  rw [packet,signal,lines,mul_sum]
  refine sum_congr rfl fun ξ hξ => ?_
  obtain ⟨ht,he⟩ := mem_filter.mp hξ
  rw [hd.eval h ht,he]
  ring

end
end Sixteen.Front.Fixed

end

section
-- PairRows
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
variable [Fintype (O ⧸ J)] {y₀ : O}

def combineJ (φ : O →+ G) (J : Ideal O) [Fintype (O ⧸ J)]
    (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ)
    (U V : Finset O) (n m : ℕ) (f g : O → ℝ) :=
  Arcs.combine φ U V s c p (Arcs.shape J n m f g)

lemma from_all (hf : Spread J U A₁ n f) (hg : Spread J V A₂ m g)
    (hu : u ∈ U) (hv : y₀ ∈ V) (ρ : Freq) :
    Arcs.shape J n m f g ρ u y₀ =
      ∑ j ∈ A₁, ∑ l ∈ A₂, smooth J n f u j * smooth J m g y₀ l * ρ (rep J (j*l)) := by
  rw [Arcs.shape,Arcs.table]
  symm
  refine Eq.trans (b:=∑ j ∈ A₁, ∑ l,
    smooth J n f u j * smooth J m g y₀ l * ρ (rep J (j*l))) ?_ ?_
  · exact sum_congr rfl fun j _ => sum_subset (subset_univ _) fun l _ hl =>
      by simp [hg.outside _ hl _ hv]
  exact sum_subset (subset_univ _) fun j _ hj => by simp [hf.outside _ hj _ hu]

lemma product_term (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (j l : O ⧸ J) (c : AddChar G ℂ → ℂ) :
    phi J^2 * (∑ ρ ∈ s.image p, smooth J n f u j * smooth J m g y₀ l *
      ρ (rep J (j*l)) * packet φ s c p ρ (u*y₀)).re =
      normalized J n f j u * normalized J m g l y₀ * profile φ π₀ s p c (j*l) (u*y₀) := by
  simp only [profile,hd.restart h,normalized,smooth,
    mul_assoc (boxavg J n f u j:ℂ),mul_assoc (boxavg J m g y₀ l:ℂ),
    ←mul_sum,Complex.re_ofReal_mul]
  ring

end
end Sixteen.Front.Fixed

end

section
-- ProductRows
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
variable [Fintype (O ⧸ J)] {y₀ : O}

lemma swap_pairs {α β : Type} {R : Type} [AddCommMonoid R]
    (A B : Finset α) (C D : Finset β) (F : α → α → β → β → R) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, F a b c d := by
  have hx := sum_comm (s:=A ×ˢ B) (t:=C ×ˢ D)
    (f:=fun a b => F a.1 a.2 b.1 b.2)
  simpa only [sum_product] using hx

lemma dispel (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hf : Spread J U A₁ n f) (hg : Spread J V A₂ m g) (hu : u ∈ U) (hv : y₀ ∈ V)
    (c : AddChar G ℂ → ℂ) :
    phi J^2 * (∑ ρ ∈ s.image p, Arcs.shape J n m f g ρ u y₀ *
      packet φ s c p ρ (u*y₀)).re =
      ∑ j ∈ A₁, ∑ l ∈ A₂, normalized J n f j u * normalized J m g l y₀ *
        profile φ π₀ s p c (j*l) (u*y₀) := by
  simp only [from_all hf hg hu hv,sum_mul]
  rw [sum_comm,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,Complex.re_sum,mul_sum]
  exact sum_congr rfl fun l _ => product_term hd h j l c

lemma product_rows (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hf : Spread J U A₁ n f) (hg : Spread J V A₂ m g) (c : AddChar G ℂ → ℂ) :
    phi J^2 * (combineJ φ J s p c U V n m f g).re =
      ∑ j ∈ A₁, ∑ l ∈ A₂, ∑ u ∈ U, ∑ v ∈ V, normalized J n f j u * normalized J m g l v *
        profile φ π₀ s p c (j*l) (u*v) := by
  rw [combineJ,Arcs.combine,swap_pairs A₁ A₂ U V]
  simp only [folded]
  rw [sum_comm,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm,Complex.re_sum,mul_sum]
  exact sum_congr rfl fun v hv => dispel hd h hf hg hu hv c

end
end Sixteen.Front.Fixed

end

section
-- MajorBill
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
variable [Fintype (O ⧸ J)] {y₀ : O}

lemma pair_sum (hu : U.Nonempty) (hv : V.Nonempty) (ha : A₁.Nonempty) (hb : A₂.Nonempty)
    (hw : 1/500 ≤ 𝔼 j ∈ A₁, 𝔼 l ∈ A₂, pairValue φ π₀ s p c U V n m f g j l) :
    ((A₁.card:ℝ)*A₂.card)*((U.card:ℝ)*V.card)/500 ≤
      ∑ j ∈ A₁, ∑ l ∈ A₂, ∑ u ∈ U, ∑ v ∈ V, normalized J n f j u * normalized J m g l v *
        profile φ π₀ s p c (j*l) (u*v) := by
  simp only [pairValue,weighted,twin,expect_eq_sum_div_card,←sum_div] at hw
  rw [le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ha)),
    le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hb)),
    le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hu)),
    le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hv))] at hw
  exact le_trans (le_of_eq (by ring)) hw

theorem fixed_gain (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hv : FitGrid φ U V N E) (hu : FitsPair U V A k) (hz : 0 ≤ Z)
    (hw : ∀ l ∈ D, relative π₀ s p c l ≤ 1024 → Averages U V A k (fun x => profile φ π₀ s p c l x - offset π₀ s p c l))
    (hf : Spread J U A₁ n f) (hg : Spread J V A₂ m g) (hp : Paired A₁ A₂ D)
    (hb : Budget π₀ s p c E Z N D) :
    ((A₁.card:ℝ)*A₂.card)*((U.card:ℝ)*V.card)/500 ≤
      phi J^2 * (combineJ φ J s p c U V n m f g).re := by
  rw [product_rows hd h hf hg]
  exact pair_sum hu.left hu.right hp.nonempty (hp.input hb.nonempty)
    (paired_gain hd h hv hu hz hw hf hg hp hb)

lemma FixedData.recover (hd : FixedData φ J s p Z) {Y M : ℕ}
    (hf : Moves (cube K M) U n f) (hg : Moves (cube K Y) V m g)
    (hn : 0 < n) (hm : 0 < m) (hz : 0 ≤ Z) (c : AddChar G ℂ → ℂ) :
    (combineJ φ J s p c U V n m f g).re ≤
      (listen φ M Y s c f g).re + ampSum s c * tax M Y n m f g Z := by
  have ha : TrueRows n m f g (s.image p) (Arcs.shape J n m f g) := by
    intro ρ hρ
    obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp hρ
    exact ⟨J,hd.nonzero,hd.period _ hξ,inferInstance,rfl⟩
  have hs := (Complex.abs_re_le_norm _).trans (reproduce hf hg hn hm hz hd.calm c ha)
  rw [Complex.sub_re,abs_le] at hs
  unfold combineJ
  linarith only [hs.1]

end
end Sixteen.Front.Fixed

end

section
-- ArcParts
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
open Patch
variable {M Y r : ℕ} {δ W ε τ R C P t₀ : ℝ} {μ : Batch} {z : O}

def surround (I : Ideal O) (k : ℕ) := I * ∏ J ∈ idealBall K (2^k), J

lemma surround_ne (hi : I ≠ 0) (k : ℕ) : surround I k ≠ 0 :=
  mul_ne_zero hi (prod_ne_zero_iff.mpr fun _ h => (mem_idealBall.mp h).1)

lemma inside (I : Ideal O) (k : ℕ) : surround I k ≤ I := Ideal.mul_le_left

lemma span_period (I : Ideal O) (h : FinitePhase Q ρ) (hk : grade ρ < k) :
    Period (surround I k) ρ := by
  refine (period_modulus ρ).mono (Ideal.dvd_iff_le.mp
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun J => J) ?_) _))
  exact mem_idealBall.mpr ⟨(Arcs.primitive h).1,(grade_high ρ).le.trans
    (Nat.pow_le_pow_right (by decide) hk.le)⟩

def onArc (φ : O →+ G) (X Q : ℕ) := univ.filter (fun ξ => arc X Q (pull φ 1 ξ))

def rest (φ : O →+ G) (J : Ideal O) (X Q : ℕ) (c : AddChar G ℂ → ℂ) :=
  ((onArc φ X Q) \ short φ J X Q).filter (fun ξ => c ξ ≠ 0)

lemma separate (φ : O →+ G) (M Y X Q : ℕ) (J : Ideal O) (c : AddChar G ℂ → ℂ)
    (f g : O → ℝ) :
    listen φ M Y univ c f g = listen φ M Y (short φ J X Q) c f g +
      listen φ M Y (rest φ J X Q c) c f g + listen φ M Y (onArc φ X Q)ᶜ c f g := by
  have hsub : short φ J X Q ⊆ onArc φ X Q :=
    fun ξ hx => mem_filter.mpr ⟨mem_univ ξ,(mem_filter.mp hx).2.1⟩
  simp only [listen_eq]
  rw [←sum_add_sum_compl (onArc φ X Q),←sum_sdiff hsub]
  rw [add_comm (∑ ξ ∈ _ \ _, _)]
  congr 2
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro ξ hξ h
  have he : c ξ = 0 := by by_contra hn; exact h (mem_filter.mpr ⟨hξ,hn⟩)
  simp [he]

end
end Sixteen.Front.Fixed

end

section
-- WeakTones
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
open Patch
variable {M Y r : ℕ} {δ W ε τ R C P t₀ : ℝ} {μ : Batch} {z : O}

def chilled (X Q : ℕ) := 64*((Q:ℝ)/X)

lemma chilled_pos (X Q : ℕ) : 0 ≤ chilled X Q := by unfold chilled; positivity

lemma amp_le (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :
    ampSum s c ≤ ampSum univ c :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)

lemma budget_le (he : 0 < E) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) (Z : ℝ)
    (N : ℕ) : Arcs.budget E Z N s c ≤ Arcs.budget E Z N univ c := by
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (sq_nonneg _)) ?_
  rw [air,air,mul_pow,mul_pow (ampSum univ c)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (amp_nonneg _ _) (amp_le s c) _) (sq_nonneg _)) (by positivity)

lemma tax_nonneg (M Y n m : ℕ) (f g : O → ℝ) (hz : 0 ≤ Z) :
    0 ≤ tax M Y n m f g Z := by
  have := radius_pos M Y n m
  unfold tax Arcs.weight
  positivity

lemma rest_info (h : ξ ∈ rest φ (surround I k) X Q c) :
    slow X Q (pull φ 1 ξ) (tune φ X Q ξ) ∧ k ≤ grade (tune φ X Q ξ) ∧ c ξ ≠ 0 := by
  obtain ⟨hξ,hc⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hξ
  have hm := (mem_filter.mp ha).2
  have hh : slow X Q (pull φ 1 ξ) (tune φ X Q ξ) := chosen hm
  refine ⟨hh,le_of_not_gt (fun hn => hb ?_),hc⟩
  exact mem_filter.mpr ⟨mem_univ _,hm,span_period I hh.1 hn⟩

lemma minor_bill (h : Region X M Y Q C P)
    (hf : ∀ x ∈ cube K M, |f x| ≤ C) (hg : ∀ y ∈ cube K Y, |g y| ≤ C)
    (φ : O →+ G) (c : AddChar G ℂ → ℂ) :
    ‖listen φ M Y (onArc φ X Q)ᶜ c f g‖ ≤ ampSum univ c * (((M:ℝ)*Y)^8 / C) := by
  refine (h.off (fun ξ hξ h => mem_compl.mp hξ (mem_filter.mpr ⟨mem_univ _,h⟩))
    hf hg c).trans (mul_le_mul_of_nonneg_right (amp_le _ _) ?_)
  exact div_nonneg (by positivity) h.zpos.le

end
end Sixteen.Front.Fixed

end

section
-- NoiseTerm
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
open Patch
variable {M Y r : ℕ} {δ W ε τ R C P t₀ : ℝ} {μ : Batch} {z : O}

structure Typical (φ : O →+ G) (U V : Finset O) (f g : O → ℝ) (c : AddChar G ℂ → ℂ)
    (M Y X Q n m N k : ℕ) (E W C : ℝ) : Prop where
  left : Moves (cube K M) U n f
  right : Moves (cube K Y) V m g
  pos : 0 < n
  pos' : 0 < m
  grid : FitGrid φ U V N E
  bound₁ : ∀ x ∈ cube K M, |f x| ≤ C
  bound₂ : ∀ y ∈ cube K Y, |g y| ≤ C
  range : ∃ P, Region X M Y Q C P
  error : ∃ (μ : Batch) (z : O) (τ R ε δ t₀ L : ℝ) (H : ℕ),
    SparseRationals μ φ z τ R H ∧ Closeout k (stamp R z) ε ∧
    (∀ ξ, c ξ ≠ 0 → 999/1000 ≤ μ.intensity φ z ξ) ∧
    chilled X Q * H ≤ 1/4 ∧ 1 ≤ Q^8 ∧ ((Q^8:ℕ):ℝ) ≤ exp (3*τ) ∧
    Controlled n f δ t₀ ∧ Controlled m g δ L ∧ δ ≤ 1/100 ∧
    ((Q^8:ℕ):ℝ) ≤ exp (δ*t₀) ∧ ((Q^8:ℕ):ℝ) ≤ exp (δ*L) ∧
    0 ≤ ε ∧ 0 ≤ W ∧ ε * Arcs.budget E (chilled X Q) N univ c ≤ W^2

lemma Typical.variable (h : Typical φ U V f g c M Y X Q n m N k E W C) (I : Ideal O) :
    ‖listen φ M Y (rest φ (surround I k) X Q c) c f g‖ ≤
      ampSum univ c * tax M Y n m f g (chilled X Q) + U.card*(V.card*W) := by
  obtain ⟨μ,z,τ,R,ε,δ,t₀,L,H,hs,hh,hu,hH,hq,hq',ha,hb,hd,ht,ht',he,hW,hw⟩ := h.error
  have hz := chilled_pos X Q
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (amp_le (rest φ (surround I k) X Q c) c)
      (tax_nonneg M Y n m f g hz)) le_rfl)
  exact variable_arc (p:=tune φ X Q) h.left h.right h.pos h.pos' hz
    (fun ξ hξ => (rest_info hξ).1.2) c h.grid (fun ξ hξ => (rest_info hξ).1.1)
    hs hh (fun ξ hξ => (rest_info hξ).2.1) (fun ξ hξ => hu _ (rest_info hξ).2.2)
    hH hq hq' ha hb hd ht ht' he hW
    ((mul_le_mul_of_nonneg_left (budget_le h.grid.tol _ _ _ _) he).trans hw)

end
end Sixteen.Front.Fixed

end

section
-- CombinedNoise
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
open Patch
variable {M Y r : ℕ} {δ W ε τ R C P t₀ : ℝ} {μ : Batch} {z : O}

def noise (U V : Finset O) (f g : O → ℝ) (M Y X Q n m : ℕ) (W C T : ℝ) :=
  T*(2*tax M Y n m f g (chilled X Q) + ((M:ℝ)*Y)^8/C) + U.card*(V.card*W)

lemma Typical.complete [Fintype (O ⧸ J)] (h : Typical φ U V f g c M Y X Q n m N k E W C)
    (hh : J = surround I k)
    (hd : FixedData φ J (short φ J X Q) (tune φ X Q) (chilled X Q)) :
    (combineJ φ J (short φ J X Q) (tune φ X Q) c U V n m f g).re ≤
      (listen φ M Y univ c f g).re + noise U V f g M Y X Q n m W C (ampSum univ c) := by
  subst J
  obtain ⟨P,hP⟩ := h.range
  have h₁ := hd.recover h.left h.right h.pos h.pos' (chilled_pos X Q) c
  have h₂ := (Complex.abs_re_le_norm _).trans (h.variable I)
  have h₃ := (Complex.abs_re_le_norm _).trans (minor_bill hP h.bound₁ h.bound₂ φ c)
  have h₄ := mul_le_mul_of_nonneg_right
    (amp_le (short φ (surround I k) X Q) c) (tax_nonneg M Y n m f g (chilled_pos X Q))
  rw [separate φ M Y X Q (surround I k),Complex.add_re,Complex.add_re,noise]
  linarith only [h₁,(abs_le.mp h₂).1,(abs_le.mp h₃).1,h₄]

lemma compare {F D B a b : ℝ} (hp : 0 < F)
    (h₁ : D/500 ≤ F^2 * a)
    (h₂ : a ≤ b + B) (h₃ : B ≤ D/(1000*F^2)) :
    D/(1000*F^2) ≤ b := by
  rw [le_div_iff₀ (by positivity)] at h₃
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (sq_nonneg F)]

end
end Sixteen.Front.Fixed

end

section
-- ArcTheorem
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
open Patch
variable {M Y r : ℕ} {δ W ε τ R C P t₀ : ℝ} {μ : Batch} {z : O}

def gain (U V : Finset O) (J : Ideal O) (A₁ A₂ : Finset (O ⧸ J)) :=
  (A₁.card:ℝ)*A₂.card*((U.card:ℝ)*V.card) / (1000 * phi J^2)

structure FixedPass (φ : O →+ G) (π₀ : G →+ (O ⧸ J))
    (U V : Finset O) (f g : O → ℝ) (c : AddChar G ℂ → ℂ)
    (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) (n m N : ℕ) (E Z : ℝ)
    (A₁ A₂ D : Finset (O ⧸ J)) : Prop where
  chart : Chart φ π₀
  left : Spread J U A₁ n f
  right : Spread J V A₂ m g
  pair : Paired A₁ A₂ D
  budget : Budget π₀ s p c E Z N D
  line : ∃ (A : Finset O) (k : ℕ), FitsPair U V A k ∧
    ∀ l ∈ D, relative π₀ s p c l ≤ 1024 → Averages U V A k (fun x => profile φ π₀ s p c l x - offset π₀ s p c l)

theorem mean_lower (h : Typical φ U V f g c M Y X Q n m N k E W C)
    (hi : I ≠ 0) (hh : J = surround I k) (hj : J.absNorm ≤ Q^8) (hn : Narrow X Q)
    (ht : FixedPass φ π₀ U V f g c (short φ J X Q) (tune φ X Q) n m N E
      (chilled X Q) A₁ A₂ D)
    (hc : noise U V f g M Y X Q n m W C (ampSum univ c) ≤ gain U V J A₁ A₂) :
    gain U V J A₁ A₂ ≤ (listen φ M Y univ c f g).re := by
  have hJ : J ≠ 0 := hh.symm ▸ surround_ne hi k
  let _ := finite_res hJ
  let _ := Fintype.ofFinite (O ⧸ J)
  have hd : FixedData φ J (short φ J X Q) (tune φ X Q) (chilled X Q) := fixed_data φ hJ hj hn
  obtain ⟨A,r,hu,hw⟩ := ht.line
  have hm := fixed_gain hd ht.chart h.grid hu (chilled_pos X Q) hw ht.left ht.right ht.pair ht.budget
  exact compare (phi_pos hJ) hm (h.complete hh hd) hc

end
end Sixteen.Front.Fixed

end

section
-- ResidualTone
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
variable [Fintype (O ⧸ J)] {y₀ : O}

def still (φ : O →+ G) (p : AddChar G ℂ → Freq) (ξ : AddChar G ℂ) :=
  pull φ 1 ξ / p ξ = 1

def drift (φ : O →+ G) (p : AddChar G ℂ → Freq) (s : Finset (AddChar G ℂ)) :=
  s.filter fun ξ => ¬still φ p ξ

lemma FixedData.avg (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hξ : ξ ∈ s) :
    (𝔼 v : G, part π₀ p ξ v) = if still φ p ξ then 1 else 0 := by
  split_ifs with he
  · have hq (v : G) : part π₀ p ξ v = 1 := by
      obtain ⟨x,rfl⟩ := h.onto v
      rw [hd.eval h hξ,show pull φ 1 ξ / p ξ = 1 from he]
      simp
    simp [hq]
  have hh : ∃ x, (pull φ 1 ξ / p ξ) x ≠ 1 := by
    by_contra! hm
    exact he (by unfold still; ext x;simpa using hm x)
  obtain ⟨x,hx⟩ := hh
  have hk (v : G) : part π₀ p ξ (v+φ x) = part π₀ p ξ v * (pull φ 1 ξ / p ξ) x := by
    obtain ⟨y,rfl⟩ := h.onto v
    rw [←map_add,hd.eval h hξ,hd.eval h hξ,AddChar.map_add_eq_mul]
  have hr : (𝔼 v : G, part π₀ p ξ v) * (pull φ 1 ξ / p ξ) x =
      (𝔼 v : G, part π₀ p ξ v) := by
    simp only [Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,sum_mul,←hk]
    exact congrArg (· / (Fintype.card G:ℂ)) (Equiv.sum_comp (Equiv.addRight (φ x)) (part π₀ p ξ))
  by_contra hne
  exact hx (mul_left_cancel₀ hne (hr.trans (mul_one _).symm))

lemma FixedData.demean (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (l : O ⧸ J) (x : O) :
    profile φ π₀ s p c l x - offset π₀ s p c l - 1 =
      (∑ ξ ∈ drift φ p s, c ξ * p ξ (rep J l) * (pull φ 1 ξ / p ξ) x).re := by
  rw [profile,offset,sub_sub_eq_add_sub,add_sub_right_comm,add_sub_cancel_right,←Complex.re_expect,
    ←Complex.sub_re,hall]
  simp only [hall,expect_sum_comm,←mul_expect,←sum_sub_distrib,drift,sum_filter]
  congr 1
  refine sum_congr rfl fun ξ hξ => ?_
  rw [hd.avg h hξ,hd.eval h hξ]
  split_ifs with hs
  · rw [show pull φ 1 ξ / p ξ = 1 from hs];simp
  simp

end
end Sixteen.Front.Fixed

end

section
-- PulseBill
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}
variable {π₀ : G →+ (O ⧸ J)} {l : O ⧸ J} {v : G}
open Linear
variable {U V A : Finset O} {N n m : ℕ} {u : O} {f g : O → ℝ}
  {L : ℝ}
variable {D A₁ A₂ : Finset (O ⧸ J)} {k : ℕ}
open Brun
variable [Fintype (O ⧸ J)] {y₀ : O}
open Angles (pulse pulse_le)
variable {ε r : ℝ}

lemma label_count {A : Finset Freq} (hp : ∀ ρ ∈ A, Period J ρ) :
    A.card ≤ J.absNorm := by
  let u (ρ : A) := classChar ρ.val J (hp _ ρ.property)
  have hu : Function.Injective u := by
    intro x y he
    apply Subtype.ext
    ext a
    rw [←rep_eval (hp _ x.property) a,←rep_eval (hp _ y.property) a]
    exact congrArg (fun θ : AddChar (O ⧸ J) ℂ => θ (Ideal.Quotient.mk J a)) he
  simpa only [Fintype.card_coe,AddChar.card_eq,cardinal] using Fintype.card_le_of_injective u hu

lemma pulse_energy (hB : 0 < B) (hu : ∀ x, ‖θ x‖ = 1)
    (hi : Set.InjOn φ (↑(cubeBase B):Set O)) :
    (∑ ξ : AddChar G ℂ, ‖pulse B (pull φ 1 ξ / θ)‖^2) = Fintype.card G / (B:ℝ)^8 := by
  have hh := translated_square (φ:=φ) (z:=1) (cubeBase B) θ hu (by simpa)
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff (by positivity),AddChar.card_eq,cube_card,
    Nat.cast_pow] at hh
  simp only [pulse,expect_eq_sum_div_card,norm_div,norm_pow,Complex.norm_natCast,div_pow,←sum_div,
    cube_card,Nat.cast_pow,hh]
  field_simp

lemma FixedData.pulse_bill (hd : FixedData φ J s p Z) (hB : 0 < B)
    (hi : Set.InjOn φ (↑(cubeBase B):Set O)) (ht : t ⊆ s) :
    (∑ ξ ∈ t, ‖pulse B (pull φ 1 ξ / p ξ)‖^2) ≤ J.absNorm * (Fintype.card G / (B:ℝ)^8) := by
  have hh (ρ) (hρ : ρ ∈ t.image p) : Period J ρ := by
    obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp hρ
    exact hd.period ξ (ht hξ)
  have hc := label_count hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity : 0 ≤ Fintype.card G / (B:ℝ)^8))
  rw [←nsmul_eq_mul,←sum_const,←sum_fiberwise_of_maps_to (fun ξ hξ => mem_image_of_mem p hξ)]
  refine sum_le_sum fun ρ hρ => ?_
  rw [←pulse_energy hB ((hh ρ hρ).norm hd.nonzero) hi]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ
    (t.filter (fun ξ => p ξ = ρ))) (fun _ _ _ => sq_nonneg _))
  exact sum_congr rfl fun ξ hξ => by rw [(mem_filter.mp hξ).2]

end
end Sixteen.Front.Fixed

end
