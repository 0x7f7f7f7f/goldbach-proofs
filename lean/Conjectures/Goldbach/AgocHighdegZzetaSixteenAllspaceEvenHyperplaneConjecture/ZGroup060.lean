import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup032
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup054
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup059

-- SPDX-License-Identifier: Apache-2.0

section
-- ExactNotes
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
variable {o v₁ v₂ v₃ : O}

def exactNotes (φ : O →+ G) (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) :=
  s.filter (still φ p)

def key (D : Finset (O ⧸ J)) (ρ : Freq) := 𝔼 l ∈ D, ρ (rep J l)

lemma key_le (h : Period J ρ) (hJ : J ≠ 0) (hD : D.Nonempty) :
    ‖key D ρ‖ ≤ 1 :=
  (RCLike.norm_expect_le (K:=ℂ)).trans <| expect_le hD fun l _ => (h.norm hJ _).le

lemma FixedData.note_count (hd : FixedData φ J s p Z) (h : Chart φ π₀) :
    (exactNotes φ s p).card ≤ J.absNorm := by
  have hi : Set.InjOn p (↑(exactNotes φ s p)) := by
    intro ξ hξ η hη he
    have hh : pull φ 1 ξ = pull φ 1 η :=
      (div_eq_one.mp (mem_filter.mp hξ).2).trans (he.trans (div_eq_one.mp (mem_filter.mp hη).2).symm)
    ext v
    obtain ⟨x,rfl⟩ := h.onto v
    simpa only [pull_eval,one_mul] using congrArg (fun r : Freq => r x) hh
  rw [←card_image_of_injOn hi]
  refine label_count fun ρ hρ => ?_
  obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp hρ
  exact hd.period ξ (mem_filter.mp hξ).1

lemma FixedData.offset_eq (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :
    offset π₀ s p c l =
      (∑ ξ ∈ exactNotes φ s p, c ξ * p ξ (rep J l)).re - 1 := by
  rw [offset,←Complex.re_expect]
  simp only [hall,expect_sum_comm,←mul_expect,exactNotes,sum_filter]
  congr 2
  refine sum_congr rfl fun ξ hξ => ?_
  rw [hd.avg h hξ]
  split <;> simp

lemma FixedData.offset_avg (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (c : AddChar G ℂ → ℂ) (hD : D.Nonempty) :
    (𝔼 l ∈ D, offset π₀ s p c l) =
      (∑ ξ ∈ exactNotes φ s p, (c ξ * key D (p ξ)).re) - 1 := by
  simp only [hd.offset_eq h,expect_sub_distrib,expect_const hD,←Complex.re_expect,
    expect_sum_comm,←mul_expect,Complex.re_sum,key]

end
end Sixteen.Front.Fixed

end

section
-- BaseEnergy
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}

lemma projection {a z : ℂ} (hk : ‖z‖ ≤ 1)
    (he : ‖a-(r:ℂ)*conj z‖ ≤ ε) :
    r * ‖z‖^2 ≤ (a*z).re + ε := by
  have hh := (Complex.abs_re_le_norm _).trans
    (le_trans (le_of_eq (norm_mul (a-(r:ℂ)*conj z) z))
      ((mul_le_of_le_one_right (norm_nonneg _) hk).trans he))
  rw [sub_mul,mul_assoc,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.sub_re,
    ←Complex.ofReal_mul,Complex.ofReal_re,abs_le] at hh
  linarith only [hh.1]

def accurately (φ : O →+ G) (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq)
    (c : AddChar G ℂ → ℂ) (D : Finset (O ⧸ J)) (α : AddChar G ℂ → ℝ) (ε : ℝ) :=
  ∀ ξ ∈ exactNotes φ s p, ‖c ξ - (α ξ : ℂ)*conj (key D (p ξ))‖ ≤ ε

lemma FixedData.energy_base (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hD : D.Nonempty) (he : 0 ≤ ε) (ha : accurately φ s p c D α ε) :
    (∑ ξ ∈ exactNotes φ s p, α ξ * ‖key D (p ξ)‖^2) ≤
      (𝔼 l ∈ D, offset π₀ s p c l) + 1 + J.absNorm * ε := by
  rw [hd.offset_avg h c hD,sub_add_cancel]
  have hb := sum_le_sum fun ξ hξ => projection
    (key_le (hd.period _ (mem_filter.mp hξ).1) hd.nonzero hD) (ha ξ hξ)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hd.note_count h)) he))

lemma FixedData.adequate (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hD : D.Nonempty) (he : 0 ≤ ε) (ha : accurately φ s p c D α ε)
    (hw : ∀ ξ, 0 ≤ α ξ) (hr : J.absNorm * ε ≤ 1/2000)
    (ht : t ⊆ exactNotes φ s p) (hu : ∀ ξ ∈ t, ‖key D (p ξ)‖ = 1)
    (hg : ∀ ξ ∈ t, r ≤ α ξ) (hc : 1999/2000 ≤ t.card * r) :
    -(1/1000) ≤ 𝔼 l ∈ D, offset π₀ s p c l := by
  have hh : (t.card:ℝ)*r ≤ ∑ ξ ∈ exactNotes φ s p, α ξ * ‖key D (p ξ)‖^2 := by
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun ξ _ _ =>
      mul_nonneg (hw ξ) (sq_nonneg _)))
    exact sum_le_sum fun ξ hξ => by rw [hu ξ hξ,one_pow,mul_one];exact hg ξ hξ
  linarith only [hc,hh,hd.energy_base h hD he ha,hr]

end
end Sixteen.Front.Fixed

end

section
-- SilentNotes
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}

def trim (π₀ : G →+ (O ⧸ J)) (hi : J ≤ I) :=
  (Ideal.Quotient.factor hi).toAddMonoidHom.comp π₀

lemma Chart.trimmed (h : Chart φ π₀) (hi : J ≤ I) : Chart φ (trim π₀ hi) :=
  ⟨h.onto,fun y => by
    change Ideal.Quotient.factor hi (π₀ (φ y)) = Ideal.Quotient.mk I y
    rw [h.exact', Ideal.Quotient.factor_mk]⟩

def via (π₁ : G →+ (O ⧸ I)) (χ : AddChar (O ⧸ I) ℂ) := χ.compAddMonoidHom π₁

lemma Chart.via_eval (h : Chart φ π₁) (χ : AddChar (O ⧸ I) ℂ) (x : O) :
    pull φ 1 (via π₁ χ) x = χ (Ideal.Quotient.mk I x) := by
  rw [pull_eval,one_mul,←h.exact']
  rfl

lemma Chart.distinct (h : Chart φ π₁) : Function.Injective (via π₁) := by
  intro χ θ he
  ext x
  obtain ⟨v,rfl⟩ := h.surj x
  exact congrArg (fun ξ : AddChar G ℂ => ξ v) he

lemma Chart.factors (h : Chart φ π₁) (χ : AddChar (O ⧸ I) ℂ) :
    Period I (pull φ 1 (via π₁ χ)) := by
  intro x y hxy
  rw [h.via_eval,h.via_eval,Ideal.Quotient.eq.mpr hxy]

lemma note_of_period (hp : Period J (pull φ 1 ξ)) (hj : J ≠ 0)
    (hc : J.absNorm ≤ Q^8) (hn : Narrow X Q) :
    ξ ∈ exactNotes φ (short φ J X Q) (tune φ X Q) := by
  have hs : slow X Q (pull φ 1 ξ) (pull φ 1 ξ) :=
    ⟨⟨J,hj,hc,hp⟩,by simp,by
      intro x y
      rw [show pull φ 1 ξ / pull φ 1 ξ = 1 from div_eq_one.mpr rfl]
      simp only [AddChar.one_apply,sub_self,norm_zero]
      exact mul_nonneg (by positivity) (ht_nonneg _)⟩
  have ha : arc X Q (pull φ 1 ξ) := ⟨_,hs⟩
  have he : tune φ X Q ξ = pull φ 1 ξ := hn _ _ _ (chosen ha) hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,he.symm ▸ hp⟩,
    div_eq_one.mpr he.symm⟩

lemma Chart.constant [Fintype (O ⧸ I)] (h : Chart φ π₁) (hi : J ≤ I)
    (hD : D.Nonempty) (hj : ∀ l ∈ D, Ideal.Quotient.factor hi l = j)
    (χ : AddChar (O ⧸ I) ℂ) : ‖key D (pull φ 1 (via π₁ χ))‖ = 1 := by
  have hh (l : O ⧸ J) (hl : l ∈ D) : pull φ 1 (via π₁ χ) (rep J l) = χ j := by
    rw [h.via_eval,←Ideal.Quotient.factor_mk hi, mk_rep,hj _ hl]
  rw [key,expect_congr rfl hh,expect_const hD,AddChar.norm_apply]

end
end Sixteen.Front.Fixed

end

section
-- BasePass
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}

lemma base_pass (h : Chart φ π₀) (hi : J ≤ I) (hJ : J ≠ 0)
    (hc : J.absNorm ≤ Q^8) (hn : Narrow X Q)
    (hD : D.Nonempty) (hj : ∀ l ∈ D, Ideal.Quotient.factor hi l = j)
    (he : 0 ≤ ε) (ha : accurately φ (short φ J X Q) (tune φ X Q) c D α ε)
    (hw : ∀ ξ, 0 ≤ α ξ) (hr : J.absNorm * ε ≤ 1/2000)
    (hg : ∀ ξ, Period I (pull φ 1 ξ) → r ≤ α ξ) (hf : 1999/2000 ≤ I.absNorm * r) :
    -(1/1000) ≤ 𝔼 l ∈ D, offset π₀ (short φ J X Q) (tune φ X Q) c l := by
  let _ := finite_res (show I ≠ 0 from fun hh => hJ (le_bot_iff.mp (hi.trans_eq hh)))
  let _ := Fintype.ofFinite (O ⧸ I)
  let q := trim π₀ hi
  have hq : Chart φ q := h.trimmed hi
  let t := univ.image (via q)
  have hsub : t ⊆ exactNotes φ (short φ J X Q) (tune φ X Q) := by
    intro ξ hξ
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hξ
    exact note_of_period ((hq.factors χ).mono hi) hJ hc hn
  refine (fixed_data φ hJ hc hn).adequate (r:=r) h hD he ha hw hr hsub ?_ ?_ ?_
  · intro ξ hξ
    have he : pull φ 1 ξ = tune φ X Q ξ := div_eq_one.mp (mem_filter.mp (hsub hξ)).2
    rw [←he]
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hξ
    exact hq.constant hi hD hj χ
  · intro ξ hξ
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hξ
    exact hg _ (hq.factors χ)
  · unfold t
    rwa [card_image_of_injective _ hq.distinct,card_univ,AddChar.card_eq,cardinal]

end
end Sixteen.Front.Fixed

end

section
-- TileControl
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}
variable {Ω : Type*} {T : Finset Ω} {F : Ω → ℂ} {a₀ : Ω → ℝ}

lemma weighted_abs (hr : 0 ≤ r) (F : Ω → ℂ) (T : Finset Ω) :
    r * ‖𝔼 v ∈ T, F v‖ ≤ 𝔼 v ∈ T, r * ‖F v‖ := by
  rw [←mul_expect]
  exact mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K:=ℂ)) hr

lemma tile_diff (hr : 0 ≤ r) (hT : T.Nonempty) (ha : ∀ x ∈ T, 0 ≤ a₀ x)
    (hv : ∀ x ∈ T, ∀ y ∈ T, r * ‖F x - F y‖ ≤ δ) :
    r * ‖(𝔼 x ∈ T, (a₀ x:ℂ)*F x) - ((𝔼 x ∈ T, a₀ x : ℝ):ℂ) * 𝔼 y ∈ T, F y‖ ≤
      (𝔼 x ∈ T, a₀ x) * δ := by
  rw [Complex.ofReal_expect,expect_mul,← expect_sub_distrib,expect_mul]
  refine (weighted_abs hr _ T).trans (expect_le_expect fun x hx => ?_)
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha x hx),mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ha x hx)
  have he : F x - 𝔼 y ∈ T, F y = 𝔼 y ∈ T, (F x - F y) := by
    rw [expect_sub_distrib,expect_const hT]
  rw [he]
  exact (weighted_abs hr _ T).trans (expect_le hT (hv x hx))

lemma tile_control (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ δ) (he' : δ ≤ 1)
    (hT : T.Nonempty) (ha : ∀ x ∈ T, 0 ≤ a₀ x) (hA : (𝔼 x ∈ T, a₀ x) ≤ 1+δ)
    (hu : ∀ x ∈ T, ‖F x‖ = 1)
    (hv : ∀ x ∈ T, ∀ y ∈ T, r * ‖F x - F y‖ ≤ δ) :
    r * ‖(𝔼 x ∈ T, (a₀ x:ℂ)*F x) - 𝔼 x ∈ T, F x‖ ≤ 1+4*δ - 𝔼 x ∈ T, a₀ x := by
  let m := 𝔼 x ∈ T, a₀ x
  let z := 𝔼 x ∈ T, F x
  have hz : ‖z‖ ≤ 1 := (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le hT fun x hx => (hu x hx).le)
  have hh : r * ‖(m:ℂ)*z-z‖ ≤ |m-1| := by
    rw [←sub_one_mul,norm_mul,←Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) hr').trans
      (mul_le_of_le_one_right (abs_nonneg _) hz)
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ ((m:ℂ)*z) z) hr) ?_
  rw [mul_add]
  refine (add_le_add (tile_diff hr hT ha hv) hh).trans ?_
  change m * δ + |m-1| ≤ 1+4*δ - m
  change m ≤ 1+δ at hA
  rw [←le_sub_iff_add_le',abs_le]
  constructor <;> nlinarith

end
end Sixteen.Front.Fixed

end

section
-- ColorMass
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}
variable {P : O → O → G} {R : Type*} [RCLike R]
variable {τ : ℝ}

def color (π₀ : G →+ (O ⧸ J)) (D : Finset (O ⧸ J)) (w : G → ℝ)
    (l : O ⧸ J) (x : G) : ℝ := if π₀ x = l then D.card * w x else 0

structure Canvas (π₀ : G →+ (O ⧸ J)) (D : Finset (O ⧸ J)) (w : G → ℝ)
    (U V : Finset O) (P : O → O → G) (δ : ℝ) : Prop where
  left : U.Nonempty
  right : V.Nonempty
  classes : D.Nonempty
  pos : ∀ x, 0 ≤ w x
  mem : ∀ x, w x ≠ 0 → π₀ x ∈ D
  mean : 1-δ ≤ 𝔼 x, w x
  cover : ∀ F : G → ℂ, (𝔼 x, F x) = 𝔼 u ∈ U, 𝔼 v ∈ V, F (P u v)
  high : ∀ u ∈ U, ∀ l ∈ D, (𝔼 v ∈ V, color π₀ D w l (P u v)) ≤ 1+δ

lemma Canvas.re (h : Canvas π₀ D w U V P δ) (F : G → ℝ) :
    (𝔼 x, F x) = 𝔼 u ∈ U, 𝔼 v ∈ V, F (P u v) := by
  exact Complex.ofReal_injective (by simp only [Complex.ofReal_expect,h.cover (fun x => (F x:ℂ))])

lemma Canvas.pos_color (h : Canvas π₀ D w U V P δ) (l : O ⧸ J) (x : G) :
    0 ≤ color π₀ D w l x := by
  unfold color
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (h.pos _)
  exact le_rfl

lemma Canvas.all (h : Canvas π₀ D w U V P δ) (F : O ⧸ J → ℂ) (x : G) :
    (𝔼 l ∈ D, (color π₀ D w l x : ℂ) * F l) = w x * F (π₀ x) := by
  by_cases hx : w x = 0
  · simp [color,hx]
  rw [expect_eq_sum_div_card,sum_eq_single_of_mem _ (h.mem _ hx)]
  · rw [color,ite_eq_left rfl,Complex.ofReal_mul,Complex.ofReal_natCast]
    have hD := card_pos.mpr h.classes
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hD.ne')]
    ring
  intro l _ hl
  simp [color,Ne.symm hl]

lemma Canvas.whole (h : Canvas π₀ D w U V P δ) (x : G) :
    (𝔼 l ∈ D, color π₀ D w l x) = w x := by
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_expect] using h.all (fun _ => 1) x

lemma Canvas.mass (h : Canvas π₀ D w U V P δ) :
    1-δ ≤ 𝔼 u ∈ U, 𝔼 l ∈ D, 𝔼 v ∈ V, color π₀ D w l (P u v) := by
  have hh := h.mean
  rw [h.re] at hh
  refine hh.trans_eq (expect_congr rfl fun u _ => ?_)
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => (h.whole _).symm

end
end Sixteen.Front.Fixed

end

section
-- ColorAverage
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}
variable {P : O → O → G} {R : Type*} [RCLike R]
variable {τ : ℝ}

lemma Canvas.pair (h : Canvas π₀ D w U V P δ) (F : O ⧸ J → G → ℂ) :
    (𝔼 x, (w x:ℂ)*F (π₀ x) x) =
      𝔼 u ∈ U, 𝔼 l ∈ D, 𝔼 v ∈ V, (color π₀ D w l (P u v) : ℂ)*F l (P u v) := by
  rw [h.cover]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun v _ => (h.all (fun l => F l (P u v)) _).symm

lemma Canvas.plain (h : Canvas π₀ D w U V P δ) (F : O ⧸ J → G → ℂ) :
    (𝔼 x, 𝔼 l ∈ D, F l x) =
      𝔼 u ∈ U, 𝔼 l ∈ D, 𝔼 v ∈ V, F l (P u v) := by
  rw [h.cover]
  exact expect_congr rfl fun u _ => expect_comm V D (fun v l => F l (P u v))

lemma Canvas.mix (h : Canvas π₀ D w U V P δ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ δ) (he' : δ ≤ 1)
    (F : O ⧸ J → G → ℂ) (hf : ∀ l x, ‖F l x‖ = 1)
    (hs : ∀ u ∈ U, ∀ l ∈ D, ∀ v ∈ V, ∀ v' ∈ V, r * ‖F l (P u v) - F l (P u v')‖ ≤ δ) :
    r * ‖(𝔼 x, (w x:ℂ)*F (π₀ x) x) - 𝔼 x, 𝔼 l ∈ D, F l x‖ ≤ 5*δ := by
  rw [h.pair F,h.plain F,←expect_sub_distrib]
  refine le_trans (weighted_abs hr _ _) ?_
  have hb : (𝔼 u ∈ U, 𝔼 l ∈ D, (1+4*δ - 𝔼 v ∈ V, color π₀ D w l (P u v))) ≤ 5*δ := by
    simp only [expect_sub_distrib,expect_const h.left,expect_const h.classes]
    linarith only [h.mass]
  refine le_trans (expect_le_expect fun u hu => ?_) hb
  rw [←expect_sub_distrib]
  refine le_trans (weighted_abs hr _ _) (expect_le_expect fun l hl => ?_)
  exact tile_control hr hr' he he' h.right (fun _ _ => h.pos_color _ _) (h.high _ hu _ hl)
    (fun _ _ => hf _ _) (hs _ hu _ hl)

end
end Sixteen.Front.Fixed

end

section
-- ShortTile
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}
variable {P : O → O → G} {R : Type*} [RCLike R]
variable {τ : ℝ}

lemma gradient (hB : 0 < B) (hu : ∀ x, ‖ρ x‖ = 1) (hx : ht (x-y) ≤ k) :
    ‖pulse B ρ‖ * ‖ρ x - ρ y‖ ≤ 64*(k:ℝ)/B := by
  have he : ‖ρ x - ρ y‖ = ‖ρ (x-y) - 1‖ := by
    rw [←mul_one ‖ρ (x-y) - 1‖,←hu y,←norm_mul,sub_mul,
      ←AddChar.map_add_eq_mul,sub_add_cancel,one_mul]
  have hh := translate_sum (n:=B) ρ (fun x => (hu x).le) hx
  simp only [AddChar.map_add_eq_mul,←sum_mul,←mul_sub_one,norm_mul] at hh
  rw [he,pulse,expect_eq_sum_div_card,cube_card,Nat.cast_pow,norm_div,norm_pow,
    Complex.norm_natCast,div_mul_eq_mul_div]
  refine le_trans (b:=2*cubeLoss B k) ?_ ?_
  · rw [cubeLoss,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  exact (mul_le_mul_of_nonneg_left (cubeLoss_le B k hB)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def tight (φ : O →+ G) (U V : Finset O) (P : O → O → G) (k : ℕ) :=
  ∀ u ∈ U, ∀ v ∈ V, ∀ v' ∈ V, ∃ x y, P u v = φ x ∧ P u v' = φ y ∧ ht (x-y) ≤ k

def voice (π₀ : G →+ (O ⧸ J)) (p : AddChar G ℂ → Freq) (ξ : AddChar G ℂ)
    (l : O ⧸ J) (v : G) := p ξ (rep J l) * part π₀ p ξ v

lemma FixedData.voice_unit (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hξ : ξ ∈ s)
    (l : O ⧸ J) (v : G) : ‖voice π₀ p ξ l v‖ = 1 := by
  rw [voice,norm_mul,(hd.period _ hξ).norm hd.nonzero,hd.unit h _ _ hξ,one_mul]

lemma FixedData.same (hd : FixedData φ J s p Z) (hξ : ξ ∈ s)
    (π₀ : G →+ (O ⧸ J)) (v : G) : voice π₀ p ξ (π₀ v) v = ξ v := by
  rw [voice,part,mul_div_cancel₀]
  exact norm_ne_zero_iff.mp (by rw [(hd.period _ hξ).norm hd.nonzero];norm_num)

lemma FixedData.voice_avg (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hξ : ξ ∈ s)
    (D : Finset (O ⧸ J)) :
    (𝔼 v, 𝔼 l ∈ D, voice π₀ p ξ l v) = if still φ p ξ then key D (p ξ) else 0 := by
  simp only [voice,←expect_mul,←mul_expect,hd.avg h hξ,key]
  split <;> simp

end
end Sixteen.Front.Fixed

end

section
-- Observed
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
variable {o v₁ v₂ v₃ : O}
variable {α : AddChar G ℂ → ℝ} {δ : ℝ}
variable {π₁ : G →+ (O ⧸ I)} {χ : AddChar (O ⧸ I) ℂ} {j : O ⧸ I}
variable {P : O → O → G} {R : Type*} [RCLike R]
variable {τ : ℝ}

def response (w : G → ℝ) (ξ : AddChar G ℂ) := 𝔼 x, (w x:ℂ)*ξ x

def observed (w : G → ℝ) (α : AddChar G ℂ → ℝ) (ξ : AddChar G ℂ) :=
  (α ξ : ℂ) * conj (response w ξ)

lemma FixedData.listen (hd : FixedData φ J s p Z) (h : Chart φ π₀) (hξ : ξ ∈ s)
    (hw : Canvas π₀ D w U V P δ) (ht : tight φ U V P k)
    (he : 0 ≤ δ) (he' : δ ≤ 1) (hB : 0 < B) (hk : 64*(k:ℝ)/B ≤ δ) :
    ‖pulse B (pull φ 1 ξ / p ξ)‖ *
      ‖response w ξ - (if still φ p ξ then key D (p ξ) else 0)‖ ≤ 5*δ := by
  have hm := hw.mix (norm_nonneg _) (pulse_le B _ (hd.calm _ hξ).unit)
    he he' _ (hd.voice_unit h hξ)
  rw [hd.voice_avg h hξ] at hm
  simp only [hd.same hξ] at hm
  refine hm fun u hu l _ v hv v' hv' => ?_
  obtain ⟨x,y,hx,hy,hz⟩ := ht u hu v hv v' hv'
  rw [hx,hy,voice,voice,←mul_sub,norm_mul,(hd.period _ hξ).norm hd.nonzero,one_mul,
    hd.eval h hξ,hd.eval h hξ]
  exact (gradient hB (hd.calm _ hξ).unit hz).trans hk

lemma FixedData.quiet (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hw : Canvas π₀ D w U V P δ) (ht : tight φ U V P k)
    (he : 0 ≤ δ) (he' : δ ≤ 1) (hB : 0 < B) (hk : 64*(k:ℝ)/B ≤ δ)
    (ha : ∀ ξ, |α ξ| ≤ 1) :
    subdued φ s p (observed w α) B (5*δ) ∧ accurately φ s p (observed w α) D α (5*δ) := by
  constructor
  · intro ξ hξ
    obtain ⟨hx,hn⟩ := mem_filter.mp hξ
    have hv := hd.listen h hx hw ht he he' hB hk
    rw [ite_eq_right hn,sub_zero,mul_comm] at hv
    rw [observed,norm_mul,Complex.norm_real,Real.norm_eq_abs,RCLike.norm_conj]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ha ξ))
      (norm_nonneg _)).trans hv
  intro ξ hξ
  obtain ⟨hx,hn⟩ := mem_filter.mp hξ
  have hv := hd.listen h hx hw ht he he' hB hk
  rw [ite_eq_left hn,show pull φ 1 ξ / p ξ = 1 from hn] at hv
  have hn' : (cubeBase B).Nonempty := card_pos.mp (by rw [cube_card];positivity)
  simp only [pulse,AddChar.one_apply,expect_const hn',norm_one,one_mul] at hv
  rw [observed,←mul_sub,←map_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha ξ)).trans hv

end
end Sixteen.Front.Fixed

end

section
-- SoftTone
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma near_of_pulse (hξ : ∀ x, ‖ξ x‖ = 1) (hu : ∀ x, CMGold.wave h x = ξ x)
    (ha : 0 < a) (ht : 0 < t) (hs : a*X ≤ n) (hx : 0 < X)
    (hq : 16 ≤ Q*a*t) (hn : t ≤ ‖pulse n ξ‖) :
    CMGold.near Q X h := by
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hs
  refine (width_le_iff (by positivity)).mpr fun i => ?_
  let v := RingOfIntegers.basis K i
  have h₁ := norm_wave_sub_one_ge h v
  rw [hu] at h₁
  have hy := (mul_le_mul hn h₁ (by positivity) (norm_nonneg _)).trans
    (pulse_shift (Nat.cast_pos.mp hn') ξ hξ (ht_basis i).le)
  have hz := (le_div_iff₀ hn').mp hy
  apply le_of_mul_le_mul_left _ (show 0 < 4*a*t by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (X:ℝ))]
  change 4*a*t*‖h v‖*X ≤ _
  linarith only [hz,hq,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ t * (4*‖h v‖))]


def signal (d b : O) (c : ℤ) (X : ℕ) (x : O) :=
  (windowWeight K d b pwt x - ((dedekindZeta_residue K)⁻¹)) * bump c X x

def scan (X : ℕ) (c : ℤ) (w : O → ℝ) (ξ : Freq) :=
  ∑ x ∈ box K c X, (w x:ℂ) * ξ x

lemma scan_eq (hu : ∀ x, CMGold.wave h x = ξ x) (d b : O) (c : ℤ) (X : ℕ) :
    scan X c (signal d b c X) ξ =
      total K d b pwt c X h - (((dedekindZeta_residue K)⁻¹):ℂ) * uSum c X h := by
  unfold scan total signal
  simp only [uSum,expSum,boxKernel,hu,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by push_cast; ring

lemma signal_bound (d b : O) (c : ℤ) (X : ℕ) (x : O) :
    |signal d b c X x| ≤ signal d b c X x + 2*((dedekindZeta_residue K)⁻¹) := by
  have hn : 0 ≤ windowWeight K d b pwt x := by
    unfold windowWeight
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (pwt_nonneg _)
    exact le_rfl
  have hk := inv_pos.mpr (dedekindZeta_residue_pos K)
  unfold signal
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg hn (bump_nonneg c X x),
      mul_le_mul_of_nonneg_left (bump_le_one c X x) hk.le]
  linarith only [hk]


end
end Sixteen.Front.Angles

end

section
-- QuietBox
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma waves (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (Q : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (ξ : Freq) (h : Fr K), (∀ x, CMGold.wave h x = ξ x) →
      CMGold.near Q X h → ‖scan X c (signal d b c X) ξ‖ ≤ ε * (X:ℝ)^8 := by
  letI : IsPrincipalIdealRing O := sixteen_pid
  letI : IsCyclotomicExtension {16} ℚ K := CyclotomicField.isCyclotomicExtension 16 ℚ
  letI : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K (by decide : 2 < 16)
  filter_upwards [primes_class hd hb hc Q he] with X hx ξ h hu hh
  rw [scan_eq hu]
  simpa only [deg_eq,cone_degree,Complex.ofReal_inv] using hx h hh

def rangeConst := 1+3^8 * (2*((dedekindZeta_residue K)⁻¹))

lemma range_pos : 0 < rangeConst := by
  have h := dedekindZeta_residue_pos K
  unfold rangeConst
  positivity

lemma amp_bound (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) :
    ∀ᶠ X : ℕ in atTop, ∀ ξ : Freq, (∀ x, ‖ξ x‖ = 1) →
      ‖scan X c (signal d b c X) ξ‖ ≤ rangeConst * (X:ℝ)^8 := by
  filter_upwards [waves hd hb hc 1 zero_lt_one,eventually_ge_atTop 1] with X hw hx ξ hξ
  have hu := hw 1 0 (fun x => by simp [wave_zero_left]) (by
    unfold CMGold.near CMGold.width
    simp)
  have hh := (Complex.re_le_norm _).trans hu
  simp only [scan,AddChar.one_apply,mul_one,Complex.re_sum,Complex.ofReal_re,one_mul] at hh
  have hv := inv_pos.mpr (dedekindZeta_residue_pos K)
  have hc' : ((box K c X).card:ℝ) ≤ 3^8 * (X:ℝ)^8 := by
    rw [card_box,deg_eq,cone_degree,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [show (1:ℝ) ≤ X by exact_mod_cast hx]) _
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine (sum_le_sum fun x _ => signal_bound d b c X x).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,rangeConst]
  linarith only [hh,mul_le_mul_of_nonneg_right hc' (show 0 ≤ 2*((dedekindZeta_residue K)⁻¹) by positivity)]


end
end Sixteen.Front.Angles

end

section
-- PulseBound
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma pulses (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, a*X ≤ n → ∀ ξ : Freq, (∀ x, ‖ξ x‖ = 1) →
      ‖pulse n ξ‖ * ‖scan X c (signal d b c X) ξ‖ ≤ ε * (X:ℝ)^8 := by
  let t := ε/rangeConst
  have ht := div_pos he range_pos
  obtain ⟨Q,hQ⟩ := exists_nat_gt (16/(a*t))
  have hq : 16 ≤ Q*a*t := by
    rw [mul_assoc]
    exact (div_lt_iff₀ (mul_pos ha ht)).mp hQ |>.le
  filter_upwards [waves hd hb hc Q he,amp_bound hd hb hc,eventually_gt_atTop 0] with
    X hw hA hx n hn ξ hξ
  rcases le_total t ‖pulse n ξ‖ with ht' | ht'
  · obtain ⟨h,hu⟩ := tone_exists ξ hξ
    exact (mul_le_of_le_one_left (norm_nonneg _) (pulse_le n ξ hξ)).trans
      (hw ξ h hu (near_of_pulse hξ hu ha ht hn hx hq ht'))
  · refine (mul_le_mul ht' (hA ξ hξ) (norm_nonneg _) ht.le).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ ε range_pos.ne']

end
end Sixteen.Front.Angles

end

section
-- ReadValue
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {y : O} {w : O → ℝ}

lemma read_value (hi : Set.InjOn φ (box K c X)) (hy : y ∈ box K c X) :
    (𝔼 ξ : AddChar G ℂ, scan X c w ((pull φ 1) ξ) * (pull φ 1) ξ (-y)) = (w y : ℂ) := by
  simp only [scan,sum_mul,pull_eval,one_mul,mul_assoc,← AddChar.map_add_eq_mul,
    ← map_add,expect_sum_comm,← mul_expect,AddChar.expect_apply_eq_ite]
  rw [sum_eq_single_of_mem y hy]
  · simp
  · intro x hx hne
    have hf : φ (x + -y) ≠ 0 := by
      rw [← sub_eq_add_neg,map_sub,sub_ne_zero]
      exact fun h => hne (hi hx hy h)
    simp only [if_neg hf,mul_zero]

lemma pulse_moment (hm : Set.InjOn φ (cubeBase M)) :
    (M:ℝ)^8 * (𝔼 ξ : AddChar G ℂ, ‖pulse M ((pull φ 1) ξ)‖ ^ 2) ≤ 1 := by
  have hh := probe_mean (cubeBase M) φ 1 (by simpa only [one_mul] using hm)
  simpa only [probe,cube_card,Nat.cast_pow,←mul_expect,amp,pulse] using hh

lemma box_inj (hN : 2*X < N) : Set.InjOn (gridMap N) (box K c X) := by
  intro x hx y hy h
  refine gridMap_eq_of_ht ?_ h
  rw [← sub_sub_sub_cancel_right x y (center K c X)]
  refine (ht_sub_le _ _).trans_lt ((add_le_add (mem_box.mp hx) (mem_box.mp hy)).trans_lt ?_)
  exact_mod_cast (by omega : X + X < N)

end
end Sixteen.Front.Angles

end

section
-- TriplePulse
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {y : O} {w : O → ℝ}

def blend (n M : ℕ) (y : O) (w : O → ℝ) :=
  𝔼 u ∈ cubeBase M, 𝔼 v ∈ cubeBase M, 𝔼 x ∈ cubeBase n, w (y-u-v-x)

def Inside (c : ℤ) (X n M : ℕ) (y : O) :=
  ∀ u ∈ cubeBase M, ∀ v ∈ cubeBase M, ∀ x ∈ cubeBase n, y-u-v-x ∈ box K c X

lemma blend_eq (hi : Set.InjOn φ (box K c X)) (hy : Inside c X n M y) :
    (blend n M y w : ℂ) =
      𝔼 ξ : AddChar G ℂ, scan X c w ((pull φ 1) ξ) * (pull φ 1) ξ (-y) * pulse n ((pull φ 1) ξ) *
        pulse M ((pull φ 1) ξ) * pulse M ((pull φ 1) ξ) := by
  simp only [blend,Complex.ofReal_expect,pulse,mul_expect,expect_mul]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun u hu => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun v hv => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun x hx => ?_
  rw [← read_value hi (hy u hu v hv x hx)]
  refine expect_congr rfl fun ξ _ => ?_
  rw [show -(y-u-v-x) = -y+u+v+x by abel]
  simp only [AddChar.map_add_eq_mul,mul_assoc]
  ac_rfl

lemma blend_control (hi : Set.InjOn φ (box K c X)) (hm : Set.InjOn φ (cubeBase M))
    (hy : Inside c X n M y) (he : 0 ≤ ε)
    (hw : ∀ ξ : Freq, (∀ x, ‖ξ x‖ = 1) → ‖pulse n ξ‖ * ‖scan X c w ξ‖ ≤ ε * (M:ℝ)^8) :
    |blend n M y w| ≤ ε := by
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  rw [blend_eq hi hy]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  apply le_trans _ (show ε*((M:ℝ)^8 * (𝔼 ξ : AddChar G ℂ, ‖pulse M ((pull φ 1) ξ)‖ ^ 2)) ≤ ε from
    mul_le_of_le_one_right he (pulse_moment hm))
  rw [← mul_assoc,mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  simp only [norm_mul,pull_unit,mul_one]
  convert mul_le_mul_of_nonneg_right (hw ((pull φ 1) ξ) (pull_unit _ _ _))
    (sq_nonneg ‖pulse M ((pull φ 1) ξ)‖) using 1
  ring

end
end Sixteen.Front.Angles

end

section
-- BlendSmall
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma blend_small (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n M : ℕ, a*X ≤ n → a*X ≤ M → ∀ y : O, Inside c X n M y →
      |blend n M y (signal d b c X)| ≤ ε := by
  filter_upwards [pulses hd hb hc ha (show 0 < ε*a^8 by positivity)] with X hw n M hn hm y hy
  obtain ⟨N,hN,_,_,hf⟩ := principal_grid_choose ⊤ (by simp)
    (show 0 ≤ ((2*X+M:ℕ):ℝ) by positivity)
  let _ : Fintype (O ⧸ principalGrid N) := Fintype.ofFinite _
  have hn' : 2*X+M < N := by exact_mod_cast hN
  apply blend_control (box_inj (show 2*X < N by omega)) _ hy he.le
  · intro ξ hξ
    refine (hw n hn ξ hξ).trans ?_
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) he.le
  · exact fun x hx v hv h => gridMap_eq_of_ht ((coneCell_ht hx hv).trans_lt
      (by exact_mod_cast (by omega : M < N))) h

end
end Sixteen.Front.Angles

end

section
-- BlendOrder
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {u v y y' : O} {w : O → ℝ}

def trail (n : ℕ) (y : O) (w : O → ℝ) := ∑ x ∈ cubeBase n, w (y-x)
lemma trail_le (hw : ∀ x, 0 ≤ w x)
    (hy : ∀ x ∈ cubeBase n, x + (y'-y) ∈ cubeBase N) :
    trail n y w ≤ trail N y' w := by
  let e := (Equiv.addRight (y'-y)).toEmbedding
  have h : (cubeBase n).map e ⊆ cubeBase N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact hy i hi
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun x => w (y'-x)) h (fun _ _ _ => hw _))
  rw [sum_map]
  exact le_of_eq (sum_congr rfl fun i _ => congrArg w
    (show y-i = y'-(i+(y'-y)) by abel))

lemma blend_total (hp : 0 < n) (M : ℕ) (y : O) (w : O → ℝ) :
    (n:ℝ)^8 * blend n M y w =
      𝔼 u ∈ cubeBase M, 𝔼 v ∈ cubeBase M, trail n (y-u-v) w := by
  rw [blend,mul_expect]
  refine expect_congr rfl fun u _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_eq_sum_div_card,cube_card,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
  rfl

lemma cube_ne (h : 0 < M) : (cubeBase M).Nonempty :=
  card_pos.mp (by rw [cube_card]; positivity)

lemma below (hw : ∀ x, 0 ≤ w x) (hm : 0 < M) (hn : 2*M < n) (y : O) :
    ((n-2*M:ℕ):ℝ)^8 * blend (n-2*M) M y w ≤ trail n y w := by
  rw [blend_total (by omega)]
  refine expect_le (cube_ne hm) fun u hu => expect_le (cube_ne hm) fun v hv => trail_le hw ?_
  intro x hx
  rw [show y-(y-u-v) = u+v by abel,cube_mem]
  intro i
  rw [coord_add,coord_add]
  have h₁ := (cube_mem _ _).mp hu i
  have h₂ := (cube_mem _ _).mp hv i
  have h₃ := (cube_mem _ _).mp hx i
  omega

lemma above (hw : ∀ x, 0 ≤ w x) (hm : 0 < M) (n : ℕ) (y : O) :
    trail n y w ≤ ((n+2*M:ℕ):ℝ)^8 * blend (n+2*M) M (y+cubeBias (2*M)) w := by
  rw [blend_total (by omega)]
  refine le_expect (cube_ne hm) fun u hu => le_expect (cube_ne hm) fun v hv => trail_le hw ?_
  intro x hx
  rw [show y+cubeBias (2*M)-u-v-y = cubeBias (2*M)-u-v by abel,cube_mem]
  intro i
  simp only [coord_add,coord_sub,coord_cubeBias]
  have h₁ := (cube_mem _ _).mp hu i
  have h₂ := (cube_mem _ _).mp hv i
  have h₃ := (cube_mem _ _).mp hx i
  omega

end
end Sixteen.Front.Angles

end

section
-- BlendShift
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {u v y y' : O} {w : O → ℝ}

lemma shift_nonneg (d b : O) (c : ℤ) (X : ℕ) (x : O) : 0 ≤ signal d b c X x + ((dedekindZeta_residue K)⁻¹) := by
  linarith only [neg_le_abs (signal d b c X x),signal_bound d b c X x]

lemma blend_plus (hn : 0 < n) (hm : 0 < M) (y : O) (w : O → ℝ) (r : ℝ) :
    blend n M y (fun x => w x+r) = blend n M y w + r := by
  simp only [blend,expect_add_distrib,expect_const (cube_ne hn),expect_const (cube_ne hm)]

lemma trail_plus (n : ℕ) (y : O) (w : O → ℝ) (r : ℝ) :
    trail n y (fun x => w x+r) = trail n y w + (n:ℝ)^8*r := by
  simp only [trail,sum_add_distrib,sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow]

lemma inside_of (h : ht (y - center K c X) + 2*M + n ≤ X) : Inside c X n M y := by
  intro u hu v hv x hx
  rw [mem_box,show y-u-v-x-center K c X = y-center K c X-u-v-x by abel]
  refine (ht_sub_le _ _).trans ?_
  exact (add_le_add ((ht_sub_le _ _).trans (add_le_add (ht_sub_le _ _) (cube_ht hv)))
    (cube_ht hx)).trans (by linarith only [h,cube_ht hu])

lemma bias_ht (n : ℕ) : ht (cubeBias n) ≤ n := by
  refine (ht_le_iff (by positivity)).mpr fun i => ?_
  rw [coord_cubeBias]
  simp

lemma signal_trail (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n M : ℕ, a*X ≤ ((n-2*M:ℕ):ℝ) → a*X ≤ M →
      ∀ y : O, ht (y - center K c X) + 4*n ≤ X →
      ((n-2*M:ℕ):ℝ)^8 * (((dedekindZeta_residue K)⁻¹)-ε) ≤ trail n y (signal d b c X) + (n:ℝ)^8*((dedekindZeta_residue K)⁻¹) ∧
      trail n y (signal d b c X) + (n:ℝ)^8*((dedekindZeta_residue K)⁻¹) ≤ ((n+2*M:ℕ):ℝ)^8 * (((dedekindZeta_residue K)⁻¹)+ε) := by
  filter_upwards [blend_small hd hb hc ha he,eventually_gt_atTop 0] with X hw hx n M hn hm y hy
  have hx' : 0 < a*X := by positivity
  have hM := Nat.cast_pos.mp (hx'.trans_le hm)
  have hP := Nat.cast_pos.mp (hx'.trans_le hn)
  have hN : 2*M < n := by omega
  have hL : 2*(M:ℝ) < n := by exact_mod_cast hN
  rw [←trail_plus]
  constructor
  · apply le_trans _ (below (shift_nonneg _ _ _ _) hM hN _)
    rw [blend_plus hP hM]
    have hs := hw _ _ hn hm y (inside_of (by
      rw [Nat.cast_sub hN.le]
      push_cast
      linarith))
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hs).1]) (by positivity)
  · apply le_trans (above (shift_nonneg _ _ _ _) hM n _) _
    rw [blend_plus (by omega) hM]
    have hs := hw (n+2*M) M (hn.trans (Nat.cast_le.mpr (by omega))) hm
      (y+cubeBias (2*M)) (inside_of (by
        rw [add_sub_right_comm]
        have hu := (ht_add_le (y-center K c X) _).trans (add_le_add le_rfl (bias_ht (2*M)))
        push_cast at hu ⊢
        linarith))
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hs).2]) (by positivity)

end
end Sixteen.Front.Angles

end

section
-- Flush
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma margin (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1/4 ∧ t < ((dedekindZeta_residue K)⁻¹) ∧
      ((dedekindZeta_residue K)⁻¹)-ε ≤ (1-2*t)^8 * (((dedekindZeta_residue K)⁻¹)-t) ∧ (1+2*t)^8 * (((dedekindZeta_residue K)⁻¹)+t) ≤ ((dedekindZeta_residue K)⁻¹)+ε := by
  have h := inv_pos.mpr (dedekindZeta_residue_pos K)
  have h₁ : Tendsto (fun s : ℝ => (1-2*s)^8 * (((dedekindZeta_residue K)⁻¹)-s)) (𝓝[>] 0) (𝓝 ((dedekindZeta_residue K)⁻¹)) := by
    have hn : ContinuousWithinAt (fun s : ℝ => (1-2*s)^8 * (((dedekindZeta_residue K)⁻¹)-s)) (Set.Ioi 0) 0 := by fun_prop
    simpa using hn.tendsto
  have h₂ : Tendsto (fun s : ℝ => (1+2*s)^8 * (((dedekindZeta_residue K)⁻¹)+s)) (𝓝[>] 0) (𝓝 ((dedekindZeta_residue K)⁻¹)) := by
    have hn : ContinuousWithinAt (fun s : ℝ => (1+2*s)^8 * (((dedekindZeta_residue K)⁻¹)+s)) (Set.Ioi 0) 0 := by fun_prop
    simpa using hn.tendsto
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (f:=fun s : ℝ => s) tendsto_id
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  filter_upwards [hh,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    ht.eventually (gt_mem_nhds h),h₁.eventually (lt_mem_nhds (sub_lt_self ((dedekindZeta_residue K)⁻¹) he)),
    h₂.eventually (gt_mem_nhds (lt_add_of_pos_right ((dedekindZeta_residue K)⁻¹) he))] with t hp hl hk hu hv
  exact ⟨hp,hl,hk,le_of_lt hu,le_of_lt hv⟩

lemma flush {w : ℝ} (ht : 0 < t) (ht' : t < 1/4) (hk : t < ((dedekindZeta_residue K)⁻¹))
    (he : ((dedekindZeta_residue K)⁻¹)-ε ≤ (1-2*t)^8 * (((dedekindZeta_residue K)⁻¹)-t)) (hf : (1+2*t)^8 * (((dedekindZeta_residue K)⁻¹)+t) ≤ ((dedekindZeta_residue K)⁻¹)+ε)
    (hm : M ≤ t*(n:ℝ))
    (hl : ((n-2*M:ℕ):ℝ)^8 * (((dedekindZeta_residue K)⁻¹)-t) ≤ w + (n:ℝ)^8*((dedekindZeta_residue K)⁻¹))
    (hu : w + (n:ℝ)^8*((dedekindZeta_residue K)⁻¹) ≤ ((n+2*M:ℕ):ℝ)^8 * (((dedekindZeta_residue K)⁻¹)+t)) : |w| ≤ ε*(n:ℝ)^8 := by
  have hp : 2*(M:ℝ) ≤ n := by nlinarith
  have hn : 2*M ≤ n := by exact_mod_cast hp
  rw [Nat.cast_sub hn] at hl
  push_cast at hl hu
  rw [abs_le]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^8)
    rw [←mul_assoc,←mul_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg n) (by linarith : 0 ≤ 1-2*t))
      (show (n:ℝ)*(1-2*t) ≤ (n:ℝ)-2*M by linarith) 8) (sub_nonneg.mpr hk.le)
    linarith only [h₁,h₂,hl]
  · have h₁ := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)^8)
    rw [←mul_assoc,←mul_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity : 0 ≤ (n:ℝ)+2*M)
      (show (n:ℝ)+2*M ≤ n*(1+2*t) by linarith) 8) (by linarith : 0 ≤ ((dedekindZeta_residue K)⁻¹)+t)
    linarith only [h₁,h₂,hu]

end
end Sixteen.Front.Angles

end

section
-- TrailSignal
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma trail_bound (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, a*X ≤ n → ∀ y : O, ht (y - center K c X) + 4*n ≤ X →
      |trail n y (signal d b c X)| ≤ ε*(n:ℝ)^8 := by
  obtain ⟨t,ht,ht',hk,h₁,h₂⟩ := margin he
  have hp : 0 < a*t/2 := by positivity
  filter_upwards [signal_trail hd hb hc hp ht,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/(a*t/2)))]
      with X hs hx n hn y hy
  let M := ⌊t*n⌋₊
  have hu : (M:ℝ) ≤ t*n := Nat.floor_le (by positivity)
  have hl : t*(n:ℝ) < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : a*t/2*X ≤ M := by
    have h := (div_le_iff₀ hp).mp hx
    linarith only [h,hl,mul_le_mul_of_nonneg_left hn ht.le]
  have hv : (4:ℝ)*M ≤ n := by nlinarith
  have hN : 4*M ≤ n := by exact_mod_cast hv
  obtain ⟨h₃,h₄⟩ := hs n M (hm.trans (Nat.cast_le.mpr (by omega))) hm y hy
  exact flush ht ht' hk h₁ h₂ hu h₃ h₄

lemma window_nn (d b x : O) : 0 ≤ windowWeight K d b pwt x := by
  unfold windowWeight
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (pwt_nonneg _)
  exact le_rfl

lemma remove_numerical {a u v r C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/8)
    (hh : 1/2 ≤ r) (hp : 0 ≤ C)
    (h₁ : |v| ≤ a*C) (h₂ : |r*(u-C)-v| ≤ a*(u+C)) : |u-C| ≤ (8*a)*C := by
  rw [abs_le] at *
  constructor
  · by_cases h : C ≤ u
    · linarith only [h,mul_nonneg ha hp]
    linarith only [h₁.1,h₂.1,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (le_of_not_ge h)),
      mul_le_mul_of_nonneg_left (le_of_not_ge h) ha,mul_nonneg ha hp]
  · by_cases h : u ≤ C
    · linarith only [h,mul_nonneg ha hp]
    linarith only [h₁.2,h₂.2,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (le_of_not_ge h)),
      mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr (le_of_not_ge h))]

end
end Sixteen.Front.Angles

end

section
-- UnweightedCell
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {y : O}

lemma variation (d b y : O) (c : ℤ) (hx : 0 < X) (hn : n ≤ t*X) :
    |bump c X y * (trail n y (windowWeight K d b pwt) - ((dedekindZeta_residue K)⁻¹) * (n:ℝ)^8) -
      trail n y (signal d b c X)| ≤ t * (trail n y (windowWeight K d b pwt) + ((dedekindZeta_residue K)⁻¹) * (n:ℝ)^8) := by
  have he : ((dedekindZeta_residue K)⁻¹) * (n:ℝ)^8 = ∑ _ ∈ cubeBase n, ((dedekindZeta_residue K)⁻¹) := by
    rw [sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,mul_comm]
  rw [he,trail,trail,←sum_sub_distrib,←sum_add_distrib,mul_sum,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [signal,mul_comm (windowWeight .. - ((dedekindZeta_residue K)⁻¹)),←sub_mul,abs_mul]
  refine mul_le_mul ((bump_lipschitz c X y (y-i)).trans ?_) ?_ (abs_nonneg _)
    (le_trans (abs_nonneg _) ((bump_lipschitz c X y (y-i)).trans ?_))
  · rw [sub_sub_cancel]
    exact (div_le_iff₀ (by positivity)).mpr ((cube_ht hi).trans hn)
  · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (window_nn _ _ _),
      abs_of_pos (inv_pos.mpr (dedekindZeta_residue_pos K))])
  · rw [sub_sub_cancel]
    exact (div_le_iff₀ (by positivity)).mpr ((cube_ht hi).trans hn)

theorem cell_class (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (ha : 0 < a) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, a*X ≤ n → n ≤ ε/8*X →
      ∀ y : O, ht (y - center K c X) ≤ (X:ℝ)/2 →
        |trail n y (windowWeight K d b pwt) - ((dedekindZeta_residue K)⁻¹) * (n:ℝ)^8| ≤ ε * (((dedekindZeta_residue K)⁻¹) * (n:ℝ)^8) := by
  have hk := inv_pos.mpr (dedekindZeta_residue_pos K)
  filter_upwards [trail_bound hd hb hc ha (by positivity : 0 < ε/8*((dedekindZeta_residue K)⁻¹)),eventually_gt_atTop 0]
    with X hw hx n hn hn' y hy
  have hh : 1/2 ≤ bump c X y := by
    refine le_max_of_le_right ?_
    have hh := (div_le_iff₀ (by positivity : 0 < (X:ℝ))).mpr
      (show ht (y-center K c X) ≤ 1/2*X by linarith)
    linarith
  have hu := hw n hn y (by linarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) X)])
  rw [mul_assoc] at hu
  simpa only [show 8*(ε/8) = ε by ring] using
    remove_numerical (by positivity : 0 ≤ ε/8) (by linarith) hh (by positivity) hu
      (variation d b y c hx hn')

end
end Sixteen.Front.Angles

end

section
-- BlockTrail
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}

def joinDigits (n : ℕ) (x : O × O) := (n:ℤ) • x.1 + x.2

lemma join_mem {u v : O} (hu : u ∈ cubeBase L) (hv : v ∈ cubeBase n) :
    joinDigits n (u,v) ∈ cubeBase (L*n) := by
  rw [cube_mem]
  intro i
  have hi := (cube_mem _ _).mp hu i
  have hj := (cube_mem _ _).mp hv i
  simp only [joinDigits,coord_add,coord_zsmul,Nat.cast_mul]
  exact ⟨add_nonneg (mul_nonneg (by positivity) hi.1) hj.1,
    by linarith only [hj.2,mul_le_mul_of_nonneg_left (show coord u i + 1 ≤ (L:ℤ) by omega) (Int.natCast_nonneg n)]⟩

lemma join_inj (L n : ℕ) :
    Set.InjOn (joinDigits n) (↑(cubeBase L ×ˢ cubeBase n) : Set (O×O)) := by
  rintro ⟨u,v⟩ huv ⟨w,x⟩ hwx h
  have hv := (mem_product.mp huv).2
  have hx := (mem_product.mp hwx).2
  change (n:ℤ) • u + v = (n:ℤ) • w + x at h
  have hu : u = w := by
    apply coord_ext
    intro i
    have hv' := (cube_mem _ _).mp hv i
    have hx' := (cube_mem _ _).mp hx i
    have h' := congrArg (fun a => coord a i) h
    simp only [coord_add,coord_zsmul] at h'
    rcases lt_trichotomy (coord u i) (coord w i) with hl|hl|hl
    · linarith [mul_le_mul_of_nonneg_left (show coord u i+1 ≤ coord w i by omega)
        (Int.natCast_nonneg n)]
    · exact hl
    linarith [mul_le_mul_of_nonneg_left (show coord w i+1 ≤ coord u i by omega)
      (Int.natCast_nonneg n)]
  subst w
  exact Prod.ext rfl (add_left_cancel h)

lemma join_eq (L n : ℕ) :
    (cubeBase L ×ˢ cubeBase n).image (joinDigits n) = cubeBase (L*n) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hx
    exact join_mem (mem_product.mp h).1 (mem_product.mp h).2
  rw [card_image_of_injOn (join_inj _ _),card_product,cube_card,cube_card,cube_card,mul_pow]

lemma disjoint_trail (L n : ℕ) (y : O) (w : O → ℝ) :
    trail (L*n) y w = ∑ u ∈ cubeBase L, trail n (y-(n:ℤ) • u) w := by
  unfold trail
  rw [←join_eq,sum_image (join_inj L n),sum_product]
  simp only [joinDigits,sub_sub]

end
end Sixteen.Front.Angles

end

section
-- WideCell
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate
variable {L : ℕ} {y : O} {w : O → ℝ}

lemma trail_mono (h : n ≤ N) (hw : ∀ x, 0 ≤ w x) (y : O) : trail n y w ≤ trail N y w := by
  refine trail_le hw fun x hx => ?_
  simp only [sub_self,add_zero,cube_mem]
  intro i
  exact ⟨((cube_mem _ _).mp hx i).1,((cube_mem _ _).mp hx i).2.trans_le (by exact_mod_cast h)⟩

lemma expanded (hd : d ≠ 0) (hb : IsCoprime b d) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (ha : 0 < a) (htp : 0 < t) (ht' : t < ((dedekindZeta_residue K)⁻¹)) (hL : 2*((dedekindZeta_residue K)⁻¹)/t ≤ L) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, a*X ≤ ((L*n:ℕ):ℝ) → ((L*n:ℕ):ℝ) ≤ (X:ℝ)/4 →
      ∀ y : O, ht (y-center K c X) ≤ (X:ℝ)/4 →
      |trail (L*n) y (windowWeight K d b pwt) - ((dedekindZeta_residue K)⁻¹)*((L*n:ℕ):ℝ)^8| ≤ t*((L*n:ℕ):ℝ)^8 := by
  have hk := inv_pos.mpr (dedekindZeta_residue_pos K)
  have hl : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hL
  filter_upwards [cell_class hd hb hc (div_pos ha hl) (div_pos htp hk) ((div_le_one hk).mpr ht'.le)]
    with X h n hn hh y hy
  rw [disjoint_trail]
  have eq (s : ℝ) : s*((L*n:ℕ):ℝ)^8 = ∑ _ ∈ cubeBase L, s*(n:ℝ)^8 := by
    rw [sum_const,nsmul_eq_mul,cube_card]
    push_cast
    ring
  rw [eq ((dedekindZeta_residue K)⁻¹),eq t,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [Nat.cast_mul] at hn hh
  have h₁ : a / L * X ≤ n := by rw [div_mul_eq_mul_div,div_le_iff₀ hl,mul_comm (n:ℝ)]; exact hn
  have h₂ : n ≤ t/((dedekindZeta_residue K)⁻¹)/8*X := by
    rw [div_right_comm,div_mul_eq_mul_div,le_div_iff₀ hk]
    have hh' := (div_le_iff₀ htp).mp hL
    linarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left hh htp.le]
  have h₃ : ht (y-(n:ℤ) • i-center K c X) ≤ (X:ℝ)/2 := by
    rw [sub_right_comm]
    refine (ht_sub_le _ _).trans ?_
    rw [ht_zsmul,Int.cast_natCast,abs_of_nonneg (by positivity)]
    linarith only [hy,hh,mul_le_mul_of_nonneg_left (cube_ht hi) (Nat.cast_nonneg n)]
  refine (h n h₁ h₂ _ h₃).trans_eq ?_
  rw [←mul_assoc,div_mul_cancel₀ _ hk.ne']

end
end Sixteen.Front.Angles

end
