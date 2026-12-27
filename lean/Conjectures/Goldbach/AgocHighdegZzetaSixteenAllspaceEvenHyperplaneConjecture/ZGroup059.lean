import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup057
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup058

-- SPDX-License-Identifier: Apache-2.0

section
-- TripleWind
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

def breeze (B : ℕ) (f : O → ℝ) (x : O) :=
  𝔼 u ∈ cubeBase B, 𝔼 v ∈ cubeBase B, 𝔼 w ∈ cubeBase B, f (x+u+v+w)

def subdued (φ : O →+ G) (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq)
    (c : AddChar G ℂ → ℂ) (B : ℕ) (ε : ℝ) :=
  ∀ ξ ∈ drift φ p s, ‖c ξ‖ * ‖pulse B (pull φ 1 ξ / p ξ)‖ ≤ ε

def centered (φ : O →+ G) (π₀ : G →+ (O ⧸ J)) (s : Finset (AddChar G ℂ))
    (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) (x : O) :=
  profile φ π₀ s p c l x - offset π₀ s p c l - 1

lemma three_avg (x : O) (B : ℕ) (a : ℂ) (ρ : Freq) :
    (𝔼 u ∈ cubeBase B, 𝔼 v ∈ cubeBase B, 𝔼 w ∈ cubeBase B, a * ρ (x+u+v+w)) =
      a * ρ x * pulse B ρ ^ 3 := by
  simp only [pulse,AddChar.map_add_eq_mul,←mul_assoc,←mul_expect,←expect_mul]
  ring

lemma FixedData.smooth (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (l : O ⧸ J) (x : O) (hB : 0 < B) (hi : Set.InjOn φ (↑(cubeBase B):Set O))
    (he : 0 ≤ ε) (hs : subdued φ s p c B ε) :
    |breeze B (centered φ π₀ s p c l) x| ≤ ε * (J.absNorm * (Fintype.card G / (B:ℝ)^8)) := by
  unfold breeze centered
  simp only [hd.demean h,← Complex.re_expect,expect_sum_comm,three_avg]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd.pulse_bill hB hi
    (show drift φ p s ⊆ s from filter_subset _ _)) he)
  rw [mul_sum]
  refine sum_le_sum fun ξ hξ => ?_
  have hm := (mem_filter.mp hξ).1
  simp only [norm_mul,norm_pow,(hd.period _ hm).norm hd.nonzero,(hd.calm _ hm).unit,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs ξ hξ)
    (sq_nonneg ‖pulse B (pull φ 1 ξ / p ξ)‖))
  unfold pulse
  exact le_of_eq (by ring)

end
end Sixteen.Front.Fixed

end

section
-- CenterSquare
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

lemma contrast (f : G → ℝ) :
    ∑ v, (f v - 𝔼 u, f u)^2 ≤ ∑ v, (f v)^2 := by
  let x := 𝔼 u, f u
  have he : ∑ v, f v = Fintype.card G * x := by
    unfold x
    rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  change ∑ v, (f v - x)^2 ≤ _
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,
    ←mul_sum,card_univ,he]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card G)) (sq_nonneg x)]

lemma real_square (F : G → ℂ) (A : Finset O) (hi : Set.InjOn φ (A:Set O)) :
    ∑ x ∈ A, ((F (φ x)).re - 𝔼 u, (F u).re)^2 ≤ ∑ v, ‖F v‖^2 := by
  let f v := (F v).re
  let g v := (f v - 𝔼 u, f u)^2
  rw [show ∑ x ∈ A, ((F (φ x)).re - 𝔼 u, (F u).re)^2 = ∑ v ∈ A.image φ, g v from
    (sum_image (f:=g) hi).symm]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    ((contrast f).trans (sum_le_sum fun v _ => ?_))
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (F v)) 2

end
end Sixteen.Front.Fixed

end

section
-- PartialBox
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

lemma centered_bound (hi : Set.InjOn φ (A:Set O)) (π₀ : G →+ (O ⧸ J))
    (s : Finset (AddChar G ℂ)) (p : AddChar G ℂ → Freq) (c : AddChar G ℂ → ℂ) (l : O ⧸ J) :
    ∑ x ∈ A, (centered φ π₀ s p c l x)^2 ≤ moment π₀ s p c l := by
  simpa only [centered,profile,offset,show ∀ a b : ℝ, a-(b-1)-1=a-b by intros; ring,moment]
    using real_square (hall π₀ s p c l) A hi

lemma bound_missed (hs : U ⊆ V) (he : 0 ≤ ε)
    (hr : ((V.card:ℝ)-U.card)*∑ x ∈ V, (f x)^2 ≤ ε^2) :
    |(∑ x ∈ V, f x) - ∑ x ∈ U, f x| ≤ ε := by
  rw [←sum_sdiff_eq_sub hs]
  apply le_of_sq_le_sq _ he
  rw [sq_abs]
  have hh := sum_mul_sq_le_sq_mul_sq (V \ U) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  refine hh.trans ?_
  have hl := sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=V) (t:=U))
    (f:=fun x => f x ^ 2) (fun _ _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_
  rwa [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

lemma shifted_inside (hm : n + 3*B ≤ m) (hx : x ∈ cell o n) (h₁ : v₁ ∈ cubeBase B)
    (h₂ : v₂ ∈ cubeBase B) (h₃ : v₃ ∈ cubeBase B) : x+v₁+v₂+v₃ ∈ cell o m := by
  rw [cell_mem,cube_mem]
  intro i
  have h := (cube_mem _ _).mp (cell_mem.mp hx) i
  have ha := (cube_mem _ _).mp h₁ i
  have hb := (cube_mem _ _).mp h₂ i
  have hc := (cube_mem _ _).mp h₃ i
  simp only [coord_sub,coord_add] at h ⊢
  omega

lemma shift_miss (hm : n + 3*B ≤ m)
    (h₁ : v₁ ∈ cubeBase B) (h₂ : v₂ ∈ cubeBase B) (h₃ : v₃ ∈ cubeBase B)
    (he : 0 ≤ ε) (hr : ((m:ℝ)^8 - (n:ℝ)^8) * ∑ x ∈ cell o m, (f x)^2 ≤ ε^2) :
    |(∑ x ∈ cell o m, f x) - ∑ x ∈ cell o n, f (x+v₁+v₂+v₃)| ≤ ε := by
  let g := fun x : O => x+v₁+v₂+v₃
  have hg : Function.Injective g := by intro x y; simp [g]
  have hs : (cell o n).image g ⊆ cell o m := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact shifted_inside hm hx h₁ h₂ h₃
  have hh := bound_missed (f:=f) hs he
    (by rw [card_image_of_injective _ hg,Linear.size,Linear.size,Nat.cast_pow,Nat.cast_pow];exact hr)
  rwa [sum_image hg.injOn] at hh

end
end Sixteen.Front.Fixed

end

section
-- FullBox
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

lemma bias (hB : 0 < B) (hf : ∀ x ∈ cubeBase B, |r - f x| ≤ ε) :
    |r - 𝔼 x ∈ cubeBase B, f x| ≤ ε := by
  have hn : (cubeBase B).Nonempty := card_pos.mp (by rw [cube_card]; positivity)
  rw [abs_le]
  have hu := expect_le hn fun x hx => (abs_le.mp (hf x hx)).2
  have hl := le_expect hn fun x hx => (abs_le.mp (hf x hx)).1
  simp only [expect_sub_distrib,expect_const hn] at hl hu
  exact ⟨hl,hu⟩

lemma restore (hB : 0 < B) (hm : n+3*B ≤ m)
    (hr : ((m:ℝ)^8 - (n:ℝ)^8) * ∑ x ∈ cell o m, (f x)^2 ≤ ((m:ℝ)^8/20000)^2)
    (hf : ∀ x, |breeze B f x| ≤ 1/20000) :
    |∑ x ∈ cell o m, f x| ≤ (cell o m).card/10000 := by
  have hh : |(∑ x ∈ cell o m, f x) - ∑ x ∈ cell o n, breeze B f x| ≤ (m:ℝ)^8/20000 := by
    simp only [breeze,← expect_sum_comm]
    refine bias hB fun a ha => bias hB fun b hb => bias hB fun c hc => ?_
    exact shift_miss hm ha hb hc (by positivity) hr
  have hu := (abs_sum_le_sum_abs (s:=cell o n) (f:=breeze B f)).trans
    (sum_le_sum fun x _ => hf x)
  rw [sum_const,nsmul_eq_mul,Linear.size,Nat.cast_pow] at hu
  rw [Linear.size,Nat.cast_pow]
  have hle := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n)
    (Nat.cast_le.mpr (show n ≤ m by omega)) 8
  rw [abs_le] at hh hu ⊢
  constructor <;> linarith only [hu,hh,hle]

lemma FixedData.box (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hB : 0 < B) (hi : Set.InjOn φ (↑(cubeBase B):Set O))
    (he : 0 ≤ ε) (hs : subdued φ s p c B ε)
    (hn : ε * (J.absNorm * (Fintype.card G / (B:ℝ)^8)) ≤ 1/20000)
    (hm : n+3*B ≤ m) (hg : Set.InjOn φ (↑(cell o m):Set O))
    (hr : ((m:ℝ)^8 - (n:ℝ)^8) * moment π₀ s p c l ≤ ((m:ℝ)^8/20000)^2) :
    |∑ x ∈ cell o m, centered φ π₀ s p c l x| ≤ (cell o m).card/10000 := by
  refine restore hB hm ?_ (fun x => (hd.smooth h l x hB hi he hs).trans hn)
  exact (mul_le_mul_of_nonneg_left (centered_bound hg π₀ s p c l)
    (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 8))).trans hr

end
end Sixteen.Front.Fixed

end

section
-- GoodWindows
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

def reserve (J : Ideal O) (G : Type) [Fintype G] : ℝ :=
  (1024:ℝ)*Fintype.card G

lemma Budget.each (_hb : Budget π₀ s p c E Z N D) (_hl : l ∈ D)
    (hr : relative π₀ s p c l ≤ 1024) :
    moment π₀ s p c l ≤ reserve J G :=
  (div_le_iff₀ (by positivity : 0 < (Fintype.card G:ℝ))).mp hr

structure Stable (φ : O →+ G) (J : Ideal O) (B : ℕ) (ε : ℝ) : Prop where
  pos : 0 < B
  inj : Set.InjOn φ (↑(cubeBase B):Set O)
  nn : 0 ≤ ε
  error : ε * (J.absNorm * (Fintype.card G / (B:ℝ)^8)) ≤ 1/20000

structure Within (φ : O →+ G) (J : Ideal O) (B : ℕ) (r : ℝ) (V : Finset O)
    (F : O → O) : Prop where
  fit : ∃ (o : O) (m n N : ℕ), Cover V F N (cell o m) (reserve J G) ∧
    r*N ≤ 1/10000 ∧ n+3*B ≤ m ∧ Set.InjOn φ (↑(cell o m):Set O) ∧
    ((m:ℝ)^8 - (n:ℝ)^8) * reserve J G ≤ ((m:ℝ)^8/20000)^2

lemma FixedData.linear {F : O → O} (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hb : Stable φ J B ε) (hs : subdued φ s p c B ε) (hz : 0 ≤ Z)
    (hw : Within φ J B (ampSum s c * Z) V F) (hl : moment π₀ s p c l ≤ reserve J G) :
    |𝔼 x ∈ V, centered φ π₀ s p c l (F x)| ≤ 1/1000 := by
  obtain ⟨o,m,n,k,hk,hr,hm,hg,ht⟩ := hw.fit
  have hle := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n)
    (Nat.cast_le.mpr (show n ≤ m by omega)) 8
  refine hk.transfer ?_ (hd.box h hb.pos hb.inj hb.nn hs hb.error hm hg
    ((mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hle)).trans ht))
    ((centered_bound hg π₀ s p c l).trans hl)
  intro x _ y hy
  rw [centered,centered,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  refine (hd.variation h c l _ _).trans ?_
  rw [show F x - (F x+y) = -y by abel,ht_neg,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (cube_ht hy) (mul_nonneg (amp_nonneg _ _) hz)).trans hr

end
end Sixteen.Front.Fixed

end

section
-- CurveMean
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

structure Curves (φ : O →+ G) (J : Ideal O) (B : ℕ) (r : ℝ)
    (U V A : Finset O) (k : ℕ) : Prop where
  left : ∀ u ∈ U, Within φ J B r V (fun v => u*v)
  right : ∀ v ∈ V, Within φ J B r U (fun u => u*v)
  sq : ∀ b ∈ A, Within φ J B r U (fun u => b*u^2)
  move : ∀ u ∈ U, ∀ w ∈ cubeBase k, r * ht (u*w) ≤ 1/20

lemma Within.decrease {F : O → O} (h : Within φ J B r V F) (hr : L ≤ r) :
    Within φ J B L V F := by
  obtain ⟨o,m,n,N,h₁,h₂,h₃⟩ := h.fit
  exact ⟨o,m,n,N,h₁,(mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans h₂,h₃⟩

theorem FixedData.curves (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hb : Stable φ J B ε) (hs : subdued φ s p c B ε) (hz : 0 ≤ Z)
    (hw : Curves φ J B r U V A k) (hr : ampSum s c * Z ≤ r)
    (hl : moment π₀ s p c l ≤ reserve J G) :
    Averages U V A k (fun x => profile φ π₀ s p c l x - offset π₀ s p c l) := by
  refine ⟨fun u hu => hd.linear h hb hs hz ((hw.left _ hu).decrease hr) hl,
    fun v hv => hd.linear h hb hs hz ((hw.right _ hv).decrease hr) hl,
    fun b hb' => (hd.linear h hb hs hz ((hw.sq _ hb').decrease hr) hl).trans
      (by norm_num),?_⟩
  intro b _ u hu w _ y hy
  rw [sub_sub_sub_cancel_right]
  refine (hd.variation h c l _ _).trans ?_
  rw [mul_add,show u*(w*b)-(u*(w*b)+u*y) = -(u*y) by abel,ht_neg,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hr (ht_nonneg _)).trans (hw.move _ hu _ hy)

theorem FixedData.pass (hd : FixedData φ J s p Z) (h : Chart φ π₀)
    (hb : Stable φ J B ε) (hs : subdued φ s p c B ε) (hz : 0 ≤ Z)
    (hw : Curves φ J B r U V A k) (hr : ampSum s c * Z ≤ r)
    (hu : FitsPair U V A k) (hf : Spread J U A₁ n f) (hg : Spread J V A₂ m g)
    (hp : Paired A₁ A₂ D) (ht : Budget π₀ s p c E Z N D) :
    FixedPass φ π₀ U V f g c s p n m N E Z A₁ A₂ D :=
  ⟨h,hf,hg,hp,ht,A,k,hu,fun _ hl hx => hd.curves h hb hs hz hw hr (ht.each hl hx)⟩

end
end Sixteen.Front.Fixed

end

section
-- PaddingRatio
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]

def Accurate (S F : ℕ) :=
  100000000 ≤ S ∧
    32 * 1024 * ((2:ℝ)*F)^8 * 20000^2 ≤ (S:ℝ)+2

lemma sufficient (F : ℕ) : ∃ S, Accurate S F := by
  obtain ⟨s,hs⟩ := exists_nat_gt (32*1024*((2:ℝ)*F)^8*20000^2)
  refine ⟨s+100000000,by omega,?_⟩
  push_cast
  linarith only [hs]

lemma spare_ratio (hS : Accurate S F) :
    (1-32/((S:ℝ)+2))*((S:ℝ)+2)^8 ≤ ((S-2:ℕ):ℝ)^8 := by
  have h := hS.1
  have hp : (100000000:ℝ) ≤ S := by exact_mod_cast h
  have hh := one_add_mul_le_pow
    (show (-2:ℝ) ≤ -(4/((S:ℝ)+2)) by
      rw [le_neg,div_le_iff₀ (by positivity)];linarith only [hp]) 8
  rw [Nat.cast_sub (show 2 ≤ S by omega)]
  push_cast at hh ⊢
  have he : (S:ℝ)-2 = (1+ -(4/((S:ℝ)+2)))*(S+2) := by field_simp;ring
  rw [he,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  convert hh using 1
  ring

lemma capacity (hS : Accurate S F) :
    (999999:ℝ)/1000000*((S:ℝ)+2)^8 ≤ ((S-2:ℕ):ℝ)^8 := by
  refine le_trans ?_ (spare_ratio hS)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  have hp : (100000000:ℝ) ≤ S := by exact_mod_cast hS.1
  linarith only [hp]

lemma pad_capacity (hS : Accurate S F) (j X : ℕ) :
    (999999:ℝ)/1000000*(((S+2)*j*X:ℕ):ℝ)^8 ≤ (X:ℝ)^8*((((S-2)*j:ℕ):ℝ))^8 := by
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (capacity hS)
    (by positivity : 0 ≤ (j:ℝ)^8*X^8)]

lemma spare_bill (hS : Accurate S F) (hN : (n:ℝ) ≤ 2*F*((S+2)*j*X:ℕ)) :
    ((((S+2)*j*X:ℕ):ℝ)^8 - X^8*((((S-2)*j:ℕ):ℝ))^8) * (1024*(n:ℝ)^8) ≤
      ((((S+2)*j*X:ℕ):ℝ)^8/20000)^2 := by
  let M : ℝ := ((S+2)*j*X:ℕ)
  have he : (1-32/((S:ℝ)+2))*M^8 ≤ (X:ℝ)^8*((((S-2)*j:ℕ):ℝ))^8 := by
    unfold M
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (spare_ratio hS)
      (by positivity : 0 ≤ (j:ℝ)^8*X^8)]
  have h₁ : M^8-X^8*((((S-2)*j:ℕ):ℝ))^8 ≤ 32/((S:ℝ)+2)*M^8 := by linarith only [he]
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) hN 8
  rw [mul_pow] at h₂
  have hp : 0 ≤ M := Nat.cast_nonneg _
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 1024))
    (by positivity) (by positivity)).trans ?_
  have hc : 32/((S:ℝ)+2)*(1024*(2*(F:ℝ))^8) ≤ (1/20000:ℝ)^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hS.2]
  change 32/((S:ℝ)+2)*M^8*(1024*((2*(F:ℝ))^8*M^8)) ≤ (M^8/20000)^2
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ M^8*M^8)]

end
end Sixteen.Front.Geometry

end

section
-- PairShape
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}

def left (p X : ℕ) := cell (p:O) X
def right (p w b : ℕ) := inset ((p*w:ℕ):O) (((999998000000:ℕ))*(p*b)) (((1000000:ℕ))*(p*b))
def base (w b : ℕ) := inset (w:O) (((999996000000:ℕ))*b) ((2*((1000000:ℕ)))*b)
def height (p b : ℕ) := ((1000000000000:ℕ))*(p*(p*b))

structure Shape (S F p j w X b : ℕ) : Prop where
  positive : 0 < j
  ratio : 0 < w
  small : 0 < X
  length : 0 < b
  fine : Accurate S F
  split : p = S*j
  narrow : geoConst K * X ≤ j
  batch : ∀ z ∈ base w b, X*(geoConst K*ht z) ≤ (p*b:ℕ)
  wide : ∀ y ∈ right p w b, X*(geoConst K*ht y) ≤ (p*(p*b):ℕ)
  stable : ∀ y ∈ right p w b, geoConst K * ht (y-((p*w:ℕ):O)) ≤ (j*w:ℕ)
  stable' : ∀ z ∈ base w b, ∀ x ∈ left p X, ∀ y ∈ left p X,
    geoConst K * ht (z*(x+y) - ((2*p*w:ℕ):O)) ≤ (2*j*w:ℕ)

lemma Shape.pos (s : Shape S F p j w X b) : 0 < p := by
  rw [s.split]
  exact Nat.mul_pos (by have := s.fine.1;omega) s.positive

lemma Shape.straight (s : Shape S F p j w X b)
    (hx : x ∈ left p X) (U : Finset O) :
    Slope U (fun y => x*y) (S*j) j := by
  apply Linear.straight
  rw [←s.split]
  exact (mul_le_mul_of_nonneg_left (Linear.small hx) (geoConst_pos _).le).trans s.narrow

lemma Shape.right_map (s : Shape S F p j w X b)
    (hy : y ∈ right p w b) :
    Slope (left p X) (fun x => x*y) (S*(j*w)) (j*w:ℕ) := by
  rw [show (fun x => x*y) = (fun x => y*x) by ext;ring,←mul_assoc,←s.split]
  exact Linear.straight (s.stable y hy) _

lemma Shape.curve (s : Shape S F p j w X b) (hz : z ∈ base w b) :
    Slope (left p X) (fun x => z*x^2) (S*(2*j*w)) (2*j*w:ℕ) := by
  rw [show S*(2*j*w) = 2*p*w by rw [s.split];ring]
  exact curved (by positivity) (s.stable' z hz)

lemma Shape.into (s : Shape S F p j w X b) (hx : x ∈ left p X) (hz : z ∈ base w b)
    (hy : y ∈ cubeBase A) (ha : A ≤ p) :
    x*z+y ∈ right p w b := by
  have he := (mul_le_mul_of_nonneg_right (Linear.small hx)
    (mul_nonneg (geoConst_pos _).le (ht_nonneg z))).trans (s.batch z hz)
  rw [right,Nat.cast_mul]
  refine directed hz hy ha he ?_ ?_
  · rw [←mul_assoc p, mul_comm p (2*((1000000:ℕ))),mul_assoc];omega
  · rw [show p*(2*((1000000:ℕ))*b+((999996000000:ℕ))*b) = (2*((1000000:ℕ))+((999996000000:ℕ)))*(p*b) by ring]
    omega

lemma Shape.image (s : Shape S F p j w X b) (hx : x ∈ left p X) (hy : y ∈ right p w b)
    (ht : ht t ≤ (p*(p*b):ℕ)) :
    x*y-t ∈ cell ((p*(p*w):ℕ):O) (height p b) := by
  have he := (mul_le_mul_of_nonneg_right (Linear.small hx)
    (mul_nonneg (geoConst_pos _).le (ht_nonneg y))).trans (s.wide y hy)
  rw [Nat.cast_mul]
  refine direct_core hy he s.pos ?_ ?_ ht
  · rw [show p*(((1000000:ℕ))*(p*b)) = ((1000000:ℕ))*(p*(p*b)) by ring];omega
  · rw [height,show p*(((1000000:ℕ))*(p*b)+((999998000000:ℕ))*(p*b)) = (((1000000:ℕ))+((999998000000:ℕ)))*(p*(p*b)) by ring];omega

end
end Sixteen.Front.Geometry

end

section
-- PairSize
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}

lemma left_size (p X : ℕ) : (left p X).card = X^8 := Linear.size _ _
lemma right_size (p w b : ℕ) : (right p w b).card = (((999998000000:ℕ))*(p*b))^8 := Linear.size _ _
lemma base_size (w b : ℕ) : (base w b).card = (((999996000000:ℕ))*b)^8 := Linear.size _ _

lemma coverage (hS : Accurate S F) (hs : p = S*j) (b : ℕ) :
    (((999998000000:ℕ))*(p*b))^8 ≤ 2*((((999996000000:ℕ))*b)^8*((S-2)*j)^8) := by
  have hh : ((((999998000000:ℕ))*(p*b):ℕ):ℝ)^8 ≤
      2*((((((999996000000:ℕ))*b):ℕ):ℝ)^8*((((S-2)*j:ℕ):ℝ))^8) := by
    rw [hs]
    simp only [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    have hm : (S:ℝ)^8 ≤ ((S:ℝ)+2)^8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hb := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 999999/1000000)
    have hk := mul_le_mul_of_nonneg_right (hb.trans (capacity hS))
      (by positivity : 0 ≤ (j:ℝ)^8*b^8)
    linarith only [hk,show 0 ≤ ((((S-2):ℕ):ℝ))^8*j^8*b^8 by positivity]
  exact_mod_cast hh

lemma Shape.pair (s : Shape S F p j w X b) :
    FitsPair (left p X) (right p w b) (base w b) ((S-2)*j) := by
  have h₁ := s.pos
  have h₂ := s.length
  have h₃ := s.positive
  have h₄ := s.fine.1
  have h₅ : 0 < S-2 := by omega
  have hn : (S-2)*j < p := by
    rw [s.split]
    exact Nat.mul_lt_mul_of_pos_right (by omega) h₃
  refine ⟨cell_pos s.small _,cell_pos (by positivity) _,card_pos.mp ?_,?_,?_,
    fun _ hx _ hz _ hy => s.into hx hz hy hn.le⟩
  · rw [card_product,base_size,cube_card];positivity
  · rw [right_size,card_product,base_size,cube_card]
    exact coverage s.fine s.split _
  intro x hx
  apply (s.straight hx (base w b)).inj
  have he : (S-2)*j+j < S*j := by
    rw [←Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) h₃
  exact_mod_cast he

lemma fill (hS : Accurate S F) (hs : p = S*j) (hn : (n:ℝ) ≤ (1+1/100000:ℝ)*height p b) :
    ((n:ℝ)^8) ≤ (1+1/1000:ℝ)*(right p w b).card*(((S-2)*j:ℕ):ℝ)^8 := by
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hn 8
  rw [right_size]
  refine hk.trans ?_
  have ht : (S:ℝ)^8 ≤ ((S:ℝ)+2)^8 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hh := (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 999999/1000000)).trans
    (capacity hS)
  have hm := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (j:ℝ)^8*(p*b)^8)
  unfold height
  rw [Nat.cast_mul, Nat.cast_mul p, hs, ←hs]
  have he : (p:ℝ)^8 = (S:ℝ)^8*j^8 := by rw [hs,Nat.cast_mul,mul_pow]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  rw [he]
  rw [mul_pow (p:ℝ)] at hm
  rw [he] at hm
  linarith only [hm,show 0 ≤ ((((S-2):ℕ):ℝ))^8*(S:ℝ)^8*j^16*b^8 by positivity]

end
end Sixteen.Front.Geometry

end

section
-- PaddingCover
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]

structure Room (S F j X n B : ℕ) : Prop where
  accurate : Accurate S F
  pos : 0 < j
  length : 0 < X
  below : (S+2)*j*X < n
  above : (n:ℝ) ≤ 2*F*((S+2)*j*X:ℕ)
  shifts : B ≤ j*X

lemma Room.gap (h : Room S F j X n B) :
    ((((S-2)*j:ℕ):ℝ)) + j < (↑(S*j):ℝ) := by
  have hs := h.accurate.1
  have he : (S-2)*j + j < S*j := by
    rw [← Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) h.pos
  exact_mod_cast he

lemma Room.width (h : Room S F j X n B) : 0 < (S-2)*j :=
  Nat.mul_pos (by have := h.accurate.1;omega) h.pos

lemma Room.large (h : Room S F j X n B) : S*j*X + 2*(j*X) < n := by
  convert h.below using 1
  ring

lemma Room.packed (h : Room S F j X n B)
    (hp : Slope (cell o X) (fun x => t*x) (S*j) j) :
    Packed (gridMap n) (cell o X) ((S-2)*j) t :=
  hp.packed h.gap h.length (Nat.cast_mul j X).ge h.large

lemma Room.cover (h : Room S F j X n B) (hp : Slope (cell o X) f (S*j) j) (J : Ideal O) :
    Cover (cell o X) f ((S-2)*j) (cell (f o-cubeBias (j*X)) ((S+2)*j*X)) (Fixed.reserve J (Γ n)) := by
  refine hp.cover h.gap h.width h.length (Nat.cast_mul j X).ge (by exact le_of_eq (by ring)) ?_ ?_
  · have hb := pad_capacity h.accurate j X
    rw [mul_assoc (2:ℝ)]
    linarith only [hb,show (0:ℝ) ≤ (X:ℝ)^8*((((S-2)*j:ℕ):ℝ))^8 by positivity]
  · rw [Fixed.reserve,torus_card,Nat.cast_pow]
    exact (spare_bill h.accurate h.above).trans (by
      have hr : (0:ℝ) ≤ (((S+2)*j*X:ℕ):ℝ)^8 := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hr (by norm_num) (by norm_num)) 2)

lemma Room.within (h : Room S F j X n B) (hp : Slope (cell o X) f (S*j) j)
    (hh : L*((S-2)*j:ℕ) ≤ 1/10000) (J : Ideal O) :
    Within (gridMap n) J B L (cell o X) f := by
  refine ⟨_,_,(S-2)*j*X,_,h.cover hp J,hh,?_,grid_inj h.below _,?_⟩
  · have h₁ : (S-2)*j*X ≤ S*j*X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h₂ : (S-2)*j*X+4*(j*X)=(S+2)*j*X := by
      rw [show S+2 = (S-2)+4 by have := h.accurate.1;omega];ring
    have := h.shifts
    omega
  · rw [Fixed.reserve,torus_card,Nat.cast_pow,Nat.cast_mul ((S-2)*j) X,mul_pow,mul_comm (((((S-2)*j:ℕ):ℝ))^8)]
    exact spare_bill h.accurate h.above

end
end Sixteen.Front.Geometry

end

section
-- PairWindows
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}

structure Gallery (S F p j w X b n B : ℕ) (L : ℝ) : Prop where
  model : Shape S F p j w X b
  main : Room S F j (((999998000000:ℕ))*(p*b)) n B
  other : Room S F (j*w) X n B
  square : Room S F (2*j*w) X n B
  grid : (n:ℝ) ≤ (1+1/100000:ℝ)*height p b
  small : 0 ≤ L
  slope : L*(2*p*w:ℕ) ≤ 1/10000
  motion : ∀ x ∈ left p X, ∀ u ∈ cubeBase ((S-2)*j), L * ht (x*u) ≤ 1/20

lemma Gallery.fit (g : Gallery S F p j w X b n B L) :
    FitGrid (gridMap n) (left p X) (right p w b) ((S-2)*j) (1/1000) := by
  refine ⟨by norm_num,g.main.width,?_,fun x hx => ?_⟩
  · rw [torus_card,Nat.cast_pow]
    exact fill g.model.fine g.model.split g.grid
  exact g.main.packed (g.model.straight hx _)

lemma Gallery.windows (g : Gallery S F p j w X b n B L) (J : Ideal O) :
    Curves (gridMap n) J B L (left p X) (right p w b) (base w b) ((S-2)*j) := by
  have h (a : ℕ) (ha : S*a ≤ 2*p*w) : L*((S-2)*a:ℕ) ≤ 1/10000 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((Nat.mul_le_mul_right a (Nat.sub_le S 2)).trans ha)) g.small).trans g.slope
  have hp := g.model.split
  have hl : S*(j*w) ≤ 2*p*w := by rw [← mul_assoc,←hp];gcongr;omega
  have hd : S*(2*j*w) ≤ 2*p*w := by rw [hp];exact le_of_eq (by ring)
  have hh : S*j ≤ 2*p*w := (Nat.le_mul_of_pos_right _ g.model.ratio).trans
    (by rw [mul_assoc S j w];exact hl)
  refine ⟨fun x hx => ?_,fun y hy => ?_,fun z hz => ?_,g.motion⟩
  · exact g.main.within (g.model.straight hx _) (h _ hh) J
  · exact g.other.within (g.model.right_map hy) (h _ hl) J
  · exact g.square.within (g.model.curve hz) (h _ hd) J

end
end Sixteen.Front.Geometry

end

section
-- Design
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}
variable {G : ℕ}

structure Design (S F G D : ℕ) : Prop where
  cost : (geoConst K) * (ht (1:O)+1) ≤ G
  nonzero : 0 < G
  scale : F = ((1000000000000:ℕ))*G
  precise : Accurate S F
  multiple : S ∣ D
  positive : 0 < D
  sufficient : (geoConst K)+2 ≤ D
  bound : (geoConst K) * (1+((1000000000000:ℕ)):ℕ) * S ≤ 16*(((1000000000000:ℕ)):ℝ)*D^2

lemma design : ∃ S F G D, Design S F G D := by
  obtain ⟨G,hG⟩ := exists_nat_gt ((geoConst K) * (ht (1:O)+1))
  have h₀ := geoConst_pos K
  have hg : 0 < G := Nat.cast_pos.mp (lt_trans
    (mul_pos h₀ (by linarith [ht_nonneg (1:O)])) hG)
  obtain ⟨S,hS⟩ := sufficient (((1000000000000:ℕ))*G)
  have hs : 0 < S := by have := hS.1;omega
  obtain ⟨d,hd⟩ := exists_nat_gt (max ((geoConst K)+2) ((geoConst K) * (1+((1000000000000:ℕ)):ℕ) * S))
  let D := S*d
  have hu : max ((geoConst K)+2) ((geoConst K) * (1+((1000000000000:ℕ)):ℕ) * S) ≤ D :=
    hd.le.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left d hs))
  obtain ⟨hl,hw⟩ := max_le_iff.mp hu
  have hp : 0 < (D:ℝ) := by linarith
  refine ⟨S,((1000000000000:ℕ))*G,G,D,hG.le,hg,rfl,hS,dvd_mul_right _ _,Nat.cast_pos.mp hp,hl,hw.trans ?_⟩
  push_cast
  nlinarith only [show 1 ≤ (D:ℝ) by linarith,hp]

def first (F D X : ℕ) := 16*F*D*X
def stretch (D b : ℕ) := 16*((1000000000000:ℕ))*D^2*b

structure Model (S F G D p j w X b : ℕ) : Prop extends Design S F G D where
  thick : 0 < X
  block : 0 < b
  location : p = D*first F D X
  shape : w = stretch D b
  piece : p = S*j

lemma Design.model (d : Design S F G D) (hx : 0 < X) (hb : 0 < b) :
    ∃ p j w, Model S F G D p j w X b := by
  have hv := dvd_mul_of_dvd_left d.multiple (first F D X)
  obtain ⟨j,hj⟩ := hv
  exact ⟨_,j,_,d,hx,hb,rfl,rfl,hj⟩

end
end Sixteen.Front.Geometry

end

section
-- ModelFacts
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}
variable {G : ℕ}
variable (s : Model S F G D p j w X b)
include s

lemma Model.factor : 0 < F := by rw [s.scale]; exact Nat.mul_pos (by decide) s.nonzero
lemma Model.p_pos : 0 < p := by
  have hd := s.positive
  have hf := s.factor
  have hx := s.thick
  rw [s.location,first]
  positivity
lemma Model.j_pos : 0 < j :=
  Nat.pos_of_ne_zero fun h => s.p_pos.ne' (by rw [s.piece,h,mul_zero])
lemma Model.w_pos : 0 < w := by
  have hd := s.positive
  have hb := s.block
  rw [s.shape,stretch]
  positivity

lemma Model.cost_eq : G*X*w = p*b := by
  rw [s.location,s.shape,first,stretch,s.scale]
  ring

lemma Model.main_eq : F*(p*w*X) = height p b := by
  have h := s.cost_eq
  rw [height,s.scale,←h]
  ring

lemma Model.big_eq : 16*height p b = first F D X * (first F D X*w) := by
  rw [←s.main_eq,s.location]
  unfold first
  ring

lemma Model.large : ((1000000000000:ℕ))*b ≤ w := by
  rw [s.shape,stretch]
  apply Nat.mul_le_mul_right
  have hh : 1 ≤ D^2 := Nat.one_le_pow _ _ s.positive
  omega

lemma Model.excess : (geoConst K)*(1+((1000000000000:ℕ)):ℕ)*(p*b:ℕ) ≤ (j*w:ℕ) := by
  rw [s.piece,s.shape,stretch]
  push_cast
  have hh := mul_le_mul_of_nonneg_right s.bound (by positivity : 0 ≤ (j:ℝ)*b)
  push_cast at hh
  linarith only [hh]

lemma Model.narrow : (geoConst K)*X ≤ j := by
  have hw : (1+((1000000000000:ℕ)):ℕ)*(G:ℝ) ≥ 1 := by have := s.nonzero;exact_mod_cast (by omega : (1+((1000000000000:ℕ)))*G ≥ 1)
  apply le_of_mul_le_mul_right _ (show 0 < (w:ℝ) by exact_mod_cast s.w_pos)
  rw [←Nat.cast_mul j w]
  refine le_trans ?_ s.excess
  rw [←s.cost_eq,Nat.cast_mul,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (geoConst K)*(X:ℝ)*w from mul_nonneg (mul_nonneg (geoConst_pos _).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))]

end
end Sixteen.Front.Geometry

end

section
-- ModelBounds
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}
variable {G : ℕ}
variable (s : Model S F G D p j w X b)
include s

lemma Model.tight {m : ℕ} (h : ht y ≤ ((((1000000000000:ℕ))*m:ℕ):ℝ)) (hm : m ≤ p*b) :
    (geoConst K)*ht y ≤ (j*w:ℕ) := by
  have hp := geoConst_pos K
  have hh : ((1000000000000:ℕ))*m ≤ (1+((1000000000000:ℕ)))*(p*b) := Nat.mul_le_mul (by omega) hm
  refine le_trans ?_ s.excess
  rw [mul_assoc,←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (Nat.cast_le.mpr hh)) hp.le

lemma Model.near {N : ℕ} (h : ht (y-(N:O)) ≤ N) :
    (geoConst K)*ht y ≤ (G:ℝ)*N := by
  have he := ht_add_le (y-(N:O)) (N:O)
  rw [sub_add_cancel] at he
  have hh : ht (N:O) = N*ht (1:O) := by simpa only [mul_one] using nat_mul N (1:O)
  rw [hh] at he
  refine le_trans (mul_le_mul_of_nonneg_left he (geoConst_pos _).le) ?_
  linarith only [mul_le_mul_of_nonneg_left h (geoConst_pos K).le,
    mul_le_mul_of_nonneg_right s.cost (Nat.cast_nonneg (α:=ℝ) N)]

lemma Model.base_near (hz : z ∈ base w b) :
    ht (z-(w:O)) ≤ (((1000000000000:ℕ))*b:ℕ) :=
  (inset_small hz).trans (Nat.cast_le.mpr (by omega))

lemma Model.right_near (hy : y ∈ right p w b) :
    ht (y-((p*w:ℕ):O)) ≤ (((1000000000000:ℕ))*(p*b):ℕ) :=
  (inset_small hy).trans (Nat.cast_le.mpr (by omega))

lemma Model.batch (hz : z ∈ base w b) : X*((geoConst K)*ht z) ≤ (p*b:ℕ) := by
  have hu := s.near ((s.base_near hz).trans (Nat.cast_le.mpr s.large))
  refine le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) ?_
  rw [←s.cost_eq,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

lemma Model.wide (hy : y ∈ right p w b) : X*((geoConst K)*ht y) ≤ (p*(p*b):ℕ) := by
  have hh : ((1000000000000:ℕ))*(p*b) ≤ p*w := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ s.large
  have hu := s.near ((s.right_near hy).trans (Nat.cast_le.mpr hh))
  refine le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) ?_
  rw [←s.cost_eq]
  push_cast
  exact le_of_eq (by ring)

lemma Model.left_near (hx : x ∈ left p X) : (geoConst K)*ht x ≤ (G:ℝ)*p := by
  have h : X ≤ p := by
    rw [s.location,first]
    have hh := s.positive
    have hf := s.factor
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*F*D)).trans
      (Nat.le_mul_of_pos_left _ hh)
  exact s.near ((Linear.small hx).trans (Nat.cast_le.mpr h))

end
end Sixteen.Front.Geometry

end

section
-- DiagonalSlope
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}
variable {G : ℕ}
variable (s : Model S F G D p j w X b)
include s

lemma Model.tight_product (hz : z ∈ base w b) (hx : x ∈ left p X) :
    ht (z*(x-(p:O))) ≤ (p*b:ℕ) := by
  apply le_trans (ht_mul_le _ _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (Linear.small hx)
    (mul_nonneg (geoConst_pos _).le (ht_nonneg z))).trans (s.batch hz)

lemma Model.diagonal (hz : z ∈ base w b) (hx : x ∈ left p X) (hy : y ∈ left p X) :
    (geoConst K)*ht (z*(x+y)-((2*p*w:ℕ):O)) ≤ (2*j*w:ℕ) := by
  have he : z*(x+y)-((2*p*w:ℕ):O) =
      z*(x-(p:O)) + z*(y-(p:O)) + ((2*p:ℕ):O)*(z-(w:O)) := by push_cast;ring
  rw [he]
  have hv := ht_add_le (z*(x-(p:O)) + z*(y-(p:O))) (((2*p:ℕ):O)*(z-(w:O)))
  rw [nat_mul] at hv
  have ht := hv.trans (add_le_add ((ht_add_le _ _).trans
    (add_le_add (s.tight_product hz hx) (s.tight_product hz hy)))
    (mul_le_mul_of_nonneg_left (s.base_near hz) (Nat.cast_nonneg _)))
  refine (mul_le_mul_of_nonneg_left ht (geoConst_pos _).le).trans ?_
  have hh := s.excess
  push_cast at hh ⊢
  linarith only [hh]

lemma Model.form : Shape S F p j w X b :=
  ⟨s.j_pos,s.w_pos,s.thick,s.block,s.precise,s.piece,s.narrow,
    fun _ hz => s.batch hz,fun _ hy => s.wide hy,
    fun _ hy => s.tight (s.right_near hy) le_rfl,
    fun _ hz _ hx _ hy => s.diagonal hz hx hy⟩

lemma Model.motion (hl : 0 ≤ L) (hm : L * G * p^2 ≤ 1/20)
    (hx : x ∈ left p X) (hy : y ∈ cubeBase ((S-2)*j)) :
    L * ht (x*y) ≤ 1/20 := by
  have he : (S-2)*j ≤ p := by rw [s.piece];gcongr;omega
  have hv := (ht_mul_le x y).trans (mul_le_mul (s.left_near hx)
    ((cube_ht hy).trans (Nat.cast_le.mpr he)) (ht_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hv hl).trans (by linarith only [hm])


end
end Sixteen.Front.Geometry

end

section
-- RegularRoom
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]
variable {w : ℕ}
variable {G : ℕ}
variable (s : Model S F G D p j w X b)
include s

lemma Model.capacity : 2*(p*w*X) ≤ ((999998000000:ℕ))*(p*(p*b)) := by
  have ht : p*w*X ≤ p*(p*b) := by
    rw [←s.cost_eq,show p*w*X = p*(X*w) by ring,mul_assoc G X w]
    exact Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left _ s.nonzero)
  omega

lemma Model.room {a Y : ℕ} (hn : height p b < n) (hn' : (n:ℝ) ≤ (1+1/100000:ℝ)*height p b)
    (ha : 0 < a) (hy : 0 < Y) (h₁ : p*w*X ≤ S*a*Y) (h₂ : S*a*Y ≤ ((999998000000:ℕ))*(p*(p*b)))
    (hb : B ≤ j*w*X) : Room S F a Y n B := by
  have hs := s.precise.1
  refine ⟨s.precise,ha,hy,?_,?_,hb.trans ?_⟩
  · have he := Nat.mul_le_mul_right (a*Y) (show 1000000*(S+2) ≤ 1000001*S by omega)
    rw [mul_assoc,mul_assoc,←mul_assoc (S+2),←mul_assoc S] at he
    unfold height at hn
    omega
  · have hf := Nat.mul_le_mul_left F (h₁.trans
      (show S*a*Y ≤ (S+2)*a*Y by gcongr;omega))
    rw [s.main_eq] at hf
    refine hn'.trans ?_
    rw [mul_assoc,←Nat.cast_mul]
    have h := Nat.cast_le (α:=ℝ) |>.mpr hf
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (height p b)]
  · have he : S*(j*w*X) ≤ S*(a*Y) := by
      rwa [←mul_assoc,←mul_assoc,←s.piece,←mul_assoc]
    exact Nat.le_of_mul_le_mul_left he (by omega)

lemma Model.gallery (hn : height p b < n) (hn' : (n:ℝ) ≤ (1+1/100000:ℝ)*height p b)
    (hb : B ≤ j*w*X) (hl : 0 ≤ L) (hp : L*(2*p*w:ℕ) ≤ 1/10000)
    (hm : L * G * p^2 ≤ 1/20) : Gallery S F p j w X b n B L := by
  have hj := s.j_pos
  have hw := s.w_pos
  have hpp := s.p_pos
  have hbb := s.block
  have hc := s.capacity
  refine ⟨s.form,?_,?_,?_,hn',hl,hp,fun _ hx _ hy => s.motion hl hm hx hy⟩
  · refine s.room hn hn' hj (by positivity) ?_ ?_ hb
    · rw [←s.piece,mul_left_comm p ((999998000000:ℕ))];omega
    · rw [←s.piece,mul_left_comm p ((999998000000:ℕ))]
  · refine s.room hn hn' (by positivity) s.thick ?_ ?_ hb <;>
      rw [←mul_assoc,←s.piece] <;> omega
  · have h : S*(2*j*w)*X = 2*(p*w*X) := by rw [s.piece];ring
    refine s.room hn hn' (by positivity) s.thick ?_ ?_ hb <;> rw [h] <;> omega


end
end Sixteen.Front.Geometry

end
