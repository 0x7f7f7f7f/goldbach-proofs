import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ModePNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWPrincipal
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxPNT
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.PrimePowers
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SliceBilinear
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SliceSpacing
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup002
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup003
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup031
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup034
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup053

-- SPDX-License-Identifier: Apache-2.0

section
-- FlexBands
open Real CMGold Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.High.Flex
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}
variable {E : Finset (Tune A)} {θ : Freq}

structure MarginTrade (β a b w : ℝ) : Prop where
  start : 100000000*β ≤ a
  swap : a ≤ b
  last : b ≤ 1
  room : w+100000000*β ≤ boost a+boost b
  high : 495/1000 ≤ w

lemma MarginTrade.width (h : MarginTrade β a b w) (hp : 0 < β) : w ≤ 2 := by
  linarith only [h.room,boost_le (h.swap.trans h.last),boost_le h.last,hp]

lemma MarginTrade.positive (h : MarginTrade β a b w) (hp : 0 < β) : 0 < a := by
  linarith only [h.start,hp]

lemma flex_top (h : Precision β δ R T) (he : MarginTrade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : Q ≤ pwr T (w/2)) (hw : 1 ≤ w) :
    Crossed n H Q s t β T w := by
  have hβ := h.pos
  obtain ⟨h₁,h₂,h₃⟩ := boost_cube (he.start.trans he.swap) he.last hβ
  obtain ⟨h₄,h₅,h₆⟩ := boost_cube he.start (he.swap.trans he.last) hβ
  exact ⟨_,_,hb.full hw (he.width hβ) hq h₁ h₂ h₃,
    ha.full hw (he.width hβ) hq h₄ h₅ h₆,by linarith only [he.room,hβ]⟩

lemma flex_low {x : ℝ} (h : Precision β δ R T)
    (hc : Profile n H s β δ R T x) (hq : Q ≤ pwr T (w/2)) (hw : 495/1000 ≤ w)
    (hw' : w ≤ 1) (hx : w-33601/100000 ≤ x) (hx' : x ≤ 33601/100000) :
    Narrow (gridMap n) H s Q (pwr T (w-gain w x+β)) := by
  obtain ⟨j,c,hc',hh⟩ := Flex.cross_route h.small (by linarith only [h.fine,h.tiny]) hw hx hx'
  exact hc.part hw hw' hq hc' (by unfold gain; linarith only [hx,hw])
    (by unfold gain; linarith only [hx',hw']) (by linarith only [hh,h.tiny])

lemma flex_bottom (h : Precision β δ R T) (he : MarginTrade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : Q ≤ pwr T (w/2)) (hw : w ≤ 1) (hl : b ≤ 336/1000) :
    Crossed n H Q s t β T w := by
  have hu := boost_ratio (he.positive h.pos).le
  have hv := boost_ratio ((he.positive h.pos).le.trans he.swap)
  have hl' : b ≤ 33601/100000 := by linarith only [hl]
  have hx : w-33601/100000 ≤ a := by linarith only [he.room,h.pos,hl,he.swap,hu,hv]
  refine ⟨_,_,flex_low h hb hq he.high hw (hx.trans he.swap) hl',
    flex_low h ha hq he.high hw hx (he.swap.trans hl'),?_⟩
  unfold gain
  linarith only [he.room,h.pos,h.tiny,hu,hv,he.swap,hl]

end
end Sixteen.Front.High.Flex

end

section
-- FlexCentral
open Real CMGold Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.High.Flex
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}
variable {E : Finset (Tune A)} {θ : Freq}

lemma MarginTrade.large (he : MarginTrade β a b w) (h : Precision β δ R T)
    (hl : 336/1000 ≤ b) : Trade β b b (495/1000) :=
  ⟨he.start.trans he.swap,le_rfl,he.last,by linarith only [hl,h.tiny],le_rfl⟩

lemma flex_lower (h : Precision β δ R T) (he : MarginTrade β a b w) (hl : 336/1000 ≤ b)
    (hw : upperRate β b-20*β ≤ w) :
    0 ≤ lowerRate β b ∧ lowerRate β b ≤ 1 ∧ (lowerRate β b)^3+β ≤ a := by
  have hn : 0 ≤ lowerRate β b := by unfold lowerRate; linarith only [he.last,h.pos]
  have hc : lowerRate β b ≤ 2/3 := by unfold lowerRate; linarith only [hl,h.tiny]
  refine ⟨hn,by linarith only [hc],?_⟩
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hc 2) hn
  unfold lowerRate at hh ⊢
  unfold upperRate at hw
  linarith only [he.room,h.pos,he.start,hh,hw,boost_ratio (he.positive h.pos).le,boost_top he.last]

lemma flex_middle (h : Precision β δ R T) (he : MarginTrade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : Q ≤ pwr T (w/2)) (hw : w ≤ 1) (hl : 336/1000 ≤ b)
    (hw' : upperRate β b-20*β ≤ w) :
    Crossed n H Q s t β T w := by
  have hq' : Q ≤ pwr T (1/2) := hq.trans (pwr_mono h.ht.le (by linarith only [hw]))
  obtain ⟨h₁,h₂,h₃⟩ := upper_rate h (by exact he.large h hl) hl
  obtain ⟨h₄,h₅,h₆⟩ := flex_lower h he hl hw'
  refine ⟨_,_,hb.full le_rfl (by norm_num) hq' h₁ h₂ h₃,
    ha.full le_rfl (by norm_num) hq' h₄ h₅ h₆,?_⟩
  unfold upperRate at hw' ⊢
  unfold lowerRate
  linarith only [hw',h.pos]

end
end Sixteen.Front.High.Flex

end

section
-- FlexPath
open Real CMGold Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.High.Flex
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}
variable {E : Finset (Tune A)} {θ : Freq}

lemma flex_path (h : Precision β δ R T) (he : MarginTrade β a b w)
    (hb : Profile n H s β δ R T b) (hq : (Q:ℝ) = pwr T (w/2))
    (hl : 336/1000 ≤ b) (hw : w ≤ upperRate β b-20*β)
    {q : ℕ} (hk : pwr T (100000*β) ≤ q) (hh : q ≤ Q^2) :
    Narrow (gridMap n) H s q (pwr T (-9*β)*q) := by
  have hq' : (q:ℝ) ≤ pwr T w := by
    refine (Nat.cast_le.mpr hh).trans_eq ?_
    rw [Nat.cast_pow,hq,pwr_sq,mul_div_cancel₀ w (by norm_num)]
  obtain ⟨v,hv⟩ := width_exists (Q:=q)
    (Nat.cast_pos.mp ((pwr_pos _ _).trans_le hk)) h.ht
  rw [hv] at hk hq' ⊢
  have hk' := pwr_ex hk h.ht
  have hv' := pwr_ex hq' h.ht
  rw [pwr_mul]
  rcases le_total v 1 with hu|hu
  · have hR : R ≤ v*T := h.far.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hk',h.pos]) h.ht.le)
    exact (hb.root hl hR hu hv.le).weaken (pwr_mono h.ht.le (by
      unfold saved; linarith only [hk']))
  obtain ⟨h₁,h₂,h₃⟩ := upper_rate h (he.large h hl) hl
  exact (hb.full hu (by linarith only [hv',hw,h₂,h.pos]) hv.le h₁ h₂ h₃).weaken
    (pwr_mono h.ht.le (by linarith only [hw,hv',h.pos]))
lemma flex_strong (h : Precision β δ R T) (he : MarginTrade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : (Q:ℝ) = pwr T (w/2)) (hl : 336/1000 ≤ b) (hw : w < 1)
    (hw' : w ≤ upperRate β b-20*β)
    (hc : Charges n H A Q j L β T)
    (hu : ∀ u ∈ E, rank u ≤ Q) (hθ : ∀ x, ‖θ x‖ = 1) :
    Returns s t (flow E (gridMap n) H θ (1/16)) (pwr T (-β)*Q) := by
  obtain ⟨k,hk,hk'⟩ := zone_index h
  have hd := (pwr_pos T β).le
  have hr := (pwr_pos T (-9*β)).le
  refine narrow_path (X:=pwr T (w-4*β)) hc.support hu hθ hc.volume hd hc.few hr
    (a:=k) (fun q hq' he' => flex_path h he hb hq hl hw'
      (hk.trans (by exact_mod_cast hq')) he') (profile_gain h (show Trade β a 1 w from ⟨he.start,he.swap.trans he.last,le_rfl,by linarith only [he.start,hw],he.high⟩) ha hq.le hw) ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hk' 2)
        hc.logCost (by positivity) (by positivity)) hd) (pwr_pos _ _).le).trans ?_
    rw [pwr_sq,pwr_mul,pwr_mul,pwr_mul]
    exact pwr_mono h.ht.le (by linarith only [h.pos])
  · have hp : 0 ≤ pwr T β * Q^2 := mul_nonneg hd (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hc.logCost
      (mul_le_mul hc.atoms (mul_le_mul_of_nonneg_right h.two hr)
        (mul_nonneg (by norm_num) hr) hd) (by positivity) hd) hp).trans ?_
    rw [hq,pwr_sq,pwr_mul,pwr_mul,pwr_mul,pwr_mul,pwr_mul]
    exact pwr_mono h.ht.le (by linarith only [h.pos])
  · refine (mul_le_mul_of_nonneg_right hc.zones (pwr_pos _ _).le).trans ?_
    rw [hq,pwr_mul,pwr_mul,pwr_sq]
    exact pwr_mono h.ht.le (by linarith only [h.pos])

end
end Sixteen.Front.High.Flex

end

section
-- FlexLevel
open Real CMGold Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.High.Flex
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}
variable {E : Finset (Tune A)} {θ : Freq}

theorem flex_return (h : Precision β δ R T) (he : MarginTrade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : (Q:ℝ) = pwr T (w/2)) (hc : Charges n H A Q j L β T)
    (hu : ∀ u ∈ E, rank u ≤ Q) (hθ : ∀ x, ‖θ x‖ = 1) :
    Returns s t (flow E (gridMap n) H θ (1/16)) (pwr T (-β)*Q) := by
  rcases le_or_gt 1 w with hw|hw
  · exact (flex_top h he ha hb hq.le hw).returns h.ht.le hq hc.support.prime hu hθ
  rcases le_total b (336/1000) with hl|hl
  · exact (flex_bottom h he ha hb hq.le hw.le hl).returns h.ht.le hq hc.support.prime hu hθ
  rcases le_total (upperRate β b-20*β) w with hm|hm
  · exact (flex_middle h he ha hb hq.le hw.le hl hm).returns h.ht.le hq hc.support.prime hu hθ
  exact flex_strong h he ha hb hq hl hw hm hc hu hθ

theorem flex_levels (h : Precision β δ R T)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (h₁ : 100000000*β ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1)
    (hd : pwr T (495/1000/2) ≤ d+1) (hq : Q ≤ pwr T ((boost a+boost b-100000000*β)/2))
    (hc : Charges n H A Q j L β T) :
    LevelBound A H d Q s t (pwr T (-β)) := by
  intro q h₄ h₅ E hE θ hθ
  obtain ⟨w,hw⟩ := width_exists (Nat.zero_le d |>.trans_lt h₄) h.ht
  have hl := pwr_ex ((hd.trans (by exact_mod_cast h₄ : (d:ℝ)+1 ≤ q)).trans_eq hw) h.ht
  have hu := pwr_ex (hw.symm.trans_le ((Nat.cast_le.mpr h₅).trans hq)) h.ht
  exact flex_return h ⟨h₁,h₂,h₃,by linarith only [hu],by linarith only [hl]⟩ ha hb hw
    (hc.mono h₅) hE hθ
theorem flex_pairs (h : Atlas U n H z m β δ γ R T)
    (ha : Painted t U z a) (hb : Painted s U z b)
    (h₁ : 100000000*β ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1)
    (hd : pwr T (495/1000/2) ≤ d+1) (hq : Q ≤ pwr T ((boost a+boost b-100000000*β)/2))
    (hc : Charges n H A Q j L β T) :
    LevelBound A H d Q s t (pwr T (-β)) :=
  flex_levels h.para (h.profile ha) (h.profile hb) h₁ h₂ h₃ hd hq hc

end
end Sixteen.Front.High.Flex

end

section
-- Inset
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}

def stepIn (p : ℕ) (x : Cell) : Cell := fun i => x i+p

lemma stepIn_inj (p : ℕ) : Function.Injective (stepIn p) := by
  intro x y h; ext i
  exact Nat.add_right_cancel (congrFun h i)

lemma inset_sub (he : n = k+4*p) :
    (cells k).image (stepIn p) ⊆ cells n := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [mem_cells] at hy ⊢
  unfold stepIn
  omega

lemma inset_height (ha : (p:ℝ)*A = T/4) (x : Cell) :
    ceiling T A (stepIn p x) = ceiling (3*T/4) A x := by
  ext i
  simp only [ceiling,stepIn,Nat.cast_add]
  linarith only [ha]

lemma Collection.inset (h : Collection m 3 C (ceiling T A) (cells n) γ Z E L M F)
    (he : n = k+4*p) (ha : (p:ℝ)*A = T/4) :
    Collection m 3 C (ceiling (3*T/4) A) (cells k) γ Z E L M (F ∘ stepIn p) := by
  constructor
  intro s hs hh
  have hsub := Subset.trans (image_mono (f:=stepIn p) hs) (inset_sub he)
  obtain ⟨V,hv,hc,hl,hq⟩ := h.realize _ hsub (hh.image _)
  rw [card_image_of_injective _ (stepIn_inj p)] at hc
  refine ⟨V,?_,hc,?_,hq⟩
  · intro i
    obtain ⟨h₀,x,hx,h₁,h₂⟩ := hv i
    obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
    rw [inset_height ha] at h₁ h₂
    exact ⟨h₀,x,hx0,h₁,h₂⟩
  intro g
  rw [hl,sum_image (stepIn_inj p).injOn]
  rfl

lemma inset_size (he : n+3 ≤ 2*k) :
    (cells n).card ≤ 64 * (cells k).card := by
  have hh : k^3 ≤ 6*(cells k).card := by exact_mod_cast cells_many k
  have hu : (cells n).card ≤ (2*k)^3 := by
    rw [card_cells]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left he _)
  rw [mul_pow] at hu
  omega

end
end Sixteen.Front.Patch

end

section
-- SliceSamples
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}

def PartOf (U V : Batch) :=
  Fintype.card U.I ≤ 64 * Fintype.card V.I ∧
    ∀ g : Oˣ → ℂ, (∀ u, ‖g u‖ ≤ 1) →
      ‖(∑ i, g (U.u i)) - ∑ j, g (V.u j)‖ ≤
        (Fintype.card U.I:ℝ) - Fintype.card V.I

lemma Collection.partOf (h : Collection m 3 C (ceiling T A) (cells n) γ Z E L M F)
    (he : n = k+4*p) (he' : n+3 ≤ 2*k)
    (hU : Fintype.card U.I = (cells n).card*C)
    (hV : Fintype.card V.I = (cells k).card*C)
    (hU' : ∀ g : Oˣ → ℂ, ∑ i, g (U.u i) = ∑ x ∈ cells n, F x g)
    (hV' : ∀ g : Oˣ → ℂ, ∑ i, g (V.u i) = ∑ x ∈ cells k, F (stepIn p x) g) :
    PartOf U V := by
  constructor
  · rw [hU,hV,←mul_assoc]
    exact Nat.mul_le_mul_right C (inset_size he')
  intro g hg
  let s := (cells k).image (stepIn p)
  have hv : s.card = (cells k).card := card_image_of_injective _ (stepIn_inj p)
  have ht := inset_sub he
  rw [hU',hV',←sum_image (f:=fun x => F x g) (stepIn_inj p).injOn,
    ←sum_sdiff_eq_sub ht,hU,hV,←hv]
  have hh : ((((cells n) \ s).card*C:ℕ):ℝ) =
      (((cells n).card*C:ℕ):ℝ) - ((s.card*C:ℕ):ℝ) := by
    rw [card_sdiff_of_subset ht,Nat.cast_mul,Nat.cast_sub (card_le_card ht)]
    push_cast
    ring
  rw [←hh]
  rcases ((cells n) \ s).eq_empty_or_nonempty with h₀|h₀
  · change ‖∑ i ∈ (cells n) \ s, F i g‖ ≤ _
    simp [h₀]
  obtain ⟨W,_,hw,hl,_⟩ := h.realize _ sdiff_subset h₀
  change ‖∑ i ∈ (cells n) \ s, F i g‖ ≤ _
  rw [←hl,←hw]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hg (W.u i)).trans_eq (by simp))

lemma PartOf.pair (h : PartOf U V) (W : Batch) : PartOf (U.pair W) (V.pair W) := by
  constructor
  · change Fintype.card (U.I × W.I) ≤ 64 * Fintype.card (V.I × W.I)
    rw [Fintype.card_prod,Fintype.card_prod,←mul_assoc]
    exact Nat.mul_le_mul_right _ h.1
  intro g hg
  change ‖(∑ i : U.I × W.I, g (U.u i.1 * W.u i.2)) -
    ∑ i : V.I × W.I, g (V.u i.1 * W.u i.2)‖ ≤
    (Fintype.card (U.I × W.I):ℝ) - Fintype.card (V.I × W.I)
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => h.2 (fun u => g (u*W.u j))
    (fun u => hg _)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_prod]
  push_cast
  ring

end
end Sixteen.Front.Patch

end

section
-- InsetCost
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}

lemma PartOf.passes (h : PartOf U V) {G : Type} [AddCommGroup G] [Fintype G]
    (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    1-V.intensity φ z ξ ≤ 64*(1-U.intensity φ z ξ) := by
  have h₁ (i : Fin 8) :
      Fintype.card U.I * wave φ z U.raw i ξ - Fintype.card V.I * wave φ z V.raw i ξ ≤
        (Fintype.card U.I:ℝ) - Fintype.card V.I := by
    have hu : ‖sumPhase U.u (pull φ z ξ) i - sumPhase V.u (pull φ z ξ) i‖ ≤
        (Fintype.card U.I:ℝ) - Fintype.card V.I :=
      h.2 (fun u => pull φ z ξ (direction i*(u:O))) fun _ => (pull_unit ..).le
    have hv := (norm_sub_norm_le _ _).trans hu
    rw [pull_norm,pull_norm] at hv
    exact hv
  have hh := expect_le univ_nonempty (fun i _ => h₁ i)
  rw [expect_sub_distrib,← mul_expect,←mul_expect] at hh
  change Fintype.card U.I * U.intensity φ z ξ - Fintype.card V.I * V.intensity φ z ξ ≤ _ at hh
  have hl : (Fintype.card U.I:ℝ) ≤ 64*Fintype.card V.I := by exact_mod_cast h.1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card V.I:ℝ))
  linarith only [hh,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (U.intensity_le φ z ξ))]

def Combined (U : Batch) (m : ℕ) (γ δ T : ℝ) :=
  U.safe m ((1+δ/4)*T) ∧ Damped U.u γ δ T ∧ Routed U γ δ T

def Twin (U V : Batch) (m : ℕ) (γ δ T : ℝ) :=
  Combined U m γ δ T ∧ Combined V m γ δ (3*T/4) ∧ PartOf U V

end
end Sixteen.Front.Patch

end

section
-- CombinedRoute
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}

set_option maxHeartbeats 700000 in
lemma combined_eventually (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hP : 0 < P) (hZ : 0 < Z) (hL : 0 ≤ L) (E : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {n C : ℕ} {A : ℝ} {F : Cell → Integral} {V : Batch},
      15 ≤ roundCost δ*n → 0 < A → ((n:ℝ)+3)*A = 4*T →
      Z*((3:ℕ).factorial:ℝ)*(A/(1+δ/4))^3 ≤ C →
      Collection m 3 C (ceiling T A) (cells n) γ Z E (L*(P*A)) (exp (roundCost δ/P*(P*A))) F →
      InSpace m 3 (ceiling T A) (cells n) E V →
      Fintype.card V.I = (cells n).card*C →
      (∀ g : Oˣ → ℂ, ∑ i, g (V.u i) = ∑ x ∈ cells n, F x g) →
      Cert m V.u 3 γ Z (L*(P*A)) (exp (roundCost δ/P*(P*A))) →
      Combined V m γ δ T := by
  have hp : 0 < (P:ℝ) := by positivity
  have hfee := fee_pos hd
  obtain ⟨K',hk,hk'⟩ := lattice_round hm
  have hs : Tendsto (fun T : ℝ => δ*T) atTop atTop := tendsto_id.const_mul_atTop hd
  filter_upwards [hs.eventually (eventually_ge_atTop (4*E)),hs.eventually (eventually_ge_atTop K'),
    beats hfee (bill δ),eventually_gt_atTop (0:ℝ),clear_band hd (L*P) (E+K') (by positivity),
    full_base hd (L*P) E (by positivity)] with T hE hK hJ ht hi hb n C A F V hn₀ ha ha' hC hf hv hN hl hc
  have hn' : 15 ≤ δ*n := hn₀.trans (mul_le_mul_of_nonneg_right (fee_le hd hd') (Nat.cast_nonneg _))
  have h₁ : (1:ℝ) ≤ n := by linarith only [hn',mul_le_of_le_one_left (Nat.cast_nonneg n) hd']
  have ht' : A ≤ T := by linarith only [ha',mul_le_mul_of_nonneg_right h₁ ha.le]
  have hm' : exp (roundCost δ/P*(P*A)) ≤ exp (roundCost δ*T) := by
    rw [exp_le_exp,← mul_assoc,div_mul_cancel₀ _ hp.ne']
    gcongr
  have hl' : L*(P*A) ≤ L*P*T := by rw [mul_assoc]; gcongr
  have hs' := outer_stock hd hd' hn' ha ha' hZ ht.le hC
  refine ⟨(hv.safe ha.le).mono (by linarith only [hE]),?_,?_⟩
  · refine hb (hv.cap ha.le) hc hZ (by positivity) hl' (exp_pos _).le
      (hm'.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (fee_le hd hd') ht.le))) ?_
    rw [hN,Nat.cast_mul]
    exact hs'
  exact route_finish hk' hd (fun t h => hi t h _ hl') ht.le hK hJ hn' hn₀ ha.le ha'
    hf hZ (by positivity) (exp_pos _).le hm' hγ.le hs' hN hl

end
end Sixteen.Front.Patch

end

section
-- TwinRoute
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}

set_option maxHeartbeats 700000 in
theorem twins (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∃ U V : Batch, Twin U V m γ δ T := by
  have hfee := fee_pos hd
  obtain ⟨p,hp⟩ := exists_nat_gt (15/roundCost δ)
  have hp₀ : 15 ≤ roundCost δ*p := (div_lt_iff₀' hfee).mp hp |>.le
  have hp' : 0 < p := Nat.cast_pos.mp (lt_trans (by positivity) hp)
  let n := 16*p - 3
  let k := 12*p - 3
  have hn : n+3 = 16*p := by unfold n; omega
  have hk : k+3 = 12*p := by unfold k; omega
  have hn₀ := hp₀.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show p ≤ n by omega)) hfee.le)
  have hk₀ := hp₀.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show p ≤ k by omega)) hfee.le)
  let P := (cells n).card
  have hP : 0 < P := by unfold P; rw [card_cells]; exact Nat.choose_pos (by omega)
  have hQ : 0 < (cells k).card := by rw [card_cells]; exact Nat.choose_pos (by omega)
  obtain ⟨E,Z,L,hE,hZ,hL,hh⟩ := program hm hP (show 3 ≤ 3 by decide) hγ
    (show 0 < δ/4 by positivity) (show 0 < roundCost δ/P by positivity)
  have he : Tendsto (fun T : ℝ => 4*T/(n+3:ℝ)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)).atTop_div_const (by positivity)
  have hq : Tendsto (fun T : ℝ => 3*T/4) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).atTop_div_const (by positivity)
  have hb := combined_eventually hm hγ hd hd' hP hZ hL E
  filter_upwards [he.eventually hh,hb,hq.eventually hb,eventually_gt_atTop (0:ℝ)]
    with T ⟨C,_,hC,h⟩ hi hj ht
  let A := 4*T/(n+3:ℝ)
  have ha : 0 < A := by unfold A; positivity
  have ha' : ((n:ℝ)+3)*A = 4*T := by unfold A; field_simp
  have hn' : (n:ℝ)+3 = 16*p := by exact_mod_cast hn
  have hk' : (k:ℝ)+3 = 12*p := by exact_mod_cast hk
  have hx : (p:ℝ)*A = T/4 := by rw [hn'] at ha'; linarith only [ha']
  have ha'' : ((k:ℝ)+3)*A = 4*(3*T/4) := by rw [hk']; linarith only [hx]
  obtain ⟨F,hf⟩ := h (ceiling T A) (cells n) le_rfl (cell_space ha ha'.le)
  have hn₁ : n = k + 4*p := by omega
  have hf' := hf.inset hn₁ hx
  obtain ⟨U,hu,hN,hl,hc⟩ := hf.realize (cells n) Subset.rfl (card_pos.mp hP)
  obtain ⟨V,hv,hM,hl',hc'⟩ := hf'.realize (cells k) Subset.rfl (card_pos.mp hQ)
  exact ⟨U,V,hi hn₀ ha ha' hC hf hu hN hl hc,hj hk₀ ha ha'' hC hf' hv hM hl' hc',
    hf.partOf hn₁ (by omega) hN hM hl hl'⟩

end
end Sixteen.Front.Patch

end

section
-- CoreCount
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {m Q H J : ℕ} {δ γ R T w b r d D : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {U : Batch}


def CoreJoint (U : Batch) (m : ℕ) (γ δ R T : ℝ) :=
  (∀ r : ℝ, R ≤ r → (1+δ)^2*r ≤ δ^2*T →
    ∃ t, r ≤ t ∧ t ≤ (1+δ)*r ∧ U.Layer m γ δ ((1+2*δ)*T) t) ∧
  ∃ V : Batch, Routed V γ δ T ∧ U.Covers V m (2*δ*T)

def CoreReady (δ T : ℝ) (H : ℕ) :=
  Room δ T H ∧ ∃ B : ℕ, Room δ T B ∧ spanRadius (2*δ*T) B ≤ H

lemma core_ready (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, exp ((1+12*δ)*T) ≤ H → CoreReady δ T H := by
  filter_upwards [ready_eventually (show 0 < 2*δ by positivity),eventually_ge_atTop (0:ℝ)]
    with T hr ht H hH
  obtain ⟨hf,B,hB,hB'⟩ := hr H (by rw [show 1+6*(2*δ) = 1+12*δ by ring]; exact hH)
  have hm {B : ℕ} (h : Room (2*δ) T B) : Room δ T B := by
    unfold Room at *
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [mul_nonneg hd.le ht])) (sq_nonneg _)
  exact ⟨hm hf,B,hm hB,hB'⟩

variable {x a : ℝ}
lemma CoreJoint.short (hc : CoreJoint U m γ δ R T)
    (hd : 0 ≤ δ) (hR : 0 ≤ R) (h₁ : R ≤ x) (h₂ : (1+δ)^2*x ≤ δ^2*T)
    (hb : Room δ T H) (hq : Q ≤ exp (4*x))
    (hu : ∀ y, ‖θ y‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hγ : 0 ≤ γ) (hr : 0 ≤ a) (hr' : a ≤ 1) (hs : s ⊆ spectrum U.u (γ+a^3+d) φ z) :
    s.card * d ≤ exp (8*x*((1+δ)*exponent δ a))*D := by
  obtain ⟨t,ht,ht',hl⟩ := hc.1 x h₁ h₂
  have hqt := hq.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)))
  refine (hl.count hd ((hR.trans h₁).trans ht) hb hqt hu hD ha hγ hr hs).trans ?_
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hD
  linarith only [mul_le_mul_of_nonneg_right ht' (exponent_nn hd hr')]


theorem CoreJoint.count (h : CoreJoint U m γ δ R T)
    (hd : 0 ≤ δ) (hγ : 0 ≤ γ) (hw : floorWidth δ ≤ w) (hw' : w ≤ 1) (hg : Route δ w J b)
    (hr : 0 ≤ r) (hb : CoreReady δ T H) (hq : Q ≤ exp (4*(w*T)))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hd' : 0 < d) (hs : ∀ ξ ∈ s, γ+b+J*r^3+d+d ≤ U.intensity φ z ξ) :
    s.card * d ≤ exp (8*T*tariff δ w r)*D := by
  obtain ⟨V,hv,W,hW,hc⟩ := h.2
  obtain ⟨B,hB,hB'⟩ := hb.2
  have hb' := hg.nn hd ((show 0 ≤ floorWidth δ by unfold floorWidth; positivity).trans hw)
  refine high_transfer (g:=fun i ξ => V.intensity φ (z*W.raw i) ξ)
    (t:=γ+b+J*r^3+d) (fun i ξ _ => Batch.intensity_le _ _ _ _) (by positivity)
    (fun ξ hξ => (hs ξ hξ).trans (hc φ z ξ)) ?_
  intro i
  refine hv φ (z*W.raw i) _ hw hw' hg hr hq hB (θ:=twistPhase (W.u i) θ)
    (fun _ => hu _) (ha.twistPhase (hW i).2 hB' (filter_subset _ _)) hD ?_
  exact fun ξ hξ => (lt_add_of_pos_right _ hd').trans_le (mem_filter.mp hξ).2


set_option maxHeartbeats 500000 in
theorem CoreJoint.subroot (h : CoreJoint U m γ δ R T)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hγ : 0 ≤ γ) (hd₀ : 0 < d)
    (hsm : γ+d+d ≤ 1/1000)
    (ht : 0 ≤ T) (hR : 0 < R) (hw : R ≤ w*T) (hw' : w ≤ 1)
    (hb : CoreReady δ T H) (hq : Q ≤ exp (4*(w*T)))
    (hu : ∀ x, ‖θ x‖ = 1) (hD : 0 ≤ D)
    (ha : Approx H Q θ ρ (pull φ z) s D)
    (hs : ∀ ξ ∈ s, 67/200 ≤ U.intensity φ z ξ) :
    s.card * d ≤ exp (8*(w*T)*saved)*D := by
  have hw₀ := pos_of_mul_pos_left (hR.trans_le hw) ht
  rcases le_total w (floorWidth δ) with hx|hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (inner_price hd hd') (by positivity : 0 ≤ 8*(w*T)))) hD)
    refine h.short hd.le hR.le hw (inner_range hd (by linarith only [hd']) ht hx)
      hb.1 hq hu hD ha hγ (by norm_num) (by norm_num) ?_
    intro ξ hξ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact le_trans (by linarith only [hsm,hd₀] : γ+(3/5:ℝ)^3+d ≤ 67/200) (hs ξ hξ)
  rcases le_total w (17/25) with hl|hl
  · obtain ⟨j,b,hg,hj⟩ := choose_route hd (by linarith only [hd']) hw₀ hl
    rw [show 8*(w*T)*saved = 8*T*(w*saved) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (travel_price hd hd' hw₀.le) (by positivity : 0 ≤ 8*T))) hD)
    refine h.count hd.le hγ hx hw' hg (by positivity) hb hq hu hD ha hd₀ ?_
    intro ξ hξ
    linarith only [hj,hsm,hs ξ hξ]
  rw [show 8*(w*T)*saved = 8*T*(w*saved) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (terminal_price hd hd' hl) (by positivity : 0 ≤ 8*T))) hD)
  refine h.count hd.le hγ (hx.trans hw') le_rfl (Route.whole rfl) (by norm_num) hb
    (hq.trans (exp_le_exp.mpr ?_)) hu hD ha hd₀ ?_
  · gcongr
  intro ξ hξ
  push_cast
  linarith only [hsm,hs ξ hξ]


end
end Sixteen.Front.Patch

end

section
-- CorePair
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

open Batch
variable {n k p m C : ℕ} {T A γ δ E Z L M : ℝ} {F : Cell → Integral} {U V W : Batch}
variable {P : ℕ} {D : ℝ}
variable {R : ℝ}

def Rich (U : Batch) (m : ℕ) (γ δ R T : ℝ) :=
  Joint U m γ δ R T ∧ ∃ V : Batch, PartOf U V ∧ CoreJoint V m γ δ R (3*T/4)

set_option maxHeartbeats 500000 in
lemma rich_one (hd : 0 < δ) (hr : 0 < R)
    (ht : (1+δ)^2*R ≤ δ^2*T)
    (h : ∀ x : ℝ, R ≤ x → ∃ U V : Batch, Twin U V m γ δ x) :
    ∃ U, Rich U m γ δ R T := by
  let L := δ^2*T/(1+δ)^2
  have hL : R ≤ L := (le_div_iff₀' (by positivity)).mpr ht
  have hT : R ≤ T := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [ht,mul_nonneg (by positivity : 0 ≤ 1+2*δ) hr.le]
  have ht' := hr.trans_le hT
  obtain ⟨d,hd₀,hd₁,hd₂⟩ := net_exists hd hr hL
  obtain ⟨W,hW,hw⟩ := Batch.combine (δ:=δ) (m:=m) (γ:=γ) d (fun x hx => by
    obtain ⟨U,V,⟨hu,hh,_⟩,_⟩ := h x (hd₀ x hx).1
    exact ⟨U,hu.mono (by linarith only [mul_nonneg hd.le (hr.trans_le (hd₀ x hx).1).le]),hh⟩)
  obtain ⟨U,V,⟨hU,hu,hr'⟩,⟨hV,_,hv⟩,hp⟩ := h T hT
  have hs : (∑ t ∈ d, (1+δ)*t) ≤ δ*T := by
    have hh : (1+δ)^2 * L = δ^2*T := by unfold L; field_simp
    apply le_of_mul_le_mul_right _ hd
    linarith only [hd₁,hh]
  have ho := mul_nonneg hd.le ht'.le
  refine ⟨U.pair W,⟨⟨(hU.pair hW).mono (by linarith only [hs,ho]),
    ((Layer.single m hu).pairLeft hW).mono (by linarith only [hs]),?_⟩,U,hr',
    (Covers.left U hW).mono hs⟩,V.pair W,hp.pair _,?_,V,hv,
    (Covers.left V hW).mono (by linarith only [hs,ho])⟩
  · intro r h₁ h₂
    obtain ⟨x,hx,hx₁,hx₂⟩ := hd₂ r h₁ ((le_div_iff₀' (by positivity)).mpr h₂)
    exact ⟨x,hx₁,hx₂,((hw x hx).pairRight hU).mono (by linarith only [hs,ho])⟩
  intro r h₁ h₂
  obtain ⟨x,hx,hx₁,hx₂⟩ := hd₂ r h₁ ((le_div_iff₀' (by positivity)).mpr
    (by linarith only [h₂,mul_nonneg (sq_nonneg δ) ht'.le]))
  exact ⟨x,hx₁,hx₂,((hw x hx).pairRight hV).mono (by linarith only [hs,ho])⟩

theorem rich (hm : 0 < m) (hγ : 0 < γ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ T : ℝ in atTop, ∃ U : Batch, Rich U m γ δ R T := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (twins hm hγ hd hd')
  refine ⟨max R 1,le_max_right _ _,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (sq_pos_of_pos hd)).eventually
    (eventually_ge_atTop ((1+δ)^2*max R 1))] with T ht
  exact rich_one hd (zero_lt_one.trans_le (le_max_right _ _)) ht
    (fun x hx => hR x ((le_max_left _ _).trans hx))

end
end Sixteen.Front.Patch

end

section
-- FiniteRay
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}

lemma ray_error (hδ : 0 < δ) (hu : δ ≤ 1/2)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (hd : d ≠ 0)
    (hc : χ ≠ 1) (hh : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) = 1) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ‖∑ I ∈ idealBall K X, (vm I:ℂ) * qCharEval χ (gen I)‖ ≤ ε * X := by
  let B (X : ℕ) : ℝ := log (X:ℝ) ^ (1/55:ℝ)
  have hs : Tendsto B atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/55:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun X => exp (B X / 2 * δ)) atTop atTop :=
    tendsto_exp_atTop.comp ((hs.atTop_div_const (by norm_num : (0:ℝ) < 2)).atTop_mul_const hδ)
  have ha := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2, hs.eventually (primeScale_eventually K hδ hu),
    hs.eventually (eventually_ge_atTop (C+dedekindZeta_residue K)),
    ht.eventually (eventually_ge_atTop ((C+dedekindZeta_residue K)*(nrm d:ℝ)^k*5)),
    hs.eventually (Sixteen.fixed_rays_eventually hd hδ hu hC hl),
    hs.eventually (eventually_ge_atTop (200*110/δ)),ha.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_ge_atTop ((5+4*(deg K:ℝ))/ε))]
    with X hX hB h₀ h₁ h₂ h₃ h₄ h₅
  dsimp only [Function.comp_apply] at h₄ h₅
  have hr : B X ^ 55 = log (X:ℝ) := by
    unfold B
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg X),show (1/55:ℝ)*((55:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  have hu' := hB.ray_psi hC hl h₀ hd h₁ hc hh (h₂ χ)
    (by decide : 48 ≤ 110) (by push_cast; exact (div_le_iff₀ hδ).mp h₃) hX hr.le
  refine hu'.trans ?_
  rw [show (110:ℕ) = 55*2 by decide,pow_mul,hr,div_le_iff₀ (by positivity)]
  have hv := (div_le_iff₀ he).mp h₅
  linarith only [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) X),
    mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ log X * X by
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _))]


end
end Sixteen.Front.Angles

end

section
-- AngularRay
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}

lemma angular_error (hδ : 0 < δ) (hu : δ ≤ 1/2) (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) (hd : d ≠ 0)
    (hψ : GoodMode ψ L) (hp : ¬TrivialMode ψ)
    (hh : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1)
    (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ‖∑ I ∈ idealBall K X, (vm I:ℂ) * qCharEval χ (gen I) *
      ψ (emb (gen I))‖ ≤ ε * X := by
  obtain ⟨ξ,hξ,heval⟩ := exists_charIdeal hd χ ψ hψ.norm hψ.mul hh
  have h₁ := hl.2 hd hψ (Or.inr hp) ξ hξ heval
  let ξ₂ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I => ξ I ^ 2
      map_zero' := by rw [map_zero]; norm_num
      map_one' := by rw [map_one,one_pow]
      map_mul' := fun I J => by rw [map_mul,mul_pow] }
  have hξ₂ (I) : ‖ξ₂ I‖ ≤ 1 := by
    change ‖ξ I ^ 2‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hξ I)
  have h₂ := hl.2 hd (χ:=χ^2) hψ.square (Or.inr (hψ.square_nontrivial hp))
    ξ₂ hξ₂ (fun x hx => by
      change ξ (spanI x) ^ 2 = qCharEval (χ^2) x * ψ (emb x) ^ 2
      rw [heval x hx,mul_pow,qCharEval,qCharEval,MulChar.pow_apply' χ (by decide : 2 ≠ 0)])
  have hm : (1:ℝ) ≤ nrm d := by
    exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  have hc {u : ℝ} (h : 1 ≤ u) : 1 ≤ C*u*(nrm d:ℝ)^k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC h) (one_le_pow₀ hm)
  have ht := (MaynardHeckeBoundary.twisted_average hξ hξ₂ (fun _ _ => rfl)
    hδ hu (hc hψ.one_le) h₁ hδ hu (hc hψ.square.one_le) h₂).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Metric.tendsto_nhds.mp ht ε he,eventually_gt_atTop 0] with X h hX
  simp only [Function.comp_apply, Nat.floor_natCast, dist_zero_right, norm_div,
    Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  refine le_trans ?_ ((div_lt_iff₀ (by positivity : 0 < (X:ℝ))).mp h).le
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun I hI => by rw [charIdeal_gen heval (mem_idealBall.mp hI).1,mul_assoc]


end
end Sixteen.Front.Angles

end

section
-- AngleLattice
/- The lattice comparison is adapted from AntCycloOddPrimePidMitsuiTernary.ModePNT
   and .SWPrincipal, Goldbach community proofs, c16c29f203, Apache-2.0.
   Used for a qualitative fixed-character limit in conductor sixteen. -/
open NumberField CMGold Filter Finset
open scoped Classical Topology
noncomputable section
namespace Sixteen.Front.Angles
variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

def modeMain {d : 𝓞 K} (χ : QChar d) (ψ : Arch K → ℂ) (N : ℕ) : ℂ :=
  if χ = 1 ∧ TrivialMode ψ then N else 0

/-- For the untwisted comparison sum the angular character descends
at level one. Thus there is no coprimality restriction on this sum. -/
theorem angular_sum_le {δ C : ℝ} {k : ℕ} (hl : LatticeBound K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, ψ (emb (u : 𝓞 K)) = 1) (hn : ¬TrivialMode ψ)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ I ∈ idealBall K N, ψ (emb (gen I))‖ ≤ C * L * (N : ℝ) ^ (1 - δ) := by
  have hq (x : 𝓞 K) : qCharEval (1 : QChar (1 : 𝓞 K)) x = 1 := by
    rw [qCharEval_one_apply, ite_eq_left isCoprime_one_right]
  obtain ⟨ξ, hξ, hrep⟩ := exists_charIdeal (d := (1 : 𝓞 K)) one_ne_zero 1 ψ hψ.norm hψ.mul
    (fun u => by rw [hq, one_mul, hu])
  have h := hl.2 (d := (1 : 𝓞 K)) one_ne_zero (χ := 1) hψ (Or.inr hn) ξ hξ hrep N hN
  have hsum : (∑ I ∈ idealBall K N, ψ (emb (gen I))) = ∑ I ∈ idealBall K N, ξ I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [charIdeal_gen hrep (mem_idealBall.mp hI).1, hq, one_mul]
  rw [hsum]
  simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], Nat.cast_one, one_pow, mul_one] using h

theorem mode_lattice_error {δ C : ℝ} {k : ℕ} (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) {d : 𝓞 K} (χ : QChar d)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ I ∈ idealBall K N, (if χ = 1 then (((dedekindZeta_residue K)⁻¹ : ℝ) : ℂ) else 0) *
        ψ (emb (gen I))) - modeMain χ ψ N‖ ≤
      (dedekindZeta_residue K)⁻¹ * C * L * (N : ℝ) ^ (1 - δ) := by
  have hr := dedekindZeta_residue_pos K
  have hC₀ := zero_le_one.trans hC
  have hL₀ := zero_le_one.trans hψ.one_le
  by_cases hc : χ = 1
  · subst χ
    simp only [modeMain, ite_true, true_and, ← Finset.mul_sum]
    by_cases hm : TrivialMode ψ
    · rw [ite_eq_left hm]
      have he : (∑ I ∈ idealBall K N, ψ (emb (gen I))) = (((idealBall K N).card : ℝ) : ℂ) := by
        calc
          _ = ∑ _ ∈ idealBall K N, (1 : ℂ) := Finset.sum_congr rfl fun I hI =>
            hm _ (emb_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1))
          _ = _ := by simp
      have heq : ((dedekindZeta_residue K)⁻¹ : ℝ) * (((idealBall K N).card : ℝ) : ℂ) - (N : ℂ) =
          (((dedekindZeta_residue K)⁻¹ * (((idealBall K N).card : ℝ) - N * dedekindZeta_residue K)
            : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast N,
          mul_sub, mul_left_comm _ (N : ℂ), ← Complex.ofReal_mul _ (dedekindZeta_residue K), inv_mul_cancel₀ hr.ne',
          Complex.ofReal_one, mul_one]
      rw [he, heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      have h := mul_le_mul_of_nonneg_left (hl.1 N hN) (inv_pos.mpr hr).le
      rw [← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hψ.one_le) (by positivity))
    · have hunit (u : (𝓞 K)ˣ) : ψ (emb (u : 𝓞 K)) = 1 := by
        have h := hu u
        rwa [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u), one_mul] at h
      rw [ite_eq_right hm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left (angular_sum_le hl hψ hunit hm hN)
        (inv_pos.mpr hr).le).trans_eq (by ring)
  · simp only [modeMain, hc, false_and, ite_false, zero_mul,
      Finset.sum_const_zero, sub_zero, norm_zero]
    positivity
lemma principal_vm_sum (X : ℕ) (d : 𝓞 K) (ξ : Ideal (𝓞 K) → ℂ)
    (hξ : ∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) :
    (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ) =
      ((((∑ I ∈ idealBall K X, vm I) - (X : ℝ)) -
        ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
  have he : (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) =
      ((∑ I ∈ (idealBall K X).filter (fun I => IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hξ I (mem_idealBall.mp hI).1]
    split <;> simp
  rw [he, ← Finset.sum_filter_add_sum_filter_not (idealBall K X)
    (fun I => IsCoprime I (spanI d)) vm, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_add]
  ring

end Sixteen.Front.Angles
end

end

section
-- PrimeMain
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}

lemma untwisted (K : Type) [Field K] [NumberField K] (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |(∑ I ∈ idealBall K X, vm I) - (X:ℝ)| ≤ ε * X := by
  have hmean := (MaynardIdealAnalytic.prime_ideal_theorem K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp hmean ε he] with X hX hL
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  simp only [Function.comp_apply, Nat.floor_natCast, Real.dist_eq] at hL
  rw [div_sub_one hx0.ne', abs_div, abs_of_pos hx0] at hL
  exact ((div_lt_iff₀ hx0).mp hL).le

lemma principal_error (hd : d ≠ 0) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ‖(∑ I ∈ idealBall K X,
      (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)) - (X:ℂ)‖ ≤ ε * X := by
  obtain ⟨C,hC,hbad⟩ := not_coprime_error K 1 (by norm_num)
  have hlim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [untwisted K (half_pos he),eventually_ge_atTop 2,
    hlim.eventually (eventually_ge_atTop (C*nrm d/(ε/2)))] with X hm hx hl
  have hcop (I : Ideal (𝓞 K)) (_ : I ≠ 0) :
      qCharEval (1 : QChar d) (gen I) = if IsCoprime I (spanI d) then 1 else 0 := by
    rw [qCharEval_one_apply,← isCoprime_spanI_iff,spanI_gen]
  rw [principal_vm_sum X d _ hcop,Complex.norm_real]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => vm_nonneg _)]
  refine (add_le_add hm (hbad X hx d hd)).trans ?_
  have hx' : 0 < log (X:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < X))
  change C*nrm d/(ε/2) ≤ log (X:ℝ) at hl
  rw [rpow_one,show ε*X = ε/2*X + ε/2*X by ring]
  refine add_le_add le_rfl ((div_le_iff₀ hx').mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos he)).mp hl)
    (Nat.cast_nonneg (α:=ℝ) X)]


end
end Sixteen.Front.Angles

end

section
-- ModePoint
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}

lemma main_error (hδ : 0 < δ) (hu : δ ≤ 1/2) (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) (hd : d ≠ 0)
    (hψ : GoodMode ψ L)
    (hh : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1)
    (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ‖(∑ I ∈ idealBall K X, (vm I:ℂ) * qCharEval χ (gen I) *
      ψ (emb (gen I))) - modeMain χ ψ X‖ ≤ ε * X := by
  by_cases hp : TrivialMode ψ
  · have heq (X : ℕ) : (∑ I ∈ idealBall K X, (vm I:ℂ) * qCharEval χ (gen I) *
        ψ (emb (gen I))) = ∑ I ∈ idealBall K X, (vm I:ℂ) * qCharEval χ (gen I) :=
      sum_congr rfl fun I hI => by
        rw [hp _ (emb_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1)),mul_one]
    by_cases hc : χ = 1
    · subst χ
      simpa only [heq,modeMain,hp,and_self,ite_true] using principal_error hd he
    have hs (u : (𝓞 K)ˣ) : qCharEval χ (u : 𝓞 K) = 1 := by
      simpa only [hp _ (emb_ne_zero u.ne_zero),mul_one] using hh u
    filter_upwards [ray_error hδ hu hC hl hd hc hs he] with X hx
    simpa only [heq,modeMain,hc,false_and,ite_false,sub_zero] using hx
  filter_upwards [angular_error hδ hu hC hl hd hψ hp hh he] with X hx
  simpa only [modeMain,hp,and_false,ite_false,sub_zero] using hx

lemma power_error (C : ℝ) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^(1-δ) ≤ ε * X := by
  filter_upwards [((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (C/ε)),eventually_gt_atTop 0] with X h hx
  have h' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hl : C ≤ (X:ℝ)^δ * ε := (div_le_iff₀ he).mp h
  rw [rpow_sub h',rpow_one,← mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos h' _)]
  linarith only [mul_le_mul_of_nonneg_right hl h'.le]

lemma fixed_mode (hδ : 0 < δ) (hu : δ ≤ 1/2) (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) (hd : d ≠ 0)
    {m : DIdx K → ℤ} (hm : ModeCompat χ m) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ‖∑ I ∈ idealBall K X,
      boxCross (dedekindZeta_residue K)⁻¹ χ I * mode χ m (emb (gen I))‖ ≤ ε * X := by
  obtain ⟨R,hR,hLip⟩ := mode_lipschitz K
  let L := R * (‖fun i => (m i : ℝ)‖ + 1)
  have hψ : GoodMode (mode χ m) L :=
    ⟨one_le_mul_of_one_le_of_one_le hR (le_add_of_nonneg_left (norm_nonneg _)),
      fun x _ => mode_norm χ m x, fun {_ _} => mode_mul χ m,
      fun _ hx _ hr => mode_scale χ m hx hr, hLip χ m⟩
  filter_upwards [main_error hδ hu hC hl hd hψ hm (half_pos he),
    power_error ((dedekindZeta_residue K)⁻¹*C*L) hδ (half_pos he),
    eventually_ge_atTop 1] with X hp hq hx
  have hh := (norm_sub_le _ _).trans (add_le_add hp ((mode_lattice_error hC hl χ hψ hm hx).trans hq))
  rw [sub_sub_sub_cancel_right,← sum_sub_distrib] at hh
  unfold boxCross
  simp_rw [sub_mul]
  exact hh.trans_eq (by ring)


end
end Sixteen.Front.Angles

end

section
-- ShellCost
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}
open CMGold.BoxGrid
variable {P D i Q : ℕ} {c : ℤ} {h : Fr K} {κ : ℝ}

omit [IsTotallyComplex K] in
lemma cross_abs (hd : d ≠ 0) (χ : QChar d) (κ : ℝ) (I : Ideal (𝓞 K)) :
    ‖boxCross κ χ I‖ ≤ vm I + |κ| := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vm_nonneg I)]
    exact mul_le_of_le_one_right (vm_nonneg _) (norm_qCharEval_le_one hd _ _)
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]
  rw [norm_zero]; exact abs_nonneg _

lemma ball_cost (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (κ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
      (∑ I ∈ idealBall K X, ‖boxCross κ χ I‖) ≤ C*X := by
  obtain ⟨G,hG,hg⟩ := card_idealBall_le K
  refine ⟨2+G*|κ|,by have : 0 ≤ G*|κ| := by positivity
                     linarith,?_⟩
  filter_upwards [untwisted K zero_lt_one] with X hm d hd χ
  refine (sum_le_sum fun I _ => cross_abs hd χ κ I).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [(abs_le.mp hm).2,mul_le_mul_of_nonneg_right (hg X) (abs_nonneg κ)]

lemma shell_cost (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (κ : ℝ) (D : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ {P : ℕ}, 1 ≤ P →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
      (∑ i ∈ range (D*P), ∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) ≤ C * (X:ℝ)^deg K := by
  obtain ⟨G,hG,hg⟩ := ball_cost K κ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨G*(D+1:ℝ)^deg K,one_le_mul_of_one_le_of_one_le hG
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))),?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with X hx hn P hp d hd χ
  rw [← shell_sum X P D (fun I => ‖boxCross κ χ I‖),mul_assoc G]
  have h₁ := hN _ (hn.trans (cut_ge K hx P (D*P))) hd χ
  refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_left (cut_le K hp X le_rfl)
    (zero_le_one.trans hG)))
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => norm_nonneg _)


end
end Sixteen.Front.Angles

end

section
-- FixedShell
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}
open CMGold.BoxGrid
variable {P D i Q : ℕ} {c : ℤ} {h : Fr K} {κ : ℝ}

lemma fixed_shell (hδ : 0 < δ) (hu : δ ≤ 1/2) (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) (hd : d ≠ 0) (χ : QChar d)
    (D P : ℕ) (hP : 1 ≤ P) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m ∈ freqBox (DIdx K) (P^2), ModeCompat χ m →
      ∀ i < D*P, ‖∑ I ∈ shell K X P i,
        boxCross (dedekindZeta_residue K)⁻¹ χ I * mode χ m (emb (gen I))‖ ≤
          2 * (ε*((D+1:ℝ)^deg K * (X:ℝ)^deg K)) := by
  refine (eventually_all_finset _).mpr fun m hm => ?_
  by_cases hmc : ModeCompat χ m
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (fixed_mode hδ hu hC hl hd hmc he)
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with X hx hn _ i hi
    have hend (j) (hj : j ≤ D*P) :
        ‖∑ I ∈ idealBall K (BoxGrid.cut K X P j),
          boxCross (dedekindZeta_residue K)⁻¹ χ I * mode χ m (emb (gen I))‖ ≤
          ε*((D+1:ℝ)^deg K * (X:ℝ)^deg K) :=
      (hN _ (hn.trans (cut_ge K hx P j))).trans
        (mul_le_mul_of_nonneg_left (cut_le K hP X hj) he.le)
    rw [shell, sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.le_succ i))),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hend _ hi) (hend _ hi.le))
  exact Eventually.of_forall fun _ h => (hmc h).elim



/- Polynomial estimate from Goldbach community AntCycloOddPrimePidMitsuiTernary.BoxShell, Apache-2.0. -/
lemma poly_bound {ι μ : Type} (T : Finset ι) (U : Finset μ) (g f : ι → ℂ)
    (a : μ → ℂ) (w : μ → ι → ℂ) {E H : ℝ}
    (hf : ∀ I ∈ T, ‖f I - ∑ m ∈ U, a m * w m I‖ ≤ E)
    (hw : ∀ m ∈ U, ‖a m * ∑ I ∈ T, g I * w m I‖ ≤ H) :
    ‖∑ I ∈ T, g I * f I‖ ≤ (∑ I ∈ T, ‖g I‖) * E + (U.card : ℝ) * H := by
  refine (norm_le_norm_sub_add _ (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I)).trans ?_
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro I hI
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf I hI) (norm_nonneg _)
  · have he : (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I) =
        ∑ m ∈ U, a m * ∑ I ∈ T, g I * w m I := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    exact (norm_sum_le_of_le U (n := fun _ => H) hw).trans (by simp)

end
end Sixteen.Front.Angles

end

section
-- FixedBox
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}
open CMGold.BoxGrid
variable {P D i Q : ℕ} {c : ℤ} {h : Fr K} {κ : ℝ}

lemma buy {A G : ℝ} (ha : 1 ≤ A) (hg : 1 ≤ G) (Q : ℕ) (he : 0 < ε) :
    ∃ P : ℕ, 1 ≤ P ∧ G*(A*(Q+1:ℝ)/P) ≤ ε/2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (G*(A*(Q+1:ℝ))/(ε/2))
  have hn₀ : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n,Nat.cast_pos.mp hn₀,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hn₀,mul_comm (ε/2)]
  exact ((div_lt_iff₀ (half_pos he)).mp hn).le

lemma pay {A : ℝ} (ha : 1 ≤ A) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ A * η ≤ ε/2 := by
  have h := zero_lt_one.trans_le ha
  exact ⟨ε/2/A,by positivity,le_of_eq (by field_simp)⟩

/- The shell expansion adapts the BoxShell proof to a fixed number
   of modes. Goldbach community proof c16c29f203, Apache-2.0. -/
set_option maxHeartbeats 600000 in
theorem fixed_box (hδ : 0 < δ) (hu : δ ≤ 1/2) (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) (hd : d ≠ 0) (χ : QChar d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (Q : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : Fr K, CMGold.near Q X h →
      ‖boxCharError c X h (dedekindZeta_residue K)⁻¹ χ‖ ≤ ε * (X:ℝ)^deg K := by
  let κ := (dedekindZeta_residue K)⁻¹
  obtain ⟨D,hD⟩ := exists_nat_gt (|(c:ℝ)| + geoConst K)
  obtain ⟨A,hA,ha⟩ := shell_approx K c D
  obtain ⟨G,hG,hg⟩ := shell_cost K κ D
  obtain ⟨P,hP,hq⟩ := buy hA hG Q he
  let E := A * (Q+1:ℝ) / P
  let R := (D+1:ℝ)^deg K
  let U := freqBox (DIdx K) (P^2)
  let T := (D:ℝ)*P*U.card*A*2*R
  have hR : 0 ≤ R := by unfold R; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  obtain ⟨η,hη,hpaid⟩ := pay (le_add_of_nonneg_left hT) he
  filter_upwards [fixed_shell hδ hu hC hl hd χ D P hP hη,hg,eventually_gt_atTop 0]
    with X hf hcost hx h hh
  let H := 2 * (η*(R*(X:ℝ)^deg K))
  have hH : 0 ≤ H := by unfold H; positivity
  rw [boxCharError_ideal_sum hx h κ χ (fun _ hy => box_mem_shells hx hP hc hD.le hy)
      (fun _ hI => (mem_idealBall.mp (mem_sdiff.mp hI).1).1),shell_sum]
  calc
    _ ≤ ∑ i ∈ range (D*P),
        ((∑ I ∈ shell K X P i, ‖boxCross κ χ I‖) * E + (U.card:ℝ) * (A * H)) := by
      apply norm_sum_le_of_le
      intro i hi
      have hi' := mem_range.mp hi
      obtain ⟨a,ha₁,ha₂,haf⟩ := ha hx hP hh hd χ i hi'
      refine poly_bound _ U (boxCross κ χ)
        (fun I => boxProfile c X h χ (boxRadius X I) (emb (gen I))) a
        (fun m I => mode χ m (emb (gen I))) haf ?_
      intro m hmem
      by_cases hmc : ModeCompat χ m
      · rw [norm_mul]
        exact mul_le_mul (ha₁ _) (hf m hmem hmc i hi') (norm_nonneg _) (by positivity)
      rw [ha₂ m hmc,zero_mul,norm_zero]
      positivity
    _ ≤ (G*E + T*η) * (X:ℝ)^deg K := by
      rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_right (hcost hP hd χ) hE) le_rfl).trans_eq ?_
      unfold H T
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      change G * E ≤ ε/2 at hq
      linarith only [hq,hpaid,hη]


end
end Sixteen.Front.Angles

end

section
-- SingleClass
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}
open CMGold.BoxGrid
variable {P D i Q : ℕ} {c : ℤ} {h : Fr K} {κ : ℝ}
variable {b : 𝓞 K}
open scoped ComplexConjugate

def windowWeight (K : Type) [Field K] [NumberField K] (d b : 𝓞 K)
    (w : 𝓞 K → ℝ) (x : 𝓞 K) :=
  if qModMk d x = qModMk d b then (qTotient d : ℝ) * w x else 0

def total (K : Type) [Field K] [NumberField K] (d b : 𝓞 K)
    (w : 𝓞 K → ℝ) (c : ℤ) (X : ℕ) (h : Fr K) :=
  ∑ x ∈ box K c X, (windowWeight K d b w x : ℂ) * boxKernel c X h x

omit [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K] in
lemma fourier_rule (hd : d ≠ 0) (hb : IsCoprime b d) [Fintype (QChar d)]
    (c : ℤ) (X : ℕ) (h : Fr K) (κ : ℝ) :
    total K d b wt c X h - (κ:ℂ)*uSum c X h =
      ∑ χ : QChar d, conj (qCharEval χ b) * boxCharError c X h κ χ := by
  simp only [boxCharError,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true,qCharEval_one_apply,ite_eq_left hb,map_one,one_mul]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ χ : QChar d, conj (qCharEval χ b) *
      (↑(wt x) * qCharEval χ x * boxKernel c X h x)) =
      (∑ χ : QChar d, conj (qCharEval χ b) * qCharEval χ x) * (wt x:ℂ) *
        boxKernel c X h x from by
          rw [sum_mul,sum_mul]; exact sum_congr rfl fun _ _ => by ring]
  rw [sum_qChar_eval_orthog hd hb,windowWeight]
  split <;> simp

lemma class_error (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (Q : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : Fr K, CMGold.near Q X h →
      ‖total K d b wt c X h - (((dedekindZeta_residue K)⁻¹:ℝ):ℂ)*uSum c X h‖ ≤
        ε * (X:ℝ)^deg K := by
  let _ := fintypeQChar hd
  have hq : 0 < (qTotient d : ℝ) := Nat.cast_pos.mpr (qTotient_pos hd)
  obtain ⟨δ,A,k,hδ,hδ',hA,hk,hg⟩ := grid_bound K
  obtain ⟨C,hC,hl⟩ := lattice_bound_of_grid hδ hδ' hA hg
  have hu (χ : QChar d) := fixed_box (half_pos hδ) (by linarith) hC hl hd χ hc Q
    (div_pos he hq)
  filter_upwards [eventually_all.mpr hu] with X hf h hh
  rw [fourier_rule hd hb]
  refine (norm_sum_le _ _).trans ?_
  have hu' (χ : QChar d) :
      ‖conj (qCharEval χ b) * boxCharError c X h (dedekindZeta_residue K)⁻¹ χ‖ ≤
      (ε / qTotient d) * (X:ℝ)^deg K := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd _ _)).trans (hf χ h hh)
  refine (sum_le_sum fun χ _ => hu' χ).trans_eq ?_
  rw [sum_const,card_univ,card_qChar_eq_qTotient hd,nsmul_eq_mul]
  field_simp


end
end Sixteen.Front.Angles

end

section
-- PoweredClass
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K]
  {δ C L ε : ℝ} {k X : ℕ} {d : 𝓞 K} {χ : QChar d} {ψ : Arch K → ℂ}
open CMGold.BoxGrid
variable {P D i Q : ℕ} {c : ℤ} {h : Fr K} {κ : ℝ}
variable {b : 𝓞 K}
open scoped ComplexConjugate

omit [NumberField K] [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K] in
lemma pwt_nonneg (x : 𝓞 K) : 0 ≤ pwt x := by
  unfold pwt; split; exact log_natCast_nonneg _; exact le_rfl

omit [IsPrincipalIdealRing (𝓞 K)] [IsTotallyComplex K] in
lemma prime_below (x : 𝓞 K) : pwt x ≤ wt x := by
  by_cases hx : Prime x
  · exact (pwt_eq_wt_of_prime hx).le
  rw [pwt,ite_eq_right hx]
  exact vm_nonneg _

lemma zero_error (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (c : ℤ) (X : ℕ) :
    ‖pSum (K:=K) c X 0 - vSum (K:=K) c X 0‖ =
      ∑ x ∈ box K c X, (wt x - pwt x) * bump c X x := by
  have he (x : 𝓞 K) : 0 ≤ (wt x - pwt x) * bump c X x :=
    mul_nonneg (sub_nonneg.mpr (prime_below x)) (bump_nonneg _ _ _)
  rw [norm_sub_rev]
  simp only [pSum,vSum,expSum,wave_zero_left,mul_one,← Complex.ofReal_sum,
    ← Complex.ofReal_sub,Complex.norm_real,← sum_sub_distrib,← sub_mul]
  exact Real.norm_of_nonneg (sum_nonneg fun x _ => he x)

lemma lift_error (d b : 𝓞 K) (c : ℤ) (X : ℕ) (h : Fr K) :
    ‖total K d b pwt c X h - total K d b wt c X h‖ ≤
      (qTotient d:ℝ) * ‖pSum (K:=K) c X 0 - vSum (K:=K) c X 0‖ := by
  rw [norm_sub_rev,total,total,← sum_sub_distrib,zero_error,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,boxKernel,norm_mul,
    norm_wave,mul_one,Complex.norm_real,Real.norm_of_nonneg (bump_nonneg _ _ _)]
  unfold windowWeight
  split
  · rw [← mul_sub,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (prime_below x))),mul_assoc]
  rw [sub_self,norm_zero,zero_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sub_nonneg.mpr (prime_below x))
    (bump_nonneg _ _ _))

lemma primes_class (hd : d ≠ 0) (hb : IsCoprime b d)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (Q : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : Fr K, CMGold.near Q X h →
      ‖total K d b pwt c X h - (((dedekindZeta_residue K)⁻¹:ℝ):ℂ)*uSum c X h‖ ≤
        ε * (X:ℝ)^deg K := by
  have he' := half_pos he
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [class_error hd hb hc Q he',prime_power_estimate
    (by linarith : geoConst K < |(c:ℝ)|) 1,
    hl.eventually (eventually_ge_atTop (qTotient d / (ε/2))),hl.eventually (eventually_gt_atTop 0)]
      with X ha hx hq hu h hh
  change 0 < log (X:ℝ) at hu
  change (qTotient d:ℝ)/(ε/2) ≤ log (X:ℝ) at hq
  have hy : (qTotient d:ℝ) * skipBound K 1 X ≤ ε/2 * (X:ℝ)^deg K := by
    rw [skipBound,pow_one,← mul_div_assoc,div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he').mp hq)
      (show 0 ≤ (X:ℝ)^deg K by positivity)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (total K d b wt c X h) _).trans ?_
  exact (add_le_add ((lift_error d b c X h).trans
    ((mul_le_mul_of_nonneg_left (hx 0) (Nat.cast_nonneg _)).trans hy)) (ha h hh)).trans_eq (by ring)


end
end Sixteen.Front.Angles

end

section
-- CubeTone
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Angles
noncomputable section

variable {n N P M B D X Q : ℕ} {h : Fr K} {ξ : Freq} {x z b d : O} {c : ℤ} {t r ε a : ℝ}
open scoped ComplexConjugate

lemma tone_exists (ξ : Freq) (hξ : ∀ x, ‖ξ x‖ = 1) : ∃ h : Fr K, ∀ x, CMGold.wave h x = ξ x := by
  have hv (x : O) : ∃ t : AddCircle (1:ℝ), (AddCircle.toCircle t:ℂ) = ξ x := by
    let v : Circle := ⟨ξ x, by change ξ x ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using hξ x⟩
    obtain ⟨u,hu⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective v
    rw [AddCircle.homeomorphCircle_apply] at hu
    exact ⟨u,congrArg (fun w : Circle => (w:ℂ)) hu⟩
  choose f hf using hv
  have inj : Function.Injective (fun t : AddCircle (1:ℝ) => (AddCircle.toCircle t:ℂ)) :=
    Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have hz : f 0 = 0 := by apply inj; simp [hf]
  have ha (x y : O) : f (x+y) = f x + f y := by
    apply inj
    simp only [AddCircle.toCircle_add,Circle.coe_mul,hf,AddChar.map_add_eq_mul]
  exact ⟨⟨⟨f,hz⟩,ha⟩,hf⟩

def pulse (n : ℕ) (ξ : Freq) := 𝔼 x ∈ cubeBase n, ξ x

lemma pulse_le (n : ℕ) (ξ : Freq) (hξ : ∀ x, ‖ξ x‖ = 1) : ‖pulse n ξ‖ ≤ 1 := by
  rcases (cubeBase n).eq_empty_or_nonempty with h|h
  · simp [pulse,h]
  exact (RCLike.norm_expect_le (K:=ℂ) (s:=cubeBase n) (f:=fun x => ξ x)).trans (expect_le h fun _ _ => (hξ _).le)

lemma pulse_shift (hn : 0 < n) (ξ : Freq) (hξ : ∀ x, ‖ξ x‖ = 1) {v : O} (hv : ht v ≤ 1) :
    ‖pulse n ξ‖ * ‖ξ v - 1‖ ≤ 64 / n := by
  have hv' : ht v ≤ ((1:ℕ):ℝ) := by simpa
  have hh := translate_sum (n:=n) ξ (fun x => (hξ x).le) hv'
  simp only [AddChar.map_add_eq_mul,← sum_mul,← mul_sub_one,norm_mul] at hh
  have he : pulse n ξ = (∑ x ∈ cubeBase n, ξ x)/(n:ℂ)^8 := by
    rw [pulse,expect_eq_sum_div_card,cube_card,Nat.cast_pow]
  rw [he,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div]
  refine le_trans (b:=2 * cubeLoss n 1) ?_ ?_
  · rw [cubeLoss,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  have hg := mul_le_mul_of_nonneg_left (cubeLoss_le n 1 hn) (by norm_num : (0:ℝ) ≤ 2)
  push_cast at hg
  exact hg.trans_eq (by ring)


end
end Sixteen.Front.Angles

end

section
-- Unbump
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}

lemma vanishing (x : O) : Tendsto (fun X : ℕ => (bump 0 X x : ℂ)) atTop (nhds 1) := by
  have hm := (tendsto_const_nhds (x := ht x)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub hm)
  simpa [bump,center,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp he

set_option maxHeartbeats 600000 in
lemma raw_sq (hm : 1 ≤ M) (hht : ht (1 : O) ≤ M) (hP : 1 ≤ P)
    (hrow : ∀ y ∈ cube K Y, ∑ z ∈ cube K Y, Slice.loss t M P (y - z) ≤ R) (a b : O → ℂ) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y, a m * b y * CMGold.wave t (m * y)‖ ^ 2 ≤
      (∑ m ∈ cube K M, ‖a m‖ ^ 2) *
        (2 * ((∑ y ∈ cube K Y, ‖b y‖ ^ 2) * (corrConst K 1 * (M : ℝ) ^ deg K * R))) := by
  let f (X : ℕ) := ∑ m ∈ cube K M, ∑ y ∈ cube K Y,
    a m * b y * (bump 0 X (m * y) : ℂ) * CMGold.wave t (m * y)
  have h : Tendsto f atTop (nhds (∑ m ∈ cube K M, ∑ y ∈ cube K Y,
      a m * b y * CMGold.wave t (m * y))) := by
    refine tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun y _ => ?_
    simpa only [mul_one] using ((tendsto_const_nhds (x:=a m * b y)).mul
      (vanishing (m*y))).mul (tendsto_const_nhds (x:=CMGold.wave t (m*y)))
  apply le_of_tendsto (h.norm.pow 2)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (M*Y)] with X hX hxy
  exact bilinear_sq hX hm hht (by rwa [one_mul]) hP 0 t a b hrow

end
end Sixteen.Front.Arcs

end

section
-- BareMinor
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}

lemma degree : deg K = 8 := by
  let : IsCyclotomicExtension {16} ℚ K := CyclotomicField.isCyclotomicExtension 16 ℚ
  rw [deg_eq,IsCyclotomicExtension.Rat.finrank 16 K]
  decide

def cost := (9:ℝ)^8 * 2 * 9^8 * corrConst K 1 * (1+9^8)

lemma sq_coefficient (hm : 1 ≤ M) (h : ∀ x ∈ cube K M, ‖a x‖ ≤ Z) :
    ∑ x ∈ cube K M, ‖a x‖^2 ≤ 9^8*(M:ℝ)^8 * Z^2 := by
  apply (sum_le_card_nsmul _ _ _ fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2).trans
  rw [nsmul_eq_mul]
  have hh := card_cube_le_four K hm (show M ≤ 4*M by omega)
  rw [degree] at hh
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

set_option maxHeartbeats 800000 in
lemma minor (hX : 0 < X) (hP : 1 ≤ P) (hP' : 9^8 ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ 20 ≤ Q) (htn : ¬ major Q X t) (hht : ht (1:O) ≤ M)
    (hz : 0 < Z) (hZ : cost * Z^6 ≤ P) (ha : ∀ x ∈ cube K M, ‖a x‖ ≤ Z)
    (hb : ∀ y ∈ cube K Y, ‖b y‖ ≤ Z) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y, a m * b y * CMGold.wave t (m * y)‖ ≤
      ((M:ℝ)*Y)^8 / Z := by
  have hp : 0 < P := by linarith
  have hm : 1 ≤ M := by exact_mod_cast (show (1:ℝ) ≤ M by linarith only [one_le_pow₀ hP (n:=5),hM])
  have hy : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
  have h₀ := raw_sq hm hht hP
    (fun _ hy => row_minor hX hP (by rwa [degree]) hM hY hlen (by rwa [degree]) htn hy) a b
  rw [degree] at h₀
  have hpos := corrConst_pos K 1
  apply le_of_sq_le_sq _ (by positivity)
  refine h₀.trans ((mul_le_mul (sq_coefficient hm ha) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sq_coefficient hy hb) (by positivity)) (by norm_num))
    (by positivity) (by positivity)).trans ?_)
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  convert mul_le_mul_of_nonneg_left hZ (show 0 ≤ (((M:ℝ)*Y)^8)^2 by positivity) using 1 <;>
    simp only [cost] <;> field_simp <;> ring

end
end Sixteen.Front.Arcs

end

section
-- Resonance
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}

def sound (t : Fr K) : Freq := ⟨CMGold.wave t, wave_zero t, wave_add t⟩

def modulus (ρ : Freq) : Ideal O :=
  { carrier := {x | ∀ y, ρ (x*y) = 1}, add_mem' := by
      intro x z hx hz y
      rw [add_mul,AddChar.map_add_eq_mul,hx,hz,mul_one]
    zero_mem' := by intro y; simp
    smul_mem' := by
      intro r x hx y
      rw [smul_eq_mul,mul_comm r,mul_assoc]
      exact hx _ }

lemma period_modulus (ρ : Freq) : Period (modulus ρ) ρ := by
  intro x y h
  have hp : ρ (x-y) = 1 := by simpa only [mul_one] using (show ∀ t, ρ ((x-y)*t) = 1 from h) 1
  calc ρ x = ρ (x-y+y) := by simp
       _ = ρ y := by rw [AddChar.map_add_eq_mul,hp,one_mul]

lemma divides (h : Period I ρ) : modulus ρ ∣ I := by
  refine Ideal.dvd_iff_le.mpr fun x hx y => ?_
  exact (h _ 0 (by simpa using I.mul_mem_right y hx)).trans (by simp)

lemma primitive (h : FinitePhase Q ρ) : modulus ρ ≠ 0 ∧ (modulus ρ).absNorm ≤ Q := by
  obtain ⟨I,hI,hQ,hp⟩ := h
  exact ⟨ne_zero_of_dvd_ne_zero hI (divides hp),(absNorm_le_of_dvd hI (divides hp)).trans hQ⟩

lemma rational (h : 0 < addOrderOf r) (h' : addOrderOf r ≤ Q) :
    FinitePhase (Q^8) (sound r) := by
  let n := addOrderOf r
  have hn : (n:O) ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨spanI (n:O),spanI_eq_zero.not.mpr hn,?_,?_⟩
  · rw [absNorm_spanI,nrm_natCast,degree]
    exact Nat.pow_le_pow_left h' _
  intro x y hx
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
  change CMGold.wave r x = CMGold.wave r y
  conv_lhs => rw [sub_eq_iff_eq_add.mp ha, wave_add,←nsmul_eq_mul,wave_nsmul,←wave_nsmul_left,
    show n • r = 0 from addOrderOf_nsmul_eq_zero _,wave_zero_left,one_mul]

end
end Sixteen.Front.Arcs

end

section
-- Cold
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}

structure Calm (ξ ρ : Freq) (Z : ℝ) : Prop where
  unit : ∀ x, ‖(ξ/ρ) x‖ = 1
  lipschitz : ∀ x y, ‖(ξ/ρ) x - (ξ/ρ) y‖ ≤ Z * ht (x-y)

lemma Calm.variation (h : Calm ξ ρ Z) (hr : ‖ρ x‖ = 1) (y : O) :
    ‖ξ x - ρ x * (ξ/ρ) y‖ ≤ Z * ht (x-y) := by
  have h₁ : ρ x ≠ 0 := norm_ne_zero_iff.mp (by rw [hr];norm_num)
  convert h.lipschitz x y using 1
  conv_rhs => rw [← one_mul ‖_‖,←hr,←norm_mul,mul_sub,AddChar.div_apply',mul_div_cancel₀ _ h₁]

lemma Calm.localize (h : Calm ξ ρ Z) (hr : ∀ x, ‖ρ x‖ = 1) (hz : 0 ≤ Z) (hH : Z*H ≤ ε) :
    Local H ξ ρ ε := by
  intro x hx
  have he := h.variation (hr x) 0
  rw [AddChar.map_zero_eq_one, mul_one, sub_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hx hz).trans hH)

lemma sound_div (t r : Fr K) : sound t / sound r = sound (t-r) := by
  ext x
  rw [AddChar.div_apply']
  change CMGold.wave t x / CMGold.wave r x = CMGold.wave (t-r) x
  rw [wave_sub_left,div_eq_mul_inv,Complex.star_def, Complex.inv_eq_conj (norm_wave r x)]

lemma calm (h : width (t-r) ≤ Z) : Calm (sound t) (sound r) (64*Z) := by
  constructor
  · intro x
    rw [sound_div]
    exact norm_wave _ _
  intro x y
  rw [sound_div]
  have hh := (norm_fr_apply_le (t-r) (x-y)).trans (mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg _) (ht_nonneg _)))
  rw [degree] at hh
  refine (norm_wave_sub_le (t-r) x y).trans ?_
  calc
    _ ≤ 2*4*((8:ℕ)*ht (x-y)*Z) := mul_le_mul
      (mul_le_mul_of_nonneg_left pi_le_four (by norm_num)) hh (norm_nonneg _) (by norm_num)
    _ = _ := by push_cast; ring

end
end Sixteen.Front.Arcs

end
