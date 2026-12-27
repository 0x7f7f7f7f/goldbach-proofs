import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup034
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup049

-- SPDX-License-Identifier: Apache-2.0

section
-- FullCost
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}
variable {Y X P T ε : ℝ} {I S r ℓ E U : ℕ}

def SmallPart (n : ℕ) [Fintype (Γ n)] (A J : Row) (c : O) (d : ℕ) (L : ℝ)
    (F D : Γ n → ℂ) (ε : ℝ) :=
  ∀ a : Row → ℝ, Band A d (L^32) a → Centered A d L (blend A a ram) →
    ‖form (tiled A J (blend A a ram) c) F D‖ ≤ ε

def LargePart (n : ℕ) [Fintype (Γ n)] (A J : Row) (c : O) (d Q : ℕ) (L : ℝ)
    (F D : Γ n → ℂ) (ε : ℝ) :=
  ∀ a : Row → ℝ, Band A Q (L^32) a → Extinct A d a →
    ‖form (tiled A J (blend A a ram) c) F D‖ ≤ ε

lemma large_nil (h : Q ≤ d) (hε : 0 ≤ ε) : LargePart n A J c d Q L F D ε := by
  intro a hB hA
  have he (e : Row) : blend A a ram e = 0 := by
    refine sum_eq_zero fun u hu => ?_
    by_cases hz : a u = 0
    · rw [hz,zero_mul]
    exact (hz (hA u hu ((hB.level _ hu hz).trans h))).elim
  simp [form,tiled,weight,he,hε]

lemma joined (ha : RangeInfo A L) (hd : 1 ≤ d) (hE : 1 ≤ E) (hU : 1 ≤ U)
    (h : SmallPart n A J c d L F D X) (h' : LargePart n A J c d (E*U) L F D Y) :
    ‖form (tiled A J (selCentered A E U) c) F D‖ ≤ X+Y := by
  obtain ⟨a,ha⟩ := expansion_exists ha hE hU
  rw [tiled_split ha J d]
  refine (norm_add_le _ _).trans (add_le_add (h _ ?_ (ha.project hd))
    (h' _ (outer_band ha.coeff (by positivity) d) (outer_zero _ _ _)))
  exact ha.coeff.restrict (by positivity) _

set_option maxHeartbeats 500000 in
lemma Range.large_part (h : Range A J L Y j m ℓ) (hp : Padded n B k c Y)
    (hc : Census C) (hC : 0 ≤ C) (hr : 1 ≤ R) (hQ : Q ≤ exp Y)
    (hT : 0 < T) (hi : geoConst K * I ≤ S) (hs : 32*(S:ℝ) ≤ n)
    (he : exp (r*(2:ℝ)^m) < (I:ℝ)^8) (hb : 0 < B)
    (hm : 0 < M) (hL : LevelBound A H d Q s t M)
    (hF : ∀ x, F x ≠ 0 → Inner n B k x)
    (hX : 0 ≤ X) (hP : 0 < P) (hR : (L^64*17^j*R^r)^2 ≤ X*P)
    (hf : Bounded F Z) (hd : Bounded D Z) (hz : 0 ≤ Z)
    (hbudget : (spectralError n H B k Q j L (screenFee C Y R m r) M / 2 + P)*
      (sqVol F+sqVol D) + X*(shed s F + shed t D) +
      truncLoss n T L r * (L^64 * 17^j * Z^2) ≤ ε) :
    LargePart n A J c d Q L F D ε := by
  obtain ⟨f,hs,hE,h₁⟩ := h.pick hp hc hC hr hT hi hs he
  exact fun _ hh he => (outside_cost h.large hh he hm hL (h.used_small hQ) hs hb hF hE h₁
    (h.few hp) hX hP hR hf hd hz).trans hbudget

end
end Sixteen.Front.High

end

section
-- FullCross
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}
variable {Y X P T ε : ℝ} {I S r ℓ E U : ℕ}

open Matrix

set_option maxHeartbeats 500000 in
theorem small_part {N V q B' W l e H₀ k₀ M₀ : ℕ} [Fintype (Γ N)] [Fintype (Γ V)]
    {z : O} {τ m' r' u δ t' C' D' η ε' R₁ R₂ E₁ E₂ : ℝ}
    {P₁ : Matrix (Γ N) (Γ N) ℂ} {P₂ : Matrix (Γ V) (Γ V) ℂ}
    (hr : Regime n A J d (2*(e+1)) k₀ H₀ B' M₀ L ε' m')
    (hz : z ≠ 0) (hτ : 18*log (1+geoConst K*((V:ℝ)+N)) ≤ τ)
    (hl : (geoConst K * (4*W))^8 ≤ 2^l)
    (hq : 1 ≤ q) (hp : Compression P₁ u) (hh : Compression P₂ r')
    (hδ : 0 ≤ δ) (ht : 0 < t') (hc : (Fintype.card (Γ N):ℝ)*t' + u*L^67 ≤ δ^2)
    (hsize : ∀ p ∈ A, Ideal.absNorm p < H₀^8) (hj : Few A n c j)
    (hC : 0 ≤ C') (hD : 0 < D') (hη : 0 ≤ η) (hR : (L^64 * 17^j)^2 ≤ C'*D')
    (hf : Routed F W z P₁ τ η R₁ E₁ Z) (hh' : Routed D W z P₂ τ η R₂ E₂ Z)
    (hK : 0 ≤ ε) (hbudget : (δ/2+D'+C'*η)*(E₁+E₂)+C'*(R₁+R₂) +
      Fintype.card (Γ n) * fracError (Γ V) (Γ N) n (2*W) r' L e k₀ q ε' m' t' l *
        (Z^2 * (L^64 * 17^j)) ≤ ε) :
    SmallPart n A J c d L F D ε :=
  fun _ h₁ h₂ => hr.routed hz hτ hl hq h₁ h₂ hp hh hδ ht hc hsize hj hC hD hη hR
    hf hh' hK hbudget

end
end Sixteen.Front.High

end

section
-- Slopes
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch
variable {a b w δ γ T r s t p q u v x y : ℝ}

def gain (w a : ℝ) := 24/100*w+52/100*a+1/1000

def crossFee (D E F G w a : ℝ) :=
  D*(max 0 (E-F*w)+1/10000)^3 + G*(gain w a)^3

variable {D E F G : ℝ}

theorem cross_chord (hD : 0 ≤ D) (hG : 0 ≤ G)
    (ha : 0 ≤ p) (hb : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : w = (1-t)*u+t*v) (he : a = (1-t)*p+t*q)
    (h₁ : crossFee D E F G u p + 1/2000 ≤ p)
    (h₂ : crossFee D E F G v q + 1/2000 ≤ q) :
    crossFee D E F G w a + 1/2000 ≤ a := by
  let f (x : ℝ) := max 0 (E-F*x)+1/10000
  have hn x : 0 ≤ f x := by unfold f; positivity
  have h : f w ≤ (1-t)*f u+t*f v := by
    have h₁ : 0 ≤ (1-t)*max 0 (E-F*u)+t*max 0 (E-F*v) := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (le_max_left _ _))
        (mul_nonneg ht (le_max_left _ _))
    have h₂ : E-F*w ≤ (1-t)*max 0 (E-F*u)+t*max 0 (E-F*v) := by
      rw [hw,show E-F*((1-t)*u+t*v) = (1-t)*(E-F*u)+t*(E-F*v) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
    unfold f
    linarith only [max_le h₁ h₂]
  have h₃ := (pow_le_pow_left₀ (hn w) h 3).trans (cube_chord (hn u) (hn v) ht ht')
  have h₄ := cube_chord (show 0 ≤ gain u p by unfold gain; positivity)
    (show 0 ≤ gain v q by unfold gain; positivity) ht ht'
  rw [show (1-t)*gain u p+t*gain v q = gain w a by rw [hw,he]; unfold gain; ring] at h₄
  change D*(f w)^3+G*(gain w a)^3+1/2000 ≤ a
  change D*(f u)^3+G*(gain u p)^3+1/2000 ≤ p at h₁
  change D*(f v)^3+G*(gain v q)^3+1/2000 ≤ q at h₂
  linarith only [he,mul_le_mul_of_nonneg_left h₃ hD,mul_le_mul_of_nonneg_left h₄ hG,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left h₂ ht]

lemma between (hu : u ≤ w) (hv : w ≤ v) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ w = (1-t)*u+t*v := by
  rcases (hu.trans hv).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  let t := (w-u)/(v-u)
  have he : t*(v-u) = w-u := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  exact ⟨t,div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le),
    (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith only [hv]),by linarith only [he]⟩

end
end Sixteen.Front.High

end

section
-- Trapezium
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch
variable {a b w δ γ T r s t p q u v x y : ℝ}

def bandEnd (D E F G w : ℝ) :=
  crossFee D E F G w (w-336/1000) + 1/2000 ≤ w-336/1000 ∧
  crossFee D E F G w (336/1000) + 1/2000 ≤ 336/1000

theorem cross_band {D E F G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hu : 336/1000 ≤ u) (hu' : u ≤ w) (hv : w ≤ v)
    (h₁ : bandEnd D E F G u) (h₂ : bandEnd D E F G v)
    (ha : w-336/1000 ≤ a) (ha' : a ≤ 336/1000) :
    crossFee D E F G w a + 1/2000 ≤ a := by
  obtain ⟨t,ht,ht',he⟩ := between hu' hv
  have hd : 0 ≤ v := by linarith only [hu,hu',hv]
  have hc : 0 ≤ u := by linarith only [hu]
  have h : bandEnd D E F G w :=
    ⟨cross_chord hD hG (sub_nonneg.mpr hu) (sub_nonneg.mpr (hu.trans (hu'.trans hv)))
      hc hd ht ht' he (by linarith only [he]) h₁.1 h₂.1,
     cross_chord hD hG (by norm_num) (by norm_num) hc hd ht ht' he
      (by ring) h₁.2 h₂.2⟩
  obtain ⟨r,hr,hr',he⟩ := between ha ha'
  exact cross_chord hD hG (sub_nonneg.mpr (hu.trans hu')) (by norm_num)
    (hc.trans hu') (hc.trans hu') hr hr' (by ring) he h.1 h.2

theorem cross_route (hd : 0 < δ) (hd' : δ ≤ 1/10000)
    (hw : 495/1000 ≤ w) (ha : w-336/1000 ≤ a) (ha' : a ≤ 336/1000) :
    ∃ J b, Route δ w J b ∧ b+J*(gain w a)^3+1/2000 ≤ a := by
  rcases le_total w (611/1000) with h|h
  · have h₁ : bandEnd 4 (3/2) (5/2) 10 (495/1000) := by norm_num [bandEnd,crossFee,gain,max_def]
    have h₂ : bandEnd 4 (3/2) (5/2) 10 (611/1000) := by norm_num [bandEnd,crossFee,gain,max_def]
    refine ⟨_,_,Route.mid,le_trans ?_
      (cross_band (by norm_num) (by norm_num) (by norm_num) hw h h₁ h₂ ha ha')⟩
    rw [crossFee,show (3-5*w)/2 = 3/2-5/2*w by ring]
    push_cast
    gcongr
  have h₁ : bandEnd 1 3 4 4 (611/1000) := by norm_num [bandEnd,crossFee,gain,max_def]
  have h₂ : bandEnd 1 3 4 4 (672/1000) := by norm_num [bandEnd,crossFee,gain,max_def]
  refine ⟨_,_,Route.corner,le_trans ?_
    (cross_band (by norm_num) (by norm_num) (by norm_num) h
      (by linarith only [ha,ha']) h₁ h₂ ha ha')⟩
  rw [crossFee,one_mul]
  push_cast
  gcongr

end
end Sixteen.Front.High

end

section
-- Powers
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

def pwr (T a : ℝ) := exp (8*T*a)

lemma pwr_pos (T a : ℝ) : 0 < pwr T a := exp_pos _

lemma pwr_mono (ht : 0 ≤ T) (h : a ≤ b) : pwr T a ≤ pwr T b :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

lemma pwr_ex (h : pwr T a ≤ pwr T b) (ht : 0 < T) : a ≤ b :=
  le_of_mul_le_mul_left (exp_le_exp.mp h) (by positivity : 0 < 8*T)

lemma pwr_mul (T a b : ℝ) : pwr T a * pwr T b = pwr T (a+b) := by
  rw [pwr,pwr,pwr,← exp_add,mul_add]

lemma pwr_sq (T a : ℝ) : pwr T a ^ 2 = pwr T (2*a) := by
  rw [sq,pwr_mul,two_mul]

lemma pwr_half (T w : ℝ) : pwr T (w/2) = exp (4*(w*T)) := by
  unfold pwr
  congr 1
  ring

lemma width_exists (hQ : 0 < Q) (ht : 0 < T) :
    ∃ w, (Q:ℝ) = pwr T (w/2) := by
  refine ⟨log Q/(4*T),?_⟩
  rw [pwr_half,show 4*(log Q/(4*T)*T) = log Q by field_simp,exp_log (by positivity)]

lemma Narrow.weaken (h : Narrow (gridMap n) H s Q M) (he : M ≤ D) :
    Narrow (gridMap n) H s Q D := by
  obtain ⟨m,r,x,y,z,h,w⟩ := h
  exact ⟨m,r,x,y,z,h,w.trans he⟩

structure Profile (n H : ℕ) [Fintype (Γ n)] (s : Finset (Dual (Γ n)))
    (β δ R T a : ℝ) : Prop where
  root {Q : ℕ} {w : ℝ} : 336/1000 ≤ a → R ≤ w*T → w ≤ 1 → Q ≤ pwr T (w/2) →
    Narrow (gridMap n) H s Q (pwr T (w*saved+β))
  part {Q J : ℕ} {w b r : ℝ} : 495/1000 ≤ w → w ≤ 1 → Q ≤ pwr T (w/2) →
    Route δ w J b → 0 ≤ r → r ≤ 1 → b+J*r^3+β ≤ a →
    Narrow (gridMap n) H s Q (pwr T (w-r+β))
  full {Q : ℕ} {w r : ℝ} : 1 ≤ w → w ≤ 2 → Q ≤ pwr T (w/2) →
    0 ≤ r → r ≤ 1 → r^3+β ≤ a →
    Narrow (gridMap n) H s Q (pwr T (w-r+β))

structure Precision (β δ R T : ℝ) : Prop where
  pos : 0 < β
  tiny : β ≤ 1/10000000000
  small : 0 < δ
  fine : δ ≤ β/1000
  ht : 0 < T
  too : 0 < R
  far : R ≤ β*T
  two : 2 ≤ pwr T β

end
end Sixteen.Front.High

end

section
-- Crossing
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

structure Trade (β a b w : ℝ) : Prop where
  start : 100000000*β ≤ a
  swap : a ≤ b
  last : b ≤ 1
  room : w+100000000*β ≤ a+b
  high : 495/1000 ≤ w

lemma Trade.width (h : Trade β a b w) (hp : 0 < β) : w ≤ 2 := by
  linarith only [h.room,h.swap,h.last,hp]

lemma Trade.positive (h : Trade β a b w) (hp : 0 < β) : 0 < a := by
  linarith only [h.start,hp]

def Crossed (n H Q : ℕ) [Fintype (Γ n)] (s t : Finset (Dual (Γ n))) (β T w : ℝ) :=
  ∃ x y : ℝ, Narrow (gridMap n) H s Q (pwr T x) ∧ Narrow (gridMap n) H t Q (pwr T y) ∧
    x+y ≤ w-2*β

lemma cross_top (h : Precision β δ R T) (he : Trade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : Q ≤ pwr T (w/2)) (hw : 1 ≤ w) :
    Crossed n H Q s t β T w := by
  have hβ := h.pos
  have hf (x : ℝ) (h₀ : a ≤ x) (h₁ : x ≤ b) : 0 ≤ x-β ∧ x-β ≤ 1 ∧ (x-β)^3+β ≤ x := by
    have hn : 0 ≤ x-β := by linarith only [he.start,h₀,hβ]
    have hl : x-β ≤ 1 := by linarith only [h₁,he.last,hβ]
    exact ⟨hn,hl,by linarith only [pow_le_of_le_one hn hl (by decide : (3:ℕ) ≠ 0)]⟩
  obtain ⟨h₁,h₂,h₃⟩ := hf b he.swap le_rfl
  obtain ⟨h₄,h₅,h₆⟩ := hf a le_rfl he.swap
  exact ⟨_,_,hb.full hw (he.width hβ) hq h₁ h₂ h₃,
    ha.full hw (he.width hβ) hq h₄ h₅ h₆,by linarith only [he.room,hβ]⟩

lemma Profile.cross_low {x : ℝ} (h : Precision β δ R T)
    (hc : Profile n H s β δ R T x) (hq : Q ≤ pwr T (w/2)) (hw : 495/1000 ≤ w)
    (hw' : w ≤ 1) (hx : w-336/1000 ≤ x) (hx' : x ≤ 336/1000) :
    Narrow (gridMap n) H s Q (pwr T (w-gain w x+β)) := by
  obtain ⟨j,c,hc',hh⟩ := cross_route h.small (by linarith only [h.fine,h.tiny]) hw hx hx'
  exact hc.part hw hw' hq hc' (by unfold gain; linarith only [hx,hw])
    (by unfold gain; linarith only [hx',hw']) (by linarith only [hh,h.tiny])

lemma cross_bottom (h : Precision β δ R T) (he : Trade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : Q ≤ pwr T (w/2)) (hw : w ≤ 1) (hl : b ≤ 336/1000) :
    Crossed n H Q s t β T w := by
  have hx : w-336/1000 ≤ a := by linarith only [he.room,h.pos,hl]
  refine ⟨_,_,hb.cross_low h hq he.high hw (hx.trans he.swap) hl,
    ha.cross_low h hq he.high hw hx (he.swap.trans hl),?_⟩
  unfold gain
  linarith only [he.room,h.pos,h.tiny]

end
end Sixteen.Front.High

end

section
-- Central
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

def upperRate (β b : ℝ) := (1+b)/2-1000*β
def lowerRate (β b : ℝ) := 1-b+3000*β

lemma upper_rate (h : Precision β δ R T) (he : Trade β a b w) (hl : 336/1000 ≤ b) :
    0 ≤ upperRate β b ∧ upperRate β b ≤ 1 ∧ (upperRate β b)^3+β ≤ b := by
  have h₁ : 0 ≤ upperRate β b := by unfold upperRate; linarith only [hl,h.tiny]
  refine ⟨h₁,by unfold upperRate; linarith only [he.last,h.pos],?_⟩
  have h₂ : ((1+b)/2)^3 ≤ b := by
    have ht : 0 ≤ b^2+4*b-1 := by linarith only [hl,sq_nonneg b]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.last) ht]
  have h₃ : upperRate β b ≤ (1+b)/2 := by unfold upperRate; linarith only [h.pos]
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₃ 2) h₁
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ (1+b)/2 by linarith only [hl]) 2) h.pos.le
  unfold upperRate at h₄ ⊢
  linarith only [h₂,h₄,h₅,h.pos]

lemma lower_rate (h : Precision β δ R T) (he : Trade β a b w) (hl : 336/1000 ≤ b)
    (hw : upperRate β b-20*β ≤ w) :
    0 ≤ lowerRate β b ∧ lowerRate β b ≤ 1 ∧ (lowerRate β b)^3+β ≤ a := by
  have hn : 0 ≤ lowerRate β b := by unfold lowerRate; linarith only [he.last,h.pos]
  have hc : lowerRate β b ≤ 2/3 := by unfold lowerRate; linarith only [hl,h.tiny]
  refine ⟨hn,by linarith only [hc],?_⟩
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hc 2) hn
  unfold lowerRate at hh ⊢
  unfold upperRate at hw
  linarith only [he.room,h.pos,he.start,hh,hw]

lemma cross_middle (h : Precision β δ R T) (he : Trade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : Q ≤ pwr T (w/2)) (hw : w ≤ 1) (hl : 336/1000 ≤ b)
    (hw' : upperRate β b-20*β ≤ w) :
    Crossed n H Q s t β T w := by
  have hq' : Q ≤ pwr T (1/2) := hq.trans (pwr_mono h.ht.le (by linarith only [hw]))
  obtain ⟨h₁,h₂,h₃⟩ := upper_rate h he hl
  obtain ⟨h₄,h₅,h₆⟩ := lower_rate h he hl hw'
  refine ⟨_,_,hb.full le_rfl (by norm_num) hq' h₁ h₂ h₃,
    ha.full le_rfl (by norm_num) hq' h₄ h₅ h₆,?_⟩
  unfold upperRate at hw' ⊢
  unfold lowerRate
  linarith only [hw',h.pos]

end
end Sixteen.Front.High

end

section
-- PathRates
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

lemma zone_index (h : Precision β δ R T) :
    ∃ k : ℕ, pwr T (100000*β) ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ pwr T (100001*β) := by
  have h₁ := h.pos
  have h₂ := h.ht
  have hx : 1 ≤ pwr T (100000*β) := one_le_exp_iff.mpr (by positivity)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  refine ⟨k+1,hk'.le,?_⟩
  rw [pow_succ]
  exact (mul_le_mul hk h.two (by norm_num) (pwr_pos _ _).le).trans_eq
    (by rw [pwr_mul]; congr 1; ring)

lemma profile_gain (h : Precision β δ R T) (he : Trade β a b w)
    (ha : Profile n H t β δ R T a) (hq : Q ≤ pwr T (w/2)) (hw : w < 1) :
    Narrow (gridMap n) H t Q (pwr T (w-999999*β)) := by
  have hw' := he.high
  have hr : 0 ≤ 1000000*β := by linarith only [h.pos]
  have hf := Route.tile (δ:=δ) 3 hw (by push_cast; linarith only [hw])
  have h₁ : fault 3 w = 0 := by
    unfold fault
    refine max_eq_left ?_
    push_cast
    linarith only [hw']
  have hs : (cells 3).card*(fault 3 w+δ*w)^3+(cells (3+1)).card*(1000000*β)^3+β ≤ a := by
    rw [volume_eq,volume_eq,h₁,zero_add]
    push_cast
    have h₂ : 0 ≤ w := by linarith only [hw']
    have h₃ : δ*w ≤ 1000000*β := by
      linarith only [mul_le_of_le_one_right h.small.le hw.le,h.fine,h.pos]
    have h₄ : (1000000*β)^3 ≤ 1000000*β :=
      pow_le_of_le_one hr (by linarith only [h.tiny]) (by decide)
    linarith only [he.start,h.pos,h₄,pow_le_pow_left₀ (mul_nonneg h.small.le h₂) h₃ 3]
  exact (ha.part hw' hw.le hq hf hr (by linarith only [h.tiny]) hs).weaken
    (pwr_mono h.ht.le (by linarith only))

lemma profile_path (h : Precision β δ R T) (he : Trade β a b w)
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
  obtain ⟨h₁,h₂,h₃⟩ := upper_rate h he hl
  exact (hb.full hu (by linarith only [hv',hw,h₂,h.pos]) hv.le h₁ h₂ h₃).weaken
    (pwr_mono h.ht.le (by linarith only [hw,hv',h.pos]))

end
end Sixteen.Front.High

end

section
-- Strength
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}
variable {E : Finset (Tune A)} {θ : Freq}

structure Charges (n H : ℕ) [Fintype (Γ n)] (A : Row) (Q j : ℕ) (L β T : ℝ) : Prop where
  volume : Spread (gridMap n) 1 H (pwr T β)
  support : RangeInfo A L
  few : ∀ u : Tune A, rank u ≤ Q^2 → (used u).card ≤ j
  atoms : (3:ℝ)^j ≤ pwr T β
  logCost : L^32 ≤ pwr T β
  zones : depths Q ≤ pwr T β

lemma Crossed.returns (hc : Crossed n H Q s t β T w)
    (ht : 0 ≤ T) (hq : (Q:ℝ) = pwr T (w/2))
    (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ E, rank u ≤ Q)
    (hθ : ∀ x, ‖θ x‖ = 1) :
    Returns s t (flow E (gridMap n) H θ (1/16)) (pwr T (-β)*Q) := by
  obtain ⟨x,y,hx,hy,hh⟩ := hc
  refine narrow_direct hx hy hp hu hθ ?_
  rw [hq,pwr_mul,pwr_mul,pwr_sq]
  exact pwr_mono ht (by linarith only [hh])

lemma strong_path (h : Precision β δ R T) (he : Trade β a b w)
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
    (a:=k) (fun q hq' he' => profile_path h he hb hq hl hw'
      (hk.trans (by exact_mod_cast hq')) he') (profile_gain h he ha hq.le hw) ?_ ?_ ?_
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
end Sixteen.Front.High

end

section
-- LevelTrade
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}
variable {E : Finset (Tune A)} {θ : Freq}

lemma Charges.mono {q : ℕ} (h : Charges n H A Q j L β T) (hq : q ≤ Q) :
    Charges n H A q j L β T where
  volume := h.volume
  support := h.support
  few _ hu := h.few _ (hu.trans (Nat.pow_le_pow_left hq _))
  atoms := h.atoms
  logCost := h.logCost
  zones := (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.pow_le_pow_left hq 2)) 2)).trans h.zones

theorem strong_return (h : Precision β δ R T) (he : Trade β a b w)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (hq : (Q:ℝ) = pwr T (w/2)) (hc : Charges n H A Q j L β T)
    (hu : ∀ u ∈ E, rank u ≤ Q) (hθ : ∀ x, ‖θ x‖ = 1) :
    Returns s t (flow E (gridMap n) H θ (1/16)) (pwr T (-β)*Q) := by
  rcases le_or_gt 1 w with hw|hw
  · exact (cross_top h he ha hb hq.le hw).returns h.ht.le hq hc.support.prime hu hθ
  rcases le_total b (336/1000) with hl|hl
  · exact (cross_bottom h he ha hb hq.le hw.le hl).returns h.ht.le hq hc.support.prime hu hθ
  rcases le_total (upperRate β b-20*β) w with hm|hm
  · exact (cross_middle h he ha hb hq.le hw.le hl hm).returns h.ht.le hq hc.support.prime hu hθ
  exact strong_path h he ha hb hq hl hw hm hc hu hθ

theorem weighted_levels (h : Precision β δ R T)
    (ha : Profile n H t β δ R T a) (hb : Profile n H s β δ R T b)
    (h₁ : 100000000*β ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1)
    (hd : pwr T (495/1000/2) ≤ d+1) (hq : Q ≤ pwr T ((a+b-100000000*β)/2))
    (hc : Charges n H A Q j L β T) :
    LevelBound A H d Q s t (pwr T (-β)) := by
  intro q h₄ h₅ E hE θ hθ
  obtain ⟨w,hw⟩ := width_exists (Nat.zero_le d |>.trans_lt h₄) h.ht
  have hl := pwr_ex ((hd.trans (by exact_mod_cast h₄ : (d:ℝ)+1 ≤ q)).trans_eq hw) h.ht
  have hu := pwr_ex (hw.symm.trans_le ((Nat.cast_le.mpr h₅).trans hq)) h.ht
  exact strong_return h ⟨h₁,h₂,h₃,by linarith only [hu],by linarith only [hl]⟩ ha hb hw
    (hc.mono h₅) hE hθ

end
end Sixteen.Front.High

end

section
-- Adapt
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

def Painted (s : Finset (Dual (Γ n))) (U : Batch) (z : O) (a : ℝ) :=
  ∀ ξ ∈ s, a ≤ U.intensity (gridMap n) z ξ

structure Atlas (U : Batch) (n H : ℕ) [Fintype (Γ n)] (z : O)
    (m : ℕ) (β δ γ R T : ℝ) : Prop where
  para : Precision β δ R T
  gamma : 0 ≤ γ
  pad : γ ≤ β/10
  sample : ∃ V : Batch, Joint V m γ δ R T ∧ U.Covers V m (δ*T)
  nonzero : z ≠ 0
  room : geoConst K * ht z * horizon T < n
  level : horizon T ≤ H
  counts : 4*(Fintype.card (Dual (Γ n)):ℝ) ≤ pwr T (1+β/5)
  discount : 1 ≤ pwr T (β/5)*δ^2
  large {Q : ℕ} {w : ℝ} : 1 ≤ w → w ≤ 2 → Q ≤ pwr T (w/2) →
    Arrival H Q (pwr T (w-1+β/5))
  small : ∃ B I : ℕ, geoConst K * ht z * B ≤ H ∧
    Spread (gridMap n) z B (pwr T (β/5)) ∧ Patch.Ready δ T I ∧ spanRadius (δ*T) I ≤ B

theorem Atlas.local_count (h : Atlas U n H z m β δ γ R T) (hs : Painted s U z a)
    (hn : δ ≤ a) (hq : Q ≤ pwr T (1/2))
    (hc : ∀ (V : Batch) (I : ℕ) (y : O) (θ : Freq) (ρ : Dual (Γ n) → Freq)
      (d : Finset (Dual (Γ n))), Joint V m γ δ R T → Patch.Ready δ T I →
      (∀ x, ‖θ x‖ = 1) → Approx I Q θ ρ (pull (gridMap n) y) d (pwr T (β/5)) →
      Painted d V y (a-δ) → d.card*δ ≤ pwr T r*pwr T (β/5)) :
    Narrow (gridMap n) H s Q (pwr T (r+2*β/5)) := by
  obtain ⟨B,I,hB,hs',hi,hI⟩ := h.small
  obtain ⟨V,hv,W,hw,hc'⟩ := h.sample
  have ht := h.para.ht
  have hd := h.para.small
  have hq' : Q ≤ exp (4*T) := by simpa only [pwr_half,one_mul] using hq
  have h₁ := arrival_one (denHeight_gt hq') ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr h.level) : geoConst K * denHeight T ≤ H)
  refine ⟨_,_,(pwr_pos _ _).le,zero_le_one,thin_intro hB hs' ?_,h₁,mul_one _ |>.le⟩
  intro θ f x hu hx ha
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  have he : (x.card:ℝ)*δ ≤ pwr T r*pwr T (β/5)/δ := by
    refine high_transfer (g:=fun j ξ => V.intensity (gridMap n) (z*W.raw j) ξ)
      (t:=a-δ) (fun j ξ _ => Batch.intensity_le _ _ _ _) (sub_nonneg.mpr hn)
      (fun ξ hξ => ?_) (fun j => (le_div_iff₀ hd).mpr ?_)
    · rw [sub_add_cancel]
      exact (hs ξ (hx hξ)).trans (hc' _ _ _)
    exact hc V I (z*W.raw j) (twistPhase (W.u j) θ) _ _ hv hi (fun _ => hu _)
      (ha.twistPhase (hw j).2 hI (filter_subset _ _)) (fun ξ hξ => (mem_filter.mp hξ).2)
  have he' := (le_div_iff₀ hd).mp he
  rw [mul_assoc,← sq] at he'
  refine he'.trans ?_
  rw [show r+2*β/5 = (r+β/5)+β/5 by ring,← pwr_mul,← pwr_mul,mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg (pwr_pos _ _).le (pwr_pos _ _).le) h.discount

end
end Sixteen.Front.High

end

section
-- WideRate
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

lemma Precision.compensate (h : Precision β δ R T) (_hr : 0 ≤ r) (hr' : r ≤ 1) :
    r-r/(1+δ) ≤ δ := by
  have hd := h.small
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg δ,mul_le_of_le_one_left hd.le hr']

lemma Precision.exponent (h : Precision β δ R T) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Front.exponent δ r ≤ 1-r+β/5 := by
  unfold Front.exponent
  linarith only [h.compensate hr hr',h.fine,h.pos]

lemma Precision.tariff (h : Precision β δ R T) (hw : w ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Patch.tariff δ w r ≤ w-r+β/5 := by
  unfold Patch.tariff
  linarith only [h.compensate hr hr',h.fine,h.pos,mul_le_of_le_one_right h.small.le hw]

theorem Atlas.wide (h : Atlas U n H z m β δ γ R T) (hs : Painted s U z a)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (hq : Q ≤ pwr T (w/2))
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : r^3+β ≤ a) :
    Narrow (gridMap n) H s Q (pwr T (w-r+β)) := by
  obtain ⟨V,hv,hc⟩ := h.sample
  have hl : U.Layer m γ δ ((1+3*δ)*T) T := by
    obtain ⟨W,hd,hw⟩ := hv.1.2.1
    exact ⟨W,hd,(hc.trans hw).mono (by linarith only)⟩
  have hx := h.para
  have ht := hx.ht
  have hm := hl.global_count (s:=s) (d:=δ) h.nonzero h.room h.gamma hr
    (fun ξ hξ => mem_filter.mpr ⟨mem_univ _,(show γ+r^3+δ ≤ a by
      linarith only [he,h.pad,hx.fine,hx.pos]).trans (hs ξ hξ)⟩)
  have hn : (s.card:ℝ) ≤ pwr T (1-r+3*β/5) := by
    apply le_of_mul_le_mul_right _ hx.small
    refine (hm.trans (mul_le_mul_of_nonneg_right h.counts (exp_pos _).le)).trans ?_
    change pwr T (1+β/5) * pwr T (exponent δ r-1) ≤ _
    rw [pwr_mul]
    refine (pwr_mono ht.le (show 1+β/5+(exponent δ r-1) ≤ 1-r+2*β/5 by
      linarith only [hx.exponent hr hr'])).trans ?_
    rw [show 1-r+3*β/5 = (1-r+2*β/5)+β/5 by ring,← pwr_mul T (1-r+2*β/5),mul_assoc]
    apply le_mul_of_one_le_right (pwr_pos _ _).le
    exact h.discount.trans (mul_le_mul_of_nonneg_left
       (pow_le_of_le_one hx.small.le (by linarith only [hx.fine,hx.tiny]) (by decide))
       (pwr_pos _ _).le)
  refine ⟨_,_,(pwr_pos _ _).le,(pwr_pos _ _).le,thin_card hn,h.large hw hw' hq,?_⟩
  rw [pwr_mul]
  exact pwr_mono ht.le (by linarith only [hx.pos])

end
end Sixteen.Front.High

end

section
-- AtlasRule
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

lemma Precision.loose (h : Precision β δ R T) : δ ≤ 1/1000000 := by
  linarith only [h.fine,h.tiny]

lemma Precision.start (h : Precision β δ R T) (hw : 495/1000 ≤ w) :
    floorWidth δ ≤ w := by
  unfold floorWidth
  linarith only [pow_le_pow_left₀ h.small.le h.loose 2,hw]

theorem Atlas.profile (h : Atlas U n H z m β δ γ R T) (hs : Painted s U z a) :
    Profile n H s β δ R T a := by
  have hx := h.para
  have ht := hx.ht.le
  have hl {Q : ℕ} {w : ℝ} (hw : w ≤ 1) (hq : Q ≤ pwr T (w/2)) :
      Q ≤ pwr T (1/2) := hq.trans (pwr_mono ht (by linarith only [hw]))
  constructor
  · intro Q w ha hw hw' hq
    refine Narrow.weaken (h.local_count hs (r:=w*saved) (by linarith only [ha,hx.loose])
      (hl hw' hq) ?_) (pwr_mono ht (by linarith only [hx.pos]))
    intro V I y θ ρ d hv hi hu hp hh
    rw [pwr,show 8*T*(w*saved) = 8*(w*T)*saved by ring]
    rw [pwr_half] at hq
    exact hv.subroot hx.small hx.loose h.gamma hx.small
      (by linarith only [h.pad,hx.tiny,hx.loose]) ht hx.too hw hw' hi hq hu
      (pwr_pos _ _).le hp (fun ξ hξ => (show 67/200 ≤ a-δ by
        linarith only [ha,hx.loose]).trans (hh ξ hξ))
  · intro Q J w b r hw hw' hq hg hr hr' he
    have hn := hg.nn hx.small.le (by linarith only [hw])
    have h₁ : δ ≤ a := by
      have h₀ : 0 ≤ (J:ℝ)*r^3 := by positivity
      linarith only [hn,he,hx.fine,hx.pos,h₀]
    refine Narrow.weaken (h.local_count hs (r:=Patch.tariff δ w r) h₁
      (hl hw' hq) ?_) (pwr_mono ht (by linarith only [hx.tariff hw' hr hr',hx.pos]))
    intro V I y θ ρ d hv hi hu hp hh
    rw [pwr_half] at hq
    refine hv.count hx.small.le h.gamma (hx.start hw) hw' hg hr hi hq hu
      (pwr_pos _ _).le hp hx.small ?_
    intro ξ hξ
    linarith only [hh ξ hξ,he,h.pad,hx.fine,hx.pos]
  exact fun hw hw' hq hr hr' he => h.wide hs hw hw' hq hr hr' he

end
end Sixteen.Front.High

end

section
-- VolumeRate
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Filter
open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

lemma pwr_eight (T a : ℝ) : exp (a*T)^8 = pwr T a := by
  rw [← exp_nat_mul,pwr]
  congr 1; push_cast; ring

lemma beats_pwr (ha : 0 < a) (C : ℝ) : ∀ᶠ T : ℝ in atTop, C ≤ pwr T a := by
  filter_upwards [beats (show 0 < 8*a by positivity) C] with T ht
  rwa [pwr,mul_right_comm]

lemma volume_dual (h : Precision β δ R T) (h₁ : 4 ≤ pwr T (β/10))
    (hn : (n:ℝ) ≤ exp ((1+16*δ)*T)) :
    4*(Fintype.card (Dual (Γ n)):ℝ) ≤ pwr T (1+β/5) := by
  unfold Dual
  rw [AddChar.card_eq,Project.torus_card,Nat.cast_pow]
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 8)
    (by positivity) (pwr_pos _ _).le).trans ?_
  rw [pwr_eight,pwr_mul]
  exact pwr_mono h.ht.le (by linarith only [h.fine,h.pos])

lemma spread_radius (hz : z ≠ 0) (h₁ : geoConst K * ht z * horizon T < n)
    (h₃ : horizon T ≤ B)
    (hc : 4*(Fintype.card (Dual (Γ n)):ℝ) ≤ pwr T (1+β/5)) :
    Spread (gridMap n) z B (pwr T (β/5)) := by
  have hi : Set.InjOn (fun x => gridMap n (z*x)) (↑(cubeBase (horizon T)) : Set O) := by
    simpa only [Units.val_one,mul_one] using base_inj hz h₁ (1:Oˣ)
  have hd : 4*(Fintype.card (Dual (Γ n)):ℝ) ≤ pwr T (β/5) * (horizon T:ℝ)^8 := by
    refine hc.trans ?_
    rw [add_comm,← pwr_mul,← pwr_eight T 1,one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (horizon_lower T) 8)
      (pwr_pos _ _).le
  intro θ s hs hx
  exact spread (horizon_pos T) hi hd θ s hs (fun η hη x he =>
    hx η hη x (he.trans (Nat.cast_le.mpr h₃)))

lemma arriving (hβ : 0 < β) (hd : 0 < δ) (hδ : δ ≤ β/1000) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, exp T ≤ H →
      ∀ {Q : ℕ} {w : ℝ}, 1 ≤ w → w ≤ 2 → Q ≤ pwr T (w/2) →
        Arrival H Q (pwr T (w-1+β/5)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (local_mass_eventually hd)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (0:ℝ),
    beats_pwr (show 0 < β/10 by positivity) 4] with T hr ht h₁ H hH Q w hw hw' hq s θ hu hf hl
  let B := ⌈exp T⌉₊
  have hb : B ≤ H := Nat.ceil_le.mpr hH
  have hp : T ≤ w*T := le_mul_of_one_le_left ht hw
  have hB : B ≤ size δ (w*T) := Nat.ceil_mono (exp_le_exp.mpr
    (hp.trans (le_mul_of_one_le_left (ht.trans hp) (by linarith only [hd]))))
  rw [pwr_half] at hq
  have he := hR _ (hr.trans hp) Q B hq (Nat.ceil_pos.mpr (exp_pos _)) hB s θ hf hu
    (fun f hv x hx => (hl f hv x (hx.trans (Nat.cast_le.mpr hb))).trans (by norm_num))
  apply le_of_mul_le_mul_right _ (pwr_pos T 1)
  have hh : pwr T 1 ≤ (B:ℝ)^8 := by
    rw [← pwr_eight,one_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) 8
  refine ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans he).trans ?_
  rw [show exp (8*((1+3*δ)*(w*T))) = pwr T ((1+3*δ)*w) by unfold pwr; congr 1; ring]
  refine (mul_le_mul_of_nonneg_right h₁ (pwr_pos _ _).le).trans ?_
  rw [pwr_mul,pwr_mul]
  exact pwr_mono ht (by linarith only [mul_le_mul_of_nonneg_left hw' hd.le,hβ,hδ])

end
end Sixteen.Front.High

end

section
-- AtlasSize
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Filter
open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

lemma precise (hβ : 0 < β) (hβ' : β ≤ 1/10000000000)
    (hd : 0 < δ) (hδ : δ ≤ β/1000) (hr : 0 < R) :
    ∀ᶠ T : ℝ in atTop, Precision β δ R T ∧ 1 ≤ pwr T (β/5)*δ^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (R/β),
    beats_pwr hβ 2,beats_pwr (show 0 < β/5 by positivity) (1/δ^2)]
    with T ht h h₁ h₂
  exact ⟨⟨hβ,hβ',hd,hδ,ht,hr,(div_le_iff₀' hβ).mp h,h₁⟩,
    (div_le_iff₀ (sq_pos_of_pos hd)).mp h₂⟩

lemma size_limit (hd : 0 < δ) (ha : 0 ≤ a) (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, C*size a T ≤ exp ((1+a+δ)*T) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),beats hd (C*2)] with T ht h
  have he : 1 ≤ exp ((1+a)*T) := one_le_exp_iff.mpr (by positivity)
  have hh : (size a T:ℝ) ≤ 2*exp ((1+a)*T) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith only [he])
  rw [add_mul,exp_add,mul_comm (exp _)]
  exact (mul_le_mul_of_nonneg_left hh hc).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le)

lemma radius_limit (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, spanRadius (δ*T) (size (6*δ) T) ≤ size (9*δ) T := by
  have hg := geoConst_pos K
  filter_upwards [size_limit hd (by positivity : 0 ≤ 6*δ) (geoConst K^2) (by positivity),
    eventually_ge_atTop (0:ℝ)] with T hs ht
  rw [spanRadius,show geoConst K*(geoConst K*exp (δ*T))*size (6*δ) T =
    exp (δ*T)*(geoConst K^2 * size (6*δ) T) by ring]
  refine (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans (le_trans ?_ (size_floor _ _))
  rw [← exp_add,exp_le_exp]
  linarith only [mul_nonneg hd.le ht]

lemma height_limit (hd : 0 < δ) (z : O) :
    ∀ᶠ T : ℝ in atTop, geoConst K * ht z * size (9*δ) T ≤ exp ((1+10*δ)*T) ∧
      horizon T ≤ size (9*δ) T ∧ ∀ H : ℕ, exp ((1+10*δ)*T) ≤ H → horizon T ≤ H := by
  have hg := geoConst_pos K
  have hz := ht_nonneg z
  filter_upwards [size_limit hd (by positivity : 0 ≤ 9*δ) (geoConst K*ht z) (by positivity),
    horizon_bound hd,eventually_ge_atTop (0:ℝ)] with T hs hh ht
  have he := mul_nonneg hd.le ht
  refine ⟨hs.trans_eq (by congr 1; ring),Nat.cast_le.mp (hh.trans
    ((exp_le_exp.mpr ?_).trans (size_floor _ _))),fun H hH =>
    Nat.cast_le.mp (hh.trans ((exp_le_exp.mpr ?_).trans hH))⟩ <;> linarith only [he]

end
end Sixteen.Front.High

end

section
-- AtlasBuild
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Filter
open Patch Sieve
variable {m n H B Q k d j : ℕ} [Fintype (Γ n)] {z : O}
  {a b w u v γ δ β T R L M D r y ℓ ι : ℝ}
  {s t : Finset (Dual (Γ n))} {A : Row} {U V : Batch}

theorem atlas_eventually (hβ : 0 < β) (hβ' : β ≤ 1/10000000000)
    (hd : 0 < δ) (hδ : δ ≤ β/1000) (hr : 0 < R) (hz : z ≠ 0) :
    ∀ᶠ T : ℝ in atTop, ∀ n H : ℕ, ∀ [Fintype (Γ n)], exp ((1+10*δ)*T) ≤ H →
      exp ((1+12*δ)*T) ≤ n → (n:ℝ) ≤ exp ((1+16*δ)*T) →
      Spread (gridMap n) 1 H (pwr T β) ∧
      ∀ {γ : ℝ} {m : ℕ} {U V : Batch}, 0 ≤ γ → γ ≤ β/10 →
        Joint V m γ δ R T → U.Covers V m (δ*T) → Atlas U n H z m β δ γ R T := by
  filter_upwards [precise hβ hβ' hd hδ hr,arriving hβ hd hδ,Patch.ready_eventually hd,
    grid_room (show 0 < 12*δ by positivity) z,grid_room (show 0 < 12*δ by positivity) 1,
    radius_limit hd,height_limit hd z,beats_pwr (show 0 < β/10 by positivity) 4]
    with T hp har hr hz' h1 hb hh h₄ n H ft hH hn hn'
  have hc := volume_dual hp.1 h₄ hn'
  have hk := hh.2.2 H hH
  have ht := hp.1.ht.le
  have hS := spread_radius one_ne_zero (h1 n hn) hk hc
  refine ⟨fun θ s hu h => (hS _ _ hu h).trans (pwr_mono ht (by linarith only [hβ])),?_⟩
  intro γ m U V hγ hγ' hv hu
  have hx : exp T ≤ H := (horizon_lower T).trans (Nat.cast_le.mpr hk)
  exact ⟨hp.1,hγ,hγ',⟨V,hv,hu⟩,hz,hz' n hn,hk,hc,hp.2,
    fun hw hw' hq => har H hx hw hw' hq,_,_,hh.1.trans hH,
    spread_radius hz (hz' n hn) hh.2.1 hc,hr _ (size_floor _ _),hb⟩

theorem pairs_level (h : Atlas U n H z m β δ γ R T)
    (ha : Painted t U z a) (hb : Painted s U z b)
    (h₁ : 100000000*β ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1)
    (hd : pwr T (495/1000/2) ≤ d+1) (hq : Q ≤ pwr T ((a+b-100000000*β)/2))
    (hc : Charges n H A Q j L β T) :
    LevelBound A H d Q s t (pwr T (-β)) :=
  weighted_levels h.para (h.profile ha) (h.profile hb) h₁ h₂ h₃ hd hq hc

end
end Sixteen.Front.High

end

section
-- Origin
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Placement
noncomputable section

open NumberField Project High
variable {n H h B j k m T : ℕ} [Fintype (Γ n)] {e : ConeIndex}
  {z x y r c : O} {ε δ a b C L Y : ℝ} {S : Finset ℕ}
  {q : Cluster m z ε δ a C T h S} {i : Vertex}

def origin (e : ConeIndex) (h j : ℕ) : O :=
  (RingOfIntegers.basis K).equivFun.symm fun i => e i * h - j

lemma coord_origin (i : Idx K) : coord (origin e h j) i = e i * h - j := by
  change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma place_point (hx : x ∈ coneCell h e) (hj : h+2*j ≤ n) (hy : ht y ≤ j) :
    x-origin e h j+y ∈ cubeBase n := by
  rw [cube_mem]
  intro i
  have he := coneCell_mem.mp hx i
  have hp : |coord y i| ≤ (j:ℤ) := by
    exact_mod_cast (ht_le_iff (by positivity)).mp hy i
  rw [coord_add,coord_sub,coord_origin]
  rw [abs_le] at hp
  omega

lemma place_zero (hx : x ∈ coneCell h e) (hj : h+2*j ≤ n) :
    x-origin e h j ∈ cubeBase n := by
  simpa only [add_zero] using place_point hx hj (show ht (0:O) ≤ j by rw [ht_zero]; positivity)

lemma near_corner (hx : x ∈ cubeBase n) (hh : 0 < h) (hj : h+2*j ≤ n) (e : ConeIndex) :
    ∃ y ∈ coneCell h e, ht (x+origin e h j-y) ≤ (n:ℝ)-h := by
  let p : ConeIndex := fun i => e i*h + max 0 (min (coord x i - j) ((h:ℤ)-1))
  let y := (RingOfIntegers.basis K).equivFun.symm p
  have he (i : Idx K) : coord y i = p i := by
    change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm _) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hp : (h:ℝ) ≤ n := by exact_mod_cast (show h ≤ n by omega)
  refine ⟨y,coneCell_mem.mpr fun i => ?_,(ht_le_iff (sub_nonneg.mpr hp)).mpr fun i => ?_⟩
  · rw [he]
    unfold p
    omega
  have hx' := (cube_mem _ _).mp hx i
  rw [coord_sub,coord_add,coord_origin,he]
  exact_mod_cast (show |coord x i + (e i*(h:ℤ)-j) - p i| ≤ (n:ℤ)-h by
    unfold p; rw [abs_le]; omega)

end
end Sixteen.Front.Placement

end

section
-- Located
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Placement
noncomputable section

open NumberField Project High
variable {n H h B j k m T : ℕ} [Fintype (Γ n)] {e : ConeIndex}
  {z x y r c : O} {ε δ a b C L Y : ℝ} {S : Finset ℕ}
  {q : Cluster m z ε δ a C T h S} {i : Vertex}

lemma balanced_norm (h : ConeBalanced a C L x) (ha : 0 ≤ a) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    (a*L)^8 ≤ nrm x ∧ nrm x ≤ (C*L)^8 := by
  have h₁ := nrm_lower_of_le_emb (by positivity : 0 ≤ a*L) (fun w => (h.2 w).1)
  have h₂ := nrm_upper_of_emb_le (by positivity : 0 ≤ C*L) (fun w => (h.2 w).2)
  rw [deg_eq,cone_degree] at h₁ h₂
  exact ⟨h₁,h₂⟩

structure Located (n h j B k : ℕ) (e : ConeIndex) (c : O) (a C L δ Y : ℝ) : Prop where
  length : 0 < h
  spacings : h+2*j ≤ n
  slack : (n:ℝ)-h+ht c+k*B ≤ δ*L
  bounded : BalancedCell a C L δ h e
  lower : 0 < a
  upper : 0 < C
  parameter : 0 < L
  ceiling : (C*L)^8 ≤ exp Y

lemma Located.balanced (p : Located n h j B k e c a C L δ Y)
    (v : Γ n) (hy : ht y ≤ k*(B:ℝ)) :
    ConeBalanced a C L (lift v + (origin e h j+c) - y) := by
  obtain ⟨x,hx,hh⟩ := near_corner (lift_mem v) p.length p.spacings e
  refine p.bounded x hx _ ?_
  rw [show lift v + (origin e h j+c) - y - x = (lift v + origin e h j-x)+c-y by abel]
  exact (ht_sub_le _ _).trans ((add_le_add ((ht_add_le _ _).trans
    (add_le_add hh le_rfl)) hy).trans p.slack)

lemma Located.padding (p : Located n h j B k e c a C L δ Y) :
    Padded n B k (origin e h j+c) Y := by
  intro v y hy
  have he := balanced_norm (p.balanced v hy) p.lower.le p.upper.le p.parameter.le
  refine ⟨?_,he.2.trans p.ceiling⟩
  have h₀ := p.lower
  have h₁ := p.parameter
  exact nrm_eq_zero.not.mp (Nat.ne_of_gt (Nat.cast_pos (α:=ℝ) |>.mp
    ((show 0 < (a*L)^8 by positivity).trans_le he.1)))

lemma prime_large (hp : Prime x) {P : Ideal O} (hP : Prime P)
    (hn : Ideal.absNorm P < nrm x) : x ∉ P := by
  intro hx
  have hm : (spanI x).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have hle : spanI x ≤ P := by rw [spanI,Ideal.span_singleton_le_iff_mem]; exact hx
  rw [← hm.eq_of_le (Ideal.isPrime_of_prime hP).ne_top hle,absNorm_spanI] at hn
  exact hn.false

end
end Sixteen.Front.Placement

end

section
-- Shifted
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Placement
noncomputable section

open NumberField Project High
variable {n H h B j k m T : ℕ} [Fintype (Γ n)] {e : ConeIndex}
  {z x y r c : O} {ε δ a b C L Y : ℝ} {S : Finset ℕ}
  {q : Cluster m z ε δ a C T h S} {i : Vertex}
open Seven (fiberFourier)
variable {v : Γ n} {w : Dual (Γ n) → ℝ} {F : Γ n → ℂ}

lemma shift_fourier {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ)
    (x : G) (ξ : AddChar G ℂ) :
    ‖fiberFourier (fun y => f (y+x)) ξ‖ = ‖fiberFourier f ξ‖ := by
  have he : fiberFourier (fun y => f (y+x)) ξ * ξ x = fiberFourier f ξ := by
    rw [fiberFourier,fiberFourier,sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun y => by
      simp only [Equiv.coe_addRight,AddChar.map_add_eq_mul,mul_assoc])
  rw [← he,norm_mul,AddChar.norm_apply,mul_one]

def datum (q : Cluster m z ε δ a C T h S) (n j : ℕ) (i : Vertex) (v : Γ n) : ℂ :=
  q.F n i (v+gridMap n (origin q.n h j))

def base (q : Cluster m z ε δ a C T h S) (j : ℕ) (i : Vertex) :=
  origin q.n h j + site z q.b₀ i

lemma datum_pool (j : ℕ) (q : Cluster m z ε δ a C T h S) (U : Batch) (i : Vertex) :
    pool (U.intensity (gridMap n) z) (datum q n j i) =
      loss (gridMap n) z U.raw (q.F n i) := by
  refine expect_congr rfl fun ξ _ => ?_
  exact congrArg (fun t => U.intensity (gridMap n) z ξ * t^2)
    (shift_fourier (fun v => (q.F n i v:ℂ)) (gridMap n (origin q.n h j)) ξ)

omit [Fintype (Γ n)] in
lemma datum_indicator (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (i : Vertex)
    (j : ℕ) (v : Γ n) : datum q n j i v = 0 ∨ datum q n j i v = 1 := by
  unfold datum
  rcases q.F_indicator hi i (v+gridMap n (origin q.n h j)) with hv|hv <;> simp [hv]

lemma datum_bound (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (i : Vertex) (j : ℕ) :
    Bounded (datum q n j i) 1 := by
  intro v
  rcases datum_indicator hi i j v with h|h <;> simp [h]

lemma datum_size (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (i : Vertex) (j : ℕ) :
    sqVol (datum q n j i) = mass (q.F n) i := by
  refine Fintype.sum_equiv (Equiv.addRight (gridMap n (origin q.n h j))) _ _
    (fun v => ?_)
  simp only [Equiv.coe_addRight,datum]
  rcases q.F_indicator hi i (v+gridMap n (origin q.n h j)) with h|h <;> simp [h]

lemma datum_hit (hj : h+2*j ≤ n) (hv : datum q n j i v ≠ 0) :
    ∃ x ∈ q.cell, x ∈ q.lattice ∧ v = gridMap n (x-origin q.n h j) ∧
      Prime (lift v + base q j i) := by
  unfold datum Cluster.F liftWeights at hv
  obtain ⟨x,hx,hp⟩ := exists_ne_zero_of_sum_ne_zero (Complex.ofReal_ne_zero.mp hv)
  split at hp
  · rename_i he
    have hm : x ∈ q.lattice := (latticeWeight_ne_zero.mp
      (by simpa only [Cluster.P,ite_eq_left hx] using hp :
        latticeWeight q.lattice (site z q.b₀ i) x ≠ 0)).1
    have h₁ : v = gridMap n (x-origin q.n h j) := by
      rw [map_sub,he,add_sub_cancel_right]
    refine ⟨x,hx,hm,h₁,?_⟩
    rw [h₁,lift_grid (place_zero hx hj),base,← add_assoc,sub_add_cancel]
    exact q.P_prime i x hp
  exact (hp rfl).elim

end
end Sixteen.Front.Placement

end
