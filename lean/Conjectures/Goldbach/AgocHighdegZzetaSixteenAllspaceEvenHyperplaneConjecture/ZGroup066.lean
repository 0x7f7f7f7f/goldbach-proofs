import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup016
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup020
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup025
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup026
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup046
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup064

-- SPDX-License-Identifier: Apache-2.0

section
-- JointClock
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Aux
variable {F D H e N S : ℕ} {α t x B P : ℝ}
variable (s : Schedule F D H e α)

include s in
lemma Schedule.level_log (n : ℕ) :
    log (level F D H e n) = log (baseSize F D)+((2*e+4:ℝ)*log H)*n := by
  have hp := s.hpos
  have hb := s.base_pos
  rw [level,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring

set_option maxRecDepth 4096 in
lemma schedule_floor {p : ℕ} (hp : 0 < P) (hx : B+P*p ≤ x^100) (hq : 2*P ≤ x^100) :
    ∃ n : ℕ, p ≤ n ∧ x^100 ≤ 2*(B+P*n) ∧ B+P*n ≤ x^100 := by
  let y := (x^100-B)/P
  have hy : (p:ℝ) ≤ y := (le_div_iff₀ hp).mpr (by linarith)
  have hy' := Nat.floor_le ((Nat.cast_nonneg p).trans hy)
  have ha := (le_div_iff₀ hp).mp hy'
  have hb := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one y)
  exact ⟨⌊y⌋₊,Nat.le_floor hy,by linarith,by linarith⟩

set_option maxRecDepth 4096 in
lemma schedule_inverse (hp : 0 < S) (hx : 2^99 ≤ x)
    (h₁ : x^100 ≤ 2*log S) (h₂ : log S ≤ x^100) :
    ∃ t : ℝ, x ≤ 2*t ∧ t ≤ x ∧ t^98 ≤ x^98 ∧ x^98 ≤ t^99 ∧ scaleT t = S := by
  let t := (log S)^((1:ℝ)/100)
  have hx₀ : 0 ≤ x := le_trans (by positivity) hx
  have hl := Real.log_natCast_nonneg S
  have ht : 0 ≤ t := Real.rpow_nonneg hl _
  have he : t^100 = log S := by
    unfold t
    rw [← Real.rpow_mul_natCast hl]
    norm_num
  have hu := le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) hx₀ (he.trans_le h₂)
  have hh : x ≤ 2*t := by
    apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by positivity)
    rw [mul_pow,he]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) hl)
  refine ⟨t,hh,hu,pow_le_pow_left₀ ht hu 98,?_,?_⟩
  · apply le_trans (pow_le_pow_left₀ hx₀ hh 98)
    rw [mul_pow, show t^99=t*t^98 from pow_succ' t 98]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx,hh]) (by positivity)
  rw [scaleT,he,exp_log (by positivity),Nat.floor_natCast]

include s in
set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
theorem Schedule.synchronize (p : ℕ) (L : ℝ) :
    ∃ t : ℝ, L ≤ t ∧ Sixteen.Aux.Good t ∧ ∃ n ≥ p, scaleT t = level F D H e n := by
  let B := log (baseSize F D)
  let P := ((2*e+4:ℝ)*log H)
  have hp : 0 < P := mul_pos (by positivity) (log_pos (by exact_mod_cast s.radix))
  let Z := max (max (B+P*p) (2*P)) (max (2*L) (2^99))
  have hz : 2^99 ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hz₁ : 1 ≤ Z := le_trans (by norm_num) hz
  obtain ⟨k,hk⟩ := exists_nat_gt (Z^98)
  obtain ⟨r,hr,ha⟩ := large_den logRatio_irrational k
  let x := (r.den:ℝ)^((1:ℝ)/98)
  have he : x^98 = (r.den:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hx : Z ≤ x := le_of_pow_le_pow_left₀ (by decide : 98 ≠ 0)
    (by unfold x;positivity) (hk.le.trans ((Nat.cast_le.mpr hr.le).trans_eq he.symm))
  have hu : Z ≤ x^100 := hx.trans (le_self_pow₀ (hz₁.trans hx) (by decide))
  obtain ⟨n,hn,h₁,h₂⟩ := schedule_floor (B:=B) (p:=p) hp
    (((le_max_left _ _).trans (le_max_left _ _)).trans hu)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hu)
  have hS := (pow_pos s.hpos n).trans_le (s.basic n)
  rw [← show log (level F D H e n) = B+P*n from s.level_log n] at h₁ h₂
  obtain ⟨t,ht,_,hd,hd',hs⟩ := schedule_inverse hS (hz.trans hx) h₁ h₂
  have hL : 2*L ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  exact ⟨t,by linarith only [ht,hx,hL],⟨r,ha,hd.trans_eq he,he.symm.trans_le hd'⟩,n,hn,hs⟩

end
end Sixteen.Front.Products

end

section
-- EqualTail
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Sixteen.Supply. The tail exponent can be held fixed
on the indicated sequence of frozen levels. -/
open Seven CMGold Real Filter Finset
open scoped Classical BigOperators
namespace Sixteen.Aux.Strip
open Sixteen.ConeSelection
set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem uniform_tail (w : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ}, 0 < m → narrowing m = w → ∀ᶠ t : ℝ in atTop, Good t →
      ∀ z : O, z ≠ 0 → ∀ s, midCut t/1000 ≤ s → s ≤ 1 →
      ∀ (n : ℕ) [Fintype (GridGroup n)], Set.InjOn (gridMap n)
        (shortWindow (baseBox m t) (unitFrequency m z) (slots (t^100) (log t)).card) →
      chance (fun ξ : AddChar (GridGroup n) ℂ =>
        s * rankSize m t ≤ ‖waveSum (baseBox m t) m z (fun _ => 1) ξ‖) ≤
          exp (-c*sqrt s*t^100) := by
  obtain ⟨m₀,hw⟩ := (narrowing_often w).exists
  have h₀ := freezeStep_pos m₀
  obtain ⟨d,hd,hf⟩ := choose_width h₀
  refine ⟨d/64,by positivity,?_⟩
  intro m hm he
  have eq : cellBase (freezeStep m₀) = cellBase m := by
    have := unitGridConst_pos
    unfold cellBase unitIndexCost
    rw [hw,he]
    congr 1
    field_simp
  rw [eq] at hf
  filter_upwards [late_rates hd,length_late hm,scaleT_card hm] with t ht hl hc h z hz s hs hs' n hn hi
  have g := ht s hs hs'
  have h₁ := hl h
  have hh := g.hpos
  have hp := g.spos
  have hw := g.lpos
  have hu : ∀ i ∈ baseBox m t, cubicHeight (unitScale m i) ≤ exp (t^100) :=
    fun i h => hc.2.2.2 i (unitSquare_sub _ _ h)
  have he := h₁.tail (gridMap n) hz hu hi (div_nonneg hh.le (by norm_num))
    (by unfold minimum; positivity : 0 < minimum m (t^100) (log t) d s)
    g.enough (g.price m) g.pay (g.sufficient hm hf (rank_lower hm hc.1))
  simpa only [waveSum,wave,one_mul,unitQ] using he.trans g.decay

end Sixteen.Aux.Strip

end

section
-- MoveWindow
/- Adapted from RealBound, based on the community conductor 20 proof
   (d6fe13e96, Apache-2.0) and @zhengjieji, Seven (108bb05fa).
   The sliding boxes are now multiplied by a fixed unit. -/
open Seven Finset NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection

variable {m T h d n N l k D : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    (hl : principalGrid N ≤ principalGrid n) (u : Oˣ)

def drift (hl : principalGrid N ≤ principalGrid n) (u : Oˣ) : Γ N →+ Γ n :=
  (gridDown hl).comp (AddMonoidHom.mulLeft (gridMap N (u:O)))

lemma drift_mk (t : O) : drift hl u (gridMap N t) = gridMap n ((u:O)*t) := by
  change gridDown hl (gridMap N (u:O)*gridMap N t) = _
  rw [← show gridMap N ((u:O)*t) = gridMap N (u:O)*gridMap N t from map_mul (qModMk _) _ _,
    gridDown_mk]

def encloses (u : Oˣ) (d D : ℕ) := ∀ t ∈ cubeBase d, ht ((u:O)*t) ≤ D

lemma encloses.inside {u : Oˣ} (hu : encloses u d D) {y t : O}
    {e : ConeIndex} (hx : y ∈ coneCell h e) (ht : t ∈ cubeBase d) :
    y-(u:O)*t ∈ slideCell h D e := by
  rw [slideCell_mem]
  intro i
  have hp := coneCell_mem.mp hx i
  have hq : |coord ((u:O)*t) i| ≤ (D:ℤ) := by
    exact_mod_cast (ht_le_iff (by positivity)).mp (hu t ht) i
  rw [coord_sub]
  rw [abs_le] at hq
  omega

def orbitFamily (hl : principalGrid N ≤ principalGrid n) (u : Oˣ) (D d : ℕ) (j : Fin 4)
    (b : O × CubeDraw l k) : Γ N → ℂ :=
  if b.1 + cubeSum b.2 ∈ slideCell h D q.n then
    slide (drift hl u) (slideBox N d) (q.slideSource n j) (gridMap n (b.1 + cubeSum b.2))
  else 0

variable {u : Oˣ} (hu : encloses u d D)

lemma orbitFamily_support (D d : ℕ) (j : Fin 4) (b : O × CubeDraw l k)
    (v : Γ N) (hv : v ∉ slideBox N d) : q.orbitFamily hl u D d j b v = 0 := by
  unfold orbitFamily
  split <;> simp [slide,hv]

include hu in
lemma orbitFamily_hits (hn : h + 2*D < n) (j : Fin 4) (b : O × CubeDraw l k)
    (v : Γ N) (hv : q.orbitFamily hl u D d j b v ≠ 0) :
    ∃ t ∈ cubeBase d, gridMap N t = v ∧
      b.1 + cubeSum b.2 + (u:O)*t ∈ q.hits j := by
  have he : v ∈ slideBox N d := by
    by_contra h₀
    exact hv (q.orbitFamily_support hl (u:=u) _ _ _ _ _ h₀)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  refine ⟨t,ht,rfl,?_⟩
  suffices h : q.P j (b.1 + cubeSum b.2 + (u:O)*t) ≠ 0 by
    exact mem_filter.mpr ⟨by_contra fun he => h (q.P_support _ _ he),h⟩
  unfold orbitFamily at hv
  split at hv
  · rename_i hx
    rw [slide,ite_eq_left he,drift_mk,← map_add,slideSource,F] at hv
    rw [lift_at _ _ _ (q.P_support j) _ ?_] at hv
    · exact fun hz => hv (by rw [hz,Complex.ofReal_zero])
    intro a ha hₐ
    have hh := slideCell_inj q.n hn (hu.inside ha ht) hx
    rw [map_sub,hₐ,map_add,add_sub_cancel_right] at hh
    exact sub_eq_iff_eq_add.mp (hh rfl)
  · exact (hv rfl).elim

lemma orbit_outside (hu : encloses u d D) (j : Fin 4) (y : Γ n)
    (hy : y ∉ (slideCell h D q.n).image (gridMap n)) :
    slide (drift hl u) (slideBox N d) (q.slideSource n j) y = 0 := by
  funext v
  unfold slide
  split
  · rename_i hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    rw [drift_mk,slideSource,F,liftWeights]
    change _ = (0:ℂ)
    rw [sum_eq_zero,Complex.ofReal_zero]
    intro a ha
    refine ite_eq_right fun he => hy (mem_image.mpr ⟨a-(u:O)*t,hu.inside ha ht,?_⟩)
    rw [map_sub,he,add_sub_cancel_right]
  · rfl

variable [Fintype (Γ n)]

include hu in
theorem orbitFamily_sum (hn : h + 2*D < n) (j : Fin 4) (r : CubeDraw l k)
    (g : (Γ N → ℂ) → ℝ) (hg : g 0 = 0) :
    (∑ x ∈ q.slideCenters D l k, g (q.orbitFamily hl u D d j (x,r))) =
    ∑ y, g (slide (drift hl u) (slideBox N d) (q.slideSource n j) y) := by
  let R := slideCell h D q.n
  let U := (q.slideCenters D l k).filter fun x => x + cubeSum r ∈ R
  have out (x : O) (h₀ : x ∈ q.slideCenters D l k) (hx : x ∉ U) :
      g (q.orbitFamily hl u D d j (x,r)) = 0 := by
    have hn' : x + cubeSum r ∉ slideCell h D q.n := fun he => hx (mem_filter.mpr ⟨h₀,he⟩)
    simp only [orbitFamily,ite_eq_right hn',hg]
  rw [← sum_subset (filter_subset _ _) out]
  rw [← sum_subset (subset_univ (R.image (gridMap n)))
    (fun y _ hy => by rw [q.orbit_outside hl hu j y hy,hg])]
  refine sum_bij (fun x _ => gridMap n (x + cubeSum r)) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_image.mpr ⟨_,(mem_filter.mp hx).2,rfl⟩
  · intro x hx y hy he
    exact add_right_cancel (slideCell_inj q.n hn (mem_filter.mp hx).2 (mem_filter.mp hy).2 he)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h₀ : ht (cubeSum r) ≤ ((k*l:ℕ):ℝ) := by rw [Nat.cast_mul]; exact cubeSum_bound r
    refine ⟨x-cubeSum r,mem_filter.mpr ⟨slideCell_sub hx h₀,?_⟩,?_⟩ <;> rw [sub_add_cancel]
    exact hx
  · intro x hx
    rw [orbitFamily,ite_eq_left (mem_filter.mp hx).2]

include hu in
theorem orbitFamily_mean (hn : h + 2*D < n) (hl' : 0 < l) (k : ℕ) (j : Fin 4)
    (g : (Γ N → ℂ) → ℝ) (hg : g 0 = 0) :
    (∑ x ∈ q.slideCenters D l k ×ˢ (univ : Finset (CubeDraw l k)),
      cubeWeight (slidePay h D l k) x * g (q.orbitFamily hl u D d j x)) =
    (slidePrice h D l k)⁻¹ *
      ∑ y, g (slide (drift hl u) (slideBox N d) (q.slideSource n j) y) := by
  have : Nonempty (CubeSample l) := cubeSample_nonempty hl'
  rw [cubeWeight_sum]
  simp only [slidePay,← mul_sum,← expect_sum_comm,q.orbitFamily_sum hl hu hn j _ g hg,
    Fintype.expect_const]

omit [Fintype (Γ n)] in
lemma orbitFamily_size {u : Oˣ} (d : ℕ) (hn : h + 2*D < n) (j : Fin 4) (b : O × CubeDraw l k) :
    ∑ v ∈ slideBox N d, ‖q.orbitFamily hl u D d j b v‖^2 ≤ ((slideBox N d).card : ℝ) := by
  have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
    intro x hx y hy he
    apply gridMap_eq_of_ht _ he
    exact (coneCell_ht hx hy).trans_lt (by exact_mod_cast (show h < n by omega))
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun v hv => ?_).trans_eq (by simp)
  unfold orbitFamily
  split
  · rw [slide,ite_eq_left hv,slideSource]
    rcases q.F_indicator hi j (gridMap n (b.1 + cubeSum b.2) + drift hl u v) with he|he <;>
      rw [he] <;> simp
  · simp

end ConeSelection
end
end Sixteen

end

section
-- MoveCRT
/- Adapted from RealBound, based on the community conductor 20 proof
   (d6fe13e96, Apache-2.0) and @zhengjieji, Seven (108bb05fa).
   The sliding boxes are now multiplied by a fixed unit. -/
open Seven Finset NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection


def backwardUnit (I : Ideal O) (u : Oˣ) : (O ⧸ I) ≃ (O ⧸ I) where
  toFun x := Ideal.Quotient.mk I (↑(u⁻¹):O) * x
  invFun x := Ideal.Quotient.mk I (u:O) * x
  left_inv x := by dsimp only;rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
  right_inv x := by dsimp only;rw [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

variable {P : Type*} {m T h d n N l k D : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    (hl : principalGrid N ≤ principalGrid n)
    (J : P → Ideal O) (hj : ∀ p, principalGrid N ≤ J p)
    (u : Oˣ)

def orbitForbidden (j : Fin 4) (b : O × CubeDraw l k) (p : P) : O ⧸ J p :=
  backwardUnit (J p) u (q.slideForbidden J j b p)

variable {u : Oˣ}
lemma orbitAvoid (hu : encloses u d D) (hn : h + 2*D < n) (hc : 0 ≤ c)
    (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*T))^8)
    (j : Fin 4) (b : O × CubeDraw l k) (p : P) (v : Γ N)
    (he : slideMap J hj p v = q.orbitForbidden J u j b p) : q.orbitFamily hl u D d j b v = 0 := by
  by_contra h₀
  obtain ⟨t,_,rfl,hx⟩ := q.orbitFamily_hits hl hu hn j b v h₀
  let y := b.1 + cubeSum b.2 + (u:O)*t + shiftedPosition z q.b₀ j
  have hp : Prime y := q.hits_prime _ _ hx
  have hh := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ)))
    (fun w => ((q.hits_balanced _ _ hx).2 w).1)
  rw [deg_eq,cone_degree] at hh
  have hlt : ((J p).absNorm:ℝ) < nrm y := (hJ p).2.trans_le hh
  have hmax : (spanI y).IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  have hmem : y ∈ J p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h₀ := congrArg (backwardUnit (J p) u).symm he
    rw [orbitForbidden, Equiv.symm_apply_apply] at h₀
    change Ideal.Quotient.mk (J p) (u:O) * Ideal.Quotient.mk (J p) t =
      -Ideal.Quotient.mk (J p) (b.1 + cubeSum b.2 + shiftedPosition z q.b₀ j) at h₀
    rw [show y = (u:O)*t + (b.1 + cubeSum b.2 + shiftedPosition z q.b₀ j) by unfold y; ring,
      map_add,map_mul,h₀,neg_add_cancel]
  have hle : spanI y ≤ J p := by
    rw [spanI,Ideal.span_singleton_le_iff_mem]
    exact hmem
  rw [← hmax.eq_of_le (hJ p).1 hle,absNorm_spanI] at hlt
  exact (lt_irrefl _ hlt)
variable [∀ p, Fintype (O ⧸ J p)]

theorem orbit_CRT (u : Oˣ) (hc : Pairwise (Function.onFun IsCoprime J))
    {B H : ℕ} (hd : 0 < d) (hl' : 0 < l) (hb : geoConst K * H ≤ B) (I : Finset P)
    (hq : (∏ p ∈ I, Fintype.card (O ⧸ J p)) < H^8)
    {η : ℝ} (hη : (32*B / (l:ℝ))^k * (H:ℝ)^8 ≤ η) (j : Fin 4) :
    CRTApprox (q.slideCenters d l k ×ˢ (univ : Finset (CubeDraw l k)))
      (cubeWeight (slidePay h d l k)) (fun p => O ⧸ J p) (q.orbitForbidden J u j) I η := by
  refine cube_CRTApprox (fun p => O ⧸ J p) I (fun p : I => J p)
    (fun i j hij => hc (Subtype.coe_injective.ne hij)) hl' hb hq hη _ _
    (fun x _ => slidePay_nonneg _ _ _ _ x) (q.slidePay_sum l k hd) _
    (fun x p => (q.slidePerm J j x p).trans (backwardUnit (J p) u)) ?_
  intro x _ r p
  rw [orbitForbidden,Equiv.trans_apply]
  apply congrArg (backwardUnit (J p) u)
  change -Ideal.Quotient.mk (J p) (x + cubeSum r + shiftedPosition z q.b₀ j) =
    -(Ideal.Quotient.mk (J p) (x + shiftedPosition z q.b₀ j) + Ideal.Quotient.mk (J p) (cubeSum r))
  rw [add_right_comm x, map_add]

end ConeSelection
end
end Sixteen

end

section
-- MoveFinal
/- Adapted from RealBound, based on the community conductor 20 proof
   (d6fe13e96, Apache-2.0) and @zhengjieji, Seven (108bb05fa).
   The sliding boxes are now multiplied by a fixed unit. -/
open Seven Finset NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection

variable {P : Type*} [Fintype P] {m T h d n N l k H B D : ℕ} {u : Oˣ}
    {z : O} {ε δ c C : ℝ} {S : Finset ℕ} (q : ConeSelection m z ε δ c C T h S)
    [Fintype (Γ n)] [Fintype (Γ N)]
    (hl : principalGrid N ≤ principalGrid n)
    (J : P → Ideal O) (hj : ∀ p, principalGrid N ≤ J p) [∀ p, Fintype (O ⧸ J p)]

set_option maxHeartbeats 800000 in
theorem drift_final (hu : encloses u d D) (hD : 0 < D) (hn : h + 2*D < n) (hd : d < N) (hc : 0 ≤ c)
    (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*T))^8)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    (hd' : 0 < d) (hl' : 0 < l) (hb : geoConst K * H ≤ B)
    {𝒲 : Finset (Finset P)} (hq : ∀ I ∈ 𝒲, ∀ I' ∈ 𝒲,
      (∏ p ∈ I ∪ I', Fintype.card (O ⧸ J p)) < H^8)
    {η : ℝ} (hη : 0 ≤ η) (hη' : (32*B / (l:ℝ))^k * (H:ℝ)^8 ≤ η)
    (hlabels : ((realLabels (fun p => O ⧸ J p) 𝒲).card : ℝ) * η ≤ 1)
    {r Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (hM : 20*r*(d:ℝ)^8*(r+1)*Δ*slidePrice h D l k ≤ totalMass (q.F n))
    (a : AddChar (Γ N) ℂ → ℝ) (y : ℝ) (φ : P → AddChar (Γ N) ℂ → ℝ)
    (ha : ∀ ξ, -r ≤ a ξ) (hy : 0 ≤ y) (hφ : FibreConstant (fun p => O ⧸ J p) (slideMap J hj) φ)
    (hcert : ∀ t ∈ Set.Icc (-r) 0, ∃ U, RowCertificate (fun p => O ⧸ J p)
      (slideMap J hj) 𝒲 (fun ξ => a ξ - t) y φ (Δ^2) U)
    (j : Fin 4) (E : Finset (AddChar (Γ N) ℂ)) (E' : Finset (AddChar (Γ n) ℂ))
    (hcut : ∀ ξ, a ξ ≤ 1 - if ξ ∈ E then r else 0)
    (hkeep : ((slideBox N d).card : ℝ) / 2 * fiberWeight (q.slideSource n j) E' ≤
      ∑ x, fiberWeight (slide (drift hl u) (slideBox N d) (q.slideSource n j) x) E) :
    r * fiberWeight (q.slideSource n j) E' ≤ 4 * totalMass (q.F n) := by
  let R := q.slideCenters D l k ×ˢ (univ : Finset (CubeDraw l k))
  let w : O × CubeDraw l k → ℝ := cubeWeight (slidePay h D l k)
  have hw : ∀ b ∈ R, 0 ≤ w b := fun b _ =>
    div_nonneg (slidePay_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have h₀ : (∑ x ∈ R, w x) = 1 := (cubeWeight_total _ _ hl' k).trans (q.slidePay_sum l k hD)
  have h₁ := fiberWeight_mask_upper (fun p => O ⧸ J p) (slideMap J hj) a y φ R w
    (q.orbitForbidden J u j) hw hr (Nat.cast_nonneg (slideBox N d).card) hη hΔ hΔ'
    (fun I hi I' hi' => q.orbit_CRT J u hcop hD hl' hb _ (hq I hi I' hi') hη' j)
    ha hy hφ hcert (slideBox N d) (q.orbitFamily hl u D d j)
    (fun b _ => q.orbitFamily_support hl D d j b) (fun b _ => q.orbitFamily_size hl d hn j b)
    (fun b _ => q.orbitAvoid hl J hj hu hn hc hJ j b) E hcut
  have hI : realInflation (fun p => O ⧸ J p) R w 𝒲 η ≤ 2 := by
    rw [realInflation,h₀]
    linarith only [hlabels]
  have ht := q.orbitFamily_mean hl hu hn hl' k j
  have he := ht (fun f => fiberWeight f E) (by simp [fiberWeight,fiberFourier])
  have hm := ht (fun f => ∑ v, ‖f v‖^2) (by simp)
  rw [slide_mass] at hm
  unfold R w at h₁
  rw [he,hm] at h₁
  refine slide_numeric hr ?_ (slidePrice_pos _ _ _ _ hD) hΔ.le hI ?_ hkeep h₁
    (q.slideSource_mass (by omega) j)
  · rw [slideBox_card hd]
    positivity
  · rw [slideBox_card hd,Nat.cast_pow]
    exact hM

end ConeSelection
end
end Sixteen

end

section
-- MoveEvents
/- Adapted from RealBound, based on the community conductor 20 proof
   (d6fe13e96, Apache-2.0) and @zhengjieji, Seven (108bb05fa).
   The sliding boxes are now multiplied by a fixed unit. -/
open Seven Finset NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection

variable {N d n B : ℕ}
variable [Fintype (Γ n)] [Fintype (Γ N)]

set_option maxRecDepth 4096 in
theorem drift_table (w : Oˣ) (hl : principalGrid N ≤ principalGrid n)
    (hd : d < N) (hd' : 0 < d) {a : ℝ} (ha : 0 < a) (he : 32 * (B:ℝ) / d ≤ a^2 / 2)
    (m T : ℕ) (z : O) (hz : ∀ i ∈ unitSquare m T, ht (unitFrequency m z i) ≤ B)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ)
    (hu : ∀ r ∈ s, ∑ i ∈ unitSquare m T, ‖u r i‖^2 ≤ 3 * (unitSquare m T).card / 2)
    (f : Γ n → ℂ) :
    ((slideBox N d).card : ℝ) / 2 * fiberWeight f (tableEvent n ((w:O)*z) m T s u (4*a)) ≤
      ∑ x, fiberWeight (slide (drift hl w) (slideBox N d) f x)
        (tableEvent N z m T s u (2*a)) := by
  refine slide_weight_lower _ _ _ _ _ _ fun χ hχ => ?_
  obtain ⟨r,hr,hχ⟩ := (mem_filter.mp hχ).2
  have hs : (unitSquare m T).Nonempty := card_pos.mp (by rw [unitSquare_card]; positivity)
  refine windowKernel_lower _ (unitSquare m T) (unitQ (gridMap N) m z) _ _
    (sq_pos_of_pos ha) hs ?_ (fun i hi => slideBox_error hd hd' (hz i hi) he)
  intro ξ hξ
  refine window_loss _ _ (u r) (χ.compAddMonoidHom (drift hl w)) ξ ha hs (hu r hr) ?_ ?_
  · simpa only [unitQ,AddChar.compAddMonoidHom_apply,drift_mk,unitFrequency,mul_assoc] using hχ
  · exact lt_of_not_ge fun hh => hξ (mem_filter.mpr ⟨mem_univ _, r, hr, hh⟩)

end ConeSelection

namespace Three
open Sixteen.ConeSelection Sixteen.Aux
variable {N d n B : ℕ} {V : Finset ℤ}
set_option maxRecDepth 4096 in
theorem drift_hits (w : Oˣ) [Fintype (Γ n)] [Fintype (Γ N)] (hl : principalGrid N ≤ principalGrid n)
    (hd : d < N) (hd' : 0 < d) {a : ℝ} (ha : 0 < a) (he : 32 * (B:ℝ) / d ≤ a^2 / 2)
    (m : ℕ) (t : ℝ) (hV : V.Nonempty) (z : O)
    (hz : ∀ i ∈ block m t V, ht (unitFrequency m z i) ≤ B) (f : Γ n → ℂ) :
    ((slideBox N d).card : ℝ) / 2 * fiberWeight f (hits n m ((w:O)*z) t V (4*a)) ≤
      ∑ x, fiberWeight (slide (drift hl w) (slideBox N d) f x) (hits N m z t V (2*a)) := by
  refine slide_weight_lower _ _ _ _ _ _ fun χ hχ => ?_
  have hs := block_nonempty m t hV
  refine windowKernel_lower _ (block m t V) (unitQ (gridMap N) m z) _ _
    (sq_pos_of_pos ha) hs ?_ (fun i hi => slideBox_error hd hd' (hz i hi) he)
  intro ξ hξ
  refine window_loss _ _ (ones ()) (χ.compAddMonoidHom (drift hl w)) ξ ha hs
    (square _ _ _ _ (mem_singleton_self ())) ?_ ?_
  · simpa only [unitQ,AddChar.compAddMonoidHom_apply,drift_mk,unitFrequency,mul_assoc,ones,one_mul] using (mem_filter.mp hχ).2
  · exact lt_of_not_ge fun hh => hξ (mem_filter.mpr ⟨mem_univ _, by simpa only [ones,one_mul] using hh⟩)

end Three
namespace ConeSelection

end ConeSelection
end
end Sixteen

end

section
-- MoveBudget
/- Adapted from RealBound, based on the community conductor 20 proof
   (d6fe13e96, Apache-2.0) and @zhengjieji, Seven (108bb05fa).
   The sliding boxes are now multiplied by a fixed unit. -/
open Seven Finset NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection

open Real Filter
variable {m T h d n N l k D : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

set_option maxRecDepth 4096 in
lemma drift_room [Fintype (Γ n)] {A r : ℝ} (hA : 1000000 ≤ A) (hr : 0 ≤ r)
    (hr' : r ≤ exp (A/10000)) (hp : q.price ≤ exp (0.01*A))
    (hs : 2 * (D + 40 * ⌊exp (2*A)⌋₊) ≤ h)
    (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1/1000) :
    20*r*(slideScale A:ℝ)^8*(r+1)*exp (-0.1*A)*slidePrice h D ⌊exp (2*A)⌋₊ 40 ≤
      totalMass (q.F n) := by
  have hs' : slidePrice h D ⌊exp (2*A)⌋₊ 40 ≤ 256*(h:ℝ)^8 := by
    unfold slidePrice
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _)
      (Nat.cast_le (α:=ℝ) |>.mpr (by omega :
        h + 2 * (D + 40 * ⌊exp (2*A)⌋₊) ≤ 2 * h)) 8
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow] at h₁
    exact h₁.trans_eq (by norm_num)
  have hM : 0 ≤ totalMass (q.F n) :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (h:ℝ)^8).trans
      (q.slide_mass_price he he')) (q.price_pos ht)
  refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (slide_penalty hA hr hr') (by positivity)).trans ?_
  rw [show -0.01*A = -(0.01*A) by ring,exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact (q.slide_mass_price he he').trans (mul_le_mul_of_nonneg_right hp hM)

section
variable {m d D n : ℕ} {z : O} {ε δ c C t : ℝ} {u : Oˣ}
set_option maxRecDepth 4096 in
structure Pass (n d D : ℕ) (u : Oˣ) (δ t : ℝ) : Prop where
  size : encloses u d D
  positive : 0 < d
  lower : d ≤ D
  short : d ≤ slideScale (slideBudget t)
  grid : gridSide δ (scaleT t) + 2*D < n
  centers : 2 * (D + 40 * ⌊exp (2*slideBudget t)⌋₊) ≤ gridSide δ (scaleT t)

variable (q : FiberShell m z ε δ c C t) [Fintype (Γ n)]
    {N : ℕ} [Fintype (Γ N)] {P : Type*} [Fintype P] (J : P → Ideal O)
    [∀ p, Fintype (O ⧸ J p)] [∀ p, Nontrivial (O ⧸ J p)]
    (hj : ∀ p, principalGrid N ≤ J p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4096 in
theorem drift_grid (h : Pass n d D u δ t) (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hl : principalGrid N ≤ principalGrid n)
    (hN : n ≤ N) (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    {R₁ : ℝ} (hR : R₁ ≤ 0.01 * slideBudget t)
    (hb : sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t)
    (hb₀ : 0 < sieveB (fun p => O ⧸ J p))
    (hr : gainRate (fun p => O ⧸ J p) ≤ t^100)
    (j₀ : Fin 4) (E : Finset (AddChar (Γ N) ℂ)) (E' : Finset (AddChar (Γ n) ℂ))
    (f : AddChar (Γ N) ℂ → ℝ) (hf : ∀ ξ ∈ E, 2 ≤ f ξ)
    (hkeep : ((slideBox N d).card : ℝ) / 2 * fiberWeight (q.slideSource n j₀) E' ≤
      ∑ x, fiberWeight (slide (drift hl u) (slideBox N d) (q.slideSource n j₀) x) E)
    (k : ℕ) (hcert : ∀ y ≤ (0:ℝ), ∃ U,
      RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (rampMask (fun p => O ⧸ J p) (slideMap J hj) k f)
        (exp (-0.1 * slideBudget t)^2) U) :
    gainRate (fun p => O ⧸ J p) *
      fiberWeight (q.slideSource n j₀)
        E' ≤
      4 * totalMass (q.F n) := by
  let A := slideBudget t
  let F := fun p => O ⧸ J p
  have hA : 1000000 ≤ A := ht.budget
  have hA₀ : 0 ≤ A := by linarith
  have h₀ := h.grid
  have hd := h.positive
  have hD := h.lower
  have hN' : d < N := by omega
  have hr₀ := (gainRate_pos F).le
  have hM := q.drift_room (n:=n) hA hr₀ (hr.trans ht.large) (ht.price q)
    h.centers ht.scale he he'
  have hM' : 20*gainRate F*(d:ℝ)^8*(gainRate F+1)*exp (-0.1*A)*
      slidePrice (gridSide δ (scaleT t)) D ⌊exp (2*A)⌋₊ 40 ≤ totalMass (q.F n) := by
    refine le_trans ?_ hM
    have hP : 0 ≤ slidePrice (gridSide δ (scaleT t)) D ⌊exp (2*A)⌋₊ 40 := by
      unfold slidePrice; positivity
    gcongr
    exact h.short
  have hq : ∀ I ∈ chargeSet F (A+R₁), ∀ I' ∈ chargeSet F (A+R₁),
      (∏ p ∈ I ∪ I', Fintype.card (F p)) < ⌊exp A⌋₊^8 := by
    intro I hi I' hi'
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (union_volume F hA₀ hR hi hi').trans_lt (slide_crt_size hA).1
  have hL : ((realLabels F (chargeSet F (A+R₁))).card:ℝ) * exp (-4*A) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (labels_bound F hA₀ hR hb) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith
  exact q.drift_final hl J hj h.size (hd.trans_le hD) h₀ hN' hc hJ hcop hd (slide_control_floor hA).2.1
    (slide_control hA ht.geo) hq (exp_pos _).le (slide_crt_size hA).2 hL hr₀
    (exp_pos _) (exp_le_one_iff.mpr (by unfold A; linarith [ht.budget])) hM' _ _ _
    (ramp_lower f hr₀) (penaltyRate_pos F hb₀ k).le (ramp_fixed F (slideMap J hj) k f)
    (fun y hy => hcert y hy.2) j₀ _ _ (ramp_upper f hr₀ hf)
    hkeep
end

end ConeSelection
end
end Sixteen

end

section
-- ShiftHeights
/- Adapted from UnitGrid and Climb for a variable dilation.
   Based on @zhengjieji, Seven (108bb05fa), and conductor 20
   (d6fe13e96), Apache License 2.0. -/
open NumberField CMGold Filter Real Finset
open scoped Classical BigOperators
namespace Sixteen
noncomputable section

private lemma tight_norm {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) (hmρ : 1 ≤ ρ*narrowing m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : O →+* ℂ)
    (h₁ : ‖σ realUnit₁‖ ≤ unitGridConst) (h₂ : ‖σ realUnit₂‖ ≤ unitGridConst) :
    ‖σ (unitScale m i)‖ ≤ Real.exp (ρ/10*Real.log T) := by
  obtain ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩⟩ := mem_unitIndices.mp hi
  let p := i.1.toNat
  let q := i.2.toNat
  have he : unitScale m i = (realUnit₁ ^ p * realUnit₂ ^ q) ^ m := by
    rw [unitScale, unitPair, ← zpow_natCast realUnit₁, ← zpow_natCast realUnit₂]
    simp only [p, q, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]
  have hsum : p + q ≤ 4 * unitRadius m T := by unfold p q; omega
  have hf : (unitRadius m T : ℝ) * unitIndexCost m ≤ Real.log T := by
    rw [← le_div_iff₀ (unitIndexCost_pos hm)]
    exact Nat.floor_le (div_nonneg (Real.log_natCast_nonneg T) (unitIndexCost_pos hm).le)
  have hb : unitGridConst ≤ Real.exp unitGridConst :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [he, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_pow, map_mul, map_pow, map_pow, norm_pow, norm_mul,
    norm_pow, norm_pow]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans hb) p)
      (pow_le_pow_left₀ (norm_nonneg _) (h₂.trans hb) q) (by positivity) (by positivity)) m).trans ?_
  rw [← pow_add, ← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
  have hc := unitGridConst_pos
  have hsum' : ((p + q : ℕ) : ℝ) ≤ 4 * unitRadius m T := by exact_mod_cast hsum
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum'
    (Nat.cast_nonneg m)) hc.le).trans ?_
  have hv : 4*(m:ℝ)*unitGridConst ≤ ρ/10*unitIndexCost m := by
    have hρ' : 1 ≤ ρ*((narrowing m:ℝ)+1) := by linarith only [hρ,hmρ]
    have hp : 0 ≤ (m:ℝ)*unitGridConst := by positivity
    unfold unitIndexCost
    linarith only [hp,mul_le_mul_of_nonneg_right hρ' hp]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (unitRadius m T)),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ ρ/10 by positivity)]

theorem tight_embeddings {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) (hmρ : 1 ≤ ρ*narrowing m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : K →+* ℂ) :
    ‖σ (unitScale m i : O)‖ ≤ Real.exp (ρ/10*Real.log T) :=
  tight_norm hm hρ hmρ hi (σ.comp (algebraMap O K))
    ((norm_embedding_le_house _ σ).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
    ((norm_embedding_le_house _ σ).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))


namespace Three
open Sixteen.ConeSelection Sixteen.Aux
variable {m b : ℕ} {ρ t : ℝ} {z : O}

lemma tight_vertical (hb : 0 < b) (hρ : 0 < ρ) :
    ∀ᶠ t in atTop, ∀ j ∈ levelsV b t, ∀ σ : K →+* ℂ,
      ‖σ (vertical j : O)‖ ≤ exp (ρ/10*t^100) := by
  let H := house (realUnit₃ : K) + |logGamma|
  have hh : 0 ≤ H := add_nonneg (house_nonneg _) (abs_nonneg _)
  filter_upwards [short_levels hb,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (10*b*H/ρ)] with t h ht hb'
  have hsq := pow_le_pow_right₀ ht (show 2 ≤ 100 by decide)
  have hs : sqrt t ≤ t := sqrt_le_iff.mpr ⟨zero_le_one.trans ht,le_self_pow₀ ht (by decide)⟩
  have hlim (p : ℕ) (hp : p ∈ range (⌊(log t)^24⌋₊ + 1)) :
      ((b*p:ℕ):ℝ) * H ≤ ρ/10*t^100 := by
    have hp' : (p:ℝ) ≤ t := by
      apply le_trans _ (h.trans hs)
      rw [levels_card hb]
      exact Nat.cast_le.mpr (mem_range.mp hp).le
    rw [Nat.cast_mul]
    have hp₁ := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℝ) b)
    linarith only [mul_le_mul_of_nonneg_right hp₁ hh,mul_le_mul_of_nonneg_left hsq hρ.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp hb') (zero_le_one.trans ht)]
  intro j hj σ
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  have hσ : ‖σ (realUnit₃ : O)‖ ≤ exp H :=
    (norm_embedding_le_house _ σ).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp H)))
  rw [vertical,zpow_natCast,Units.val_pow_eq_pow_val,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_pow,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) hσ _).trans
  rw [← exp_nat_mul,exp_le_exp]
  exact hlim p hp

def rangeB (ρ t : ℝ) := ⌊exp (ρ/2*t^100)⌋₊

lemma tight_both (hb : 0 < b) (hm : 0 < m) (hρ : 0 < ρ) (hmρ : 1 ≤ ρ*narrowing m) (z : O) :
    ∀ᶠ t : ℝ in atTop, (∀ i ∈ block m t (levelsV b t), ht (unitFrequency m z i) ≤ rangeB ρ t) ∧
      (∀ i ∈ baseBox m t, ht (Sixteen.unitFrequency m z i) ≤ rangeB ρ t) := by
  have hu : Tendsto (fun t : ℝ => ρ/10*t^100) atTop atTop :=
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [scaleT_log,tight_vertical hb hρ,hu.eventually (eventually_ge_atTop 1),
    (tendsto_exp_atTop.comp hu).eventually (eventually_ge_atTop (geoConst K * ‖emb z‖))]
    with t hl hv hlarge hz
  let A := ρ/10*t^100
  have base (i) (hi : i ∈ baseBox m t) (σ : K →+* ℂ) :
      ‖σ (Sixteen.unitScale m i : O)‖ ≤ exp A :=
    (tight_embeddings hm hρ hmρ (unitSquare_sub _ _ hi) σ).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl.2.2 (by positivity)))
  have fin (x : O) (hw : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (A+A)) :
      ht (z*x) ≤ rangeB ρ t := by
    have hu' : ‖emb x‖ ≤ exp (A+A) :=
      (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr (fun w => hw w.embedding)
    refine (ht_le_norm_emb _).trans ?_
    rw [emb_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
    rw [← mul_assoc]
    change geoConst K*‖emb z‖ ≤ exp A at hz
    refine (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact slide_floor (by unfold A;linarith only [hlarge]) (by unfold A;linarith only [hlarge])
  constructor
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    apply fin (unitScale m i)
    intro σ
    rw [unitScale,Units.val_mul,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,norm_mul,exp_add]
    exact mul_le_mul (base _ h₁ σ) (hv _ h₂ σ) (norm_nonneg _) (exp_pos _).le
  intro i hi
  exact fin _ fun σ => (base _ hi σ).trans
    (exp_le_exp.mpr (by unfold A;linarith only [hlarge]))

end Three
end
end Sixteen

end

section
-- ShiftPass
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.ConeSelection
noncomputable section
open Sixteen.Aux
variable {ρ ε δ t a c C : ℝ} {m b n d D B j : ℕ} {z : O} {u : Oˣ}


def smallSide (ρ t : ℝ) := ⌊exp (ρ*t^100)⌋₊
def bigSide (ρ t : ℝ) := ⌊exp ((1-ρ)*t^100)⌋₊

private lemma inner {x : O} (hx : x ∈ cubeBase d) : ht x ≤ d := by
  have hn := card_pos.mpr (show (cubeBase d).Nonempty from ⟨x,hx⟩)
  rw [cube_card] at hn
  have hp : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  have hz : (0:O) ∈ cubeBase d := (cube_mem d 0).mpr (by simp [coord,hp])
  simpa using coneCell_ht (h := d) (n := 0) hx hz

lemma squeezes (hr : ρ ≤ 1/1000000) (ht : 1 ≤ ρ*t^100)
    (hu : geoConst K * CMGold.ht (u:O) ≤ exp ((1-3*ρ)*t^100)) :
    encloses u (smallSide ρ t) (bigSide ρ t) := by
  intro x hx
  have hl := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ t^100 by positivity)
  refine (ht_mul_le _ _).trans (le_trans (mul_le_mul hu
    ((inner hx).trans (Nat.floor_le (exp_pos _).le)) (ht_nonneg _) (exp_pos _).le) ?_)
  rw [← exp_add]
  exact slide_floor (by linarith only [ht]) (by linarith only [hl,ht])

lemma side_room (hr : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, (bigSide ρ t:ℝ) ≤ c * scaleT t := by
  have hu : Tendsto (fun t : ℝ => ρ*t^100) atTop atTop :=
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop hr
  filter_upwards [(tendsto_exp_atTop.comp hu).eventually (eventually_ge_atTop (2/c)),
    scaleT_log] with t h ⟨ht,_,_⟩
  have hl : exp (t^100) ≤ 2 * scaleT t := by
    have hp : (1:ℝ) ≤ scaleT t := by exact_mod_cast ht
    have he : exp (t^100) < (scaleT t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  apply le_trans (Nat.floor_le (exp_pos _).le)
  apply le_of_mul_le_mul_left _ (exp_pos (ρ*t^100))
  rw [← exp_add,show ρ*t^100+(1-ρ)*t^100=t^100 by ring]
  exact hl.trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h) (Nat.cast_nonneg _))

set_option maxHeartbeats 400000 in
theorem pass_eventually (hr : 0 < ρ) (hr' : ρ ≤ 1/1000000) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ (n : ℕ) (u : Oˣ), (1+ε/2)*gridSide δ (scaleT t) < n →
      geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) →
      Pass n (smallSide ρ t) (bigSide ρ t) u δ t := by
  have hu : Tendsto (fun t : ℝ => ρ*t^100) atTop atTop :=
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop hr
  filter_upwards [hu.eventually (eventually_ge_atTop 1),scaleT_atTop.eventually (gridSide_bounds hd),
    side_room hr (mul_pos he hd),side_room hr (show 0 < δ/100 by positivity)]
    with t hl ⟨_,hg,_⟩ ha hb n u hn h
  have h₀ : 0 ≤ t^100 := by positivity
  have h₁ : ρ*t^100 ≤ 1/1000000*t^100 := mul_le_mul_of_nonneg_right hr' h₀
  refine ⟨squeezes hr' hl h,?_,?_,?_,?_,?_⟩
  · exact Nat.floor_pos.mpr (one_le_exp_iff.mpr (zero_le_one.trans hl))
  · exact Nat.floor_mono (exp_le_exp.mpr (by linarith only [h₁,h₀]))
  · exact Nat.floor_mono (exp_le_exp.mpr (by unfold slideBudget;linarith only [h₁]))
  · apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    linarith only [hn,ha,mul_le_mul_of_nonneg_left hg he.le]
  · have hj : ⌊exp (2*slideBudget t)⌋₊ ≤ bigSide ρ t :=
      Nat.floor_mono (exp_le_exp.mpr (by unfold slideBudget;linarith only [h₁,h₀]))
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hj,hg,hb, Nat.cast_nonneg (α:=ℝ) (bigSide ρ t)]

end
end Sixteen.ConeSelection

end

section
-- ShiftCost
/- Adapted from UnitGrid, RealTable and the low-frequency argument.
   Based on @zhengjieji Seven (108bb05fa) and conductor 20 (d6fe13e96), Apache-2.0. -/
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.ConeSelection
noncomputable section
open Sixteen.Aux
variable {ρ ε δ t a c C : ℝ} {m b n d D B j : ℕ} {z : O} {u : Oˣ}


open Three (rangeB)
variable {v : ℝ}

structure Accurate (ρ t : ℝ) : Prop where
  large : 1000 ≤ ρ*t^100
  long : 1 ≤ t^100
  growth : (t^100)^2 ≤ exp (ρ/10*t^100)

lemma accurate (hr : 0 < ρ) : ∀ᶠ t : ℝ in atTop, Accurate ρ t := by
  have hu : Tendsto (fun t : ℝ => ρ/10*t^100) atTop atTop :=
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [hu.eventually (eventually_ge_atTop 100),eventually_ge_atTop (1:ℝ),
    ((tendsto_exp_div_pow_atTop 2).comp hu).eventually (eventually_ge_atTop ((10/ρ)^2))]
    with t h₁ ht he
  change (10/ρ)^2 ≤ exp (ρ/10*t^100)/(ρ/10*t^100)^2 at he
  have hp := zero_lt_one.trans_le ht
  rw [le_div_iff₀ (by positivity)] at he
  refine ⟨by linarith only [h₁],one_le_pow₀ ht,le_trans ?_ he⟩
  rw [← mul_pow,← mul_assoc,show 10/ρ*(ρ/10)=1 by field_simp,one_mul]

variable (h : Accurate ρ t)
include h
set_option maxRecDepth 4096 in
lemma Accurate.cost (ha : exp (-(ρ/10*t^100)) ≤ a) :
    32 * (rangeB ρ t:ℝ) / smallSide ρ t ≤ a^2 / 2 := by
  have hA := h.large
  have hd : exp (9/10*ρ*t^100) ≤ (smallSide ρ t:ℝ) :=
    slide_floor (by linarith only [hA]) (by linarith only [hA])
  unfold rangeB
  rw [div_le_div_iff₀ ((exp_pos _).trans_le hd) (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (show 32 ≤ exp 32 by linarith [add_one_le_exp 32])
    (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _) (exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 2 by linarith [add_one_le_exp 2])
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le ha 2) hd (exp_pos _).le
    (sq_nonneg _))
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith

set_option maxRecDepth 4096 in
lemma Accurate.base (hl : 1 ≤ log t) (hv : 1 ≤ v) :
    exp (-(ρ/10*t^100)) ≤ v*lowBase t := by
  have hh := (le_self_pow₀ h.long (by decide : 2 ≠ 0)).trans h.growth
  have hp : 0 < t^100 := zero_lt_one.trans_le h.long
  rw [exp_neg,lowBase,← mul_div_assoc,inv_eq_one_div]
  exact (one_div_le_one_div_of_le hp hh).trans
    (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hv (one_le_sqrt.mpr hl)) hp.le)

set_option maxRecDepth 4096 in
lemma Accurate.full {V : Finset ℤ} (u : Three.Supply m z t c V) (hv : 1 ≤ v) :
    exp (-(ρ/10*t^100)) ≤ Three.step t v V := by
  have hl := u.long
  have hp := u.positive
  have ht := u.base.pos
  rw [exp_neg, inv_eq_one_div, Three.step, lowBase, ← mul_div_assoc, div_div]
  apply (one_div_le_one_div_of_le (by positivity) h.growth).trans
  rw [sq]
  have h := one_le_mul_of_one_le_of_one_le hv (one_le_sqrt.mpr u.base.scale)
  exact div_le_div₀ (zero_le_one.trans h) h (by positivity)
    (mul_le_mul_of_nonneg_left u.poly (by positivity))


end
end Sixteen.ConeSelection

end

section
-- ShiftLow
open scoped Classical BigOperators
open Finset Real Filter CMGold NumberField Seven
namespace Sixteen.Three
noncomputable section
open Sixteen.ConeSelection Sixteen.Aux

variable {m n b : ℕ} [Fintype (Γ n)] {V : Finset ℤ} {z z' : O}
  {t ε δ c C v ρ c₀ : ℝ} {w : Oˣ}
  (q : FiberShell m z ε δ c C t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem moved_weight (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hc₀ : 0 < c₀)
    (h : Supply m z' t c V) (hv : 1 ≤ v) (j₀ : Fin 4)
    (a : Setup n c t c₀ v m z' V)
    (h₁ : Pass n (smallSide ρ t) (bigSide ρ t) w δ t) (h₂ : Accurate ρ t)
    (h₃ : ∀ i ∈ block m t V, CMGold.ht (unitFrequency m z' i) ≤ rangeB ρ t) :
    fiberWeight (q.slideSource n j₀) (hits n m ((w:O)*z') t V (4*step t v V)) ≤
      4/c₀ * totalMass (q.F n) / (v * sqrt v) := by
  obtain ⟨N,hN₀,P,hP,J,hF,hf₀,hj,R₁,f,k,hl,hN,hJ,hcop,hR,hb,hb₀,hr,hgain,hf,hcert⟩ := a
  have hN' : smallSide ρ t < N := by have := h₁.grid;have := h₁.lower;omega
  have hw := h₂.full h hv
  exact slide_divide hv hc₀ hgain (fiber_weight_nonneg _ _)
    (q.drift_grid J hj h₁ ht he he' hc hl hN hJ hcop hR hb hb₀ hr j₀ _ _ f hf
      (drift_hits w hl hN' h₁.positive ((exp_pos _).trans_le hw) (h₂.cost hw)
        m t h.sample z' h₃ _) k hcert)

end
end Sixteen.Three

end

section
-- LowGrain
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}

def grain (n m : ℕ) (z : O) (t : ℝ) (V : Finset ℤ) (ξ : AddChar (Γ n) ℂ) :=
  ‖𝔼 w : ↥(Three.block m t V), ξ (gridMap n (z*(Three.unitScale m w.val : O)))‖

lemma grain_nonneg (ξ : AddChar (Γ n) ℂ) : 0 ≤ grain n m z t V ξ := norm_nonneg _

lemma hits_iff (hv : V.Nonempty) (ξ : AddChar (Γ n) ℂ) :
    ξ ∈ Three.hits n m z t V a ↔ a ≤ grain n m z t V ξ := by
  have hp : 0 < ((Three.block m t V).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr (Three.block_nonempty _ _ hv))
  simp only [Three.hits,mem_filter,mem_univ,true_and,grain,Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_coe,norm_div,Complex.norm_natCast,le_div_iff₀ hp]
  exact iff_of_eq (congrArg (fun x : ℂ => a * (Three.block m t V).card ≤ ‖x‖)
    (fiber_sum_reindex (s:=Three.block m t V) (Equiv.refl _)
      (fun w => ξ (Three.unitQ (gridMap n) m z w))).symm)

def clipped (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) (b : ℝ) :=
  𝔼 ξ, min (H ξ) b * ‖fiberFourier f ξ‖^2

lemma clip_one (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) (h : 0 ≤ a) (he : 0 ≤ e)
    {E : Finset (AddChar (Γ n) ℂ)} (ha : ∀ ξ, a ≤ H ξ → ξ ∈ E) :
    clipped f H e ≤ a * (∑ x, ‖f x‖^2) + e * fiberWeight f E := by
  rw [clipped,← fiber_fourier_parseval,fiberWeight,Finset.mul_expect,Finset.mul_expect,
    ← Finset.expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  by_cases hu : ξ ∈ E
  · rw [ite_eq_left hu]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  rw [ite_eq_right hu,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (lt_of_not_ge (mt (ha ξ) hu)).le)
    (sq_nonneg _)

lemma clip_low (q : FiberShell m z ε δ c C t)
    (h : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (h₀ : 0 < a) (h₁ : 0 ≤ e)
    (hs : Three.Supply m z' t c V) (hv : 1 ≤ v) (j₀ : Fin 4)
    (ha : Three.Setup n c t a v m z' V)
    (hp : Pass n (smallSide ρ t) (bigSide ρ t) u δ t) (ht : Accurate ρ t)
    (hx : ∀ i ∈ Three.block m t V, CMGold.ht (Three.unitFrequency m z' i) ≤ Three.rangeB ρ t) :
    clipped (q.slideSource n j₀) (grain n m ((u:O)*z') t V) e ≤
      (20*Three.step t v V + 64*(e*(4/a)/(v*sqrt v))) * totalMass (q.F n) := by
  have hm := Three.moved_weight q h he he' hc h₀ hs hv j₀ ha hp ht hx
  have hv' := zero_lt_one.trans_le hv
  have hh := h.pos
  have hl := zero_lt_one.trans_le h.loglarge
  have hst : 0 ≤ Three.step t v V := by unfold Three.step lowBase;positivity
  have hN := hp.grid
  have hS := q.slideSource_mass (show gridSide δ (scaleT t) < n by omega) j₀
  have hM := (sum_nonneg fun _ _ => sq_nonneg _).trans hS
  refine (clip_one _ _ (show 0 ≤ 4*Three.step t v V by positivity) h₁
    (E:=Three.hits n m ((u:O)*z') t V (4*Three.step t v V))
    (fun ξ => (hits_iff hs.sample ξ).mpr)).trans ?_
  apply (add_le_add (mul_le_mul_of_nonneg_left hS (by positivity))
    (mul_le_mul_of_nonneg_left hm h₁)).trans
  rw [add_mul]
  apply add_le_add
  · gcongr
    norm_num
  rw [show e*(4/a*totalMass (q.F n)/(v*sqrt v)) =
      e*(4/a)/(v*sqrt v)*totalMass (q.F n) by ring]
  apply mul_le_mul_of_nonneg_right _ hM
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end
end Sixteen.Front.Slide

end

section
-- LowOrbit
/- The uniform estimate for each moving unit. Density estimate adapted from
    @zhengjieji, Seven, Part013 (108bb05fa) and conductor 20 (d6fe13e96), Apache-2.0. -/
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}

theorem density_moved (m : ℕ) {z : O} :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {h : ℕ} {ε δ c C : ℝ}
        (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t))),
      a ≤ q.density * t^100 ∧ q.density * t^100 ≤ b := by
  have hf := frozenDensityFactor_pos m
  refine ⟨frozenDensityFactor m / 12, frozenDensityFactor m / 3, by positivity, by positivity, ?_⟩
  filter_upwards [scaleT_shell_logs, eventually_gt_atTop (0:ℝ)] with t ht hpos h ε δ c C q
  have h₁ := ht.1
  have h₂ := ht.2.1
  have hl : 0 < Real.log (shellX (scaleT t) : ℝ) := lt_of_lt_of_le (by positivity) h₁
  rw [q.density_eq, q.dempty, show splitEta ∅ = 1 by simp [splitEta], one_mul, div_mul_eq_mul_div]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hl]
    linarith only [mul_le_mul_of_nonneg_left h₂ hf.le]
  · rw [div_le_div_iff₀ hl (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h₁ hf.le]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
theorem orbit_low (hb : 0 < b) (hm : 0 < m) (hz : z' ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (h : 0 < e)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/1000000) (hmρ : 1 ≤ ρ*narrowing m) (z : O) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t → ∀ (q : FiberShell m z ε δ c C t)
      (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      ∀ u : Oˣ, geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) →
      ∀ j : Fin 4, clipped (q.slideSource n j)
        (grain n m ((u:O)*z') t (Three.levelsV b t)) (Three.topCut t) ≤
        e*q.density*totalMass (q.F n) := by
  obtain ⟨a,b',ha,_,hp⟩ := density_moved m (z:=z)
  obtain ⟨C₀,K',hC,hK,hb₀⟩ := lowBand_eventually hm
  let K₁ := 4/(exp (-C₀)/64)
  filter_upwards [Three.supply_eventually hb hm hz hc,slideReady_eventually hm z hd,hp,hb₀,
    Three.sample_eventually K',tendsto_log_atTop.eventually
      (eventually_ge_atTop ((20+64*K₁)/(e*a))),pass_eventually hr hr' he hd,accurate hr,
    Three.tight_both hb hm hr hmρ z'] with t hs ht hden hb' hv hk hpass hacc hx hG q n hn hg u hu j
  have hN : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) hg)
  have hD : 0 ≤ Three.topCut t := by
    have ht' := ht.pos
    have hl := zero_lt_one.trans_le ht.loglarge
    unfold Three.topCut
    positivity
  have hh := hpass n u hg hu
  have hh' := hh.grid
  have hS := (sum_nonneg fun _ _ => sq_nonneg _).trans
    (q.slideSource_mass (show gridSide δ (scaleT t) < n by omega) j)
  obtain ⟨r,h₁,h₂⟩ := hG
  have hband := hb' _ hv.1 hv.2
  exact (clip_low q ht he he' hc.le (by positivity : 0 < exp (-C₀)/64) hD hs hband.first j
    (hs.setup hband h₁ h₂ hN) hh hacc hx.1).trans
      (mul_le_mul_of_nonneg_right (Three.rate hb ht.pos ht.loglarge
        (show 0 < K₁ by unfold K₁;positivity) h ha (hden q).1 hk) hS)
end
end Sixteen.Front.Slide

end

section
-- WideMove
/- Adapted from RealBound, based on the community conductor 20 proof
   (d6fe13e96, Apache-2.0) and @zhengjieji, Seven (108bb05fa).
   The sliding boxes are now multiplied by a fixed unit. -/
open Seven Finset NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection
open Real Filter
variable {m t₀ T₀ h d n N l k D : ℕ} {z : O} {u : Oˣ} {ε δ t c C : ℝ}
variable (q : FiberShell m z ε δ c C t) [Fintype (Γ n)]
    {N : ℕ} [Fintype (Γ N)] {P : Type*} [Fintype P] (J : P → Ideal O)
    [∀ p, Fintype (O ⧸ J p)] [∀ p, Nontrivial (O ⧸ J p)]
    (hj : ∀ p, principalGrid N ≤ J p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem wide_move (h : Pass n d D u δ t) (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hl : principalGrid N ≤ principalGrid n)
    (hN : n ≤ N) (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    {R₁ : ℝ} (hR : R₁ ≤ 0.01 * slideBudget t)
    (hb : sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t)
    (hb₀ : 0 < sieveB (fun p => O ⧸ J p))
    (hr : gainRate (fun p => O ⧸ J p) ≤ t^100)
    (j₀ : Fin 4) (E : Finset (AddChar (Γ N) ℂ)) (E' : Finset (AddChar (Γ n) ℂ))
    (f : AddChar (Γ N) ℂ → ℝ) (hf : ∀ ξ ∈ E, 2 ≤ f ξ)
    (hkeep : ((slideBox N d).card : ℝ) / 2 * fiberWeight (q.slideSource n j₀) E' ≤
      ∑ x, fiberWeight (slide (drift hl u) (slideBox N d) (q.slideSource n j₀) x) E)
    (k : ℕ) (T : ℝ) (hcert : ∀ y ≤ (0:ℝ), ∃ U,
      RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (chargedMask (fun p => O ⧸ J p) (slideMap J hj) T f)
        (exp (-0.1 * slideBudget t)^2) U) :
    gainRate (fun p => O ⧸ J p) *
      fiberWeight (q.slideSource n j₀)
        E' ≤
      4 * totalMass (q.F n) := by
  let A := slideBudget t
  let F := fun p => O ⧸ J p
  have hA : 1000000 ≤ A := ht.budget
  have hA₀ : 0 ≤ A := by linarith
  have h₀ := h.grid
  have hd := h.positive
  have hD := h.lower
  have hN' : d < N := by omega
  have hr₀ := (gainRate_pos F).le
  have hM := q.drift_room (n:=n) hA hr₀ (hr.trans ht.large) (ht.price q)
    h.centers ht.scale he he'
  have hM' : 20*gainRate F*(d:ℝ)^8*(gainRate F+1)*exp (-0.1*A)*
      slidePrice (gridSide δ (scaleT t)) D ⌊exp (2*A)⌋₊ 40 ≤ totalMass (q.F n) := by
    refine le_trans ?_ hM
    have hP : 0 ≤ slidePrice (gridSide δ (scaleT t)) D ⌊exp (2*A)⌋₊ 40 := by
      unfold slidePrice; positivity
    gcongr
    exact h.short
  have hq : ∀ I ∈ chargeSet F (A+R₁), ∀ I' ∈ chargeSet F (A+R₁),
      (∏ p ∈ I ∪ I', Fintype.card (F p)) < ⌊exp A⌋₊^8 := by
    intro I hi I' hi'
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (union_volume F hA₀ hR hi hi').trans_lt (slide_crt_size hA).1
  have hL : ((realLabels F (chargeSet F (A+R₁))).card:ℝ) * exp (-4*A) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (labels_bound F hA₀ hR hb) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith
  exact q.drift_final hl J hj h.size (hd.trans_le hD) h₀ hN' hc hJ hcop hd (slide_control_floor hA).2.1
    (slide_control hA ht.geo) hq (exp_pos _).le (slide_crt_size hA).2 hL hr₀
    (exp_pos _) (exp_le_one_iff.mpr (by unfold A; linarith [ht.budget])) hM' _ _ _
    (ramp_lower f hr₀) (penaltyRate_pos F hb₀ k).le (charged_fixed F (slideMap J hj) T f)
    (fun y hy => hcert y hy.2) j₀ _ _ (ramp_upper f hr₀ hf)
    hkeep

end ConeSelection
end
end Sixteen

end

section
-- BoxOrbit
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}

def plane (n m : ℕ) (z : O) (t : ℝ) (ξ : AddChar (Γ n) ℂ) :=
  ‖𝔼 w : ↥(baseBox m t), ξ (gridMap n (z*(unitScale m w.val : O)))‖

lemma plane_iff (ξ : AddChar (Γ n) ℂ) :
    ξ ∈ tableEvent n z m (scaleT t) {()} (fun _ _ => 1) a ↔ a ≤ plane n m z t ξ := by
  have hp : 0 < ((baseBox m t).card:ℝ) := by
    rw [baseBox,unitSquare_card]
    positivity
  simp only [tableEvent,mem_filter,mem_univ,true_and,mem_singleton,exists_const,one_mul,
    plane,Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_coe,norm_div,Complex.norm_natCast,le_div_iff₀ hp]
  exact iff_of_eq (congrArg (fun x : ℂ => a * (baseBox m t).card ≤ ‖x‖)
    (fiber_sum_reindex (s:=baseBox m t) (Equiv.refl _)
      (fun w => ξ (unitQ (gridMap n) m z w))).symm)

def central_table (n m : ℕ) (z : O) (c t c₀ c₁ K₀ : ℝ) :=
  ∀ v, K₀ ≤ v → v * highWidth t ^ 40 ≤ t^100 →
    SlideInput n c t (midGain t c₀ c₁ v) v m z ({()} : Finset Unit) (fun _ _ => 1)

set_option maxRecDepth 4096 in
lemma central_make (h : Sixteen.Aux.Good t) (hn : 0 < n)
    (ha : Sixteen.Aux.Range m t K₀ c₀ c₁) (hr : Sixteen.Aux.Ready m z' t c 1) :
    central_table n m z' c t (exp (-c₀)/64) (exp (-c₁)/64) K₀ := by
  obtain ⟨r,hm,ht⟩ := h
  intro v hv hv'
  have hw := singleton_table m ha.log_one
  rw [midGain]
  split
  · exact (ha.low v hv (by assumption)).slide hr hw hm ht hn
  · exact (ha.high v (le_of_not_ge (by assumption)) hv').slide hr hw hm ht ha.scale hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem central_point (q : FiberShell m z ε δ c C t) (ht : SlideReady m z δ t)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 ≤ c)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hK : 1 ≤ K₀)
    (h : central_table n m z' c t c₀ c₁ K₀) (hM : 0 < M) (hr : MidRates t c₀ c₁ K₀ M)
    (hp : Pass n (smallSide ρ t) (bigSide ρ t) u δ t) (ht₀ : Accurate ρ t)
    (hZ : ∀ i ∈ baseBox m t, CMGold.ht (unitFrequency m z' i) ≤ Three.rangeB ρ t)
    (j₀ : Fin 4) (x : ℝ) (hx : entryCut t ≤ x) (hx' : x < midCut t) :
    x * upperMass (fun ξ => ‖fiberFourier (q.slideSource n j₀) ξ‖^2)
      (plane n m ((u:O)*z') t) (x/5) ≤ 80 * lowBase t * totalMass (q.F n) / (M*log t) := by
  let v := x / (20 * lowBase t)
  have hb := lowBase_pos hr.large
  have heq : x = 20*v*lowBase t := by unfold v;field_simp
  obtain ⟨hv,hv',h₂⟩ := hr.range (hx.trans_eq heq) (heq.symm.trans_lt hx')
  obtain ⟨N,_,P,_,J,_,_,hj,R₁,f,k,hl,hN,hJ,hcop,hR,hb',hb₀,hr',hg,hf,hcert⟩ :=
    h v hv hv'
  have hu : ∀ _r ∈ ({()} : Finset Unit),
      ∑ _w ∈ unitSquare m (scaleT t), ‖(1:ℂ)‖^2 ≤ 3*(unitSquare m (scaleT t)).card/2 := by
    intro _ _
    simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) (unitSquare m (scaleT t)).card]
  have hv₀ := hK.trans hv
  have hN' : smallSide ρ t < N := by have := hp.grid;have := hp.lower;omega
  have hw := ht₀.base ht.loglarge hv₀
  have hk := drift_table u hl hN' hp.positive ((exp_pos _).trans_le hw) (ht₀.cost hw)
    m (scaleT t) z' hZ {()} (fun _ _ => 1) hu (q.slideSource n j₀)
  have h₃ := q.drift_grid J hj hp ht he he' hc hl hN hJ hcop hR hb' hb₀ hr' j₀ _ _ f hf hk k hcert
  rw [heq, show 20*v*lowBase t/5 = 4*(v*lowBase t) by ring]
  have hid : upperMass (fun ξ => ‖fiberFourier (q.slideSource n j₀) ξ‖^2)
      (plane n m ((u:O)*z') t) (4*(v*lowBase t)) =
      fiberWeight (q.slideSource n j₀)
        (tableEvent n ((u:O)*z') m (scaleT t) {()} (fun _ _ => 1) (4*(v*lowBase t))) := by
    simp only [upperMass,fiberWeight,plane_iff]
  rw [hid]
  exact mid_point_size hM (zero_lt_one.trans_le hr.size) hb (fiber_weight_nonneg _ _)
    ((hr.gain hv₀ h₀ h₁ h₂).trans hg) h₃

end
end Sixteen.Front.Slide

end

section
-- MiddleOrbit
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}

def above (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) (d : ℝ) :=
  𝔼 ξ, if d ≤ H ξ then H ξ * ‖fiberFourier f ξ‖^2 else 0

lemma above_small (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) {d D : ℝ}
    (he : 0 ≤ D) (hh : D ≤ d) : above f H d ≤ above f H D := by
  apply expect_le_expect
  intro ξ _
  by_cases hx : d ≤ H ξ
  · rw [ite_eq_left hx,ite_eq_left (hh.trans hx)]
  rw [ite_eq_right hx]
  split
  · exact mul_nonneg (he.trans (by assumption)) (sq_nonneg _)
  · exact le_rfl

lemma above_step (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) {d D B : ℝ}
    (hd : 0 ≤ d) (he : d ≤ D) (hD : D ≤ 2*d) (hB : 0 ≤ B)
    (hm : d * upperMass (fun ξ => ‖fiberFourier f ξ‖^2) H (d/5) ≤ B) :
    above f H d ≤ above f H D + 432*B := by
  have hk := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)
  apply le_trans _ (add_le_add le_rfl (show 2*(d*upperMass _ H (d/5)) ≤ 432*B by linarith only [hk,hB]))
  rw [above,above,upperMass,mul_expect,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  by_cases hx : D ≤ H ξ
  · rw [ite_eq_left (he.trans hx),ite_eq_left hx,ite_eq_left
      (show d/5 ≤ H ξ by linarith only [hd,he,hx])]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hx,zero_add]
  by_cases hy : d ≤ H ξ
  · rw [ite_eq_left hy,ite_eq_left (show d/5 ≤ H ξ by linarith only [hy,hd]),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((lt_of_not_ge hx).le.trans hD) (sq_nonneg _)
  rw [ite_eq_right hy]
  split <;> positivity

lemma above_interval (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) {d D B : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ D) (hB : 0 ≤ B)
    (hm : ∀ x, d ≤ x → x < D →
      x*upperMass (fun ξ => ‖fiberFourier f ξ‖^2) H (x/5) ≤ B)
    (r : ℕ) (hn : D ≤ d*2^r) : above f H d ≤ above f H D + 432*r*B := by
  induction r generalizing d with
  | zero =>
    rw [pow_zero,mul_one] at hn
    simpa only [Nat.cast_zero,mul_zero,zero_mul,add_zero] using above_small f H he hn
  | succ r ih =>
    by_cases h : 2*d < D
    · have h₁ := above_step f H hd (by linarith : d ≤ 2*d) le_rfl hB (hm d le_rfl (by linarith))
      have h₂ := ih (d:=2*d) (by positivity) (fun x hx => hm x (by linarith))
        (hn.trans_eq (by rw [pow_succ];ring))
      push_cast
      linarith only [h₁,h₂]
    by_cases h' : d < D
    · apply le_trans (above_step f H hd h'.le (le_of_not_gt h) hB (hm d le_rfl h'))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr (Nat.succ_pos _))) hB)
    exact (above_small f H he (le_of_not_gt h')).trans (le_add_of_nonneg_right (by positivity))

end
end Sixteen.Front.Slide

end

section
-- OrbitRange
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem orbit_middle (hm : 0 < m) (hz : z' ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (h : 0 < e)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/1000000) (hmρ : 1 ≤ ρ*narrowing m) (z : O) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t → ∀ (q : FiberShell m z ε δ c C t)
      (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      ∀ u : Oˣ, geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) →
      ∀ j : Fin 4, above (q.slideSource n j) (plane n m ((u:O)*z') t) (entryCut t) ≤
        above (q.slideSource n j) (plane n m ((u:O)*z') t) (midCut t) +
         e*q.density*totalMass (q.F n) := by
  obtain ⟨a,b,ha,_,hp⟩ := density_moved m (z:=z)
  obtain ⟨K₀,B,B',hK,hx⟩ := range_exists hm
  let M := 7000000 / (e*a)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [slideReady_eventually hm z hd,midRates_top (exp (-B)/64) (exp (-B')/64) K₀ M,
    hp,hx,ready_eventually hm hz hc (le_refl 1),pass_eventually hρ hρ' he hd,accurate hρ,
    Three.tight_both (show 0 < 1 by decide) hm hρ hmρ z']
    with t ht hr hu hh hy hpass hacc hZ hgood q n _ hg u hU j
  have hN : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) hg)
  have hs' := (hpass n u hg hU).grid
  have hs := (sum_nonneg fun _ _ => sq_nonneg _).trans
    (q.slideSource_mass (show gridSide δ (scaleT t) < n by omega) j)
  have hb := lowBase_pos hr.large
  have hl := zero_lt_one.trans_le hr.size
  have hD : 0 ≤ entryCut t := by unfold entryCut; positivity
  have hE : 0 ≤ midCut t := by unfold midCut highWidth; positivity
  have hP : (a/log t)*lowBase t ≤ q.density := by
    rw [lowBase,← mul_div_assoc,div_le_iff₀ (pow_pos ht.pos 100)]
    refine le_trans ?_ (hu q).1
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hl.le,le_self_pow₀ hr.size (by norm_num)⟩) ha.le
  have hM' : 0 < M*log t := mul_pos hM hl
  have hB : 0 ≤ 80*lowBase t*totalMass (q.F n)/(M*log t*log t) := by positivity
  refine (above_interval _ _ hD hE hB
    (central_point q ht he he' hc.le (by positivity : 0 < exp (-B)/64)
      (by positivity : 0 < exp (-B')/64) hK (central_make hgood hN hh hy) hM' hr
      (hpass n u hg hU) hacc hZ.2 j) _ hr.cover).trans ?_
  refine add_le_add le_rfl ((mid_sum_size hM' hl hb (div_pos ha hl) hs hP hr.height).trans_eq ?_)
  rw [show 7000000/(M*log t*(a/log t)) = e by unfold M; field_simp]

end
end Sixteen.Front.Slide

end

section
-- WideOrbit
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {r s L B₀ d₀ : ℝ}
  {W : Finset (AddChar (Γ n) ℂ)}

def images (u : Oˣ) (W : Finset (AddChar (Γ n) ℂ)) :=
  W.image fun χ => χ.compAddMonoidHom (drift (le_refl (principalGrid n)) u)

def bundle (W : Finset (AddChar (Γ n) ℂ)) (H : AddChar (Γ n) ℂ → ℝ) (a : ℝ) :=
  univ.filter fun ξ => ∃ χ ∈ W, a ≤ H (ξ-χ)

lemma image_wave (χ : AddChar (Γ n) ℂ) (i : ℤ × ℤ) :
    widePhase m z (χ.compAddMonoidHom (drift (le_refl (principalGrid n)) u)) i =
    (-χ) (unitQ (gridMap n) m ((u:O)*z) i) := by
  simp only [widePhase,unitQ,unitFrequency,AddChar.neg_apply,AddChar.compAddMonoidHom_apply,
    map_neg,drift_mk,mul_assoc]

lemma images_iff (u : Oˣ) (W : Finset (AddChar (Γ n) ℂ)) :
    tableEvent n ((u:O)*z) m (scaleT t) (images u W) (widePhase m z) a =
      bundle W (plane n m ((u:O)*z) t) a := by
  ext ξ
  simp only [bundle,mem_filter,mem_univ,true_and,← plane_iff,tableEvent,mem_singleton,
    exists_const,images,exists_mem_image,image_wave,sub_eq_add_neg,AddChar.add_apply,one_mul]
  exact exists_congr fun χ => and_congr_right fun _ => by simp only [mul_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma wide_bound (q : FiberShell m z ε δ c C t)
    (hp : Pass n (smallSide ρ t) (bigSide ρ t) u δ t) (ht₀ : Accurate ρ t)
    (hZ : ∀ i ∈ baseBox m t, CMGold.ht (unitFrequency m z' i) ≤ Three.rangeB ρ t)
    (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 ≤ c)
    (j : Fin 4) (hv : 1 ≤ v) (hs : WideSlideInput n c t r v m z' (images u W)
      (widePhase m z')) :
    r * fiberWeight (q.slideSource n j)
      (bundle W (plane n m ((u:O)*z') t) (4*v*lowBase t)) ≤
      4 * totalMass (q.F n) := by
  obtain ⟨N,_,P,_,J,_,_,hj,R₁,f,k,T,hl,hN,hJ,hcop,hR,hb,hb₀,hr,hg,hf,hcert⟩ := hs
  rw [← images_iff, mul_assoc 4 v]
  have hN' : smallSide ρ t < N := by have := hp.grid;have := hp.lower;omega
  have hw := ht₀.base ht.loglarge hv
  have hk := drift_table u hl hN' hp.positive ((exp_pos _).trans_le hw) (ht₀.cost hw)
    m (scaleT t) z' hZ (images u W) (widePhase m z') (fun χ _ => widePhase_energy m _ _ χ)
    (q.slideSource n j)
  exact (mul_le_mul_of_nonneg_right hg (fiber_weight_nonneg _ _)).trans
    (q.wide_move J hj hp ht he he' hc hl hN hJ hcop hR hb hb₀ hr j _ _ f hf hk k T hcert)


end
end Sixteen.Front.Slide

end

section
-- WideRelease
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {r s L B₀ d₀ : ℝ}
  {W : Finset (AddChar (Γ n) ℂ)}

def OpenBound (q : FiberShell m z ε δ c C t) (n : ℕ) [Fintype (Γ n)]
    (H : AddChar (Γ n) ℂ → ℝ) (M : ℝ) :=
  ∀ W : Finset (AddChar (Γ n) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) →
    ∀ a, midCut t / 50 ≤ a → a ≤ 1 → ∀ j : Fin 4,
      fiberWeight (q.slideSource n j) (bundle W H a) ≤
        M * (highStart t / (sqrt a * t^100)) * totalMass (q.F n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
lemma orbit_wide (w : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℕ}, 0 < m → narrowing m = w → ∀ {z' : O} {ε δ c C ρ : ℝ}, z' ≠ 0 →
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      0 < ρ → ρ ≤ 1/1000000 → 1 ≤ ρ*narrowing m → ∀ z : O,
      ∀ᶠ t in atTop, Sixteen.Aux.Good t → ∀ (q : FiberShell m z ε δ c C t)
      (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      ∀ u : Oˣ, geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) →
      OpenBound q n (plane n m ((u:O)*z') t) D := by
  obtain ⟨b,hb,h⟩ := Sixteen.Aux.Strip.uniform_tail w
  obtain ⟨B,hB,h'⟩ := chargedBand_eventually
  let d := min (1/100000) (b/(40*(B+1)))
  have hbp : 0 < 40*(B+1) := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hx : (40*(B+1))*d ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hbp).mp (min_le_right _ _)
  refine ⟨1024 / (exp (-B) * d),by positivity,?_⟩
  intro m hm hw z' ε δ c C ρ hz he he' hδ hc hρ hρ' hmρ z
  filter_upwards [h hm hw,h' d hd (min_le_left _ _),ready_eventually hm hz hc (le_refl 1),
    slideReady_eventually hm z hδ,pass_eventually hρ hρ' he hδ,accurate hρ,
    Three.tight_both (show 0 < 1 by decide) hm hρ hmρ z']
    with t hw ha hr hs hpass hacc hZ hg q n _ hgn u hu W hW a ha₁ ha₂ j
  have hn₀ : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) hgn)
  have ha₀ : 0 < midCut t := by
    have hl := log_pos ha.start
    unfold midCut highWidth
    positivity
  have ha' : midCut t/1000 ≤ a/16 := by linarith
  have hu' : a/16 ≤ 1 := by linarith
  have hW' : ((images u W).card:ℝ) ≤ (t^100)^(highK t) :=
    (Nat.cast_le.mpr card_image_le).trans hW
  have hs' := ha.slide hr ha' hu' (hw hg) hx (images u W) hW' hn₀ hg
  have heq := wide_bound q (hpass n u hgn hu) hacc hZ.2 hs he he' hc.le j (ha.speed_one ha') hs'
  rw [mul_assoc 4, ha.speed_base, show 4 * (4 * (a/16)) = a by ring] at heq
  exact wide_divide ha.rpos ha.pos (zero_lt_one.trans ha.start) (by linarith) heq

end
end Sixteen.Front.Slide

end

section
-- OrbitMoments
/- Adapted from PreGate (community conductor 20, d6fe13e96 and
   @zhengjieji, Seven 108bb05fa, Apache-2.0). -/
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {r s L B₀ d₀ : ℝ}
  {W : Finset (AddChar (Γ n) ℂ)}


variable {N : ℕ} [Fintype (Γ N)]
    (q : FiberShell m z ε δ c C t)
    (hg : gridSide δ (scaleT t)+2*D < n)
    {I : Type*} [Fintype I] (v₀ : I → O)
include hg

lemma moving_base (hn : n ≤ N) (k : Fin 4)
    (d : O) (hd : ht d ≤ 2*D) :
    preMoment (gridMap N) v₀ (q.F N k) 0 d =
      ∑ x ∈ q.cell, q.P k x * q.P k (x+d) := by
  rw [preMoment_zero]
  refine lift_product (gridMap N) q.cell (q.P k) (q.P k) (q.P_support k) d ?_
  intro x hx y hy he
  apply gridMap_eq_of_ht _ he
  rw [show y - (x+d) = (y-x)-d by ring]
  have h' : (gridSide δ (scaleT t):ℝ)+2*D < n := by exact_mod_cast hg
  exact (ht_sub_le _ _).trans_lt ((add_le_add (coneCell_ht hy hx) hd).trans_lt
    (h'.trans_le (Nat.cast_le.mpr hn)))

lemma moving_equal (hn : n ≤ N) (k : Fin 4)
    {B : ℝ} (hv : ∀ i, ht (v₀ i) ≤ B)
    (r : ℕ) (d : O) (hd : ht d + 2*r*B ≤ 2*D) :
    preMoment (gridMap n) v₀ (q.F n k) r d =
      preMoment (gridMap N) v₀ (q.F N k) r d := by
  induction r generalizing d with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at hd
    rw [moving_base q hg v₀ le_rfl k d hd, moving_base q hg v₀ hn k d hd]
  | succ r ih =>
    rw [preMoment_next,preMoment_next]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ih _ ?_
    rw [Nat.cast_succ] at hd
    linarith only [hd,hv i,hv j,ht_add_le d (v₀ i - v₀ j),ht_sub_le (v₀ i) (v₀ j)]


omit hg in
lemma plane_range (m : ℕ) (z : O) (t : ℝ) (n : ℕ) [Fintype (Γ n)]
    (ξ : AddChar (Γ n) ℂ) : plane n m z t ξ ∈ Set.Icc (0:ℝ) 1 := by
  let _ : Nonempty ↥(baseBox m t) := (card_pos.mp (by rw [baseBox,unitSquare_card];positivity :
    0 < (baseBox m t).card)).to_subtype
  refine ⟨norm_nonneg _,(RCLike.norm_expect_le (K:=ℂ)).trans ?_⟩
  exact expect_le univ_nonempty fun _ _ => (AddChar.norm_apply _ _).le

set_option maxRecDepth 4096 in
lemma moving_power (hn : n ≤ N) (k : Fin 4)
    {Y : ℝ} (hv : ∀ i ∈ baseBox m t, ht (unitFrequency m z' i) ≤ Y)
    (hY : 0 ≤ Y) (hw : (bridgeOrder t:ℝ)*Y ≤ D) (r : ℕ) (hr : r ≤ bridgeOrder t) :
    (𝔼 ξ, ‖realTransform (q.F n k) ξ‖^2 * ((plane n m z' t ξ)^2)^r) =
    𝔼 ξ, ‖realTransform (q.F N k) ξ‖^2 * ((plane N m z' t ξ)^2)^r := by
  let v₁ := fun i : ↥(baseBox m t) => unitFrequency m z' i.val
  have hx : ht (0:O) + 2*r*Y ≤ 2*D := by
    rw [ht_zero,zero_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hY).trans hw) (by norm_num)
  have he := moving_equal q hg v₁ hn k (fun i => hv i.val i.property) r 0 hx
  simp only [preMoment,map_zero,AddChar.map_zero_eq_one,Complex.one_re,mul_one] at he
  exact he

omit hg in
set_option maxRecDepth 4096 in
lemma fits_power (hρ : ρ ≤ 1/1000000) (h : Accurate ρ t)
    (hu : geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100))
    (hx : ∀ i ∈ baseBox m t, ht (unitFrequency m z' i) ≤ Three.rangeB ρ t) :
    ∃ Y : ℝ, (∀ i ∈ baseBox m t, ht (unitFrequency m ((u:O)*z') i) ≤ Y) ∧
      0 ≤ Y ∧ (bridgeOrder t:ℝ)*Y ≤ bigSide ρ t := by
  have hh := h.large
  have hl := mul_le_mul_of_nonneg_right hρ (show (0:ℝ) ≤ t^100 by positivity)
  refine ⟨exp ((1-2*ρ)*t^100),?_,(exp_pos _).le,?_⟩
  · intro i hi
    rw [unitFrequency,mul_assoc]
    refine (ht_mul_le _ _).trans ((mul_le_mul hu
      ((hx i hi).trans (Nat.floor_le (exp_pos _).le)) (ht_nonneg _) (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    linarith only [hh]
  have hb : (bridgeOrder t:ℝ) ≤ exp (ρ/10*t^100) :=
    (Nat.floor_le (show 0 ≤ t^100 by positivity)).trans
      ((le_self_pow₀ h.long (by decide : 2 ≠ 0)).trans h.growth)
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact slide_floor (by linarith only [hh]) (by linarith only [hh,hl])

end
end Sixteen.Front.Slide

end

section
-- OrbitTransfer
/- Adapted from PreGate (community conductor 20, d6fe13e96 and
   @zhengjieji, Seven 108bb05fa, Apache-2.0). -/
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {r s L B₀ d₀ : ℝ}
  {W : Finset (AddChar (Γ n) ℂ)}


variable {N : ℕ} [Fintype (Γ N)]
    (q : FiberShell m z ε δ c C t)
    (hg : gridSide δ (scaleT t)+2*D < n)
include hg
open scoped ComplexConjugate

lemma moving_mass (hN : n ≤ N) (k : Fin 4) :
    (𝔼 ξ, ‖realTransform (q.F N k) ξ‖^2) ≤ totalMass (q.F n) := by
  have hq : Set.InjOn (gridMap N) (↑q.cell : Set O) := by
    intro x hx y hy he
    exact gridMap_eq_of_ht ((coneCell_ht hx hy).trans_lt
      (((Nat.cast_lt (α:=ℝ)).mpr (show gridSide δ (scaleT t) < n by omega)).trans_le
        (Nat.cast_le.mpr hN))) he
  rw [q.F_mass,← q.F_mass N,realTransform,fiber_fourier_parseval]
  simp only [Complex.norm_real, Real.norm_eq_abs,sq_abs]
  exact binary_mass _ (q.F_indicator hq) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma moving_transfer (h : SlideReady m z δ t) {Y : ℝ}
    (hv : ∀ i ∈ baseBox m t, ht (unitFrequency m z' i) ≤ Y)
    (hY : 0 ≤ Y) (hw : (bridgeOrder t:ℝ)*Y ≤ D) (hN : n ≤ N)
    (ht : 1000 ≤ t) (ha : 1/t ≤ a) (ha' : a ≤ 1/10) (k : Fin 4) :
    upperMass (fun ξ => ‖realTransform (q.F n k) ξ‖^2) (plane n m z' t) (2*a) ≤
      4 * gateMass (q.slideSource N k) (plane N m z' t) a +
        2 * (t^200)⁻¹ * totalMass (q.F n) := by
  let B := fun x => Gate.area (bridgeOrder t) (2*a^2) (x^2)
  have he : (𝔼 ξ, ‖realTransform (q.F n k) ξ‖^2 * B (plane n m z' t ξ)) =
      𝔼 ξ, ‖realTransform (q.F N k) ξ‖^2 * B (plane N m z' t ξ) :=
    preArea (P := fun ξ => ‖realTransform (q.F n k) ξ‖^2)
      (H := fun ξ => (plane n m z' t ξ)^2)
      (Q := fun ξ => ‖realTransform (q.F N k) ξ‖^2)
      (B := fun ξ => (plane N m z' t ξ)^2)
      (moving_power q hg hN k hv hY hw) _
  apply le_trans (b := 2 * (𝔼 ξ, ‖realTransform (q.F n k) ξ‖^2 *
      B (plane n m z' t ξ)))
  · rw [upperMass,mul_expect]
    refine expect_le_expect fun ξ _ => ?_
    have hx := plane_range m z' t n ξ
    unfold B
    split
    · next hξ =>
      nlinarith only [mul_le_mul_of_nonneg_left (pre_gate_above ht ha ha' hx hξ)
        (sq_nonneg (‖realTransform (q.F n k) ξ‖))]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (Gate.area_bounds ⟨sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩ _ _).1)
  rw [he]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (moving_mass q hg hN k)
    (by have hp := h.pos; positivity)))
  rw [gateMass, mul_expect,mul_expect,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  change 2 * (‖realTransform (q.F N k) ξ‖^2 * Gate.area _ _ _) ≤
    4 * (Gate.gate _ _ * ‖realTransform (q.F N k) ξ‖^2) +
      2 * (t^200)⁻¹ * ‖realTransform (q.F N k) ξ‖^2
  linarith only [mul_le_mul_of_nonneg_left
    (pre_gate_below ht ha ha' (plane_range m z' t N ξ))
    (sq_nonneg (‖realTransform (q.F N k) ξ‖))]


end
end Sixteen.Front.Slide

end

section
-- GateOrbit
/- Adapted from PreGate (community conductor 20, d6fe13e96 and
   @zhengjieji, Seven 108bb05fa, Apache-2.0). -/
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {r s L B₀ d₀ : ℝ}
  {W : Finset (AddChar (Γ n) ℂ)}


def Screened (q : FiberShell m z ε δ c C t) (n : ℕ) (y : O) (E : ℝ) :=
  ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∀ k : Fin 4,
    ∃ (N : ℕ) (_ : Fintype (Γ N)), n ≤ N ∧ principalGrid N ≤ principalGrid n ∧
    ∃ W : Finset (AddChar (Γ N) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) ∧
    ∃ J : Γ N → ℂ, (∀ x, J x * q.slideSource N k x = q.slideSource N k x) ∧
      (∀ ξ ∉ W, fiberFourier J ξ = 0) ∧
      let f := gateSource (q.slideSource N k) (plane N m y t) a
      highStart t * (∑ x, ‖J x * f x‖^2) ≤
        E / sqrt (sqrt a) * q.density * t^100 * ((∑ x, ‖f x‖^2) +
          q.density * totalMass (q.F N))

variable {E : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
lemma orbit_point (q : FiberShell m z ε δ c C t)
    (hg : gridSide δ (scaleT t)+2*d < n)
    {Y : ℝ} (hv : ∀ i ∈ baseBox m t, ht (unitFrequency m z' i) ≤ Y)
    (hY : 0 ≤ Y) (hw₀ : (bridgeOrder t:ℝ)*Y ≤ d)
    (ht : 1000 ≤ t) (hs : SlideReady m z δ t)
    (h₀ : 1/t ≤ midCut t / 10) (h₁ : (t^200)⁻¹ ≤ q.density)
    (hD : 0 < M) (hE : 0 < E)
    (hw : ∀ N : ℕ, ∀ [Fintype (Γ N)], n ≤ N → OpenBound q N (plane N m z' t) M)
    (hp : Screened q n z' E)
    (k : Fin 4) (x : ℝ) (hx : midCut t ≤ x) (hu : x ≤ 1) :
    x * upperMass (fun ξ => ‖fiberFourier (q.slideSource n k) ξ‖^2)
      (plane n m z' t) (x/5) ≤
      preCost M E * (q.density * totalMass (q.F n)) * fourthRoot x := by
  let a := x/10
  have ha : midCut t/10 ≤ a := by unfold a; linarith
  have ht' := hs.pos
  have ha₀ : 0 < a := (one_div_pos.mpr ht').trans_le (h₀.trans ha)
  have ha₁ : a ≤ 1/10 := by unfold a; linarith
  have ha₂ : a ≤ 1 := by linarith
  obtain ⟨N,hN,hn,_,W,hW,J,hJ,hj,hcost⟩ := hp a ha ha₂ k
  let f := q.slideSource N k
  let H := plane N m z' t
  let V := ∑ y, ‖J y * gateSource f H a y‖^2
  have hh : ∀ ξ, H ξ ∈ Set.Icc (0:ℝ) 1 := plane_range _ _ _ _
  have hw' := hw N hn W hW (a/2) (by linarith) (by linarith) k
  dsimp only at hcost
  rw [q.F_mass, ← q.F_mass n] at hw' hcost
  have hb := gateSource_energy f hh ha₀ ha₂
  have hX := (sum_nonneg fun _ _ => sq_nonneg _).trans hb
  have hP := (q.density_pos hs.scale).le
  have hM := (sum_nonneg fun _ _ => sq_nonneg _).trans
    (q.slideSource_mass (show gridSide δ (scaleT t) < n by omega) k)
  have hL : 0 < t^100 := pow_pos ht' _
  have hR : 0 < highStart t :=
    (mul_pos (by norm_num : (0:ℝ) < 1000000) (log_pos (one_lt_pow₀ (by linarith) (by decide))))
      |>.trans_le (highStart_bounds hs.loglarge).1
  have heq : x = 10*a := by unfold a; ring
  rw [heq,show 10*a/5 = 2*a by ring]
  refine pre_scalar (X:=gateMass f H a) (V:=V) hD hE hR hL hP hM ha₀ ha₂ hX ?_ ?_ ?_
  · exact (gateMass_cauchy f hh ha₀ ha₂ W J hJ hj).trans
      (mul_le_mul_of_nonneg_right hw' (sum_nonneg fun _ _ => sq_nonneg _))
  · exact hcost.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity))
  exact (moving_transfer q hg hs hv hY hw₀ hn ht (h₀.trans ha) ha₁ k).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) hM))


end
end Sixteen.Front.Slide

end

section
-- OrbitBreak
/- Adapted from PreGate (community conductor 20, d6fe13e96 and
   @zhengjieji, Seven 108bb05fa, Apache-2.0). -/
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {r s L B₀ d₀ : ℝ}
  {W : Finset (AddChar (Γ n) ℂ)}

lemma gate_cut (h : 0 < e) {D E : ℝ} (hD : 0 < D) (hE : 0 < E) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 8640 * preCost D E * fourthRoot θ ≤ e := by
  let A := 8640 * preCost D E
  have hp : 0 < A := by unfold A preCost; positivity
  let u := min 1 (e/A)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u^4,by positivity,pow_le_one₀ hu.le (min_le_left _ _),?_⟩
  have he : fourthRoot (u^4) = u := by
    rw [fourthRoot,show 4=2*2 by rfl,pow_mul,sqrt_sq (by positivity),sqrt_sq hu.le]
  rw [he,mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

variable {m : ℕ} {z : O} {ε δ c C t D E θ : ℝ}

lemma gate_scales (m : ℕ) (z : O) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in atTop, 1000 ≤ t ∧ 0 < midCut t ∧ midCut t ≤ θ ∧
      1/t ≤ midCut t/10 ∧ ∀ q : FiberShell m z ε δ c C t, (t^200)⁻¹ ≤ q.density := by
  obtain ⟨r,_,hr,_,hs⟩ := density_moved m (z:=z)
  have he : Tendsto (fun t => highWidth t ^ 40) atTop atTop :=
    (tendsto_pow_atTop (by decide : 40 ≠ 0)).comp
      ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (1000:ℝ),band_cheap, hs,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1), he.eventually (eventually_ge_atTop (1/θ)),
    eventually_ge_atTop (1/r)] with t ht hh hp hl hx hr'
  have ht' : 0 < t := by linarith
  have hw : 0 < highWidth t ^ 40 := by unfold highWidth; positivity
  have hc : midCut t ≤ θ := by
    rw [midCut, ← one_div, div_le_iff₀ hw,mul_comm]
    exact (div_le_iff₀ hθ).mp hx
  refine ⟨ht,inv_pos.mpr hw,hc,?_,?_⟩
  · rw [midCut,← one_div,div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  intro q
  have hq := (hp q).1
  have h₀ : 1 ≤ r*t^100 := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hr'.trans (le_self_pow₀ (by linarith) (by decide)))
  rw [← one_div,div_le_iff₀ (by positivity),show 200=100+100 by rfl,pow_add,← mul_assoc]
  exact h₀.trans (mul_le_mul_of_nonneg_right hq (by positivity))


def Transfer {t : ℝ} (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) (θ Y e K : ℝ) :=
  above f H (entryCut t) ≤ above f H θ + 2*e*Y ∧
    upperMass (fun ξ => ‖fiberFourier f ξ‖^2) H (θ/5) ≤ K * Y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma combine (f : Γ n → ℂ) (H : AddChar (Γ n) ℂ → ℝ) (hD : 0 < D) (hE : 0 < E)
    (hd : 0 < midCut t) (hd' : midCut t ≤ θ) (hθ : θ ≤ 1)
    (hcost : 8640 * preCost D E * fourthRoot θ ≤ e)
    {Y : ℝ} (hy : 0 ≤ Y)
    (h₀ : above f H (entryCut t) ≤ above f H (midCut t) + e*Y)
    (h₁ : ∀ x, midCut t ≤ x → x ≤ 1 → x * upperMass (fun ξ => ‖fiberFourier f ξ‖^2) H (x/5) ≤
      preCost D E * Y * fourthRoot x) :
    Transfer (t:=t) f H θ Y e (preCost D E*fourthRoot θ/θ) := by
  have hb : 0 ≤ preCost D E * Y := by unfold preCost; positivity
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (θ/midCut t) (by norm_num : (1:ℝ)<2)
  have hc : θ ≤ midCut t * 2^l := by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hl).le
  have hh := bridge_sequence (above f H) hd.le hb (fun x y hx hxy hy' hu =>
    above_step f H (hd.le.trans hx) hxy hu (mul_nonneg hb (sqrt_nonneg _))
      (h₁ x hx (hxy.trans (hy'.trans hθ)))) hd' l hc
  constructor
  · linarith only [h₀,hh,mul_le_mul_of_nonneg_right hcost hy,
      mul_nonneg hb (show 0 ≤ fourthRoot (midCut t) from sqrt_nonneg _)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (hd.trans_le hd')]
  linarith only [h₁ θ hd' hθ]

end
end Sixteen.Front.Slide

end

section
-- PlaneTransfer
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
theorem plane_transfer (w : ℕ) (he₀ : 0 < e) {E : ℝ} (hE : 0 < E) :
    ∃ θ K₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < K₀ ∧
    ∀ {m : ℕ}, 0 < m → narrowing m = w → ∀ {z' : O} {ε δ c C ρ : ℝ}, z' ≠ 0 → 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      0 < ρ → ρ ≤ 1/1000000 → 1 ≤ ρ*narrowing m → ∀ z : O,
      ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t → ∀ (q : FiberShell m z ε δ c C t)
      (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      ∀ u : Oˣ, geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) →
      Screened q n ((u:O)*z') E → ∀ j : Fin 4,
      Transfer (t:=t) (q.slideSource n j) (plane n m ((u:O)*z') t)
        θ (q.density*totalMass (q.F n)) e K₀ := by
  obtain ⟨B,hB,hw⟩ := orbit_wide w
  obtain ⟨θ,hθ,hθ',hc⟩ := gate_cut he₀ hB hE
  have hp := fourthRoot_pos hθ
  refine ⟨θ,preCost B E*fourthRoot θ/θ,hθ,hθ',by unfold preCost; positivity,?_⟩
  intro m hm htie z' ε δ c C ρ hz he he' hd hl hr hr' hmρ z
  filter_upwards [hw hm htie (C:=C) hz he he' hd hl hr hr' hmρ z,
    orbit_middle hm hz he he' hd hl he₀ hr hr' hmρ z C,
    gate_scales (ε:=ε) (δ:=δ) (c:=c) (C:=C) m z hθ,
    slideReady_eventually hm z hd,pass_eventually hr hr' he hd,accurate hr,
    Three.tight_both (show 0 < 1 by decide) hm hr hmρ z']
    with t h₁ h₂ ⟨ht,hb,hb',hsmall,hD⟩ hs hpass hacc hZ hg q n _ hn u hu hscr j
  have hwide (N : ℕ) [Fintype (Γ N)] (hN : n ≤ N) :
      OpenBound q N (plane N m ((u:O)*z') t) B :=
    h₁ hg q N (hn.trans_le (Nat.cast_le.mpr hN)) u hu
  obtain ⟨Y,hv,hY,hm₀⟩ := fits_power hr' hacc hu hZ.2
  have hgrid := (hpass n u hn hu).grid
  have hm' := (sum_nonneg fun _ _ => sq_nonneg _).trans
    (q.slideSource_mass (show gridSide δ (scaleT t) < n by omega) j)
  apply combine _ _ hB hE hb hb' hθ' hc (mul_nonneg (q.density_pos hs.scale).le hm')
  · simpa only [mul_assoc] using h₂ hg q n hn u hu j
  exact orbit_point q hgrid hv hY hm₀ ht hs hsmall (hD q) hB hE hwide hscr j

end
end Sixteen.Front.Slide

end
