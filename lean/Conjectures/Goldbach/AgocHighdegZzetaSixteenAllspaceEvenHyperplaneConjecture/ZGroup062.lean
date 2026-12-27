import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup059
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup061

-- SPDX-License-Identifier: Apache-2.0

section
-- PaintPass
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)
open Linear
variable {α : AddChar (Γ n) ℂ → ℝ} {b₁ : AddChar (Γ n) ℂ → ℂ}
  {N k₀ n₁ n₂ : ℕ} {E L : ℝ} {U V A : Finset O} {f g : O → ℝ}
  {j₁ j₂ : O ⧸ frozenLevel m}

structure Tuned (q : Cluster m z ε δ a C T h S) (π₀ : Γ n →+ (O ⧸ J)) (B : ℕ) (η : ℝ) : Prop where
  chart : Chart (gridMap n) π₀
  nonzero : J ≠ 0
  stable : Stable (gridMap n) J B (5*η)
  pos : 0 ≤ η
  small : η ≤ 1
  detail : ∃ (H k : ℕ) (c : ℤ) (r : ℝ), Scene q n H k J c r η ∧ 64*(k:ℝ)/B ≤ η

lemma Tuned.clear (h : Tuned q π₀ B η) (hj : J ≤ frozenLevel m)
    (hb : Passband (gridMap n) (frozenLevel m) α) (hi : b₁ = observed (paint q n i) α)
    (hQ : J.absNorm ≤ Q^8) (hn : Narrow X Q) :
    subdued (gridMap n) (short (gridMap n) J X Q) (tune (gridMap n) X Q) b₁ B (5*η) ∧
    -(1/1000) ≤ 𝔼 l ∈ targetSet q hj i,
      offset π₀ (short (gridMap n) J X Q) (tune (gridMap n) X Q) b₁ l := by
  obtain ⟨H,k,c,r,hs,hk⟩ := h.detail
  have hc := hs.canvas h.chart hj h.nonzero i
  have hd := fixed_data (gridMap n) h.nonzero hQ hn
  subst b₁
  obtain ⟨h₁,h₂⟩ := hd.quiet h.chart hc (tiling_tight n H k _) h.pos h.small h.stable.pos hk hb.bound
  exact ⟨h₁,hb.base h.chart hj h.nonzero hQ hn hc.classes
    (j:=Ideal.Quotient.mk (frozenLevel m) (mark q i))
    (fun _ hl => (lifts_mem.mp hl).2) h.stable h₂⟩

lemma Tuned.provide (h : Tuned q π₀ B η) (hj : J ≤ frozenLevel m)
    (hb : Passband (gridMap n) (frozenLevel m) α) (hi : b₁ = observed (paint q n i) α)
    (hQ : J.absNorm ≤ Q^8) (hn : Narrow X Q)
    (hc : Cap π₀ (targetSet q hj i) b₁)
    (he : 0 < E) (he' : E ≤ 1/1000)
    (ha : air E (chilled X Q) N (short (gridMap n) J X Q) b₁ ≤ 1/1000)
    (hs : Curves (gridMap n) J B L U V A k₀)
    (hr : ampSum (short (gridMap n) J X Q) b₁ * chilled X Q ≤ L)
    (hu : FitsPair U V A k₀)
    (hf : Spread J U (lifts hj j₁) n₁ f) (hg : Spread J V (lifts hj j₂) n₂ g)
    (hj₁ : IsUnit j₁) (ht : j₁*j₂ = Ideal.Quotient.mk (frozenLevel m) (mark q i)) :
    FixedPass (gridMap n) π₀ U V f g b₁ (short (gridMap n) J X Q) (tune (gridMap n) X Q)
      n₁ n₂ N E (chilled X Q) (lifts hj j₁) (lifts hj j₂) (targetSet q hj i) := by
  obtain ⟨hw,hl⟩ := h.clear hj hb hi hQ hn
  have hp := paired_lifts hj hj₁ j₂
  rw [ht] at hp
  have hD : (targetSet q hj i).Nonempty := lifts_pos hj (q.hw i)
  have hd : FixedData (gridMap n) J (short (gridMap n) J X Q)
    (tune (gridMap n) X Q) (chilled X Q) := fixed_data _ h.nonzero hQ hn
  exact hd.pass h.chart h.stable hw (chilled_pos _ _) hs hr hu hf hg hp
    ⟨hD,hc.mean hD hd h.chart,hl,ha,he,he'⟩

end
end Sixteen.Front.Fixed

end

section
-- ProperGrid
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)
open Angles (portion portion_pos Flat flatWidth flatWidth_pos central)
variable {β : ℝ}

def residueMap (hle : principalGrid n ≤ J) : Γ n →+ (O ⧸ J) :=
  (Ideal.Quotient.factor hle).toAddMonoidHom

lemma grid_chart (hle : principalGrid n ≤ J) : Chart (gridMap n) (residueMap hle) :=
  ⟨Ideal.Quotient.mk_surjective,fun y => Ideal.Quotient.factor_mk hle y⟩

lemma frozen_cone (q : Cluster m z ε δ a C T h S) :
    spanI (coneLevel (frozenLevel m) q.D) = frozenLevel m := by
  letI : IsPrincipalIdealRing O := sixteen_pid
  rw [q.dempty,coneLevel,prod_empty,Nat.cast_one,mul_one,spanI_gen]

lemma choose_grid (q : Cluster m z ε δ a C T h S) (hj : J ≤ frozenLevel m)
    (hd : J.absNorm ∣ H) (hH : 0 < H) (he : 0 < ε) (hs : H ≤ ε/2*h) :
    ∃ g : Grid q, principalGrid g.n ≤ J ∧ H ∣ g.n := by
  let t := (1+ε/2)*h
  let k := ⌊t/H⌋₊ + 1
  let w := H*k
  have hl : t < w := by
    rw [show w = H*k by rfl, Nat.cast_mul,mul_comm,←div_lt_iff₀ (by positivity : 0 < (H:ℝ))]
    simp only [k,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hu : (w:ℝ) ≤ (1+ε)*h := by
    have ht : 0 ≤ t := by unfold t;positivity
    have hm := (le_div_iff₀ (by positivity : 0 < (H:ℝ))).mp
      (Nat.floor_le (show 0 ≤ t/H by positivity))
    unfold w k
    push_cast
    unfold t at hm
    linarith only [hs,hm]
  have hp : 0 < w := Nat.cast_pos.mp (lt_of_le_of_lt (by unfold t; positivity) hl)
  have hw : principalGrid w ≤ J := by
    rw [principalGrid,Ideal.span_singleton_le_iff_mem]
    obtain ⟨v,hv⟩ := dvd_trans hd (show H ∣ w from dvd_mul_right _ _)
    rw [hv,Nat.cast_mul,mul_comm]
    exact J.mul_mem_left _ (Ideal.absNorm_mem J)
  have hf : Finite (Γ w) := (Ideal.absNorm_ne_zero_iff _).mp
    (by rw [principal_grid_norm];positivity)
  exact ⟨⟨w,hf,by rw [frozen_cone];exact hw.trans hj,hl,hu⟩,hw,dvd_mul_right _ _⟩

end
end Sixteen.Front.Fixed

end

section
-- Lens
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)
open Angles (portion portion_pos Flat flatWidth flatWidth_pos central)
variable {β : ℝ}

lemma stable_grid (hβ : 0 < β) (hB : β*n ≤ B) (hB' : B < n)
    (he : 0 ≤ η) (hc : 5*η*J.absNorm ≤ β^8/20000) :
    Stable (gridMap n) J B (5*η) := by
  have hn := torus_pos n
  have hb : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) hB
  refine ⟨Nat.cast_pos.mp hb,fun _ hx _ hy h =>
    gridMap_eq_of_ht ((coneCell_ht hx hy).trans_lt (Nat.cast_lt.mpr hB')) h,by positivity,?_⟩
  rw [torus_card,Nat.cast_pow,←mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)^8)).trans ?_
  have hh := pow_le_pow_left₀ (by positivity) hB 8
  rw [mul_pow] at hh
  linarith only [hh]

lemma choose_tolerance (J : Ideal O) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 5*η*J.absNorm ≤ β^8/20000 := by
  have hs : ∀ᶠ η : ℝ in nhds 0, 5*η*J.absNorm ≤ β^8/20000 :=
    (show ContinuousAt (fun t : ℝ => 5*t*J.absNorm) 0 by fun_prop).eventually
      (ge_mem_nhds (by simp;positivity))
  have hh : ∀ᶠ x : ℝ in nhds 0, x ≤ 1 := ge_mem_nhds (by norm_num)
  obtain ⟨η,hη,h₁,h₂⟩ := (frequently_gt_nhds 0 |>.and_eventually (hh.and hs)).exists
  exact ⟨η,hη,h₁,h₂⟩

lemma choose_precision (he : 0 < η) :
    ∀ᶠ ε : ℝ in nhds 0, (1-η)*(1+ε)^8*(1+ε) ≤ 1-ε := by
  have h : ContinuousAt (fun ε : ℝ => (1-η)*(1+ε)^8*(1+ε)-(1-ε)) 0 := by fun_prop
  filter_upwards [h.eventually (ge_mem_nhds (show (1-η)*(1+0)^8*(1+0)-(1-0) < 0 by
    simp; linarith))] with ε hε
  exact sub_nonpos.mp hε

end
end Sixteen.Front.Fixed

end

section
-- ProperScale
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)
open Angles (portion portion_pos Flat flatWidth flatWidth_pos central)
variable {β : ℝ}

lemma scene_mass (he : 0 < ε) (he' : η ≤ 1) (hε : (1-η)*(1+ε)^8*(1+ε) ≤ 1-ε)
    (hhi : (n:ℝ) ≤ (1+ε)*h) :
    (1-η)*(n:ℝ)^8*(1+ε) ≤ (1-ε)*(h:ℝ)^8 := by
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) hhi 8
  rw [mul_pow] at hh
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he')) (by positivity)) ?_
  linarith only [mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ (h:ℝ)^8)]

lemma sizes (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hlo : (1+ε/2)*h < (n:ℝ)) (hhi : (n:ℝ) ≤ (1+ε)*h)
    (hh : 4*portion*T ≤ h) (hh' : (h:ℝ) ≤ portion*(8*T)) :
    h < n ∧ (T:ℝ)/32 ≤ n ∧ (n:ℝ) ≤ (T:ℝ)/8 ∧
    (h:ℝ) + portion*(8*T) + n ≤ (T:ℝ)/4 := by
  have hn : (h:ℝ) < n := by nlinarith
  refine ⟨Nat.cast_lt.mp hn,?_⟩
  unfold Angles.portion at *
  have hs := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) h)
  constructor
  · linarith only [hh,hn]
  constructor <;> linarith only [hh',hs,hhi,Nat.cast_nonneg (α:=ℝ) T]

lemma dimensions (hH : 0 < H) (hw : 64 ≤ η*β*H)
    (he : 0 ≤ η) (hβ : 0 ≤ β) (hB : β*T ≤ B) (hB' : 0 < B)
    (hn : n = H*k) (ht : (T:ℝ)/32 ≤ n) (ht' : (n:ℝ) ≤ (T:ℝ)/8) :
    (1/(32*H:ℝ))*T ≤ k ∧ (k:ℝ) ≤ (T:ℝ)/8 ∧ 64*(k:ℝ)/B ≤ η := by
  have hc : k ≤ n := hn.symm ▸ (Nat.le_mul_of_pos_left k hH)
  refine ⟨?_,(Nat.cast_le.mpr hc).trans ht',?_⟩
  · rw [hn,Nat.cast_mul] at ht
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [ht]
  rw [div_le_iff₀ (by positivity : 0 < (B:ℝ))]
  have hv : (n:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [hn,Nat.cast_mul] at hv
  linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hv (mul_nonneg he hβ),mul_le_mul_of_nonneg_left hB he]

end
end Sixteen.Front.Fixed

end

section
-- TunedSize
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)
open Angles (portion portion_pos Flat flatWidth flatWidth_pos central)
variable {β : ℝ}

def Prepared (q : Flat m z ε c T) (g : Grid q) (J : Ideal O) (β η : ℝ) :=
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  ∃ π₀ : Γ g.n →+ (O ⧸ J), ∀ B : ℕ, β*T ≤ B → (B:ℝ) ≤ (T:ℝ)/64 → Tuned q π₀ B η

lemma prepare {q : Flat m z ε c T} (g : Grid q) (hc : central q)
    (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hε : (1-η)*(1+ε)^8*(1+ε) ≤ 1-ε)
    (hβ : 0 < β) (hη : 0 < η) (hη' : η ≤ 1)
    (hJ : J ≠ 0) (hl : principalGrid g.n ≤ J) (hH : 0 < H)
    (hw : 64 ≤ η*β*H) (hd : H ∣ g.n)
    (hr : 5*η*J.absNorm ≤ β^8/20000)
    (hs : 0 < gridSide Angles.portion T)
    (hs' : 4*Angles.portion*T ≤ gridSide Angles.portion T)
    (hs'' : (gridSide Angles.portion T:ℝ) ≤ Angles.portion*(8*T))
    (hT : 0 < T) (h₁ : J.absNorm < (Angles.portion*(8*T))^8)
    (h₂ : counts J c T (1/(32*H)) η) : Prepared q g J β η := by
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  refine ⟨residueMap hl,fun B hB hB' => ?_⟩
  obtain ⟨hn,ht,ht',hz⟩ := sizes he he' g.lo g.hi hs' hs''
  have hbn : β*g.n ≤ B := (mul_le_mul_of_nonneg_left
    (show (g.n:ℝ) ≤ T by linarith) hβ.le).trans hB
  have hbn' : B < g.n := Nat.cast_lt.mp (show (B:ℝ) < g.n by
    linarith only [ht,hB',show 0 < (T:ℝ) by positivity])
  have hstable := stable_grid hβ hbn hbn' hη.le hr
  obtain ⟨k,hk⟩ := hd
  obtain ⟨h₃,h₄,h₅⟩ := dimensions hH hw hη.le hβ.le hB hstable.pos hk ht ht'
  exact ⟨grid_chart hl,hJ,hstable,hη.le,hη',H,k,c,1/(32*H),
    ⟨hn,hk,hs,hT,hc.1,hc.2,hz,h₂,h₃,h₄,scene_mass he hη' hε g.hi,he.le,
      Angles.portion_pos.le,(flatWidth_pos c).le,h₁⟩,h₅⟩

end
end Sixteen.Front.Fixed

end

section
-- TunedChoice
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs Project
open scoped ComplexConjugate
open Angles (joinDigits join_eq join_inj join_mem upper upper_mem coord_upper)
variable {n H k m T h B Q : ℕ} {y u v b x z : O}
variable {J I : Ideal O} [Fintype (Γ n)]
  {ε δ Z r d C : ℝ} {i : Vertex} {e : ConeIndex}
open Brun
variable [Fintype (O ⧸ J)] {a₁ a₂ t : O ⧸ I} {l₀ l : O ⧸ J} {hi : J ≤ I}
variable {S : Finset ℕ} {a : ℝ} {q : Cluster m z ε δ a C T h S}
  {π₀ : Γ n →+ (O ⧸ J)} {x₀ : Γ n} {hj : J ≤ frozenLevel m}
open Placement
open Seven
variable {w₀ : ℝ}
variable {X : ℕ} {c : ℤ} {η : ℝ}
open Angles (trail all_classes class_count log_region windowWeight)
open Angles (portion portion_pos Flat flatWidth flatWidth_pos central)
variable {β : ℝ}
open scoped Topology

lemma block_count (hβ : 0 < β) (hη : 0 < η) (hJ : J ≠ 0) :
    ∃ H : ℕ, 0 < H ∧ J.absNorm ∣ H ∧ 64 ≤ η*β*H := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (absNorm_pos hJ)
  obtain ⟨v,hv⟩ := exists_nat_gt (64/(η*β*J.absNorm))
  have hv' : 0 < v := Nat.cast_pos.mp (lt_trans (by positivity) hv)
  refine ⟨J.absNorm*v,Nat.mul_pos (absNorm_pos hJ) hv',dvd_mul_right _ _,?_⟩
  rw [Nat.cast_mul,←mul_assoc,mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < η*β*J.absNorm)).mp hv).le

lemma ready_choice (m : ℕ) (z : O) (hJ : J ≠ 0) (hj : J ≤ frozenLevel m)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hβ : 0 < β)
    (hη : 0 < η) (hη' : η ≤ 1) (hr : 5*η*J.absNorm ≤ β^8/20000)
    (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hε : (1-η)*(1+ε)^8*(1+ε) ≤ 1-ε) :
    ∀ᶠ T : ℕ in atTop, ∀ q : Flat m z ε c T, central q →
      ∃ g : Grid q, Prepared q g J β η := by
  obtain ⟨H,hH,hd,hw⟩ := block_count hβ hη hJ
  have hp := Angles.portion_pos
  have h₁ : Tendsto (fun T : ℕ => (Angles.portion*(8*T))^8) atTop atTop :=
    (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
        (by norm_num : (0:ℝ)<8) |>.const_mul_atTop hp)
  have h₂ : Tendsto (fun T : ℕ => ε/2*(4*Angles.portion*T)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
        (by positivity : 0 < 4*Angles.portion)).const_mul_atTop (by positivity)
  filter_upwards [prime_counts hJ hc (by positivity : 0 < 1/(32*H:ℝ)) hη hη',
    gridSide_bounds hp,eventually_gt_atTop 0,h₁.eventually (eventually_gt_atTop (J.absNorm:ℝ)),
    h₂.eventually (eventually_ge_atTop (H:ℝ))] with T ha hh hT hb hs q hq
  obtain ⟨g,hl,hg⟩ := choose_grid q hj hd hH he
    (hs.trans (mul_le_mul_of_nonneg_left hh.2.1 (by positivity)))
  exact ⟨g,prepare g hq he he' hε hβ hη hη' hJ hl hH hw hg hr hh.1 hh.2.1 hh.2.2 hT hb ha⟩

end
end Sixteen.Front.Fixed

end

section
-- FlexibleMass
open NumberField CMGold Seven Filter
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Fixed
noncomputable section

open scoped Topology
open Cluster
open Angles (Flat central)

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    {q : Cluster m z ε δ c C T h S}

set_option maxRecDepth 4096 in
private lemma mass_flex {B : ℝ} (hB : B < 256) {P : ℝ → Prop} (hp : ∃ᶠ ε in 𝓝[>] 0, P ε) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ P ε ∧
      (1 + ε) * (max B 0 * (1 + ε)^8) ≤ 256 * (1 - 2 * ε) := by
  let f : ℝ → ℝ := fun x => 256 * (1 - 2 * x) - (1 + x) * (max B 0 * (1 + x)^8)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : 0 < f 0 := by simpa [f, sub_pos] using (max_lt hB (by norm_num : (0:ℝ) < 256))
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  obtain ⟨x, hP, hx, hy, hz⟩ := (hp.and_eventually ((eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < 1/1000 by norm_num))).and
      (ht.eventually (lt_mem_nhds h₀)))) : ∀ᶠ x in 𝓝[>] (0:ℝ),
        x ∈ Set.Ioi 0 ∧ x < 1/1000 ∧ 0 < f x)).exists
  exact ⟨x,hx,hy.le,hP,(sub_pos.mp hz).le⟩


set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
lemma free_mass {B : ℝ} (hB : B < 256) {P : ℝ → Prop} (hp : ∃ᶠ ε in 𝓝[>] 0, P ε) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ P ε ∧ 
    ∀ {m T h : ℕ} {z : O} {δ c C : ℝ} {S : Finset ℕ}
    {q : Cluster m z ε δ c C T h S} (g : Grid q) [Fintype (Γ g.n)],
    0 < T → B * q.density * Fintype.card (q.Δ g.n) ≤ ∑ x, mass (q.F g.n) x := by
  obtain ⟨ε,he,he',hP,hnum⟩ := mass_flex hB hp
  refine ⟨ε,he,he',hP,?_⟩
  intro m T h z δ c C S q g inst ht
  have hc : (Fintype.card (q.Δ g.n) : ℝ) *
      ((frozenLevel m).absNorm * (splitB q.D : ℝ)) = (g.n : ℝ)^8 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast q.Δ_card g.level
  have hl : 256 * (1 - 2 * ε) * (h : ℝ)^8 ≤
      (1 + ε) * q.price * (∑ x, mass (q.F g.n) x) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg g.n) g.hi 8
  rw [mul_pow] at hpow
  rw [density, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (q.price_pos ht),
    mul_assoc B, mul_comm _ (Fintype.card (q.Δ g.n) : ℝ), hc, mul_comm (∑ x, mass (q.F g.n) x)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  calc
    _ ≤ (1 + ε) * (max B 0 * ((1 + ε)^8 * (h : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hpow (by positivity)
        (le_max_right _ _)) (by positivity)
    _ ≤ 256 * (1 - 2 * ε) * (h : ℝ)^8 := by
      rw [← mul_assoc (max B 0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hl.trans_eq (mul_assoc _ _ _)

end
end Sixteen.Front.Fixed

end

section
-- PreparedGoal
open Filter Polynomial CMGold
open scoped Classical
namespace Sixteen.Front.Fixed
open Angles (Flat central flat_selection)
open scoped Topology
noncomputable section

def ReadyEstimate (z : O) (B : ℝ) : Prop :=
  ∃ (m : ℕ) (c : ℤ) (J : Ideal O) (β : ℝ), geoConst K + 2 ≤ |(c:ℝ)| ∧
    J ≠ 0 ∧ J ≤ frozenLevel m ∧ 0 < β ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ᶠ t : ℝ in atTop, ∀ (q : Flat m z ε c (scaleT t)), central q →
      ∀ g : Grid q, Prepared q g J β η →
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        Success g B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem of_ready_estimate {z : O} (ha : Admissible z) {B : ℝ} (hb : B < 2) (hs : ReadyEstimate z B) :
    Represents z := by
  let r := (max B 0+2)/4
  have h₀ : max B 0 < 2 := max_lt hb (by norm_num)
  have h₁ : 0 < r := by unfold r; linarith [le_max_right B (0:ℝ)]
  have h₂ : B < 2*r := by unfold r; linarith [le_max_left B (0:ℝ)]
  obtain ⟨m,c,J,β,hc,hJ,hj,hβ,hi⟩ := hs
  let _ := Brun.finite_res hJ
  let _ := Fintype.ofFinite (O ⧸ J)
  obtain ⟨η,hη,hη',hr⟩ := choose_tolerance J hβ
  have hs' := (hi η hη hη').and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (choose_precision hη))
  obtain ⟨ε,he,he',⟨h,hε⟩,hm⟩ := free_mass (show 256*r < 256 by unfold r; linarith) hs'
  have hg := ready_choice m z hJ hj hc hβ hη hη' hr he he' hε
  obtain ⟨t,hw,⟨q,hq,_⟩,hg',ht⟩ := (h.and_eventually
    (scaleT_atTop.eventually ((flat_selection m ha hc he he').and
      (hg.and (eventually_gt_atTop 0))))).exists
  obtain ⟨g,hg⟩ := hg' q hq
  have hu := hw q hq g hg
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  obtain ⟨I,hI,hI',U,hU,hU'⟩ := hu
  let _ : Fintype I := hI
  let _ : Nonempty I := hI'
  have hp := q.density_pos ht
  have hp' := hm g ht
  rw [mul_assoc 256] at hp'
  by_contra hn
  obtain ⟨x,hx,hx'⟩ := g.heavy hU he (mul_pos h₁ hp) hp' hn
  rw [← mul_assoc 2] at hx'
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₂ hp) hx).not_ge
    (hx'.trans (hU' x hx))

theorem reduce_ready (hs : ∀ z : O, z ≠ 0 → Admissible z → ∃ B : ℝ, B < 2 ∧ ReadyEstimate z B) :
    (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
    let mk16 : (Fin 8 → ℤ) → Polynomial ℤ ⧸ I := fun a =>
      Ideal.Quotient.mk I (∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
    ∀ a : Fin 8 → ℤ,
      Even (∑ k : Fin 8, a k) →
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = mk16 a) := by
  intro I mk16 a ha
  change Represents (vector16 a)
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv (vector16 a) = 0
  · rw [hz]
    exact represents_zero
  have had := even_admissible a ha
  obtain ⟨B,hB,h⟩ := hs _ hz had
  exact of_ready_estimate had hB h

end
end Sixteen.Front.Fixed

end

section
-- ExactCells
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
open Angles

lemma cell_anchor {e : ConeIndex} {u : O} (hh : 0 < h)
    (hx : (h:O)*u ∈ coneCell h e) : coneCell h e = cell ((h:O)*u) h := by
  obtain rfl := ((coneCell_index hh).mp hx).symm
  have hc (i : Idx K) : coneIndex h ((h:O)*u) i * h = coord ((h:O)*u) i := by
    rw [coneIndex,nat_coord]
    exact Int.ediv_mul_cancel (dvd_mul_right _ _)
  ext x
  rw [coneCell_mem,cell_mem,cube_mem]
  simp only [coord_sub,hc]
  exact forall_congr' fun i => by omega

lemma in_anchor {e : ConeIndex} {c : ℤ} (hh : 0 < h)
    (hx : center K c (16*h) ∈ coneCell h e) : coneCell h e = cell (center K c (16*h)) h := by
  have he : center K c (16*h) = (h:O)*((c:O)*16) := by unfold center;push_cast;ring
  rw [he] at hx ⊢
  exact cell_anchor hh hx

lemma exact_side (h : ℕ) : gridSide Angles.portion (16*h) = h := by
  unfold gridSide Angles.portion
  rw [show (1/(128:ℝ)) * (8*((16*h:ℕ):ℝ)) = (h:ℝ) by push_cast;ring,Nat.floor_natCast]

def fraction (S F : ℕ) : ℝ := 1/(16*F*S:ℝ)

variable (s : Model S F G D p j w X b)
include s

lemma Model.side_pos : 0 < height p b :=
  Nat.mul_pos (by decide) (Nat.mul_pos s.p_pos (Nat.mul_pos s.p_pos s.block))

lemma Model.centered :
    center K ((D:ℤ)^2) (16*height p b) = ((p*(p*w):ℕ):O) := by
  rw [center,s.big_eq,s.location];push_cast;ring

lemma Model.bias_calc : fraction S F * (16*height p b:ℕ) = (j*w*X:ℕ) := by
  have hf := s.factor
  have hs : 0 < S := by have := s.precise.1;omega
  rw [fraction,←s.main_eq,s.piece]
  push_cast
  field_simp

lemma Model.bias_small : ((j*w*X:ℕ):ℝ) ≤ ((16*height p b:ℕ):ℝ) / 64 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<64),←s.main_eq,s.piece]
  have hs : 64 ≤ S := by have := s.precise.1;omega
  have h : 64 ≤ 16*F*S := hs.trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) s.factor))
  push_cast
  have he := Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul_right (j*w*X) h)
  push_cast at he
  linarith only [he]


end
end Sixteen.Front.Geometry

end

section
-- CenterPack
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
open Angles
variable {ε η : ℝ} {T : ℕ}

def small_marks (m : ℕ) (z : O) (T : ℕ) := ∀ i : Vertex,
  ((frozenLevel m).absNorm:ℝ) + ht (z*position i) ≤ (T:ℝ) / (16*((1000000000000:ℕ)))

lemma marks (m : ℕ) (z : O) : ∀ᶠ T in atTop, small_marks m z T := by
  apply eventually_all.mpr
  intro i
  simp only [le_div_iff₀ (by norm_num : (0:ℝ) < 16*((1000000000000:ℕ)))]
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)

variable (s : Model S F G D p j w X b)
include s

lemma Model.clusterCell (q : Flat m z ε ((D:ℤ)^2) T) (hq : central q)
    (ht : T = 16*height p b) :
    q.cell = cell ((p*(p*w):ℕ):O) (height p b) := by
  have hh : center K ((D:ℤ)^2) T ∈ coneCell (gridSide Angles.portion T) q.n := hq.1
  unfold Cluster.cell
  subst T
  generalize q.n = e at hh ⊢
  rw [exact_side] at hh ⊢
  rw [in_anchor s.side_pos hh,s.centered]

lemma Model.image (q : Flat m z ε ((D:ℤ)^2) T) (hq : central q)
    (ht : T = 16*height p b) (hm : small_marks m z T) (i : Vertex)
    (hx : x ∈ left p X) (hy : y ∈ right p w b) :
    x*y-site z q.b₀ i ∈ q.cell := by
  rw [s.clusterCell q hq ht]
  apply s.form.image hx hy
  have hb := q.hb
  rw [coneLevel_norm,q.dempty,prod_empty,one_pow,mul_one] at hb
  refine (ht_add_le _ _).trans (((add_le_add hb le_rfl).trans (hm i)).trans ?_)
  rw [ht,height]
  push_cast
  exact le_of_eq (by ring)

lemma Model.packing {q : Flat m z ε ((D:ℤ)^2) T} (g : Grid q)
    (he : 0 < ε) (he' : ε ≤ 1/100000) (ht : T = 16*height p b)
    (hl : 0 ≤ L) (hp : L*(2*p*w:ℕ) ≤ 1/10000)
    (hm : L * G * p^2 ≤ 1/20) : Gallery S F p j w X b g.n (j*w*X) L := by
  have hlo := g.lo
  have hhi := g.hi
  subst T
  have hfin := g.finite
  generalize g.n = k at hlo hhi hfin ⊢
  let _ := @Fintype.ofFinite _ hfin
  rw [exact_side] at hlo hhi
  apply s.gallery _ _ le_rfl hl hp hm
  · exact_mod_cast lt_of_le_of_lt
      (le_mul_of_one_le_left (Nat.cast_nonneg _ ) (by linarith : (1:ℝ) ≤ 1+ε/2)) hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

lemma Model.tuned {q : Flat m z ε ((D:ℤ)^2) T} (g : Grid q)
    (ht : T = 16*height p b) (hp : Prepared q g J (fraction S F) η) :
    let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
    ∃ π₀ : Γ g.n →+ (O ⧸ J), Tuned q π₀ (j*w*X) η := by
  obtain ⟨π₀,hu⟩ := hp
  exact ⟨π₀,hu _ (by rw [ht,s.bias_calc]) (by rw [ht];exact s.bias_small)⟩


end
end Sixteen.Front.Geometry

end

section
-- Primed
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Factors
noncomputable section

open NumberField Arcs Linear Fixed Brun
variable {I J : Ideal O} {hi : J ≤ I} {j : O ⧸ I} {l : O ⧸ J}
  {U V S : Finset O} {x y u v o : O} {n m k N T X h M : ℕ}
  {t a δ L E r C : ℝ} {c : ℤ} {f : O → ℝ}

def fare (T : ℕ) := (dedekindZeta_residue K)*Real.log (shellX T)
def primed (I : Ideal O) (j : O ⧸ I) (T : ℕ) (S : Finset O) (x : O) : ℝ :=
  if x ∈ S ∧ Ideal.Quotient.mk I x = j ∧ Prime x then fare T else 0

lemma fare_nn (T : ℕ) : 0 ≤ fare T :=
  mul_nonneg (dedekindZeta_residue_pos K).le (log_natCast_nonneg _)

lemma range (I : Ideal O) (j : O ⧸ I) (T : ℕ) (S : Finset O) (x : O) :
    primed I j T S x ∈ Set.Icc (0:ℝ) (fare T) := by
  unfold primed
  split <;> exact ⟨by first | exact le_rfl | exact fare_nn _,by first | exact le_rfl | exact fare_nn _⟩

lemma hit (h : primed I j T S x ≠ 0) : x ∈ S ∧ Ideal.Quotient.mk I x = j ∧ Prime x := by
  unfold primed at h
  split at h
  · assumption
  exact (h rfl).elim

lemma land (hh : h+n ≤ m) (hx : x ∈ cell o h) (hy : y ∈ cubeBase n) : x+y ∈ cell o m := by
  rw [cell_mem,cube_mem]
  intro i
  have ha := (cube_mem _ _).mp (cell_mem.mp hx) i
  have hb := (cube_mem _ _).mp hy i
  rw [coord_sub] at ha
  rw [coord_sub,coord_add]
  omega

lemma ship (hg : h+n ≤ m) (hs : cell o h ⊆ S) (I : Ideal O) (j : O ⧸ I) (T : ℕ) :
    Moves S (cell o m) n (primed I j T (cell o h)) :=
  ⟨fun _ hx => hs (hit hx).1,fun _ hx _ hy => land hg (hit hx).1 hy⟩

lemma peak [Fintype (O ⧸ J)] (hl : l ∈ lifts hi j) (hx : x ∈ S) (T : ℕ) :
    phi J * (if Ideal.Quotient.mk J x = l then primed I j T S x else 0) = crop J T l x := by
  have hj : Ideal.Quotient.mk J x = l → Ideal.Quotient.mk I x = j := fun h =>
    by rw [← Ideal.Quotient.factor_mk hi,h,(lifts_mem.mp hl).2]
  by_cases h : Ideal.Quotient.mk J x = l
  · simp only [h,ite_true,primed,hx,hj h,true_and,crop,normalPrice,fare]
    split <;> ring
  simp [crop,h]

end
end Sixteen.Front.Factors

end

section
-- SideMass
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Factors
noncomputable section

open NumberField Arcs Linear Fixed Brun
variable {I J : Ideal O} {hi : J ≤ I} {j : O ⧸ I} {l : O ⧸ J}
  {U V S : Finset O} {x y u v o : O} {n m k N T X h M : ℕ}
  {t a δ L E r C : ℝ} {c : ℤ} {f : O → ℝ}
variable [Fintype (O ⧸ J)]

lemma partial_sum (hf : ∀ x, f x ≠ 0 → x ∈ S) (hv : ∀ x ∈ S, x+v ∈ U) :
    ∑ u ∈ U, f (u-v) = ∑ x ∈ S, f x := by
  have hh : S.image (·+v) ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hv x hx
  have hg (u) (_ : u ∈ U) (hu : u ∉ S.image (·+v)) : f (u-v) = 0 := by
    by_contra h
    exact hu (mem_image.mpr ⟨u-v,hf _ h,sub_add_cancel _ _⟩)
  rw [←sum_subset hh hg,sum_image (add_left_injective v).injOn]
  simp

lemma primed_sum (hl : l ∈ lifts hi j) (hn : 0 < n) (hg : h+n ≤ m) (T : ℕ) (o : O) :
    (∑ u ∈ cell o m, normalized J n (primed I j T (cell o h)) l u) =
      ∑ x ∈ cell o h, crop J T l x := by
  let F := fun x => if Ideal.Quotient.mk J x = l then primed I j T (cell o h) x else 0
  have hf (x : O) (hx : F x ≠ 0) : x ∈ cell o h := by
    unfold F at hx
    split at hx
    · exact (hit hx).1
    exact (hx rfl).elim
  have he (v : O) (hv : v ∈ cubeBase n) :
      (∑ u ∈ cell o m, F (u-v)) = ∑ x ∈ cell o h, F x :=
    partial_sum hf fun _ hx => land hg hx hv
  simp only [normalized,boxavg,Brun.slice,congruent_rep,←mul_sum,←sum_div]
  rw [sum_comm,sum_congr rfl he,sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^8 ≠ 0),mul_sum]
  exact sum_congr rfl fun _ hx => peak hl hx T

lemma outside (hi : J ≤ I) (hp : J ≠ 0) (hL : ∀ x ∈ S, J.absNorm < nrm x)
    (hl : l ∉ lifts hi j) (T n : ℕ) (u : O) :
    Arcs.smooth J n (primed I j T S) u l = 0 := by
  have hh (v : O) (_ : v ∈ cubeBase n) :
      (if congruent J (rep J l) (u-v) then primed I j T S (u-v) else 0) = 0 := by
    rw [congruent_rep]
    split
    · rename_i he
      by_contra hn
      obtain ⟨hs,hf,hp'⟩ := hit hn
      apply hl
      rw [←he,lifts_mem,Ideal.Quotient.factor_mk]
      exact ⟨prime_residue hp hp' (hL _ hs),hf⟩
    rfl
  rw [Arcs.smooth,boxavg,Brun.slice,sum_eq_zero hh,zero_div,Complex.ofReal_zero]

end
end Sixteen.Front.Factors

end

section
-- SideCounts
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Factors
noncomputable section

open NumberField Arcs Linear Fixed Brun
variable {I J : Ideal O} {hi : J ≤ I} {j : O ⧸ I} {l : O ⧸ J}
  {U V S : Finset O} {x y u v o : O} {n m k N T X h M : ℕ}
  {t a δ L E r C : ℝ} {c : ℤ} {f : O → ℝ}
variable [Fintype (O ⧸ J)]

def endPoint (o : O) (h : ℕ) := o + cubeBias (h-1)

lemma reverse_sum (hh : 0 < h) (o : O) (f : O → ℝ) :
    (∑ x ∈ cell o h, f x) = ∑ v ∈ cubeBase h, f (endPoint o h-v) := by
  symm
  refine sum_bij' (fun v _ => endPoint o h-v) (fun x _ => endPoint o h-x)
    ?_ ?_ (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)
  · intro v hv
    rw [cell_mem,cube_mem]
    intro i
    rw [endPoint,coord_sub,coord_sub,coord_add,coord_cubeBias]
    have ha := (cube_mem _ _).mp hv i
    omega
  intro x hx
  rw [cube_mem]
  intro i
  rw [endPoint,coord_sub,coord_add,coord_cubeBias]
  have ha := (cube_mem _ _).mp (cell_mem.mp hx) i
  rw [coord_sub] at ha
  omega

lemma site_close (ho : ht (o-center K c T) ≤ (T:ℝ)/8) (hh : (h:ℝ) ≤ (T:ℝ)/8) :
    ht (endPoint o h - center K c T) ≤ (T:ℝ)/4 := by
  rw [endPoint,add_sub_right_comm]
  exact (ht_add_le _ _).trans ((add_le_add ho (Angles.bias_ht _)).trans (by
    linarith only [hh,Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le h 1)]))

lemma crop_counts (hl : IsUnit l) (hc : counts J c T a (1/10000))
    (ho : ht (o-center K c T) ≤ (T:ℝ)/8) (hh : 0 < h) (hs : a*T ≤ h)
    (hh' : (h:ℝ) ≤ (T:ℝ)/8) :
    (1-1/10000)*(h:ℝ)^8 ≤ ∑ x ∈ cell o h, crop J T l x ∧
    (∑ x ∈ cell o h, crop J T l x) ≤ (1+1/10000)*(h:ℝ)^8 := by
  have hh₁ := hc _ hs hh' _ (site_close ho hh') _ hl
  rw [reverse_sum hh]
  simpa only [expect_eq_sum_div_card,cube_card,Nat.cast_pow,
    le_div_iff₀ (by positivity : 0 < (h:ℝ)^8),
    div_le_iff₀ (by positivity : 0 < (h:ℝ)^8)] using hh₁

lemma equalize (hl : l ∈ lifts hi j) (hc : counts J c T a (1/10000))
    (ho : ht (o-center K c T) ≤ (T:ℝ)/8) (hh : 0 < h) (hs : a*T ≤ h)
    (hh' : (h:ℝ) ≤ (T:ℝ)/8) (hn : 0 < n) (hg : h+n ≤ m)
    (hm : (1-1/10000)*(m:ℝ)^8 ≤ (h:ℝ)^8) :
    |(𝔼 u ∈ cell o m, normalized J n (primed I j T (cell o h)) l u)-1| ≤ 1/1000 := by
  have hmp : 0 < m := by omega
  rw [expect_eq_sum_div_card,primed_sum hl hn hg,Linear.size,Nat.cast_pow,abs_le,
    le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have hl' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h)
    (Nat.cast_le.mpr (show h ≤ m by omega)) 8
  have ht := crop_counts (lifts_mem.mp hl).1 hc ho hh hs hh'
  constructor <;> linarith only [ht.1,ht.2,hl',hm,show 0 < (m:ℝ)^8 by positivity]

end
end Sixteen.Front.Factors

end

section
-- SideInput
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Factors
noncomputable section

open NumberField Arcs Linear Fixed Brun
variable {I J : Ideal O} {hi : J ≤ I} {j : O ⧸ I} {l : O ⧸ J}
  {U V S : Finset O} {x y u v o : O} {n m k N T X h M : ℕ}
  {t a δ L E r C : ℝ} {c : ℤ} {f : O → ℝ}
variable [Fintype (O ⧸ J)]

def clockT (T : ℕ) := Real.log (8*T:ℝ)

lemma fare_eq (T : ℕ) : fare T = 8*clockT T / (dedekindZeta_residue K)⁻¹ := by
  unfold fare clockT shellX
  push_cast
  rw [Real.log_pow,Nat.cast_ofNat,div_inv_eq_mul,mul_comm]

lemma concession (hL : Brun.threshold δ (clockT T) < T^8)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (ho : ht (o-center K c T) ≤ (T:ℝ)/8)
    (hh : (h:ℝ) ≤ (T:ℝ)/8) (I : Ideal O) (j : O ⧸ I) (x : O) :
    primed I j T (cell o h) x ≤ 8*clockT T/(dedekindZeta_residue K)⁻¹ * isLarge (Brun.threshold δ (clockT T)) x := by
  rw [←fare_eq]
  unfold primed isLarge
  split
  · rename_i hx
    have hx' : x ∈ box K c T := mem_box.mpr (by
      rw [show x-center K c T = x-o+(o-center K c T) by abel]
      exact (ht_add_le _ _).trans (by linarith only [small hx.1,hh,ho,Nat.cast_nonneg (α:=ℝ) T]))
    rw [ite_eq_left (And.intro hx.2.2 (hL.trans_le
      (by exact_mod_cast (Angles.region_norm hc hx').1))),mul_one]
  split
  · rw [mul_one];exact fare_nn _
  simp

lemma controlled_max (hJ : J ≠ 0) (hv : J.absNorm ≤ exp (δ*t))
    (hd : δ ≤ 1/1000000) (hw : Controlled n f δ t) (hf : ∀ x, 0 ≤ f x)
    (l : O ⧸ J) (u : O) :
    normalized J n f l u ≤ 2+1/10000 := by
  have h := hw _ hJ hv _ (valid_phi hJ) u l
  rw [Arcs.smooth,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (avg_nonneg hf _ _ _ _),
    mul_comm] at h
  exact h.trans (by linarith)

structure Site (o : O) (h m n T : ℕ) (J : Ideal O) (δ : ℝ) : Prop where
  lower : 0 < h
  padding : 0 < n
  fits : h+n ≤ m
  thick : (1-1/10000)*(m:ℝ)^8 ≤ (h:ℝ)^8
  small : (h:ℝ) ≤ (T:ℝ)/8
  loc : ∃ (a : ℝ) (c : ℤ), geoConst K+2 ≤ |(c:ℝ)| ∧ counts J c T a (1/10000) ∧
    ht (o-center K c T) ≤ (T:ℝ)/8 ∧ a*T ≤ h
  ne : J ≠ 0
  level : J.absNorm < T^8
  cost : J.absNorm ≤ exp (δ*clockT T)
  fine : δ ≤ 1/1000000

lemma Site.big (hs : Site o h m n T J δ) (hx : x ∈ cell o h) :
    J.absNorm < nrm x := by
  obtain ⟨a,c,hc,_,ho,_⟩ := hs.loc
  have hx' : x ∈ box K c T := mem_box.mpr (by
    rw [show x-center K c T = x-o+(o-center K c T) by abel]
    exact (ht_add_le _ _).trans (by linarith only [Linear.small hx,hs.small,ho,Nat.cast_nonneg (α:=ℝ) T]))
  exact hs.level.trans_le (by exact_mod_cast (Angles.region_norm hc hx').1)

end
end Sixteen.Front.Factors

end

section
-- SideReady
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Factors
noncomputable section

open NumberField Arcs Linear Fixed Brun
variable {I J : Ideal O} {hi : J ≤ I} {j : O ⧸ I} {l : O ⧸ J}
  {U V S : Finset O} {x y u v o : O} {n m k N T X h M : ℕ}
  {t a δ L E r C : ℝ} {c : ℤ} {f : O → ℝ}
variable [Fintype (O ⧸ J)]

lemma Site.spread (hs : Site o h m n T J δ) (hi : J ≤ I) (j : O ⧸ I)
    (hw : Controlled n (primed I j T (cell o h)) δ (clockT T)) :
    Spread J (cell o m) (lifts hi j) n (primed I j T (cell o h)) := by
  obtain ⟨a,c,_,hc,ho,hh⟩ := hs.loc
  have hf (x) := (range I j T (cell o h) x).1
  refine ⟨?_,fun _ hl u _ => outside hi hs.ne (fun _ hx => hs.big hx) hl T n u⟩
  intro l hl
  have he := equalize hl hc ho hs.lower hh hs.small hs.padding hs.fits hs.thick
  refine ⟨⟨fun u _ => mul_nonneg (phi_pos hs.ne).le (avg_nonneg hf _ _ _ _),
    fun u _ => controlled_max hs.ne hs.cost hs.fine hw hf l u,?_⟩, he⟩
  linarith only [(abs_le.mp he).1]

lemma clock_limit : Tendsto clockT atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (by norm_num : (0:ℝ) < 8))

lemma cut_large (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, Brun.threshold δ (clockT T) < T^8 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (8:ℝ)),
    clock_limit.eventually (eventually_gt_atTop (0:ℝ))] with T hT hC
  have ht := (exp_lt_exp.mpr
    (show (4-12*δ)*clockT T < 4*clockT T by linarith only [mul_pos hδ hC]))
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    clockT,exp_log (by positivity : 0 < (8:ℝ)*T)] at ht
  have hh := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hT.le (Nat.cast_nonneg (α:=ℝ) T)) 4
  refine Nat.floor_lt (by positivity) |>.mpr ?_
  rw [Nat.cast_pow]
  exact (ht.trans_le hh).trans_eq (by ring)

lemma ready (hδ : 0 < δ) (hδ' : δ ≤ 1/1000000) :
    ∀ᶠ T : ℕ in atTop, ∀ {o h m n}, Site o h m n T J δ →
      exp ((1-δ)*clockT T) ≤ n → ∀ (hi : J ≤ I) (j : O ⧸ I),
      Controlled n (primed I j T (cell o h)) δ (clockT T) ∧
      Spread J (cell o m) (lifts hi j) n (primed I j T (cell o h)) := by
  filter_upwards [clock_limit.eventually (control hδ (by linarith)),cut_large hδ] with
    T hc ht o h m n hs hn hi j
  obtain ⟨a,c,hw,_,ho,_⟩ := hs.loc
  have h := hc n hn _ (fun x => (range I j T (cell o h) x).1)
    (concession ht hw ho hs.small I j)
  exact ⟨h,hs.spread hi j h⟩

end
end Sixteen.Front.Factors

end

section
-- Footprint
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
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}

structure Frame (S F G D M : ℕ) : Prop extends Design S F G D where
  broad : 32*F*D ≤ M
  reach : (D:ℝ)*ht (1:O)+2 ≤ M

lemma Design.frame (d : Design S F G D) : ∃ M, Frame S F G D M := by
  obtain ⟨u,hu⟩ := exists_nat_gt ((D:ℝ)*ht (1:O)+2)
  exact ⟨max (32*F*D) u,d,le_max_left _ _,hu.le.trans (Nat.cast_le.mpr (le_max_right _ _))⟩

structure Footprint (D M T h : ℕ) (o : O) : Prop where
  short : 8*h ≤ T
  wide : T ≤ M*h
  loc : ht (o-center K D T) ≤ (T:ℝ)/8

lemma Model.support₁ (s : Model S F G D p j w X b) (d : Frame S F G D M) :
    Footprint D M (first F D X) X (p:O) := by
  have hf := s.factor
  have hd := s.positive
  unfold first
  refine ⟨Nat.mul_le_mul_right _ ?_,Nat.mul_le_mul_right _ ?_,?_⟩
  · have hh : 1 ≤ F*D := Nat.mul_pos hf hd
    rw [mul_assoc];omega
  · have hh := d.broad
    rw [mul_assoc] at hh ⊢;omega
  · rw [s.location,first,center,Nat.cast_mul,Int.cast_natCast,sub_self,ht_zero]
    positivity

lemma Model.support₂ (s : Model S F G D p j w X b) (d : Frame S F G D M) :
    Footprint D M (first F D X*w) (((999998000000:ℕ))*(p*b)) (((p*w:ℕ):O) + cubeBias (((1000000:ℕ))*(p*b))) := by
  have he : first F D X*w = 16*((1000000000000:ℕ))*D*(p*b) := by rw [s.location,s.shape,stretch];ring
  have hh : 8*(((999998000000:ℕ))*(p*b)) ≤ first F D X*w := by
    rw [he,←mul_assoc]
    apply Nat.mul_le_mul_right
    have := s.positive;omega
  refine ⟨hh,?_,?_⟩
  · rw [he,←mul_assoc M]
    apply Nat.mul_le_mul_right
    have hb := d.broad
    have hd := Nat.le_mul_of_pos_left D s.factor
    rw [mul_assoc] at hb
    omega
  · rw [show ((p*w:ℕ):O) = center K D (first F D X*w) by
        rw [s.location,mul_assoc,center,Int.cast_natCast,Nat.cast_mul],add_sub_cancel_left]
    apply le_trans (Angles.bias_ht _)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    exact_mod_cast (by omega : ((1000000:ℕ))*(p*b)*8 ≤ first F D X*w)

lemma Footprint.near (h₀ : Footprint D M T h o)
    (h₁ : (D:ℝ)*ht (1:O)+2 ≤ M) : cell o h ⊆ cube K (M*T) := by
  intro x hx
  rw [mem_cube,Nat.cast_mul]
  have hr : ht (center K D T) = (D:ℝ)*T*ht (1:O) := by
    rw [center,Int.cast_natCast,←Nat.cast_mul]
    simpa only [Nat.cast_mul,mul_one] using nat_mul (D*T) (1:O)
  have hs : (8:ℝ)*h ≤ T := by exact_mod_cast h₀.short
  rw [show x = (x-o)+(o-center K D T)+center K D T by abel]
  refine (ht_add_le _ _).trans ((add_le_add ((ht_add_le _ _).trans
    (add_le_add (Linear.small hx) h₀.loc)) le_rfl).trans ?_)
  rw [hr]
  linarith only [hs,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) T),Nat.cast_nonneg (α:=ℝ) T]


end
end Sixteen.Front.Geometry

end

section
-- Trend
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}

def margin (δ : ℝ) (T : ℕ) := ⌈exp ((1-δ)*clockT T)⌉₊

lemma margin_pos (δ : ℝ) (T : ℕ) : 0 < margin δ T := Nat.ceil_pos.mpr (exp_pos _)

lemma clock_exact (ht : 0 < T) : exp (clockT T) = 8*T := exp_log (by positivity)

lemma Frame.at_least (d : Frame S F G D M) : 1 ≤ M :=
  le_trans (by have h := d.scale; have := d.nonzero; have := d.positive
               exact Nat.mul_pos (Nat.mul_pos (by decide) (by rw [h];positivity)) d.positive) d.broad

lemma frame_cost (hδ : 0 < δ) :
    Tendsto (fun T => exp (δ*clockT T)) atTop atTop :=
  tendsto_exp_atTop.comp (clock_limit.const_mul_atTop hδ)

lemma margin_bound (hδ : 0 < δ) (hδ' : δ ≤ 1) (ht : 0 < T) (hp : 0 ≤ clockT T) :
    (margin δ T:ℝ)*exp (δ*clockT T) ≤ 16*(T:ℝ) := by
  have he := one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hδ') hp)
  have hh : (margin δ T:ℝ) ≤ 2*exp ((1-δ)*clockT T) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith only [he])
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [mul_assoc,←Real.exp_add,show (1-δ)*clockT T+δ*clockT T = clockT T by ring,clock_exact ht]
  exact le_of_eq (by ring)

lemma margin_small (M : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ T in atTop, M * margin δ T ≤ T := by
  filter_upwards [eventually_gt_atTop 0, clock_limit.eventually (eventually_ge_atTop 0),
    (frame_cost hδ).eventually (eventually_ge_atTop (16*M:ℝ))] with T ht hp hm
  have he := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans (margin_bound hδ hδ' ht hp)
  exact_mod_cast (show (M:ℝ)*margin δ T ≤ T by linarith only [he])

lemma trim_size (hn : 1000000*n ≤ m) :
    (1-1/10000)*(m:ℝ)^8 ≤ ((m-n:ℕ):ℝ)^8 := by
  have he : (1000000:ℝ)*n ≤ m := by exact_mod_cast hn
  have h : (999999/1000000:ℝ)*m ≤ (m-n:ℕ) := by
    rw [Nat.cast_sub (by omega)];linarith
  have hh := pow_le_pow_left₀ (by positivity) h 8
  rw [mul_pow] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hh

lemma trim_rate (hp : 0 < M) (hr : T ≤ M*m) (hn : 1000000*n ≤ m) :
    (1/(2*M:ℝ))*T ≤ (m-n:ℕ) := by
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have hh := Nat.mul_le_mul_left M (show m ≤ 2*(m-n) by omega)
  have he := Nat.cast_le (α:=ℝ) |>.mpr (hr.trans hh)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  linarith only [he]


end
end Sixteen.Front.Geometry

end

section
-- Trimming
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}

lemma Frame.positive_center (d : Frame S F G D M) : (geoConst K)+2 ≤ |((D:ℤ):ℝ)| := by
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact d.sufficient

lemma Frame.eventual (d : Frame S F G D M) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000000)
    (hJ : J ≠ 0) :
    ∀ᶠ T : ℕ in atTop, ∀ {h o}, Footprint D M T h o →
      Site o (h-margin δ T) h (margin δ T) T J δ := by
  have hm : 0 < M := d.at_least
  have ha : 0 < 1/(2*M:ℝ) := by positivity
  filter_upwards [margin_small (M*1000000) hδ (by linarith),
    prime_counts hJ d.positive_center ha (by norm_num : (0:ℝ) < 1/10000) (by norm_num),
    (frame_cost hδ).eventually (eventually_ge_atTop (J.absNorm:ℝ)),
    eventually_gt_atTop J.absNorm] with T hT ht hc hh h o h₀
  have hr : 1000000*margin δ T ≤ h := by
    rw [mul_assoc] at hT
    exact Nat.le_of_mul_le_mul_left (hT.trans h₀.wide) hm
  have hp := margin_pos δ T
  refine ⟨by omega,hp,by omega,trim_size hr,?_,⟨_,_,d.positive_center,ht,h₀.loc,trim_rate hm h₀.wide hr⟩,
    hJ,hh.trans_le (Nat.le_self_pow (by decide) _),hc,hδ'⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  exact_mod_cast (by have := h₀.short;omega : (h-margin δ T)*8 ≤ T)

def portionPrime (I : Ideal O) (j : O ⧸ I) (T h : ℕ) (o : O) (δ : ℝ) :=
  primed I j T (cell o (h-margin δ T))

structure Portion (I J : Ideal O) [Fintype (O ⧸ J)] (a : O ⧸ I) (hi : J ≤ I)
    (T M h D : ℕ) (o : O) (δ : ℝ) : Prop where
  foot : Footprint D M T h o
  site : Site o (h-margin δ T) h (margin δ T) T J δ
  moves : Moves (cube K (M*T)) (cell o h) (margin δ T) (portionPrime I a T h o δ)
  controlled : Controlled (margin δ T) (portionPrime I a T h o δ) δ (clockT T)
  spread : Spread J (cell o h) (lifts hi a) (margin δ T) (portionPrime I a T h o δ)

lemma Frame.portions (d : Frame S F G D M) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000000)
    (hJ : J ≠ 0) (hi : J ≤ I) :
    ∀ᶠ T : ℕ in atTop, ∀ {h o}, Footprint D M T h o →
      ∀ j : O ⧸ I, Portion I J j hi T M h D o δ := by
  filter_upwards [d.eventual hδ hδ' hJ,Factors.ready (I:=I) (J:=J) hδ hδ']
    with T ht hh h o h₀ j
  have hs := ht h₀
  obtain ⟨hc,hb⟩ := hh hs (Nat.le_ceil _) hi j
  refine ⟨h₀,hs,ship hs.fits ?_ _ _ _,hc,hb⟩
  intro x hx
  apply h₀.near d.reach
  have hz := land hs.fits hx ((cube_mem _ _).mpr
    (show ∀ i, 0 ≤ coord 0 i ∧ coord 0 i < (margin δ T:ℤ) by simp [coord,margin_pos]))
  simpa using hz


end
end Sixteen.Front.Geometry

end
