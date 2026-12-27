import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup055
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup062
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup064

-- SPDX-License-Identifier: Apache-2.0

section
-- ScaleSides
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}

structure Allow (e : ℕ) (δ ρ : ℝ) : Prop where
  large : 0 < δ
  fine : δ ≤ 1/1000000
  width : 0 < ρ
  slow : 10000*ρ*(2*e+5) ≤ δ

lemma allow (e : ℕ) : ∃ δ ρ, Allow e δ ρ := by
  have hh : (0:ℝ) < 10000*(2*e+5) := by positivity
  refine ⟨1/1000000,(1/1000000)/(10000*(2*e+5)),by norm_num,le_rfl,by positivity,le_of_eq ?_⟩
  field_simp

lemma scale_log (h : 0 < T) (h' : T ≤ U) : clockT T ≤ clockT U := by
  apply log_le_log (by positivity : 0 < 8*(T:ℝ))
  gcongr

lemma Timed.growth (ht : Timed H e N T) (al : Allow e δ ρ)
    (hr : r = exp (ρ*clockT T)) :
    r^10000 ≤ exp (δ*pace H N) := by
  rw [hr,←Real.exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left ht.clock al.width.le,
    mul_le_mul_of_nonneg_right al.slow ht.positive.le]

lemma Timed.delta (ht : Timed H e N T) (al : Allow e δ ρ)
    (hr : r = exp (ρ*clockT T)) : r^10000 ≤ (H^N:ℕ) := by
  have hh : 0 < H := Nat.zero_lt_of_lt ht.radix
  have he : exp (pace H N) = (H^N:ℕ) := by simpa using pace_exp hh 1 N
  refine (ht.growth al hr).trans ?_
  rw [←he,exp_le_exp]
  exact mul_le_of_le_one_left ht.positive.le (by linarith only [al.fine])

lemma Timed.span (ht : Timed H e N T) (al : Allow e δ ρ)
    (hr : r = exp (ρ*clockT T)) (hf : fare T ≤ r) (hs : H^N ≤ U) (hu : U ≤ T) :
    Span U δ r := by
  have hh : 0 < H := Nat.zero_lt_of_lt ht.radix
  have he : exp (pace H N) ≤ U := by
    apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr hs)
    exact le_of_eq (by simpa using pace_exp hh 1 N)
  have hp := (pow_pos hh N).trans_le hs
  have hd : pace H N ≤ clockT U := by
    apply exp_le_exp.mp
    rw [clock_exact hp]
    exact he.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact ⟨(ht.delta al hr).trans (Nat.cast_le.mpr hs),(fare_mono hp hu).trans hf,
    (ht.growth al hr).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd al.large.le)),
    ht.positive.le.trans hd⟩

lemma Schedule.above (s : Schedule F D H e α) (hj : j < N) :
    H^N ≤ shortSide F D H e N j ∧ H^N ≤ longSide F D H e N j :=
  ⟨(Nat.pow_le_pow_right s.hpos (Nat.le_mul_of_pos_left _ s.power)).trans (s.short_lb N j),
    (Nat.pow_le_pow_right s.hpos (Nat.le_mul_of_pos_left N (show 0 < e+3 by omega))).trans
      (s.long_lb hj)⟩


end
end Sixteen.Front.Products

end

section
-- SeriesChoice
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}

structure Sweep (F H e N T M D : ℕ) (I J : Ideal O) [Fintype (O ⧸ J)] (hi : J ≤ I)
    (δ ρ r α : ℝ) : Prop where
  schedule : Schedule F D H e α
  allow : Allow e δ ρ
  timed : Timed H e N T
  index : T = level F D H e N
  size : r = exp (ρ*clockT T)
  expense : fare T ≤ r
  span : ∀ U, H^N ≤ U → ∀ {h o}, Footprint D M U h o →
      ∀ a : O ⧸ I, Portion I J a hi U M h D o δ

lemma sweep (d : Geometry.Frame S F G D M) (s : Schedule F D H e α)
    (a : Allow e δ ρ) (hJ : J ≠ 0) (hi : J ≤ I) :
    ∀ᶠ N in atTop, let T := level F D H e N; Sweep F H e N T M D I J hi δ ρ (exp (ρ*clockT T)) α := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (d.portions a.large a.fine hJ hi)
  have hf : ∀ᶠ T : ℕ in atTop, fare T ≤ exp (ρ*clockT T) := by
    filter_upwards [clock_limit.eventually (beats_power a.width 1 (8*(dedekindZeta_residue K)))] with T ht
    rw [fare_rate]
    simpa only [pow_one] using ht
  filter_upwards [eventually_gt_atTop 0,s.up.eventually (eventually_ge_atTop (8*baseSize F D)),
    s.up.eventually (eventually_ge_atTop U),s.level_up.eventually hf] with N hn ht hu he
  exact ⟨s,a,s.timed hn ht,rfl,rfl,he,fun V hv => hU V (hu.trans hv)⟩

variable (hs : Sweep F H e N T M D (frozenLevel m) J hj δ ρ r α)
include hs
lemma Sweep.parts (hj' : j < N) :
    doubleSite (frozenLevel m) J hj (shortSide F D H e N j) D M δ r ∧
    doubleSite (frozenLevel m) J hj (longSide F D H e N j) D M δ r := by
  obtain ⟨hl,hr⟩ := hs.schedule.above hj'
  have ht := hs.index.trans (hs.schedule.over hj')
  have hp := pow_pos hs.schedule.hpos N
  exact ⟨⟨hs.timed.span hs.allow hs.size hs.expense hl
      ((Nat.le_mul_of_pos_left _ (hp.trans_le hr)).trans_eq ht.symm),hs.span _ hl⟩,
    ⟨hs.timed.span hs.allow hs.size hs.expense hr
      ((Nat.le_mul_of_pos_right _ (hp.trans_le hl)).trans_eq ht.symm),hs.span _ hr⟩⟩

lemma Sweep.trial (hsc : Scenario S F G M D n T Q k r δ qf hj i c₁) (j : Fin N) :
    ∃ d : Trial, d.U = shortSide F D H e N j ∧ d.V = longSide F D H e N j ∧
      d.good (frozenLevel m) J hj T M D δ qf.cell (mark qf i) ∧
      d.succeeds (gridMap n) (frozenLevel m) M δ
        (Ideal.Quotient.mk (frozenLevel m) (mark qf i)) c₁ := by
  have h := hs.parts j.isLt
  refine hsc.trial (hs.schedule.xl_pos N j) (hs.schedule.bl_pos N j)
    (hs.index.trans (hs.schedule.target j.isLt)) rfl ?_ h.1 h.2
  exact (hsc.bounds.power (by decide)).trans ((hs.timed.delta hs.allow hs.size).trans
    (Nat.cast_le.mpr (hs.schedule.ratio_lb j.isLt)))


end
end Sixteen.Front.Products

end

section
-- RealizedGain
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}

variable (hs : Sweep F H e N T M D (frozenLevel m) J hj δ ρ r α)
include hs
lemma Sweep.assemble (hsc : Scenario S F G M D n T Q k r δ qf hj i c₁) :
    ∃ ds : Fin N → Trial, Series ds (frozenLevel m) J hj T M D δ qf.cell (mark qf i) ∧
      (∀ x, arms (ds x) (Real.log (shellX T)) α) ∧
      (∀ x, (ds x).succeeds (gridMap n) (frozenLevel m) M δ
        (Ideal.Quotient.mk (frozenLevel m) (mark qf i)) c₁) := by
  choose ds hu hv hd he using hs.trial hsc
  refine ⟨ds,⟨hsc.frame.positive_center,hd,?_,?_⟩,?_,he⟩
  · intro i j
    rw [hu,hv]
    exact hs.schedule.mixed i.isLt j.isLt
  · intro i j hij
    rw [hu,hu]
    rcases lt_or_gt_of_ne hij with h|h
    · exact Or.inl (hs.schedule.apart h N)
    exact Or.inr (hs.schedule.apart h N)
  · intro i
    apply hs.timed.arms hs.schedule.tiny hs.schedule.width
    · rw [hu];exact hs.schedule.short_lb _ _
    rw [hv];exact hs.schedule.long_lb i.isLt

def reserve (M H e : ℕ) := saving M (countCost H e)

lemma Sweep.reserve_pos (hsc : Scenario S F G M D n T Q k r δ qf hj i c₁) :
    0 < reserve M H e := saving_pos hsc.frame.at_least hs.schedule.count_pos

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem Sweep.realized (hsc : Scenario S F G M D n T Q k r δ qf hj i
      (Fixed.observed (paint qf n i) β))
    (he : ε ≤ 1/4) (hgrid : gridSide Angles.portion T+2*j ≤ n)
    (ha : Access J₀ B E P (Real.log (shellX T)) α) :
    ∃ Z : Γ n → ℝ,
      Strict.Samples J₀ (selUpper B E) P (Placement.base qf j i) (datum qf n j i) Z ∧
      qf.density^2*(reserve M H e * mass (qf.F n) i) ≤
        Synthesis.energy Z (through (raised m β) (datum qf n j i)) := by
  obtain ⟨ds,s,hu,hv⟩ := hs.assemble hsc
  have ht : gridSide Angles.portion T ≤ T := by
    rw [gridSide,Angles.portion]
    exact Nat.floor_le_of_le (by linarith only [Nat.cast_nonneg (α:=ℝ) T])
  exact s.strict hsc.center.2 he ht hv hu ha hgrid hs.timed.pos hsc.frame.at_least
    hs.schedule.count_pos (by rw [Fintype.card_fin];exact hs.timed.fares)


end
end Sixteen.Front.Products

end

section
-- PeakCount
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}

lemma edge_cube (hσ : 0 < σ) (hσ' : σ ≤ 1/1000) (hb : ν ≤ σ) :
    (1-σ)^3+ν ≤ 1-σ := by
  linarith only [hb,mul_le_mul_of_nonneg_right hσ' hσ.le,pow_nonneg hσ.le 3,hσ]

set_option maxHeartbeats 500000 in
lemma peak_count (h : Atlas μ n H z m ν δ γ R₁ τ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/1000) (hb : ν ≤ σ)
    (hs : Painted s μ z (1-σ)) : (s.card:ℝ) ≤ pwr τ (2*σ) := by
  obtain ⟨V,hv,hc⟩ := h.sample
  have hl : μ.Layer m γ δ ((1+3*δ)*τ) τ := by
    obtain ⟨W,hd,hw⟩ := hv.1.2.1
    exact ⟨W,hd,(hc.trans hw).mono (by linarith only)⟩
  have hx := h.para
  have ht := hx.ht
  have hr : 0 ≤ 1-σ := by linarith
  have he := edge_cube hσ hσ' hb
  have hm := hl.global_count (s:=s) (d:=δ) h.nonzero h.room h.gamma hr
    (fun ξ hξ => mem_filter.mpr ⟨mem_univ _,(show γ+(1-σ)^3+δ ≤ 1-σ by
      linarith only [he,h.pad,hx.fine,hx.pos]).trans (hs ξ hξ)⟩)
  apply le_of_mul_le_mul_right _ hx.small
  refine (hm.trans (mul_le_mul_of_nonneg_right h.counts (exp_pos _).le)).trans ?_
  change pwr τ (1+ν/5)*pwr τ (exponent δ (1-σ)-1) ≤ _
  rw [pwr_mul]
  refine (pwr_mono ht.le (show 1+ν/5+(exponent δ (1-σ)-1) ≤ 2*σ-ν/5 by
    linarith only [hb,hσ,hx.exponent hr (by linarith only [hσ])])).trans ?_
  conv_rhs => rw [show 2*σ=2*σ-ν/5+ν/5 by ring,←pwr_mul,mul_assoc]
  apply le_mul_of_one_le_right (pwr_pos _ _).le
  exact h.discount.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hx.small.le (by linarith only [hx.fine,hx.tiny]) (by decide))
    (pwr_pos _ _).le)

lemma peak_amp (h : Atlas μ n H z m ν δ γ R₁ τ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/1000) (hb : ν ≤ σ)
    (hs : ∀ ξ, c₁ ξ ≠ 0 → 1-σ ≤ μ.intensity (gridMap n) z ξ)
    (he : Arcs.total univ c₁ ≤ 10) (hr : 10 ≤ r) (hw : pwr τ (2*σ) ≤ r) :
    ampSum univ c₁ ≤ r := by
  let s := univ.filter fun ξ => c₁ ξ ≠ 0
  have hh := (peak_count (s:=s) h hσ hσ' hb (fun ξ hξ => hs ξ (mem_filter.mp hξ).2)).trans hw
  have hk : (ampSum s c₁)^2 ≤ s.card * Arcs.total s c₁ := by
    simpa [ampSum,Arcs.total] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun ξ => ‖c₁ ξ‖)
  have hi : Arcs.total s c₁ ≤ Arcs.total univ c₁ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hf : ampSum s c₁ = ampSum univ c₁ := by
    unfold ampSum
    refine sum_subset (subset_univ _) fun ξ _ hξ => ?_
    have hu : c₁ ξ = 0 := by simpa [s] using hξ
    rw [hu,norm_zero]
  rw [hf] at hk
  exact le_of_sq_le_sq (hk.trans (by
    rw [sq r];exact mul_le_mul hh ((hi.trans he).trans hr) (by unfold Arcs.total;positivity)
      (by linarith))) (by linarith)


end
end Sixteen.Front.Products

end

section
-- ArcRange
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}

def factor (ρ : ℝ) (T : ℕ) := exp (ρ*clockT T)
def minorQ (ρ : ℝ) (T : ℕ) := ⌈factor ρ T ^ 600⌉₊
def midH (T : ℕ) := ⌈exp (9/10*clockT T)⌉₊

lemma Allow.limit (al : Allow e δ₀ ρ) : ρ ≤ 1/1000000 := by
  linarith only [al.slow,al.fine,mul_nonneg al.width.le (Nat.cast_nonneg (α:=ℝ) e)]

lemma factor_limit (hρ : 0 < ρ) : Tendsto (factor ρ) atTop atTop := frame_cost hρ

lemma envelope (d : Geometry.Frame S F G D M) (I : Ideal O) (hρ : 0 < ρ) :
    ∀ᶠ T in atTop, Envelope I M D G (minorQ ρ T) (factor ρ T) := by
  have hh (a : ℝ) := (factor_limit hρ).eventually (eventually_ge_atTop a)
  filter_upwards [hh (100000000:ℝ),hh Arcs.cost,hh (ht (1:O)),hh ((M:ℝ)^32),
    hh (geoConst K*(M+1:ℝ)),hh D,hh ((G:ℝ)*D^2),hh (10000*(phi I)^2)] with T h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  refine ⟨d.at_least,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,Nat.le_ceil _,?_⟩
  have hr : 2 ≤ factor ρ T := by linarith only [h₁]
  have hp := one_le_pow₀ (by linarith : 1 ≤ factor ρ T) (n:=600)
  refine (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans ?_
  rw [pow_succ _ 600]
  linarith only [hp,mul_le_mul_of_nonneg_left hr (zero_le_one.trans hp)]

lemma height_bound (h : Envelope I M D G Q (factor ρ T))
    (hρ : ρ ≤ 1/1000000) (ht : 0 ≤ clockT T) : (Q:ℝ) ≤ exp (1/1000*clockT T) := by
  refine h.upper.trans ?_
  rw [factor,←Real.exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  linarith only [ht,mul_le_mul_of_nonneg_right hρ ht]

lemma height_norm_floor (h : Envelope I M D G Q r)
    (hk : (J.absNorm:ℝ) ≤ r) : J.absNorm ≤ Q^8 := by
  have he := hk.trans ((h.base (by decide)).trans h.lower)
  exact (Nat.cast_le.mp he).trans (Nat.le_self_pow (by decide) Q)


end
end Sixteen.Front.Products

end

section
-- MinorRoom
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}

lemma minor_width (ht : 0 < T) (ht' : 0 ≤ clockT T)
    (hh : 4096 ≤ exp (1/100*clockT T))
    (hq : (Q:ℝ) ≤ exp (1/1000*clockT T)) : chilled T Q * midH T ≤ 1/4 := by
  have hp := one_le_exp_iff.mpr (by linarith : 0 ≤ 9/10*clockT T)
  have hb : (midH T:ℝ) ≤ 2*exp (9/10*clockT T) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith only [hp])
  have he := mul_le_mul hh (mul_le_mul hq hb (Nat.cast_nonneg _) (exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (exp_pos _).le
  rw [show exp (1/100*clockT T) * (exp (1/1000*clockT T) * (2*exp (9/10*clockT T))) =
      2*(exp (1/100*clockT T) * exp (1/1000*clockT T) * exp (9/10*clockT T)) by ring,
      ←exp_add,←exp_add] at he
  have hs := he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show 1/100*clockT T+1/1000*clockT T+9/10*clockT T ≤ clockT T by
      linarith)) (by norm_num))
  rw [clock_exact ht] at hs
  rw [chilled,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hs,Nat.cast_nonneg (α:=ℝ) T]

lemma minor_narrow (ht : 0 ≤ clockT T)
    (hh : 2*geoConst K ≤ exp (1/100*clockT T))
    (hq : (Q:ℝ) ≤ exp (1/1000*clockT T))
    (hl : chilled T Q * midH T ≤ 1/4) : Fixed.Narrow T Q := by
  refine Fixed.narrow (H:=Q^2+1) ?_ ?_ hl
  · have hp := one_le_exp_iff.mpr (by linarith : 0 ≤ 2*(1/1000*clockT T))
    have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
    rw [←exp_nat_mul,Nat.cast_ofNat] at he
    have hf := mul_le_mul_of_nonneg_left
      (show (Q:ℝ)^2+1 ≤ 2*exp (2*(1/1000*clockT T)) by linarith only [he,hp]) (geoConst_pos K).le
    have hg := mul_le_mul_of_nonneg_right hh (exp_pos (2*(1/1000*clockT T))).le
    push_cast
    refine (hf.trans (le_trans (le_of_eq (by ring)) hg)).trans ?_
    rw [←exp_add]
    exact (exp_le_exp.mpr (by linarith : 1/100*clockT T+2*(1/1000*clockT T) ≤ 9/10*clockT T)).trans
      (Nat.le_ceil _)
  rw [←pow_mul,mul_comm 8, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)


end
end Sixteen.Front.Products

end

section
-- AudibleRange
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}

structure Acoustic (I : Ideal O) (M D G Q T k : ℕ) (ρ : ℝ) : Prop where
  envelope : Envelope I M D G Q (factor ρ T)
  start : 0 ≤ clockT T
  tight : chilled T Q * midH T ≤ 1/4
  narrow : Fixed.Narrow T Q
  size : (surround I k).absNorm ≤ Q^8
  bound : (Q:ℝ) ≤ exp (1/1000*clockT T)

lemma acoustic (d : Geometry.Frame S F G D M) (al : Allow e δ₀ ρ)
    (I : Ideal O) (hI : I ≠ 0) (k : ℕ) :
    ∀ᶠ T in atTop, Acoustic I M D G (minorQ ρ T) T k ρ := by
  let _ := finite_res hI
  let _ := Fintype.ofFinite (O ⧸ I)
  let _ := finite_res (surround_ne hI k)
  let _ := Fintype.ofFinite (O ⧸ surround I k)
  filter_upwards [envelope d I al.width, (factor_limit al.width).eventually
    (eventually_ge_atTop ((surround I k).absNorm:ℝ)),
    clock_limit.eventually (beats (by norm_num : 0 < (1:ℝ)/100) 4096),
    clock_limit.eventually (beats (by norm_num : 0 < (1:ℝ)/100) (2*geoConst K)),
    clock_limit.eventually (eventually_ge_atTop 0),eventually_gt_atTop 0] with T he hh h₁ h₂ h₃ ht
  have hb := height_bound he al.limit h₃
  have hm := minor_width ht h₃ h₁ hb
  exact ⟨he,h₃,hm,minor_narrow h₃ h₂ hb hm,height_norm_floor he hh,hb⟩

def scale_ok (T : ℕ) (τ : ℝ) := clockT T / 2 ≤ τ ∧ τ ≤ clockT T

lemma Acoustic.conductor (h : Acoustic I M D G Q T k ρ) (ht : scale_ok T τ) :
    ((Q^8:ℕ):ℝ) ≤ exp (3*τ) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h.bound 8).trans ?_
  rw [←exp_nat_mul,Nat.cast_ofNat,exp_le_exp]
  linarith only [h.start,ht.1]

lemma Acoustic.ready (h : Acoustic I M D G Q T k ρ) (ht : scale_ok T τ) (hi : I ≠ 0)
    (ha : Atlas μ n H z m ν δ γ R₁ τ)
    (hk : Closeout k (stamp R₁ z) (cutoff I))
    (hw : SparseRationals μ (gridMap n) z τ R₁ (midH T))
    (hσ : 0 < σ) (hσ' : σ ≤ 1/1000) (hb : ν ≤ σ) (hr : 16*σ ≤ ρ)
    (hs : ∀ ξ, c₁ ξ ≠ 0 → 1-σ ≤ μ.intensity (gridMap n) z ξ)
    (he : Arcs.total univ c₁ ≤ 10) : Audible (gridMap n) I T Q k (factor ρ T) c₁ := by
  have hp : pwr τ (2*σ) ≤ factor ρ T := by
    rw [pwr,factor,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hr h.start,mul_le_mul_of_nonneg_left ht.2 hσ.le]
  exact ⟨hi,peak_amp ha hσ hσ' hb hs he (by linarith only [h.envelope.large]) hp,he,
    h.narrow,h.size,μ,z,τ,R₁,midH T,hw,hk,fun ξ hξ => by linarith only [hσ',hs ξ hξ],
    h.tight,h.conductor ht⟩


end
end Sixteen.Front.Products

end

section
-- Meter
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}
variable {π₀ : Γ n →+ (O ⧸ J)} {θ : ℝ}

def dial (m : ℕ) (w : AddChar (Γ n) ℂ → ℝ) (ξ : AddChar (Γ n) ℂ) :=
  w ξ / (frozenLevel m).absNorm

lemma raise_dial (m : ℕ) (w : AddChar (Γ n) ℂ → ℝ) : raised m (dial m w) = w := by
  have hl : (0:ℝ) < (frozenLevel m).absNorm := Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m))
  ext ξ
  exact mul_div_cancel₀ _ hl.ne'

def tuneIn (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex) (w : AddChar (Γ n) ℂ → ℝ) :=
  Fixed.observed (paint q n i) (dial m w)

lemma meter_ne {ξ : AddChar (Γ n) ℂ} (hw : tuneIn q i w ξ ≠ 0) : w ξ ≠ 0 := by
  intro he
  simp [tuneIn,Fixed.observed,dial,he] at hw

lemma meter (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex) (j : ℕ)
    (w : AddChar (Γ n) ℂ → ℝ) (ht : 0 < T) (x : Γ n) :
    q.density^2 * ‖sectionSum univ (tuneIn q i w) (x+gridMap n (Placement.base q j i))‖^2 =
    ‖through w (datum q n j i) x‖^2 := by
  have he (x : Γ n) :
      (paint q n i (x+gridMap n (Placement.base q j i)):ℂ) =
      (q.price:ℂ) * datum q n j i x := by
    rw [paint,Placement.base,map_add,←add_assoc,mark,add_sub_cancel_right,Complex.ofReal_mul,datum]
  have hf := raise_through q (dial m w) (datum q n j i) ht x
  rw [raise_dial] at hf
  rw [tuneIn,observed_sum _ he,hf,norm_mul,norm_mul,norm_mul,RCLike.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (q.density_pos ht),mul_pow q.density]

lemma meter_total (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex) (j : ℕ)
    (w : AddChar (Γ n) ℂ → ℝ) (ht : 0 < T) :
    q.density^2 * (Fintype.card (Γ n) * Arcs.total univ (tuneIn q i w)) =
      sqVol (through w (datum q n j i)) := by
  rw [← Arcs.parseval,mul_sum,sqVol]
  symm
  exact Fintype.sum_equiv (Equiv.addRight (gridMap n (Placement.base q j i))) _ _
    (fun x => (meter q i j w ht x).symm)

lemma meter_price (ht : 0 < T) (hq : Angles.balanced_mass q) (he : ε ≤ 1/100000) (hn : h ≤ n)
    (i : Vertex) :
    (frozenLevel m).absNorm * mass (q.F n) i ≤
      (1001/1000:ℝ) * Fintype.card (Γ n) * q.density := by
  have hp := (hq i).2
  rw [← price_mass q i n] at hp
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h) (Nat.cast_le.mpr hn) 8
  have hx : q.price * mass (q.F n) i ≤ 1001/1000*(n:ℝ)^8 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-ε by linarith only [he])
    refine hp.trans ?_
    linarith only [hh,mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg (α:=ℝ) h) 8),
      mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 8),
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 8]
  rw [torus_card,Nat.cast_pow]
  have hh' : q.price * q.density = (frozenLevel m).absNorm := by
    rw [density_eq,mul_div_cancel₀ _ (q.price_pos ht).ne']
  rw [← hh',mul_right_comm]
  exact mul_le_mul_of_nonneg_right hx (q.density_pos ht).le

end
end Sixteen.Front.Products

end

section
-- MeterCost
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}
variable {π₀ : Γ n →+ (O ⧸ J)} {θ : ℝ}

def passes (q : Cluster m z ε η a₀ C T h S₀) (π₀ : Γ n →+ (O ⧸ J))
    (hj : J ≤ frozenLevel m) (j : ℕ) (i : Vertex) (x : Γ n) : ℝ :=
  if π₀ (x+gridMap n (Placement.base q j i)) ∈ targetSet q hj i then 1 else 0

lemma meter_lifts (q : Cluster m z ε η a₀ C T h S₀) (π₀ : Γ n →+ (O ⧸ J))
    (hj : J ≤ frozenLevel m) (i : Vertex) (j : ℕ)
    (w : AddChar (Γ n) ℂ → ℝ) (ht : 0 < T) :
    q.density^2 * (∑ x, if π₀ x ∈ targetSet q hj i then
        ‖sectionSum univ (tuneIn q i w) x‖^2 else 0) =
      Synthesis.energy (passes q π₀ hj j i) (through w (datum q n j i)) := by
  rw [mul_sum,Synthesis.energy]
  symm
  refine Fintype.sum_equiv (Equiv.addRight (gridMap n (Placement.base q j i))) _ _
    (fun x => ?_)
  have he (p : Prop) [Decidable p] (b d f : ℝ) (hf : b*d=f) :
      (if p then (1:ℝ) else 0)*f = b*(if p then d else 0) := by
    split <;> simp [hf]
  exact he (π₀ (x+gridMap n (Placement.base q j i)) ∈ targetSet q hj i) _ _ _ (meter q i j w ht x)

lemma meter_range (ht : 0 < T) (hq : Angles.balanced_mass q)
    (he : ε ≤ 1/100000) (hn : h ≤ n)
    (hs : sqVol (through w (datum q n j i)) ≤ 3*q.density*mass (q.F n) i) :
    Arcs.total univ (tuneIn q i w) ≤ 10 := by
  have hp := q.density_pos ht
  have hx := meter_price ht hq he hn i
  have hb : (1:ℝ) ≤ (frozenLevel m).absNorm := by
    exact_mod_cast absNorm_pos (frozenLevel_ne m)
  have hm : 0 ≤ mass (q.F n) i := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 3*q.density)).mp
    ((show 0 ≤ sqVol (through w (datum q n j i)) from sum_nonneg fun x _ => sq_nonneg _).trans hs)
  have hm' := (le_mul_of_one_le_left hm hb).trans hx
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Γ n):ℝ) by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [meter_total q i j w ht]
  refine hs.trans ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 3*q.density)).trans ?_)
  linarith only [mul_nonneg (sq_nonneg q.density) (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Γ n)))]

def regulated (q : Cluster m z ε η a₀ C T h S₀)
    (π₀ : Γ n →+ (O ⧸ J)) (hj : J ≤ frozenLevel m) (j : ℕ) (i : Vertex)
    (w : AddChar (Γ n) ℂ → ℝ) :=
  J.absNorm * Synthesis.energy (passes q π₀ hj j i) (through w (datum q n j i)) ≤
    2002/1000 * (targetSet q hj i).card * q.density *
      ((frozenLevel m).absNorm * mass (q.F n) i)

lemma meter_cap (ht : 0 < T) (hq : Angles.balanced_mass q)
    (he : ε ≤ 1/100000) (hn : h ≤ n) (hs : regulated q π₀ hj j i w) :
    Fixed.Cap π₀ (targetSet q hj i) (tuneIn q i w) := by
  have hp := q.density_pos ht
  have hx := meter_price ht hq he hn i
  unfold Fixed.Cap
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [mul_left_comm,meter_lifts q π₀ hj i j w ht]
  exact hs.trans ((mul_le_mul_of_nonneg_left hx (by positivity :
    0 ≤ 2002/1000*((targetSet q hj i).card:ℝ)*q.density)).trans
    (by linarith only [show 0 ≤ q.density^2 * (targetSet q hj i).card *
      (Fintype.card (Γ n):ℝ) by positivity]))

end
end Sixteen.Front.Products

end

section
-- DirectDial
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}
variable {π₀ : Γ n →+ (O ⧸ J)} {θ : ℝ}

lemma direct_score (hu : μ.safe m T₀) {ξ : AddChar Ξ ℂ}
    (hp : Period (frozenLevel m) (pull φ 1 ξ)) (z : O) :
    μ.intensity φ z ξ = 1 := by
  have hh (i : Fin 8) (u : μ.I) : ξ (φ (z * direction i * (μ.raw u-1))) = 1 := by
    have hd : μ.raw u-1 ∈ frozenLevel m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,Batch.raw,((coneE_mem _ _).mp (hu u).1).2,
        map_one,sub_self]
    have h := hp (z*direction i*(μ.raw u-1)) 0 (by
      rw [sub_zero]
      exact Ideal.mul_mem_left _ _ hd)
    simpa only [pull_eval,one_mul,map_zero,AddChar.map_zero_eq_one] using h
  simp [Batch.intensity,score,wave,hh]

structure Peak (μ : Batch) (z : O) (σ : ℝ) (w : AddChar (Γ n) ℂ → ℝ) : Prop where
  range : ∀ ξ, w ξ ∈ Set.Icc (0:ℝ) 1
  full : ∀ ξ, μ.intensity (gridMap n) z ξ = 1 → 1999/2000 ≤ w ξ
  live : ∀ ξ, w ξ ≠ 0 → 1-σ ≤ μ.intensity (gridMap n) z ξ

lemma Peak.direct (h : Peak μ z σ w) (hu : μ.safe m T₀) :
    Passband (gridMap n) (frozenLevel m) (dial m w) := by
  have hb : (1:ℝ) ≤ (frozenLevel m).absNorm := by
    exact_mod_cast absNorm_pos (frozenLevel_ne m)
  have hn : (0:ℝ) < (frozenLevel m).absNorm := zero_lt_one.trans_le hb
  refine ⟨fun ξ => ⟨div_nonneg (h.range ξ).1 hn.le,
      (div_le_one hn).mpr ((h.range ξ).2.trans hb)⟩,
    1999/2000 / (frozenLevel m).absNorm,?_,fun ξ hξ => ?_⟩
  · rw [mul_div_cancel₀ _ hn.ne']
  exact div_le_div_of_nonneg_right (h.full ξ (direct_score hu hξ z)) hn.le

lemma Peak.tuned (h₀ : Peak μ z σ w) (q : Cluster m z ε η a₀ C T h S₀) (i : Vertex)
    (ξ : AddChar (Γ n) ℂ) (hn : tuneIn q i w ξ ≠ 0) :
    1-σ ≤ μ.intensity (gridMap n) z ξ := h₀.live ξ (meter_ne hn)

end
end Sixteen.Front.Products

end

section
-- PeakSweep
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}
variable {π₀ : Γ n →+ (O ⧸ J)} {θ : ℝ}
variable {R₂ : ℕ}

structure Hall (S F G M D e H N T m n k Q : ℕ) (z : O) (α ε δ ρ τ σ : ℝ) [Fintype (Γ n)]
    (μ : Batch) (q : Angles.Flat m z ε ((D:ℤ)^2) T)
    (hj : J ≤ frozenLevel m) (π₀ : Γ n →+ (O ⧸ J)) : Prop where
  frame : Geometry.Frame S F G D M
  sweep : Sweep F H e N T M D (frozenLevel m) J hj δ ρ (factor ρ T) α
  acoustic : Acoustic (frozenLevel m) M D G Q T k ρ
  close : ∃ (R₁ ν δ₁ γ : ℝ) (R₂ : ℕ), Atlas μ n R₂ z m ν δ₁ γ R₁ τ ∧
    Closeout k (stamp R₁ z) (cutoff (frozenLevel m)) ∧
    SparseRationals μ (gridMap n) z τ R₁ (midH T) ∧ ν ≤ σ
  scale : scale_ok T τ
  pos : 0 < σ
  tiny : σ ≤ 1/1000
  narrow : 16*σ ≤ ρ
  safe : ∃ T₀, μ.safe m T₀
  center : Angles.central q
  outer : small_marks m z T
  lower : gridSide Angles.portion T < n
  upper : (n:ℝ) ≤ (1+1/100000:ℝ)*gridSide Angles.portion T
  error : ε ≤ 1/100000
  level : J = surround (frozenLevel m) k
  tunings : ∃ η, ∀ B : ℕ, fraction S F*T ≤ B → (B:ℝ) ≤ (T:ℝ)/64 → Tuned q π₀ B η

variable (hall : Hall S F G M D e H N T m n k Q z α ε δ ρ τ σ μ qf hj π₀)
include hall
lemma Hall.scenario (hp : Peak μ z σ w)
    (hs : sqVol (through w (datum qf n j i)) ≤ 3*qf.density*mass (qf.F n) i)
    (hc : regulated qf π₀ hj j i w) :
    Scenario S F G M D n T Q k (factor ρ T) δ qf hj i (tuneIn qf i w) := by
  obtain ⟨R₁,ν,δ₁,γ,R₂,ha,hh,hw,hν⟩ := hall.close
  obtain ⟨T₀,hT⟩ := hall.safe
  obtain ⟨η,hη⟩ := hall.tunings
  have ht := hall.sweep.timed.pos
  have hq := hall.center.2
  let _ := finite_res (frozenLevel_ne m)
  let _ := Fintype.ofFinite (O ⧸ frozenLevel m)
  have hr := meter_range ht hq hall.error hall.lower.le hs
  exact ⟨hall.frame,hall.acoustic.envelope,hall.sweep.allow.large,hall.sweep.allow.fine,
    hall.center,hall.outer,hall.lower,hall.upper,
    hall.acoustic.ready hall.scale (frozenLevel_ne m) ha hh hw hall.pos hall.tiny hν hall.narrow
      (hp.tuned qf i) hr,hall.level,π₀,η,dial m w,hη,hp.direct hT,rfl,
      meter_cap ht hq hall.error hall.lower.le hc⟩

theorem Hall.profit (hp : Peak μ z σ w)
    (hs : sqVol (through w (datum qf n j i)) ≤ 3*qf.density*mass (qf.F n) i)
    (hc : regulated qf π₀ hj j i w)
    (hgrid : gridSide Angles.portion T+2*j ≤ n)
    (ha : Access J₀ B E P (Real.log (shellX T)) α) :
    ∃ Z : Γ n → ℝ,
      Strict.Samples J₀ (selUpper B E) P (Placement.base qf j i) (datum qf n j i) Z ∧
      qf.density^2*(reserve M H e * mass (qf.F n) i) ≤
        Synthesis.energy Z (through w (datum qf n j i)) := by
  have hv := hall.sweep.realized (β:=dial m w) (hall.scenario hp hs hc)
    (by linarith only [hall.error]) hgrid ha
  rw [raise_dial] at hv
  exact hv

end
end Sixteen.Front.Products

end

section
-- Allowances
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}
open Synthesis NumberField Filter
variable {Z : Γ n → ℝ} {E : ℝ} {i : ι}
variable {θ ν η β τ M d r b t w u v : ℝ}

structure Gap (d θ r : ℝ) : Prop where
  pos : 0 < d
  fine : d ≤ 1/100000
  left : 0 ≤ θ
  right : θ ≤ 1
  gain : 400*d ≤ θ*r

lemma bound_collect (hd : 0 < d) (hd' : d ≤ 1/100000)
    (ht : 0 < t) (hu : 0 ≤ u)
    (he : E ≤ d*t*(t*u+v))
    (hs : (2+d)*t*v ≤ ((2+d)*t)^2*u + E) :
    v ≤ (2+4*d)*t*u := by
  apply le_of_mul_le_mul_left _ ht
  have h := mul_nonneg (sub_nonneg.mpr hd') (mul_nonneg hd.le
    (mul_nonneg (sq_nonneg t) hu))
  linarith only [he,hs,h,show 0 ≤ d*t^2*u by positivity]

lemma margin (h : Gap d θ r) (ht : 0 < t) (hu : 0 ≤ u)
    (hv : v ≤ (2+4*d)*t*u) (he : E ≤ d*t*(t*u+v))
    (hr : t^2*(r*u) ≤ w)
    (hs : (2+d)*t*M + θ/8*w ≤
      ((2+d)*t)^2*u + (1+θ)*E + (2+d)*t*(d*(t*u+v))) :
    M ≤ (2-d)*t*u := by
  have hd := h.pos
  have h₁ := h.left
  have h₂ := h.right
  have hv' : t*u+v ≤ 4*t*u := by
    linarith only [hv,mul_le_mul_of_nonneg_right h.fine (show 0 ≤ t*u by positivity),
      show 0 ≤ t*u by positivity]
  have he' := he.trans (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ d*t))
  have he₁ := (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1+θ)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h₂] : 1+θ ≤ 2)
      (by positivity : 0 ≤ d*t*(4*t*u)))
  have he₂ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' hd.le)
    (by positivity : 0 ≤ (2+d)*t)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [h.fine] : 2+d ≤ 3) ht.le)
      (by positivity : 0 ≤ d*(4*t*u)))
  have h₃ := mul_le_mul_of_nonneg_left hr h₁
  have h₄ := mul_le_mul_of_nonneg_right h.gain (show 0 ≤ t^2*u by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (2+d)*t by positivity)
  linarith only [hs,he₁,he₂,h₃,h₄,mul_le_mul_of_nonneg_right h.fine
    (show 0 ≤ d*t^2*u by positivity),show 0 ≤ d*t^2*u by positivity]

lemma discount {θ r : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hr : 0 < r) :
    ∃ d : ℝ, Gap d θ r := by
  refine ⟨min (1/100000) (θ*r/400),by positivity,min_le_left _ _,hθ.le,hθ',?_⟩
  linarith only [min_le_right (1/100000) (θ*r/400)]

end
end Sixteen.Front.Strict

end

section
-- Ledger
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.Strict
noncomputable section

open WedgeGrid Sieve Project High
open Seven (fiberFourier fiber_fourier_parseval)
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {a : ι → ℝ} {φ : Dual G → ι → ℝ} {P : G → ℂ}
  {n : ℕ} [Fintype (Γ n)] {A J : Row} {D : ι → ℕ} {c : O}
  {L R V C ρ U δ : ℝ}
variable {f g : ι → Γ n → ℂ} {p : Γ n → ℂ} {ψ : Dual (Γ n) → ι → ℝ}
  {J₀ J₁ : Row} {k : ℕ}
open Synthesis NumberField Filter
variable {Z : Γ n → ℝ} {E : ℝ} {i : ι}
variable {θ ν η β τ M d r b t w u v : ℝ}

def funds (a : ι → ℝ) (ψ : Dual (Γ n) → ι → ℝ) (p : Γ n → ℂ) (t : ℝ) :=
  t*sqVol p + collected a ψ p

structure Ledger (A J₀ J₁ : Row) (D : ι → ℕ) (c : O) (a : ι → ℝ)
    (ψ : Dual (Γ n) → ι → ℝ) (p : Γ n → ℂ) (i : ι) (t d θ M : ℝ) : Prop where
  pos : 0 < t
  masks : Masks a ψ
  data : clean (A ∪ (J₀ ∪ J₁)) c p
  reach : M ≤ collected a ψ p - θ*collected a (cut i ψ) p + d*funds a ψ p t
  paid : ∃ (k : ℕ) (C ρ V R δ L U E : ℝ),
    Calibration A J₀ J₁ D a k C ρ V ∧
    Tests A J₀ J₁ D c (channel a ψ p) k ρ R δ L U E ∧
    price J₁ k ρ C ≤ (2+d)*t ∧
    0 ≤ R ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 ≤ U ∧
    errors ι J₁ k ρ V R δ L U E ≤ d*t*funds a ψ p t

variable (hl : Ledger A J₀ J₁ D c a ψ p i t d θ M) (hg : Gap d θ r)
include hl hg

lemma Ledger.collected_le : collected a ψ p ≤ (2+4*d)*t*sqVol p := by
  obtain ⟨k,C,ρ,V,R,δ,L,U,E,hc,h,hp,_,_,_,_,he⟩ := hl.paid
  refine bound_collect hg.pos hg.fine hl.pos (sum_nonneg fun x _ => sq_nonneg _) he ?_
  have hx := h.saturation hc hl.masks hl.data hp ((2+d)*t)
  rw [show 2*((2+d)*t) - (2+d)*t = (2+d)*t by ring] at hx
  exact (le_add_of_nonneg_left (defect_nonneg _ _ _ _ _ _ _ _)).trans hx

lemma Ledger.top_le : sqVol (channel a ψ p i) ≤ 2001/1000*t*sqVol p := by
  have hm := hl.masks
  have hu := collected_sq hm.pos hm.top hm.nonneg hm.partition p
  have he : sqVol (channel a ψ p i) ≤ ∑ j, sqVol (channel a ψ p j) :=
    single_le_sum (f:=fun j => sqVol (channel a ψ p j))
      (fun j _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ _)
  exact he.trans (hu.trans ((hl.collected_le hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hg.fine]) hl.pos.le)
      (sum_nonneg fun x _ => sq_nonneg _))))

theorem Ledger.finish
    (hs : Samples (J₀ ∪ J₁) A (D i) c p Z)
    (hr : t^2*(r*sqVol p) ≤ Synthesis.energy Z (channel a ψ p i)) :
    M ≤ (2-d)*t*sqVol p := by
  obtain ⟨k,C,ρ,V,R,δ,L,U,E,hc,h,hp,hR,hE,hL,hU,he⟩ := hl.paid
  exact margin hg hl.pos (sum_nonneg fun x _ => sq_nonneg _) (hl.collected_le hg) he hr
    (pressure h hc hl.masks hl.data hp hR hE hL hU hs hg.left hg.right hl.reach)

end
end Sixteen.Front.Strict

end

section
-- DirectProfit
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}
variable {L α : ℝ}
open Sieve Project Synthesis Placement
variable {P B E R : ℕ} {J₀ : Row} {c₀ : O} [Fintype (Γ n)]
  {p₀ : Γ n → ℂ} {m₀ : ℕ} {S₀ : Finset ℕ} {a₀ C : ℝ} {i : Vertex}
  {q : Cluster m z ε η a₀ C T h S₀}
open scoped ComplexConjugate
variable {β : AddChar (Γ n) ℂ → ℝ}
  {c₁ : AddChar (Γ n) ℂ → ℂ} {A₁ : Type} [Fintype A₁]
variable {hj : J ≤ frozenLevel m} {W₁ C₁ : ℝ}
  {w : AddChar (Γ n) ℂ → ℝ}
variable {H N e f b₀ Q : ℕ} {ρ : ℝ}
  {qf : Angles.Flat m z ε ((D:ℤ)^2) T}
open High Patch
variable {ν γ σ R₁ T₀ : ℝ} {μ V₀ : Batch}
  {s : Finset (Dual (Γ n))}
variable {δ₀ R₀ : ℝ}
variable {π₀ : Γ n →+ (O ⧸ J)} {θ : ℝ}
variable {R₂ : ℕ}
open Strict
variable {ι : Type} [Fintype ι] {a₁ : ι → ℝ} {ψ₀ : Dual (Γ n) → ι → ℝ}
  {i₀ : ι} {d₀ : ι → ℕ} {u₀ : ℝ}

structure Paid (q : Cluster m z ε η a₀ C T h S₀)
    (hj : J ≤ frozenLevel m) (π₀ : Γ n →+ (O ⧸ J))
    (α d σ : ℝ) (μ : Batch) (i : Vertex) : Prop where
  evidence : ∃ (ι : Type) (_ : Fintype ι) (i₀ : ι) (a : ι → ℝ)
    (ψ : Dual (Γ n) → ι → ℝ) (D : ι → ℕ) (J₀ J₁ : Row) (B E j : ℕ) (v : ℝ),
    h+2*j ≤ n ∧
    Access (J₀ ∪ J₁) B E (D i₀) (Real.log (shellX T)) α ∧
    Peak μ z σ (fun ξ => a i₀ * ψ ξ i₀) ∧
    Ledger (selUpper B E) J₀ J₁ D (Placement.base q j i)
      a ψ (datum q n j i) i₀ q.density (16*σ) 1 v ∧
    (v ≤ (2-16*σ)*q.density*mass (q.F n) i →
      loss (gridMap n) z μ.raw (q.F n i) ≤ (2-d)*q.density*mass (q.F n) i) ∧
    (sqVol (channel a ψ (datum q n j i) i₀) ≤ 2001/1000*q.density*mass (q.F n) i →
      regulated q π₀ hj j i (fun ξ => a i₀ * ψ ξ i₀))

variable (hall : Hall S F G M D e H N T m n k Q z α ε δ ρ τ σ μ qf hj π₀)
include hall

set_option maxHeartbeats 700000 in
theorem Hall.paid (hgap : Gap (16*σ) 1 (reserve M H e))
    (hp : Paid qf hj π₀ α u₀ σ μ i) :
    loss (gridMap n) z μ.raw (qf.F n i) ≤ (2-u₀)*qf.density*mass (qf.F n) i := by
  obtain ⟨ι,inst,i₀,a,ψ,D₀,J₀,J₁,B,E,j,v,hj',ha,hb,hl,hd,hc⟩ := hp.evidence
  let _ : Fintype ι := inst
  have hi : Set.InjOn (gridMap n) (↑qf.cell : Set O) :=
    fun u hu v hv he => gridMap_eq_of_ht ((coneCell_ht hu hv).trans_lt
      (Nat.cast_lt.mpr hall.lower)) he
  have he := datum_size hi i j
  have hv := hl.top_le hgap
  rw [he] at hv
  have hm : 0 ≤ mass (qf.F n) i := he ▸ (show 0 ≤ sqVol (datum qf n j i)
      from sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨Z,hs,hr⟩ := hall.profit hb (hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (qf.density_pos hall.sweep.timed.pos).le) hm))
    (hc hv) hj' ha
  rw [← he] at hr
  exact hd ((hl.finish hgap hs hr).trans_eq (by rw [he]))

theorem Hall.bound (hgap : Gap (16*σ) 1 (reserve M H e))
    (hp : ∀ i, 0 < mass (qf.F n) i → Paid qf hj π₀ α u₀ σ μ i) :
    ∀ i, 0 < mass (qf.F n) i →
      loss (gridMap n) z μ.raw (qf.F n i) ≤ (2-u₀)*qf.density*mass (qf.F n) i :=
  fun i hi => hall.paid hgap (hp i hi)

end
end Sixteen.Front.Products

end

section
-- BalancedSeat
open CMGold Seven Finset NumberField Filter Real
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Seats
noncomputable section

open Angles
variable {n h m T Y : ℕ} {z x y b : O} {ε δ l C t d : ℝ} {c : ℤ} {i : Vertex}
  {q : Cluster m z ε δ l C T n ∅} {q₀ : Flat m z ε c T}

lemma half_mod (a : ℤ) {N : ℕ} (hN : 0 < N) :
    2 * |a - (N:ℤ)*((a+N/2)/(N:ℤ))| ≤ (N:ℤ) := by
  have hn : (0:ℤ) < N := by exact_mod_cast hN
  have h₀ := Int.emod_nonneg (a+N/2) hn.ne'
  have h₁ := Int.emod_lt_of_pos (a+N/2) hn
  rw [Int.emod_def] at h₀ h₁
  rw [abs_eq_max_neg]; rcases le_total (a-(N:ℤ)*((a+N/2)/(N:ℤ))) (-(a-(N:ℤ)*((a+N/2)/(N:ℤ)))) with h|h
  · rw [max_eq_right h];omega
  rw [max_eq_left h];omega

lemma balance {W : Ideal O} (hW : W ≠ 0) (x : O) :
    ∃ y : O, Ideal.Quotient.mk W y = Ideal.Quotient.mk W x ∧
      ht y ≤ (W.absNorm:ℝ)/2 := by
  let N := W.absNorm
  have hn : 0 < N := absNorm_pos hW
  let f := fun i => (coord x i + (N:ℤ)/2)/(N:ℤ)
  let b := (RingOfIntegers.basis K).equivFun.symm f
  have hb (i : Idx K) : coord b i = f i :=
    congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply f) i
  refine ⟨x - (N : ℤ) • b, ?_, ?_⟩
  · have h₀ : Ideal.Quotient.mk W (N : O) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem W)
    rw [map_natCast] at h₀
    rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_natCast,h₀,zero_mul,sub_zero]
  apply (ht_le_iff (by positivity)).mpr
  intro i
  rw [coord_sub,coord_zsmul,hb,le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  exact_mod_cast half_mod (coord x i) hn

def enough (m : ℕ) (z : O) :=
  ∀ i, 2*ht (z*position i) ≤ (frozenLevel m).absNorm

def seated (q : Cluster m z ε δ l C T n ∅) :=
  ∀ i, ht (site z q.b₀ i) ≤ (frozenLevel m).absNorm

lemma half_ring {D : Finset ℕ} (hD : D = ∅) : Subsingleton (HalfRing D) := by
  subst D
  exact ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩

lemma reserve (q : Cluster m z ε δ l C T n ∅) (hw : enough m z) :
    ∃ b : O, ht b ≤ nrm (coneLevel (frozenLevel m) q.D) ∧
      (∀ i, ht (site z b i) ≤ (frozenLevel m).absNorm) ∧
      ∀ i, IsUnit (Ideal.Quotient.mk (frozenLevel m) (site z b i)) := by
  obtain ⟨b,hb,he⟩ := balance (frozenLevel_ne m) q.b₀
  refine ⟨b,?_,fun i => (ht_add_le _ _).trans ?_,fun i => ?_⟩
  · rw [coneLevel_norm,q.dempty,prod_empty,one_pow,mul_one]
    linarith only [he,Nat.cast_nonneg (α:=ℝ) (frozenLevel m).absNorm]
  · linarith only [hw i,he]
  · have hh := q.hw i
    rw [site,map_add] at hh
    rwa [site,map_add,hb]

end
end Sixteen.Front.Seats

end

section
-- SeatChoice
open CMGold Seven Finset NumberField Filter Real
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Seats
noncomputable section

open Angles
variable {n h m T Y : ℕ} {z x y b : O} {ε δ l C t d : ℝ} {c : ℤ} {i : Vertex}
  {q : Cluster m z ε δ l C T n ∅} {q₀ : Flat m z ε c T}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem seat_replace (q : Cluster m z ε δ l C T n ∅)
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (he : 0 < ε)
    (hh : 0 < gridSide portion T) (hh' : (gridSide portion T:ℝ) ≤ (T:ℝ)/8)
    (hw : enough m z) (hB : ((frozenLevel m).absNorm:ℝ) ≤ portion*(8*T))
    (hf : fitted m c ε T) : ∃ q : Flat m z ε c T, central q ∧ seated q := by
  let _ := half_ring q.dempty
  obtain ⟨b,hhb,hsite,hunit⟩ := reserve q hw
  have hb (j : Vertex) := (hsite j).trans hB
  let h := gridSide portion T
  let v := coneIndex h (center K c T)
  have hv : center K c T ∈ coneCell h v := (coneCell_index hh).mpr rfl
  let f := fun j => ∑ x ∈ coneCell h v, latticeWeight q.lattice (site z b j) x
  have H (j : Vertex) : (1-ε)*(h:ℝ)^8 ≤ (1+ε)*(q.price*f j) ∧
      (1-ε)*(q.price*f j) ≤ (1+ε)*(h:ℝ)^8 := by
    unfold Cluster.price
    rw [q.dempty]
    exact hf _ (hunit j) ((hb j).trans (by unfold portion; linarith)) v hv
      z q.D q.dempty (splitTuple q.φ)
  have hu : 256 * (1 - 2 * ε) * h ^ 8 ≤ (1+ε) * q.price * ∑ j, f j := by
    have hl := sum_le_sum (s:=univ) (fun j _ => (H j).1)
    rw [sum_const,nsmul_eq_mul,card_univ,vertices,Nat.cast_ofNat,←mul_sum,←mul_sum] at hl
    linarith only [hl,mul_nonneg he.le (by positivity : 0 ≤ (h:ℝ)^8)]
  rw [Cluster.price,←mul_assoc (1+ε) (dedekindZeta_residue K)] at hu
  let q' : Flat m z ε c T := ⟨q.hS,q.hbudget,q.D,q.hD,q.dempty,q.hcard,q.hd,q.hray,q.φ,
    q.A,q.hA,b,hhb,hb,hunit,fun _ => Subsingleton.elim ..,v,flat_balance hc hh' hv,hu⟩
  exact ⟨q',⟨hv,H⟩,hsite⟩

theorem seat_selection (m : ℕ) (hw : enough m z) (hz : Admissible z) (hc : geoConst K + 2 ≤ |(c:ℝ)|)
    (he : 0 < ε) (he' : ε ≤ 1/1000) :
    ∀ᶠ T : ℕ in atTop, ∃ q : Flat m z ε c T, central q ∧ seated q ∧ Nonempty (Grid q) := by
  obtain ⟨δ,l,C,hδ,hl,hC,ha⟩ := grid_selection m hz he he'
  filter_upwards [ha,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (16*((frozenLevel m).absNorm:ℝ))),fitted_eventually m hc he,gridSide_bounds portion_pos,
    grid_eventually (mul_pos (by norm_num : (0:ℝ)<4) portion_pos) he] with T hy hb hf hh hg
  obtain ⟨q,_⟩ := hy
  obtain ⟨v,hv⟩ := seat_replace q hc he hh.1
    (hh.2.2.trans (by unfold portion; linarith)) hw (by unfold portion; linarith only [hb]) hf
  exact ⟨v,hv.1,hv.2,hg _ hh.2.1 v⟩

end
end Sixteen.Front.Seats

end

section
-- ShadowSeat
open CMGold Seven Finset NumberField Filter Real
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Seats
noncomputable section

open Angles
variable {n h m T Y : ℕ} {z x y b : O} {ε δ l C t d : ℝ} {c : ℤ} {i : Vertex}
  {q : Cluster m z ε δ l C T n ∅} {q₀ : Flat m z ε c T}

lemma platform (q : Cluster m z ε δ l C T n ∅) (z₁ : O) :
    coneLattice (frozenLevel m) z₁ (splitTuple q.φ) = q.lattice := by
  let _ := half_ring q.dempty
  ext x
  rw [Cluster.lattice,coneLattice_mem,coneLattice_mem]
  exact and_congr_right fun _ => iff_of_true (Subsingleton.elim ..) (Subsingleton.elim ..)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
def shadow (hs : seated q) (he : 0 < ε) (hm : balanced_mass q) (i : Vertex) :
    ConeSelection m 0 ε δ l C T n ∅ := by
  let _ := half_ring q.dempty
  refine ⟨by simp [splitAllowed],q.hbudget,q.D,q.hD,q.dempty,q.hcard,q.hd,q.hray,
    q.φ,q.A,q.hA,site z q.b₀ i,?_,?_,?_,fun _ => Subsingleton.elim ..,q.n,q.hbal,?_⟩
  · rw [coneLevel_norm,q.dempty,prod_empty,one_pow,mul_one]
    exact hs i
  · intro j
    simpa only [shiftedPosition,zero_mul,add_zero] using q.hpositions i
  · intro j
    simpa only [shiftedPosition,zero_mul,add_zero] using q.hw i
  · rw [platform q]
    simp only [shiftedPosition,zero_mul,add_zero,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat]
    have hb := (hm i).1
    unfold Cluster.price Cluster.cell at hb
    linarith only [hb,mul_nonneg he.le (show 0 ≤ (n:ℝ)^8 by positivity)]

variable (hs : seated q) (he : 0 < ε) (hm : balanced_mass q) (i : Vertex)

lemma shadow_lattice : (shadow hs he hm i).lattice = q.lattice := platform q 0

lemma shadow_density : (shadow hs he hm i).density = q.density := rfl

lemma shadow_value (j : Fin 4) : (shadow hs he hm i).P j = q.P i := by
  funext x
  rw [ConeSelection.P,Cluster.P,shadow_lattice,shiftedPosition,zero_mul,add_zero]
  rfl

lemma shadow_F (h : ℕ) (j : Fin 4) : (shadow hs he hm i).F h j = q.F h i := by
  rw [ConeSelection.F,Cluster.F,shadow_value]
  rfl

lemma shadow_size (h : ℕ) [Fintype (Γ h)] :
    totalMass ((shadow hs he hm i).F h) = 4*mass (q.F h) i := by
  simp only [totalMass,shadow_F,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mass]

end
end Sixteen.Front.Seats

end

section
-- EnoughSeat
open CMGold Seven Finset NumberField Filter Real
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Seats
noncomputable section

open Angles
variable {n h m T Y : ℕ} {z x y b : O} {ε δ l C t d : ℝ} {c : ℤ} {i : Vertex}
  {q : Cluster m z ε δ l C T n ∅} {q₀ : Flat m z ε c T}

theorem level_large (d : ℝ) :
    ∀ᶠ Y in atTop, d ≤ ((frozenLevel (freezeStep Y)).absNorm:ℝ) := by
  obtain ⟨a,ha,_,hf⟩ := Strict.width
  have hh : Tendsto (fun L : ℝ => exp (a*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  obtain ⟨L,hL,h⟩ := (hf.and (hh.eventually (eventually_ge_atTop d))).exists
  have hne : (Strict.ample L a).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hL
    norm_num at hL
  obtain ⟨P,hP⟩ := hne
  obtain ⟨hp,hg,_⟩ := (mem_oneDegreeBand K).mp hP
  filter_upwards [eventually_ge_atTop P.absNorm] with Y hy
  have hv := frozenFactor_of_norm (prime_of_prime_norm K hp) hy
  have hd : P.absNorm ∣ (frozenLevel (freezeStep Y)).absNorm := by
    rw [frozenLevel_norm]
    exact dvd_prod_of_mem _ hv
  exact h.trans (hg.le.trans (Nat.cast_le.mpr (Nat.le_of_dvd
    (absNorm_pos (frozenLevel_ne _)) hd)))

theorem enough_large (z : O) : ∀ᶠ Y in atTop, enough (freezeStep Y) z :=
  eventually_all.mpr (fun _ => level_large _)

theorem step_large (r : ℝ) : ∀ᶠ Y in atTop, r ≤ (freezeStep Y:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop r)] with Y hY h
  exact h.trans (Nat.cast_le.mpr (Nat.le_of_dvd (freezeStep_pos _) (dvd_freezeStep hY le_rfl)))

end
end Sixteen.Front.Seats

end

section
-- SeatedGoal
open Filter Polynomial CMGold
open scoped Classical
namespace Sixteen.Front.Fixed
open Angles (Flat central)
open Seats
open scoped Topology
noncomputable section

def SeatedEstimate (z : O) (B : ℝ) : Prop :=
  ∃ (m : ℕ) (c : ℤ) (J : Ideal O) (β : ℝ), geoConst K + 2 ≤ |(c:ℝ)| ∧
    enough m z ∧ J ≠ 0 ∧ J ≤ frozenLevel m ∧ 0 < β ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ᶠ t : ℝ in atTop, ∀ (q : Flat m z ε c (scaleT t)), central q → seated q →
      ∀ g : Grid q, Prepared q g J β η →
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        Success g B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem of_seated_estimate {z : O} (ha : Admissible z) {B : ℝ} (hb : B < 2) (hs : SeatedEstimate z B) :
    Represents z := by
  let r := (max B 0+2)/4
  have h₀ : max B 0 < 2 := max_lt hb (by norm_num)
  have h₁ : 0 < r := by unfold r; linarith [le_max_right B (0:ℝ)]
  have h₂ : B < 2*r := by unfold r; linarith [le_max_left B (0:ℝ)]
  obtain ⟨m,c,J,β,hc,hen,hJ,hj,hβ,hi⟩ := hs
  let _ := Brun.finite_res hJ
  let _ := Fintype.ofFinite (O ⧸ J)
  obtain ⟨η,hη,hη',hr⟩ := choose_tolerance J hβ
  have hs' := (hi η hη hη').and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (choose_precision hη))
  obtain ⟨ε,he,he',⟨h,hε⟩,hm⟩ := free_mass (show 256*r < 256 by unfold r; linarith) hs'
  have hg := ready_choice m z hJ hj hc hβ hη hη' hr he he' hε
  obtain ⟨t,hw,⟨q,hq,hseat,_⟩,hg',ht⟩ := (h.and_eventually
    (scaleT_atTop.eventually ((seat_selection m hen ha hc he he').and
      (hg.and (eventually_gt_atTop 0))))).exists
  obtain ⟨g,hg⟩ := hg' q hq
  have hu := hw q hq hseat g hg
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

theorem reduce_seated (hs : ∀ z : O, z ≠ 0 → Admissible z → ∃ B : ℝ, B < 2 ∧ SeatedEstimate z B) :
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
  exact of_seated_estimate had hB h

end
end Sixteen.Front.Fixed

end
