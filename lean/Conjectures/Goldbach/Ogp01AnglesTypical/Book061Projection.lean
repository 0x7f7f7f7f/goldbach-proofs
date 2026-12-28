import Conjectures.Goldbach.Ogp01AnglesTypical.Book024General
import Conjectures.Goldbach.Ogp01AnglesTypical.Book056Critical
import Conjectures.Goldbach.Ogp01AnglesTypical.Book058Frequency
import Conjectures.Goldbach.Ogp01AnglesTypical.Book059Paired
import Conjectures.Goldbach.Ogp01AnglesTypical.Book060Weights
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Projection.Evaluate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
theorem evaluate [NeZero v] (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (hp : γ.IsPrimitive) (x t : ℝ) :
    project γ d e (vector θ K x t) =
      Rankin.gauss γ⁻¹ * ∑ m ∈ e.divisors, ∑ l ∈ d.divisors, packetAt θ γ d e l m x t := by
  have h (r : ℕ) (hr : r ∈ range (v*e)) : d*r < K := by
    rw [hK]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hr) (Nat.pos_of_ne_zero hd)
  have hh := hasSum_sum (s:=range (v*e)) fun r hr =>
    ((vector_sum θ (h r hr) x t).mul_left (γ r))
  have ha := hasSum_sum (s:=e.divisors) fun m hm =>
    hasSum_sum (s:=d.divisors) fun l hl => packet_sum θ γ hl hm x t
  apply hh.unique
  refine (ha.mul_left (Rankin.gauss γ⁻¹)).congr_fun fun n => ?_
  have ht := congrArg (· * (mask θ n * sample (fun _ => 1) x t n))
    (project_atom (Λ:=Λ) γ hd he hK hp n)
  simp only [project,sum_mul,mul_assoc] at ht
  simpa only [mul_assoc,mul_left_comm (mask θ n)] using ht
abbrev Choice := Σ _ : ℕ, Σ _ : ℕ, ℕ
def choices (d e : ℕ) : Finset Choice :=
  e.divisors.sigma fun j => (e/j).divisors.sigma fun _ => (d*j).divisors
def stretch (d e : ℕ) (w : Choice) := dilation (d*w.1) (e/w.1) w.2.2 w.2.1
def front (w : Choice) := w.1*w.2.2
def back (w : Choice) := w.2.1
def value (θ : DirichletCharacter ℂ M) (d e : ℕ) (w : Choice) :=
  mu w.1 * scalar θ (d*w.1) (e/w.1) w.2.2 w.2.1
def rotate (χ : DirichletCharacter ℂ v) (w : Choice) := χ (front w) * χ⁻¹ (back w)
def component (θ : DirichletCharacter ℂ M) (χ : DirichletCharacter ℂ v) (d e : ℕ)
    (x t : ℝ) (w : Choice) :=
  (value θ d e w * rotate χ w) * sumAt (fun _ => 1) (marked θ χ)
    (x-Real.log (stretch d e w)) t
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
set_option maxHeartbeats 450000 in
theorem lifted [NeZero v] [NeZero e] (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (hd : d ≠ 0) (hK : K=d*(v*e)) (hp : γ.IsPrimitive) (x t : ℝ) :
    project (lift e γ) d 1 (vector θ K x t) =
      Rankin.gauss γ⁻¹ * ∑ w ∈ choices d e, component θ γ d e x t w := by
  rw [mask_project,choices,sum_sigma,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hK' : K = d*j*(v*(e/j)) := by
    rw [hK,mul_assoc d j,mul_left_comm j,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)]
  rw [evaluate θ (mul_ne_zero hd (Nat.pos_of_mem_divisors hj).ne') (quotient_ne hj)
    hK' hp,sum_sigma,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  simp only [packetAt,component,stretch,value,rotate,front,back,Nat.cast_mul,map_mul]
  ring
variable {w : Choice}
lemma belongs (hw : w ∈ choices d e) :
    w.1 ∈ e.divisors ∧ w.2.1 ∈ (e/w.1).divisors ∧ w.2.2 ∈ (d*w.1).divisors :=
  ⟨(mem_sigma.mp hw).1,mem_sigma.mp (mem_sigma.mp hw).2⟩
lemma front_pos (hw : w ∈ choices d e) : 0 < front w :=
  mul_pos (Nat.pos_of_mem_divisors (belongs hw).1) (Nat.pos_of_mem_divisors (belongs hw).2.2)
lemma back_pos (hw : w ∈ choices d e) : 0 < back w :=
  Nat.pos_of_mem_divisors (belongs hw).2.1
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Parseval
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
variable {neg : Bool}
lemma project_unit (χ : DirichletCharacter ℂ q) (d : ℕ) (G : ℕ → ℂ) :
    project χ d 1 G = ∑ a ∈ units q, χ a * G (d*a) := by
  rw [project,mul_one,units,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  split
  · rfl
  next h => rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime a q).mp h),zero_mul]
lemma right_signed (neg : Bool) (χ : DirichletCharacter ℂ q) (hd : d ≠ 0) (G : ℕ → ℂ) :
    (∑ a ∈ units q, χ a * atSign neg (d*q) G (d*a)) =
      sign neg χ * project χ d 1 G := by
  rw [← project_unit]
  cases neg
  · simp [sign,atSign]
  exact project_opposite χ hd (by rw [mul_one]) G
theorem parseval [NeZero q] (neg : Bool) (hd : d ≠ 0) (F G : ℕ → ℂ) :
    block neg d q F G =
      (q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        sign neg χ * (conj (project χ d 1 F) * project χ d 1 G) := by
  have h (a : ℕ) (ha : a ∈ units q) :
      conj (F (d*a)) * atSign neg (d*q) G (d*a) =
      (q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        conj (project χ d 1 F) * (χ a * atSign neg (d*q) G (d*a)) := by
    rw [invert ha d F,map_mul,map_inv₀,map_natCast,map_sum,mul_assoc,sum_mul]
    simp only [map_mul,starRingEnd_self_apply]
    refine congrArg _ (sum_congr rfl fun χ _ => ?_)
    ring
  rw [block,sum_congr rfl h,← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  rw [← mul_sum,right_signed neg χ hd]
  ring
lemma sign_lift (neg : Bool) (e : ℕ) (χ : DirichletCharacter ℂ v) :
    sign neg (lift e χ) = sign neg χ := by
  cases neg
  · simp [sign]
  simpa [sign,Quartic.Select.lift] using
    changeLevel_eq_cast_of_dvd' χ (dvd_mul_right v e) (a:=-1) ⟨-1,0,by simp⟩
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
variable {neg : Bool} {F : Face}
def wave (θ : DirichletCharacter ℂ M) (d : ℕ) (x t : ℝ) (n : ℕ) :=
  θ (d^2*n:ℕ) * row d (fun _ => 1) x t n
theorem wave_sum [NeZero M] (θ : DirichletCharacter ℂ M) {a : ℕ}
    (hd : 0 < d) (hK : K=d*q) (ha : a ∈ units q) (x t : ℝ) :
    HasSum (fun n => wave θ d x t n * phase q n (rep q a)) (vector θ K x t (d*a)) := by
  have hr := Nat.mul_lt_mul_of_pos_left (mem_units.mp ha).1 hd
  rw [← hK] at hr
  have hz : 0 < d^2 := by positivity
  have hin : Function.Injective (fun n => d^2*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hz he
  have ht := vector_sum θ hr x t
  have hu := (hin.hasSum_iff
    (f:=fun N => mask θ N * (atom K N (d*a) * sample (fun _ => 1) x t N)) (fun n hn => by
      have hz' : ¬ d^2 ∣ n := fun ⟨b,hb⟩ => hn ⟨b,hb.symm⟩
      simp [atom_eq hd.ne' hK (mem_units.mp ha).2,cell,hz'])).mpr ht
  refine hu.congr_fun fun n => ?_
  rw [Function.comp_apply,atom_eq hd.ne' hK (mem_units.mp ha).2,cell,
    ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hz,wave,row,mask,active]
  split
  case isFalse => simp
  by_cases hn : n=0
  · simp [hn,A_zero]
  rw [Quartic.sample_mul hz (Nat.pos_of_ne_zero hn),raw_eq hz,rad_square]
  have hc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp
theorem signed_sum [NeZero M] (θ : DirichletCharacter ℂ M) {a : ℕ} (neg : Bool)
    (hd : 0 < d) (hK : K=d*q) (ha : a ∈ units q) (x t : ℝ) :
    HasSum (fun n => wave θ d x t n * rev neg (phase q n (rep q a)))
      (atSign neg K (vector θ K x t) (d*a)) := by
  cases neg
  · exact wave_sum θ hd hK ha x t
  have : NeZero q := ⟨((Nat.zero_le a).trans_lt (mem_units.mp ha).1).ne'⟩
  rw [atSign,ite_eq_left rfl,reverseAt,hK,opposite_scale hd.ne']
  exact (wave_sum θ hd rfl (opposite_units ha) x t).congr_fun fun n => by
    rw [phase_rep_reverse ha];rfl
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
variable {neg : Bool} {F : Face}
def term (neg : Bool) (θ : DirichletCharacter ℂ M) (d q : ℕ) (x : ℝ)
    (F : Face) (p : Indices) :=
  color θ p * (score F x d p * ram neg q p.1 p.2)
def orbit (neg : Bool) (θ : DirichletCharacter ℂ M) (d q : ℕ) (x : ℝ) (F : Face) :=
  ∑' p, term neg θ d q x F p
lemma orbit_sum [NeZero M] (h : Weyl.Regular F) (hd : 0 < d) (hq : q ≠ 0) (neg : Bool)
    (θ : DirichletCharacter ℂ M) (x : ℝ) :
    HasSum (term neg θ d q x F) (orbit neg θ d q x F) := by
  have hs := (h.has_cell hd hq neg x).summable.norm
  refine (hs.of_norm_bounded (f:=term neg θ d q x F) fun p => ?_).hasSum
  rw [term,norm_mul,color,norm_mul,norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (θ.norm_le_one _)
    (norm_nonneg _) (θ.norm_le_one _))
lemma wave_pair [NeZero M] (θ : DirichletCharacter ℂ M) (hc : d.Coprime M)
    (x t y u : ℝ) (p : Indices) :
    conj (wave θ d x t p.1) * wave θ d y u p.2 =
      color θ p * rows (fun _ => 1) (fun _ => 1) x t y u d p := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_left 2)
  have hh : ‖θ (↑(d^2:ℕ))‖ = 1 := θ.unit_norm_eq_one hu.unit
  simp only [wave,Nat.cast_mul,map_mul,rows,color]
  rw [show ∀ A B C D E : ℂ, (A * B * C) * (D * E * row d (fun _ => 1) y u p.2) =
      A * D * ((B*E)*(C*row d (fun _ => 1) y u p.2)) by intros;ring,
    conj_mul',hh,ofReal_one,one_pow,one_mul]
theorem probe_orbit [NeZero M] [NeZero q] (hd : 0 < d) (hc : d.Coprime M)
    (neg : Bool) (θ : DirichletCharacter ℂ M) (x : ℝ) (v z : Pair) :
    probe (orbit neg θ d q x) (fun _ => 1) v z =
      block neg d q (vector θ (d*q) (x+z.1) v.1) (vector θ (d*q) (x+z.2) v.2) := by
  have h (a : ℕ) (ha : a ∈ units q) :=
    hermitian_sum (wave_sum θ hd (K:=d*q) rfl ha (x+z.1) v.1)
      (signed_sum θ neg hd rfl ha (x+z.2) v.2)
  unfold probe orbit
  apply HasSum.tsum_eq
  refine (hasSum_sum h).congr_fun fun p => ?_
  rw [term,Weyl.score_beams,ram,← rep_sum (biPhase neg q p.1 p.2),mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,← wave_pair θ hc,biPhase,map_mul,mul_mul_mul_comm]
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
variable {neg : Bool} {F : Face}
lemma orbit_action [NeZero M] (hd : 0 < d) (hq : q ≠ 0) (neg : Bool)
    (θ : DirichletCharacter ℂ M) (x : ℝ) : Action (orbit neg θ d q x) := by
  let c := term neg θ d q x (fun _ _ => 1)
  let L := fun n : ℕ => x-Real.log (d^2:ℕ)-Real.log n
  have he (F : Face) (p : Indices) :
      term neg θ d q x F p = c p * F (L p.1) (L p.2) := by
    simp only [term,c,score,L]
    ring
  have hh : orbit neg θ d q x = Sampling.atomic c (fun p => L p.1) (fun p => L p.2) := by
    funext F
    exact tsum_congr (he F)
  rw [hh]
  apply Sampling.atomic_action
  have hs := (orbit_sum (Λ:=Λ) Spectral.plane_regular hd hq neg θ x).summable.norm
  exact hs.congr fun p => by rw [he,Spectral.plane,norm_mul,Weyl.E_norm]
def leftIndex (w w' : Choice) := front w * back w'
def pairValue (θ : DirichletCharacter ℂ M) (d e : ℕ) (w w' : Choice) :=
  conj (value θ d e w) * value θ d e w'
lemma rotate_pair (γ : DirichletCharacter ℂ v) (w w' : Choice) :
    conj (rotate γ w) * rotate γ w' = color γ (leftIndex w w',leftIndex w' w) := by
  have hh (m : ℕ) : γ⁻¹ m = conj (γ m) := (MulChar.star_apply' γ m).symm
  simp only [rotate,hh,map_mul,starRingEnd_self_apply,color,leftIndex,Nat.cast_mul]
  ring
def product (neg : Bool) (θ : DirichletCharacter ℂ M) (γ : DirichletCharacter ℂ v)
    (d e : ℕ) (x : ℝ) (w w' : Choice) (F : Face) :=
  pairValue θ d e w w' * Quadrature.pick neg (leftIndex w w') (leftIndex w' w) γ *
    two (marked θ γ) (marked θ γ) (x-Real.log (stretch d e w))
      (x-Real.log (stretch d e w')) F
lemma product_action (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) (w w' : Choice) :
    Action (product neg θ γ d e x w w') :=
  ((marked_right θ γ).action (marked_right θ γ) _ _).mul _
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
variable {neg : Bool} {F : Face}
open Quartic (primitive)
lemma read_product (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) (w w' : Choice) (r z : Pair) :
    probe (product neg θ γ d e x w w') (fun _ => 1) r z =
      sign neg γ * (conj (component θ γ d e (x+z.1) r.1 w) *
        component θ γ d e (x+z.2) r.2 w') := by
  have hr := marked_right θ γ
  unfold product
  change _ * probe (two (marked θ γ) (marked θ γ) (x-Real.log (stretch d e w))
    (x-Real.log (stretch d e w'))) (fun _ => 1) r z = _
  rw [Sampling.reads one_strip hr.zero hr.zero hr.sum hr.sum]
  simp only [Quadrature.pick,pairValue,← rotate_pair,component,map_mul,
    show ∀ a b c : ℝ, a-b+c=a+c-b by intros;ring]
  ring
lemma gauss_pair [NeZero v] (hp : γ.IsPrimitive) (x y : ℂ) :
    conj (Rankin.gauss γ⁻¹ * x) * (Rankin.gauss γ⁻¹ * y) = v * (conj x * y) := by
  rw [map_mul,mul_mul_mul_comm,conj_mul',Rankin.norm_gauss γ⁻¹ hp.inv,← ofReal_pow,
    Real.sq_sqrt (by positivity),ofReal_natCast]
def spectral (neg : Bool) (θ : DirichletCharacter ℂ M)
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) (F : Face) :=
  (v:ℂ) * ∑ w ∈ choices d e, ∑ w' ∈ choices d e, product neg θ γ d e x w w' F
theorem read_spectral [NeZero v] [NeZero e] (hd : d ≠ 0) (neg : Bool)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (hp : γ.IsPrimitive) (x : ℝ) (r z : Pair) :
    probe (spectral neg θ γ d e x) (fun _ => 1) r z =
      sign neg (lift e γ) *
      (conj (project (lift e γ) d 1 (vector θ (d*(v*e)) (x+z.1) r.1)) *
        project (lift e γ) d 1 (vector θ (d*(v*e)) (x+z.2) r.2)) := by
  rw [lifted θ hd rfl hp,lifted θ hd rfl hp,gauss_pair hp,sign_lift,map_sum,mul_left_comm,
    Finset.sum_mul]
  simp only [probe,spectral,Finset.mul_sum]
  refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
  exact congrArg ((v:ℂ)*·) (read_product neg θ γ d e x w w' r z)
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Collect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
variable {neg : Bool} {F : Face}
open Quartic (primitive)
def sector (neg : Bool) (θ : DirichletCharacter ℂ M)
    (d v e : ℕ) (x : ℝ) (F : Face) := ∑ γ ∈ primitive v, spectral neg θ γ d e x F
def separation (neg : Bool) (θ : DirichletCharacter ℂ M)
    (d q : ℕ) (x : ℝ) (F : Face) :=
  (q.totient:ℂ)⁻¹ * ∑ v ∈ q.divisors, sector neg θ d v (q/v) x F
def reading (neg : Bool) (θ : DirichletCharacter ℂ M) (d : ℕ) (x : ℝ)
    (r z : Pair) (χ : DirichletCharacter ℂ q) :=
  sign neg χ *
    (conj (project χ d 1 (vector θ (d*q) (x+z.1) r.1)) *
      project χ d 1 (vector θ (d*q) (x+z.2) r.2))
lemma conductor_eq [NeZero v] [NeZero q] (hd : d ≠ 0) (neg : Bool)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (hv : v ∣ q) (x : ℝ) (r z : Pair) :
    (∑ χ : DirichletCharacter ℂ q with χ.conductor = v, reading neg θ d x r z χ) =
      probe (sector neg θ d v (q/v) x) (fun _ => 1) r z := by
  obtain ⟨e,rfl⟩ := hv
  have : NeZero e := ⟨(Nat.pos_of_mul_pos_left (NeZero.pos (v*e))).ne'⟩
  rw [Quartic.sum_conductor (dvd_mul_right v e),Nat.mul_div_cancel_left _ (NeZero.pos v)]
  exact sum_congr rfl fun χ hχ => (read_spectral hd neg θ (mem_filter.mp hχ).2 x r z).symm
theorem compare [NeZero q] (hd : 0 < d) (hc : d.Coprime (Paired.modulus i δ))
    (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (x : ℝ) (r z : Pair) :
    probe (orbit neg θ d q x) (fun _ => 1) r z =
      probe (separation neg θ d q x) (fun _ => 1) r z := by
  rw [probe_orbit hd hc,parseval neg hd.ne']
  change (q.totient:ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ q, reading neg θ d x r z χ) = _
  rw [← sum_fiberwise_of_maps_to (g:=conductor) (t:=q.divisors)
    (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩)]
  unfold probe separation
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have : NeZero v := ⟨(Nat.pos_of_mem_divisors hv).ne'⟩
  exact conductor_eq hd.ne' neg θ (Nat.dvd_of_mem_divisors hv) x r z
end GLPrime.Eisen.Higher.Projection
end
end

-- Projection.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Projection
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Quartic.Select (mu lift)
open Ramified (marked marked_right)
open Paired (PartLevel Divisor)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {γ : DirichletCharacter ℂ v}
open Paired (sign color)
open Weyl (Face Indices score beams)
open Sampling (Action probe two)
open Spectral (Pair)
variable {neg : Bool} {F : Face}
open GapAnalysis
open Quartic (primitive)
variable {W : Test} {w w' : Choice}
lemma spectral_action (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (γ : DirichletCharacter ℂ v) (d e : ℕ) (x : ℝ) :
    Action (spectral neg θ γ d e x) :=
  (Action.sum (s:=choices d e) fun w _ => Action.sum (s:=choices d e)
    fun w' _ => product_action neg θ γ d e x w w').mul _
lemma separation_action (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ))
    (d q : ℕ) (x : ℝ) :
    Action (separation neg θ d q x) :=
  (Action.sum (s:=q.divisors) fun v _ => Action.sum (s:=primitive v)
    fun γ _ => spectral_action neg θ γ d (q/v) x).mul _
theorem projection (hw : Good 10 W) (hd : 0 < d) (hq : q ≠ 0) (hc : d.Coprime base)
    (neg : Bool) (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (x r : ℝ) :
    orbit neg θ d q x (Weyl.complementary neg W r) =
      separation neg θ d q x (Weyl.complementary neg W r) := by
  have : NeZero q := ⟨hq⟩
  exact (orbit_action hd hq neg θ x).identify (Λ:=Λ) (separation_action neg θ d q x)
    (compare hd (Paired.modulus_cop i δ hc) neg θ x) hw neg r
end GLPrime.Eisen.Higher.Projection
end
end

-- Quiet.Fiber
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quiet
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quadrature
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
structure NullWeight (U : ℕ) (w : ℕ → ℂ) : Prop where
  le : Limited w
  sum : ∀ l : ℕ, 0 < l → ∀ N : ℕ, ‖prefixOf (fun n => w (l*n)) N‖ ≤ 2*U+3
lemma NullWeight.dilate (hw : NullWeight U w) (hl : 0 < l) :
    NullWeight U (fun n => w (l*n)) := by
  refine ⟨fun n => hw.le _,fun d hd N => ?_⟩
  simp only [← mul_assoc]
  exact hw.sum _ (mul_pos hl hd) _
lemma NullWeight.price (hw : NullWeight U w) (u x : ℝ) :
    ‖prefixOf w (count x)‖ ≤ periodCost U u := by
  have h := hw.sum 1 one_pos (count x)
  simp only [one_mul] at h
  exact h.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.exp_pos _).le))
variable [NeZero U]
lemma char_mean (χ : DirichletCharacter ℂ U) (hχ : χ ≠ 1) : mean χ = 0 := by
  have h : (∑ i ∈ range U, χ ((i+1:ℕ):ZMod U)) = 0 := by
    simp only [Nat.cast_add,Nat.cast_one]
    rw [← GLPrime.Registry.sum_reps (fun z : ZMod U => χ (z+1))]
    exact (Equiv.sum_comp (Equiv.addRight (1:ZMod U)) χ).trans (MulChar.sum_eq_zero_of_ne_one hχ)
  rw [mean,prefix_range]
  exact div_eq_zero_iff.mpr (.inl h)
theorem of_character (χ : DirichletCharacter ℂ U) (hχ : χ ≠ 1)
    (hw : Limited w) (h : ∀ n : ℕ, 1 < n → w n = χ n) : NullWeight U w := by
  refine ⟨hw,fun l hl N => ?_⟩
  have hb : ‖prefixOf (cyc χ) N‖ ≤ 2*U := by
    simpa [char_mean χ hχ] using prefix_error χ.norm_le_one N
  have hd := norm_sub_le_norm_sub_add_norm_sub (prefixOf (fun n => w (l*n)) N)
    (χ l * prefixOf (cyc χ) N) 0
  rw [sub_zero,sub_zero,norm_mul] at hd
  apply hd.trans
  have he : ‖prefixOf (fun n => w (l*n)) N - χ l * prefixOf (cyc χ) N‖ ≤ 2 := by
    by_cases hn : N = 0
    · simp [prefixOf,hn,Ioc_self]
    simp only [prefixOf,mul_sum,← sum_sub_distrib]
    rw [sum_eq_single 1]
    · exact (norm_sub_le _ _).trans (by
        rw [norm_mul,show (2:ℝ) = 1 + 1 by norm_num]
        exact add_le_add (hw _) (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _)
          (χ.norm_le_one _)))
    · intro b hb hn
      have hb' : 1 < b := by have := (mem_Ioc.mp hb).1; omega
      rw [h _ (hb'.trans_le (Nat.le_mul_of_pos_left _ hl)),Nat.cast_mul,map_mul]
      exact sub_self _
    exact fun hs => False.elim (hs (mem_Ioc.mpr ⟨Nat.zero_lt_one,Nat.pos_of_ne_zero hn⟩))
  exact (add_le_add he ((mul_le_of_le_one_left (norm_nonneg _)
    (χ.norm_le_one _)).trans hb)).trans (by linarith)
end GLPrime.Eisen.Higher.Quiet
end
end

-- Quiet.Comparison
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quiet
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quadrature
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
theorem prefix_const (N : ℕ) (c : ℂ) (w : ℕ → ℂ) :
    prefixOf (fun n => c*w n) N = c*prefixOf w N := by simp only [prefixOf,mul_sum]
theorem prefix_sum {ι : Type} (S : Finset ι) (N : ℕ) (V : ι → ℕ → ℂ) :
    prefixOf (fun n => ∑ i ∈ S, V i n) N = ∑ i ∈ S, prefixOf (V i) N := by
  exact sum_comm
lemma controlled_sum [NeZero U] (hw : NullWeight U w) (q : ℕ) (hm : 0 < m) (u x : ℝ) :
    ‖prefixOf (filtered q m w) (count x)‖ ≤ tauD q * tauD m * periodCost U u := by
  rw [filtered_eq q hm,prefix_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc]
  refine (sum_le_card_nsmul _ _ (tauD m * periodCost U u) ?_).trans_eq
    (by rw [nsmul_eq_mul];rfl)
  intro d hd
  rw [prefix_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (periodCost U u) ?_).trans_eq
    (by rw [nsmul_eq_mul];rfl))
  intro k hk
  have hl := Nat.lcm_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hk)
  rw [prefix_const,norm_mul,swept,scale_count hl]
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((hw.dilate hl).price _ _)
  rw [norm_mul,norm_div,norm_natCast]
  exact mul_le_one₀ ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))).mpr
    (by rw [one_mul]; exact (mu_small _).trans (by exact_mod_cast Nat.pos_of_mem_divisors hd)))
      (norm_nonneg _) (mu_small _)
lemma compare [NeZero U] (hw : NullWeight U w) (hq : 0 < q) (hm : 0 < m) (g : ℕ) (u x : ℝ) :
    ‖prefixOf (gated q m g w) (count x)‖ ≤
    tauD q * tauD m * periodCost U u + tauD g * (1+Real.exp u) := by
  have ht := tauD_nn g
  by_cases hg : g=0
  · rw [show gated q m g w = filtered q m w from funext fun i => by simp [gated,hg]]
    exact (controlled_sum hw _ hm _ _).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le
    (mul_nonneg (mul_nonneg (tauD_nn _) (tauD_nn _)) (period_nn _ _))
  exact (sparse hw.le hq hg _ _).trans
    (le_mul_of_one_le_right ht (le_add_of_nonneg_right (Real.exp_pos _).le))
end GLPrime.Eisen.Higher.Quiet
end
end

-- Quiet.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quiet
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quadrature
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
variable [NeZero U]
lemma prefix_rule (w : ℕ → ℂ) (e m g : ℕ) (u x : ℝ) :
    prefixOf (kernel w e m g) (count x) =
    ∑ l ∈ Ioc 0 (top x u), scalar e m l * prefixOf (ray w e m g l) (count (x-Real.log l)) := by
  rw [prefix_le (le_max_right (count (x+u)) _)]
  exact sum_congr rfl fun l hl => by rw [scale_count (mem_Ioc.mp hl).1]
lemma single_ray (hc : Controlled ε C) (hε : 0 ≤ ε) (hw : NullWeight U w) (he : 0 < e)
    (hm : 0 < m) (hn : 0 < n) (neg : Bool) (u x : ℝ) (hl : 0 < l) :
    ‖prefixOf (ray w e (m*n) (gap neg m n) l) (count x)‖ ≤ Quadrature.cost C U u *
      Real.exp (ε*(Real.log 2+Real.log e+(Real.log m+Real.log n)+Real.log l)) := by
  have hC := zero_le_one.trans hc.1
  apply (Quiet.compare (hw.dilate hl) (mul_pos he hl) (mul_pos hm hn) (gap neg m n) u x).trans
  rw [Quadrature.cost,add_mul]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul (hc.2 _) (hc.2 _)
      (tauD_nn _) (by positivity)) (period_nn _ _)).trans
    rw [mul_mul_mul_comm C _ C,← sq,← Real.exp_add,mul_right_comm (C^2),
      Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity : (e:ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (sq_nonneg _) (period_nn _ _))
    linarith [mul_nonneg hε (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  apply (mul_le_mul_of_nonneg_right (hc.2 _) (by positivity : 0 ≤ 1+Real.exp u)).trans
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ hε)) (by positivity)
  linarith [gap_log neg hm hn,Real.log_natCast_nonneg e,Real.log_natCast_nonneg l]
lemma one_divisor (hc : Controlled ε C) (hε : 0 ≤ ε) (hw : NullWeight U w) (he : 0 < e)
    (hm : 0 < m) (hn : 0 < n) (neg : Bool) (hη : 0 ≤ η) (hl : l ∈ Ioc 0 (top x u)) :
    ‖scalar e (m*n) l * prefixOf (ray w e (m*n) (gap neg m n) l) (count (x-Real.log l))‖ ≤
      (C * Quadrature.cost C U u * Real.exp (ε*Real.log 2+η*max u 0)) *
      Real.exp (ε*(Real.log e+Real.log m+Real.log n)) * Real.exp (η*x) *
      fade (1+η-2*ε) l := by
  have hC := zero_le_one.trans hc.1
  have ht := Quadrature.cost_nn hC U u
  have hs := (scalar_bound he (mem_Ioc.mp hl).1 (m*n)).trans
    (mul_le_mul_of_nonneg_right (hc.2 _) (Real.exp_pos _).le)
  rw [norm_mul]
  apply (mul_le_mul hs (single_ray hc hε hw he hm hn neg u (x-Real.log l) (mem_Ioc.mp hl).1)
    (norm_nonneg _) (by positivity)).trans
  rw [mul_assoc C,mul_mul_mul_comm C _ (Quadrature.cost C U u)]
  simp only [fade,mul_assoc (C * Quadrature.cost C U u),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left (top_log hl) hη]
end GLPrime.Eisen.Higher.Quiet
end
end

-- Quiet.Savings
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quiet
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quadrature
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
theorem savings (U : ℕ) [NeZero U] (hε : 0 < ε) (hη : 2*ε < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : ℕ → ℂ), NullWeight U w → ∀ e m n : ℕ,
      0 < e → 0 < m → 0 < n → ∀ neg,
      ∀ x : ℝ, ‖prefixOf (kernel w e (m*n) (gap neg m n)) (count x)‖ ≤
        (B * Real.exp (ε*(Real.log e+Real.log m+Real.log n))) * Real.exp (η*x) := by
  let u : ℝ := 0
  obtain ⟨C,hc⟩ := controlled hε
  let A := C * Quadrature.cost C U u * Real.exp (ε*Real.log 2+η*max u 0)
  have hC := zero_le_one.trans hc.1
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC (Quadrature.cost_nn hC U _)) (Real.exp_pos _).le
  let F := fade (1+η-2*ε)
  have hF : Summable F := fade_sum (by linarith)
  have h₀ : 0 ≤ ∑' l, F l := tsum_nonneg (fade_nn _)
  refine ⟨A*(∑' l, F l),mul_nonneg hA h₀,fun w hw e m n he hm hn neg x => ?_⟩
  let b := Real.exp (ε*(Real.log e+Real.log m+Real.log n))
  rw [Quiet.prefix_rule _ _ _ _ u]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun l hl => one_divisor hc hε.le hw he hm hn neg
    (show 0 ≤ η by linarith) hl)).trans
  rw [← mul_sum]
  change A*b*Real.exp (η*x)*_ ≤ _
  exact (mul_le_mul_of_nonneg_left (hF.sum_le_tsum (Ioc 0 (top x u))
    (fun i _ => fade_nn _ _)) (by unfold b; positivity)).trans_eq (by ring)
end GLPrime.Eisen.Higher.Quiet
end
end

-- Incline.Slide
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
structure Mark (ρ : DirichletCharacter ℂ f) : Prop where
  prim : ρ.IsPrimitive
  sq : ρ^2 = 1
  nontrivial : ρ ≠ 1
lemma Mark.inv (hρ : Mark ρ) : ρ⁻¹ = ρ :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_two,hρ.sq])
lemma Mark.square (hρ : Mark ρ) {x : ZMod f} (hx : IsUnit x) : ρ x ^ 2 = 1 := by
  rw [← MulChar.pow_apply' _ two_ne_zero,hρ.sq,MulChar.one_apply hx]
lemma Mark.conj (hρ : Mark ρ) (x : ZMod f) : conj (ρ x) = ρ x := by
  rw [Rankin.char_conj,hρ.inv]
lemma Mark.gauss [NeZero f] (hρ : Mark ρ) (n : ℕ) :
    ∑ j ∈ range f, ρ j * phase f n j = ρ n * Rankin.gauss ρ := by
  simpa only [bigGauss,one_mul,mul_one,Nat.cast_one,hρ.inv] using bigGauss_eq ρ hρ.prim 1 n
def slide (q h i j : ℕ) := ((i:ZMod q) - h*j).val
variable [NeZero q]
omit [NeZero q] in
lemma nilpotent (hq : q=h*f) (he : f ∣ h) (j : ℕ) : ((h:ZMod q)*j)^2 = 0 := by
  rw [mul_pow,← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr
    (show q ∣ h^2 by rw [hq,pow_two];exact Nat.mul_dvd_mul_left _ he),zero_mul]
lemma slide_inv (hi : i ∈ units q) (hq : q=h*f) (he : f ∣ h) (j : ℕ) :
    (slide q h i j:ZMod q) * ((i:ZMod q)⁻¹ + (h:ZMod q)*j*(i:ZMod q)⁻¹^2) = 1 := by
  rw [slide,ZMod.natCast_zmod_val]
  have hu := ZMod.coe_mul_inv_eq_one _ (mem_units.mp hi).2
  linear_combination (1 + (h:ZMod q)*j*(i:ZMod q)⁻¹) * hu -
    (i:ZMod q)⁻¹^2 * (nilpotent hq he j)
lemma slide_mem (hi : i ∈ units q) (hq : q=h*f) (he : f ∣ h) (j : ℕ) :
    slide q h i j ∈ units q := by
  rw [mem_units,← ZMod.isUnit_iff_coprime]
  have hs := slide_inv hi hq he j
  exact ⟨ZMod.val_lt _,⟨⟨_,_,hs,by rw [mul_comm];exact hs⟩,rfl⟩⟩
lemma slide_phase (hi : i ∈ units q) (hq : q=h*f) (he : f ∣ h) (n j : ℕ) :
    phase q n (rep q (slide q h i j)) =
      phase q n (rep q i) * phase f (n * (rep q i)^2) j := by
  have hh : h ≠ 0 := left_ne_zero_of_mul (hq.symm.trans_ne (NeZero.ne q))
  rw [← phase_scale hh hq,phase_std,phase_std,phase_std,rep_nat,rep_nat,
    ZMod.inv_eq_of_mul_eq_one _ _ _ (slide_inv hi hq he j),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,rep_nat,← AddChar.map_add_eq_mul]
  congr 1
  ring
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
variable [NeZero q] [NeZero f] [NeZero K]
omit [NeZero q] [NeZero K] in
lemma Mark.gauss_conj (hρ : Mark ρ) (n : ℕ) :
    ∑ j ∈ range f, ρ j * conj (phase f n j) = ρ n * (ρ (-1)*Rankin.gauss ρ) := by
  have hh : Rankin.gauss ρ⁻¹ = ρ (-1) * conj (Rankin.gauss ρ) :=
    gaussSum_inv_eq_conj ρ _
  rw [hρ.inv] at hh
  have he : ρ (-1)*Rankin.gauss ρ = conj (Rankin.gauss ρ) := by
    conv_lhs => rhs; rw [hh]
    rw [← mul_assoc,← pow_two,Rankin.square_neg,one_mul]
  simpa only [map_sum,map_mul,hρ.conj,he] using congrArg (starRingEnd ℂ) (hρ.gauss n)
omit [NeZero K] in
lemma Mark.shifted (hρ : Mark ρ) (hi : i ∈ units q) (hq : q = h*f) (he : f ∣ h)
    (n : ℕ) :
    (∑ j ∈ range f, ρ j * phase q n (rep q (slide q h i j))) =
      phase q n (rep q i) * (ρ n * Rankin.gauss ρ) := by
  simp_rw [slide_phase hi hq he,mul_left_comm (ρ _) (phase q n (rep q i)),← mul_sum,
    hρ.gauss,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow]
  have hc := (mem_units.mp (rep_units hi)).2.of_dvd_right
    (show f ∣ q by rw [hq];exact dvd_mul_left _ _)
  rw [hρ.square ((ZMod.isUnit_iff_coprime _ _).mpr hc),mul_one]
omit [NeZero K] [NeZero f] in
lemma slide_phase_neg (hq : q = h*f) (i j n : ℕ) :
    phase q (slide q h i j) n = phase q i n * conj (phase f n j) := by
  have hh : h ≠ 0 := left_ne_zero_of_mul (hq.symm.trans_ne (NeZero.ne q))
  rw [phase_comm f,← phase_scale hh hq,phase_std,slide,ZMod.natCast_zmod_val,
    phase_std,phase_std,Nat.cast_mul,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
def stripe (ρ : DirichletCharacter ℂ f) (F : ℕ → ℂ) (a : ℕ) := ρ a * F a
omit [NeZero K] in
lemma Mark.fourier (hρ : Mark ρ) (hd : 0 < d) (hK : K=d*q) (hq : q=h*f)
    (i : ℕ) (F : ℕ → ℂ) :
    (∑ j ∈ range f, ρ j * Voronoi.fourier K F (d*slide q h i j)) =
      Rankin.gauss ρ * (ρ (-1) * Voronoi.fourier K (stripe ρ F) (d*i)) := by
  simp only [Voronoi.fourier,stripe,phase_scale hd.ne' hK,slide_phase_neg hq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have he (j : ℕ) : ρ j * ((rad K)⁻¹ * (phase q i n * conj (phase f n j) * F n)) =
      (rad K)⁻¹ * phase q i n * F n * (ρ j * conj (phase f n j)) := by ring
  simp_rw [he,← mul_sum,hρ.gauss_conj]
  ring
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Answer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
variable [NeZero q] [NeZero f] [NeZero K]
variable {x y t u : ℝ}
def paired (K : ℕ) (x t : ℝ) := Voronoi.parity K (dualTest K x t false) (dualTest K x t true)
def reply (ρ : DirichletCharacter ℂ f) (K : ℕ) (x t : ℝ) (a : ℕ) :=
  data.ξ (-1) * (ρ (-1) * fourier K (stripe ρ (paired K x t)) a)
lemma Mark.row (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (hd : 0 < d) (hc : d.Coprime base) (hK : K=d*q) (hi : i ∈ units q) (x t : ℝ) :
    HasSum (fun n : ℕ => ρ n * Voronoi.row d (fun _ => 1) x t n * phase q n (rep q i))
      (reply ρ K x t (d*i)) := by
  have hq := (hc.pow_right 2).symm.dvd_of_dvd_mul_left (hK ▸ hk)
  obtain ⟨l,hl⟩ := (pow_dvd_pow_of_dvd hf 2).trans hq
  have hu : q = (f*l)*f := by rw [hl];ring
  have hs (j : ℕ) (_ : j ∈ range f) :=
    (row_sum one_strip hd hK (slide_mem hi hu (dvd_mul_right _ _) j) x t).mul_left (ρ j)
  have hb : (∑ j ∈ range f, ρ j * cleanTest (fun _ => 1) K x t (d*slide q (f*l) i j)) =
      Rankin.gauss ρ * reply ρ K x t (d*i) := by
    have he (j : ℕ) : d*slide q (f*l) i j < K := by
      rw [hK]
      exact Nat.mul_lt_mul_of_pos_left (mem_units.mp (slide_mem hi hu (dvd_mul_right _ _) j)).1 hd
    simp_rw [Voronoi.form hk (he _) x t,mul_left_comm (ρ (_ : ZMod f)) (data.ξ (-1)),
      ← mul_sum,hρ.fourier hd hK hu]
    rw [reply,paired,mul_left_comm]
  have H := hasSum_sum hs
  rw [hb] at H
  have HH := H.mul_left (Rankin.gauss ρ)⁻¹
  rw [inv_mul_cancel_left₀ (Rankin.gauss_ne ρ hρ.prim)] at HH
  apply HH.congr_fun
  intro n
  simp_rw [mul_left_comm (ρ (_ : ZMod f)) (Voronoi.row _ _ _ _ _),← mul_sum,
    hρ.shifted hi hu (dvd_mul_right _ _)]
  field_simp [Rankin.gauss_ne ρ hρ.prim]
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Input
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
variable [NeZero q] [NeZero f] [NeZero K]
variable {x y t u : ℝ}
open Weyl
variable {x y s t u : ℝ} {F G : ℂ → ℂ} {neg : Bool}
def directCell (ρ : DirichletCharacter ℂ f) (F : Face) (x : ℝ) (d q : ℕ) :=
  ∑' p : Indices, ρ p.2 * score F x d p * ram false q p.1 p.2
def direct (ρ : DirichletCharacter ℂ f) (F : Face) (x : ℝ) (K : ℕ) :=
  ∑ d ∈ K.divisors, directCell ρ F x d (K/d)
lemma Mark.direct_sum (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (hd : 0 < d) (hK : K=d*q) (x t y u : ℝ) :
    HasSum (fun p : Indices =>
      ρ p.2 * rows (fun _ => 1) (fun _ => 1) x t y u d p * ram false q p.1 p.2)
      (block false d q (cleanTest (fun _ => 1) K x t) (reply ρ K y u)) := by
  rw [block,← hK]
  by_cases hc : d.Coprime base
  · have H (i : ℕ) (hi : i ∈ units q) :
        HasSum (fun p : Indices =>
          ρ p.2 * rows (fun _ => 1) (fun _ => 1) x t y u d p *
            biPhase false q p.1 p.2 (rep q i))
          (conj (cleanTest (fun _ => 1) K x t (d*i)) * atSign false K (reply ρ K y u) (d*i)) := by
      refine (hermitian_sum (row_sum one_strip hd hK hi x t) (hρ.row hf hk hd hc hK hi y u)).congr_fun
        fun p => ?_
      simp only [rows,map_mul,biPhase,rev,Bool.false_eq_true,ite_false]
      ring
    refine (hasSum_sum H).congr_fun fun p => ?_
    rw [← mul_sum,rep_sum (biPhase false q p.1 p.2)]
    rfl
  have he (n : ℕ) : Voronoi.row d (fun _ => 1) x t n = 0 := by
    have hn : ¬ (d^2*n).Coprime base := fun h => hc
      (h.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
    simp [Voronoi.row,active,hn]
  have hz (i : ℕ) (hi : i ∈ units q) :
      cleanTest (fun _ => 1) K x t (d*i) = 0 := by
    rw [← (row_sum one_strip hd hK hi x t).tsum_eq]
    simp [he]
  rw [sum_eq_zero (fun i hi => by rw [hz i hi,map_zero,zero_mul])]
  simp [rows,he,hasSum_zero]
omit [NeZero q] in
theorem Mark.direct_beams (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (x a t b u : ℝ) :
    direct ρ (beams (fun _ => 1) (fun _ => 1) a t b u) x K =
      innerF K (cleanTest (fun _ => 1) K (x+a) t) (reply ρ K (x+b) u) := by
  rw [show innerF K _ (reply ρ K (x+b) u) = innerF K (cleanTest (fun _ => 1) K (x+a) t)
    (atSign false K (reply ρ K (x+b) u)) from rfl,inner_blocks false (NeZero.ne K)]
  refine sum_congr rfl fun d hd => ?_
  have : NeZero (K/d) := ⟨quotient_ne hd⟩
  rw [directCell,score_beams]
  exact (hρ.direct_sum hf hk (Nat.pos_of_mem_divisors hd)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm _ _ _ _).tsum_eq
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Signs
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
variable {x y s t u : ℝ} {F G : ℂ → ℂ} {neg : Bool}
variable {L R : Bool → ℕ → ℂ}
def flip (ρ : DirichletCharacter ℂ f) (p : Bool) := if ρ.Even then p else !p
def angle (ρ : DirichletCharacter ℂ f) (p : Bool) := if ρ.Even then (1:ℂ) else if p then -I else I
def paint (ρ : DirichletCharacter ℂ f) (L : Bool → ℕ → ℂ) (p : Bool) (a : ℕ) :=
  angle ρ p * stripe ρ (L (flip ρ p)) a
lemma opposite_value (ρ : DirichletCharacter ℂ f) (hk : f ∣ K) (hi : i < K) :
    ρ (opposite K i) = ρ (-1) * ρ i := by
  have hs := congrArg (ZMod.castHom hk (ZMod f)) (opposite_cast hi)
  simp only [map_neg,map_natCast] at hs
  rw [hs,← neg_one_mul,map_mul]
lemma paint_parity (ρ : DirichletCharacter ℂ f) (hk : f ∣ K) (hi : i < K)
    (L : Bool → ℕ → ℂ) :
    Voronoi.parity K (paint ρ L false) (paint ρ L true) i =
      ρ (-1) * (ρ i * Voronoi.parity K (L false) (L true) i) := by
  rcases ρ.even_or_odd with h|h
  · simp only [Voronoi.parity,paint,stripe,angle,flip,ite_eq_left h,
      opposite_value ρ hk hi,show ρ (-1)=1 from h]
    ring
  simp only [Voronoi.parity,paint,stripe,angle,flip,ite_eq_right h.not_even,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
    opposite_value ρ hk hi,show ρ (-1)= -1 from h]
  ring_nf
  simp [I_sq]
  ring
lemma Mark.parseval [NeZero K] (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (x t y u : ℝ) :
    innerF K (cleanTest (fun _ => 1) K x t) (reply ρ K y u) =
      balanced (paint ρ (dualTest K x t) false) (paint ρ (dualTest K x t) true)
        (dualTest K y u false) (dualTest K y u true) K := by
  let L₀ := paired K x t
  let R₀ := paired K y u
  trans ρ (-1) * innerF K (Voronoi.fourier K L₀) (Voronoi.fourier K (stripe ρ R₀))
  · rw [innerF,innerF,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Voronoi.form hk (mem_range.mp hi),reply,scalar_cancel,mul_left_comm]
    rfl
  rw [Voronoi.parseval,← inner_parity,innerF,innerF,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := hf.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hk)
  rw [paint_parity ρ h (mem_range.mp hi),map_mul,hρ.conj,map_mul,hρ.conj]
  simp only [L₀,R₀,paired,stripe]
  ring
lemma unpaint (ρ : DirichletCharacter ℂ f) (L : Bool → ℕ → ℂ) (F : ℕ → ℂ) (j : Bool) :
    innerF K (paint ρ L j) F =
      conj (angle ρ j) * innerF K (stripe ρ (L (flip ρ j))) F := by
  simp only [innerF,paint,map_mul,mul_assoc,mul_sum]
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Output
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
variable {x y s t u : ℝ} {F G : ℂ → ℂ} {neg : Bool}
variable {L R : Bool → ℕ → ℂ}
def crest (ρ : DirichletCharacter ℂ f) (neg : Bool) (q m n : ℕ) :=
  ∑ i ∈ units q, ρ i * biPhase neg q m n i
def backCell (ρ : DirichletCharacter ℂ f) (neg : Bool) (F : Face) (x : ℝ) (d q : ℕ) :=
  ∑' p : Indices, ρ d * score F x d p * crest ρ neg q p.1 p.2
def back (ρ : DirichletCharacter ℂ f) (neg : Bool) (F : Face) (x : ℝ) (K : ℕ) :=
  ∑ d ∈ K.divisors, backCell ρ neg F x d (K/d)
lemma Mark.reciprocal [NeZero q] (hρ : Mark ρ) (hf : f ∣ q) (hi : i ∈ units q) :
    ρ (Voronoi.rep q i) = ρ i := by
  have he := congrArg (ZMod.castHom hf (ZMod f)) (show
    (i:ZMod q) * Voronoi.rep q i = 1 by
      rw [rep_nat];exact ZMod.coe_mul_inv_eq_one _ (mem_units.mp hi).2)
  simp only [map_mul,map_natCast,map_one] at he
  have hh := hρ.square ((ZMod.isUnit_iff_coprime _ _).mpr ((mem_units.mp hi).2.of_dvd_right hf))
  have h := congrArg ρ he
  rw [map_mul,map_one] at h
  linear_combination ρ i * h - ρ (Voronoi.rep q i) * hh
theorem Mark.out_sum [NeZero q] (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (neg : Bool) (hF : Strip F) (hG : Strip G) (hd : 0 < d) (hK : K=d*q) (x t y u : ℝ) :
    HasSum (fun p : Indices => ρ d * rows F G x t y u d p * crest ρ neg q p.1 p.2)
      (block neg d q (stripe ρ (cleanTest F K x t)) (cleanTest G K y u)) := by
  rw [block,← hK]
  have H (i : ℕ) (hi : i ∈ units q) :
      HasSum (fun p : Indices => ρ d * rows F G x t y u d p *
        (ρ (Voronoi.rep q i) * biPhase neg q p.1 p.2 (Voronoi.rep q i)))
        (conj (stripe ρ (cleanTest F K x t) (d*i)) * atSign neg K (cleanTest G K y u) (d*i)) := by
    rw [stripe,map_mul,hρ.conj,Nat.cast_mul,map_mul,mul_assoc (ρ _ * ρ _)]
    refine ((hermitian_sum (row_sum hF hd hK hi x t)
      (signed_row_sum neg hG hd hK hi y u)).mul_left _).congr_fun fun p => ?_
    by_cases hc : d.Coprime base
    · have hh := (hc.pow_right 2).symm.dvd_of_dvd_mul_left (hK ▸ hk)
      rw [hρ.reciprocal (hf.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hh)) hi]
      simp only [rows,map_mul,biPhase]
      ring
    have hn : ¬ (d^2*p.1).Coprime base := fun h => hc
      (h.of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
    simp [rows,Voronoi.row,active,hn]
  refine (hasSum_sum H).congr_fun fun p => ?_
  rw [← mul_sum,rep_sum (fun a => ρ a * biPhase neg q p.1 p.2 a)]
  rfl
theorem Mark.back_beams [NeZero K] (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (neg : Bool) (hF : Strip F) (hG : Strip G) (x a t b u : ℝ) :
    back ρ neg (beams F G a t b u) x K =
      innerF K (stripe ρ (cleanTest F K (x+a) t)) (atSign neg K (cleanTest G K (x+b) u)) := by
  rw [back,inner_blocks neg (NeZero.ne K)]
  refine sum_congr rfl fun d hd => ?_
  have : NeZero (K/d) := ⟨quotient_ne hd⟩
  rw [backCell,score_beams]
  exact (hρ.out_sum hf hk neg hF hG (Nat.pos_of_mem_divisors hd)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm _ _ _ _).tsum_eq
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.CRT
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open GLPrime.Registry (firstMod lastMod new_fibers)
open General (combine combine_nat)
open Rankin (phaseSum lift_unit)
variable [NeZero q] [NeZero Q]
lemma combine_cast (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (x : ZMod (Q*q)) :
    combine (χ,ψ) x = χ (firstMod Q q x) * ψ (lastMod Q q x) := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [combine_nat,map_natCast (firstMod Q q),map_natCast (lastMod Q q)]
lemma phase_pair (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (hc : Q.Coprime q) (x : ZMod (Q*q)) :
    phaseSum (combine (χ,ψ)) x =
      χ q * ψ Q * (phaseSum χ (firstMod Q q x) * phaseSum ψ (lastMod Q q x)) := by
  let y := (Q:ZMod (Q*q)) + q
  let e := (scale_unit hc).unit.mulLeft
  have he (z : ZMod (Q*q)) : e z = y*z := rfl
  rw [phaseSum,← Equiv.sum_comp e (fun z => stdAddChar (x*z) * combine (χ,ψ) z),
    phaseSum,phaseSum,← new_fibers hc,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [he,mul_left_comm x,show stdAddChar (y*(x*z)) = _ from split_std (x*z),
    combine_cast]
  simp only [y,map_mul,map_add,map_natCast,ZMod.natCast_self,zero_add,add_zero]
  ring
def diff (Q : ℕ) (neg : Bool) (m n : ℕ) : ZMod Q :=
  if neg then - (m:ZMod Q) - n else n - (m:ZMod Q)
omit [NeZero Q] in
lemma phase_diff (neg : Bool) (m n i : ℕ) :
    biPhase neg q m n i = stdAddChar (diff q neg m n * (i:ZMod q)) := by
  cases neg <;> simp only [biPhase,phase_std,rev,diff,Bool.false_eq_true,ite_false,ite_true,
    ← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul] <;> congr 1 <;> ring
omit [NeZero Q] in
theorem folded (χ : DirichletCharacter ℂ q) (neg : Bool) (m n : ℕ) :
    phaseSum χ (diff q neg m n) = ∑ i ∈ units q, χ i * biPhase neg q m n i := by
  rw [phaseSum,← Sieve.nat_mod_sum,units,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.Coprime q
  · rw [ite_eq_left hi,phase_diff,mul_comm]
  rw [ite_eq_right hi,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hi),mul_zero]
omit [NeZero Q] in
theorem basic (neg : Bool) (m n : ℕ) :
    phaseSum (1:DirichletCharacter ℂ q) (diff q neg m n) = ram neg q m n := by
  rw [folded,ram]
  refine sum_congr rfl fun i hi => ?_
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (mem_units.mp hi).2),one_mul]
omit [NeZero Q] in
theorem flagged (ρ : DirichletCharacter ℂ f) (hf : f ∣ q) (neg : Bool) (m n : ℕ) :
    phaseSum (ρ.changeLevel hf) (diff q neg m n) = crest ρ neg q m n := by
  rw [folded,crest]
  refine sum_congr rfl fun i hi => ?_
  rw [lift_unit _ _ ((ZMod.isUnit_iff_coprime _ _).mpr (mem_units.mp hi).2),map_natCast]
lemma separated (ρ : DirichletCharacter ℂ f) (hf : f ∣ Q) (hc : Q.Coprime q)
    (neg : Bool) (m n : ℕ) :
    crest ρ neg (Q*q) m n = ρ q * (crest ρ neg Q m n * ram neg q m n) := by
  have hl : combine (ρ.changeLevel hf,(1:DirichletCharacter ℂ q)) =
      ρ.changeLevel (hf.trans (dvd_mul_right Q q)) := by
    simp only [combine,map_one,mul_one]
    exact (changeLevel_trans ρ hf (dvd_mul_right _ _)).symm
  have H := phase_pair (ρ.changeLevel hf) 1 hc (diff (Q*q) neg m n)
  rw [hl,flagged,lift_unit hf ρ ((ZMod.isUnit_iff_coprime _ _).mpr hc.symm),
    map_natCast,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc),mul_one] at H
  have hs : firstMod Q q (diff (Q*q) neg m n) = diff Q neg m n := by cases neg <;> simp [diff]
  have ht : lastMod Q q (diff (Q*q) neg m n) = diff q neg m n := by cases neg <;> simp [diff]
  rwa [hs,ht,flagged,basic] at H
end GLPrime.Eisen.Higher.Incline
end
end

-- Priced.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R K : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {η : ℂ}
open scoped MatrixGroups ModularForm UpperHalfPlane
open DM (SL Label label lift)
variable [NeZero M] {f₀ g₀ : ℍ → ℂ}
lemma seq_scale (hN : N.Coprime M) (k : ℕ) (f g : ℍ → ℂ)
    (b : Cells M → ℂ) (z : ℂ) :
    General.seq hN k f g (fun x => z * b x) = z • General.seq hN k f g b := by
  have hr (x : Cells M) (n : ℕ) :
      rowSeq (fun y => z*b y) x n = z * rowSeq b x n := by
    simp [rowSeq,rescale,mul_ite]
  have he (H : Label M) :
      General.piece hN k f g (fun y => z*b y) H = z • General.piece hN k f g b H := by
    funext n
    simp only [General.piece,LSeries.convolution_def,hr,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  simp only [General.seq,he,← Finset.smul_sum,smul_comm z]
def perm (u : (ZMod M)ˣ) : Equiv.Perm (Cells M) := scaleBoth (u*u)
lemma dual_rule (u : (ZMod M)ˣ) (b : Cells M → ℂ) (w : ℂ)
    (h : ∀ x, b (times (u.val^2) x) = w * b x) :
    General.dual u b = fun x => w * General.dual 1 b x := by
  funext x
  have hp (y : Cells M) : perm u y = times (u.val^2) y := by
    simp only [perm,scaleBoth,Equiv.prodCongr_apply,Units.mulLeft_apply,Units.val_mul,
      times,pow_two]
    rfl
  have he (y : Cells M) :
      bracket (perm u y) (times ((u⁻¹).val^2) x) = bracket y x := by
    rw [hp]
    have he : u.val^2 * (u⁻¹).val^2 = 1 := by rw [← mul_pow,u.mul_inv,one_pow]
    simp only [bracket,times]
    linear_combination (y.1*x.2-y.2*x.1)*he
  have ht : times (((1:(ZMod M)ˣ)⁻¹).val^2) x = x := by simp [times]
  rw [General.dual,General.dual,ht,hat,hat,
    ← Equiv.sum_comp (perm u) (fun y => stdAddChar (bracket y (times ((u⁻¹).val^2) x)) * b y),
    ← mul_div_assoc,mul_sum]
  refine congrArg (· / (M:ℂ)) (sum_congr rfl (fun y _ => ?_))
  rw [he,hp,h,mul_left_comm]
variable [NeZero r]
theorem dual_pick (ρ : DirichletCharacter ℂ M)
    (h : Q.Coprime (M*r)) (hv : Enabled Q M r) :
    General.dual (ZMod.unitOfCoprime Q h) (pickTest ρ r) =
    fun x => (ρ Q)^2 * General.dual 1 (pickTest ρ r) x := by
  rcases hv with ⟨hr,_⟩|⟨_,_,hQ⟩
  · apply dual_rule
    intro x
    have hh : front M r (times ((ZMod.unitOfCoprime Q h).val^2) x) =
        times ((Q^2:ℕ):ZMod M) (front M r x) := by
      simp only [front,times,ZMod.coe_unitOfCoprime,map_mul,map_pow,map_natCast,Nat.cast_pow]
    simp only [pickTest,ite_eq_left hr,hh]
    rw [row_scale,Nat.cast_pow,map_pow]
  subst Q
  have hu : ZMod.unitOfCoprime 1 h = 1 := Units.ext (by simp)
  rw [hu]
  simp
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Mirror
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R K : ℕ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {ε₀ : ℂ}
open scoped MatrixGroups ModularForm UpperHalfPlane
open DM (SL Label label lift)
variable [NeZero M] {f₀ g₀ : ℍ → ℂ}
def AtRoot (ω : ℂ) (X k : ℕ) (α : DirichletCharacter ℂ Q) (c d : ℕ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Growth F ∧ ‖ω‖ = 1 ∧
    ∀ s : ℂ, 1 < s.re →
      F s = archD X k s * LSeries (tw α c) s ∧
      F (1-s) = ω * archD X k s * LSeries (tw α⁻¹ d) s
def localRoot [NeZero Q] (ε₀ : ℂ) (α : DirichletCharacter ℂ Q) (M : ℕ) :=
  ε₀ * gauss α^4 / Q / Q * α M ^4
omit [NeZero M] in
lemma AtRoot.pull {a b : ℕ → ℂ} {X : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : AtRoot ε₀ X k α a (z • b)) : AtRoot (ε₀*z) X k α a b := by
  obtain ⟨F,hd,hg,hn,he⟩ := h
  refine ⟨F,hd,hg,by rw [norm_mul,hz,hn,mul_one],fun s hs => ⟨(he s hs).1,?_⟩⟩
  have hh : tw α⁻¹ (z • b) = z • tw α⁻¹ b := funext fun n => mul_left_comm _ _ _
  rw [(he s hs).2,hh,LSeries_smul]
  ring
variable [NeZero N] [NeZero Q] {f g : ℍ → ℂ}
variable (h : Q.Coprime M) (hn : N ∣ Q) (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g) (ha : α.IsPrimitive)
include hn hf hg ha in
theorem exact_mirror (hd : N^2 ∣ Q) (hb : ZeroAt Q b₀)
    (ht : ZeroAt Q (dual (ZMod.unitOfCoprime Q h) b₀)) :
    AtRoot (localRoot (ξ (-1)) α M) ((Q*M)^2) k α (General.seq hN k f g b₀)
      (General.seq hN k f g (dual (ZMod.unitOfCoprime Q h) b₀)) := by
  let T := test h hN hf hg
  let u := ZMod.unitOfCoprime Q h
  let dchar : DirichletCharacter ℂ Q := ξ.changeLevel hn
  let ω := sign α dchar M
  let F := rows α dchar b₀ T hb
  let H := rows α⁻¹ dchar (dual u b₀) T ht
  have hi : Dual F H ω := reflection α b₀ T h hn hd ha hb ht
  have hu : ‖α M‖ = 1 := α.unit_norm_eq_one (ZMod.unitOfCoprime M h.symm)
  have ho : localRoot (ξ (-1)) α M = ω*α M^2 := by
    have hz : dchar (-1) = ξ (-1) := by
      rw [show dchar = ξ.changeLevel hn from rfl,Rankin.lift_unit _ _ isUnit_one.neg,map_neg,map_one]
    rw [localRoot,show ω = sign α dchar M from rfl,sign,root,Rankin.factor,hz]
    ring
  rw [ho]
  refine ⟨fun s => α M * completed Q F H ω s,
    (General.entire _ _ _ _).const_mul _,?_,by rw [norm_mul,hi.norm,norm_pow,hu,one_pow,one_mul],
    fun s hs => ⟨?_,?_⟩⟩
  · obtain ⟨B,hB,hv⟩ := growth Q hi
    exact ⟨B,hB,fun z => by rw [norm_mul,hu,one_mul];exact hv z⟩
  · have hv := seq_full h hn hN α b₀ hf hg ha hb hi hs
    change completed Q F H ω s = _ at hv
    dsimp only
    rw [hv,← mul_assoc,mul_inverse α h,one_mul]
  · have hv := seq_full h hn hN α⁻¹ (dual u b₀) hf hg ha.inv ht hi.symm hs
    change completed Q H F ω⁻¹ s = _ at hv
    dsimp only
    rw [symmetry Q hi,sub_sub_cancel,hv,inv_inv]
    unfold u
    ring
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R K : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {ε₀ : ℂ}
open Residual
variable {ν₀ : DirichletCharacter ℂ K} [NeZero N] [NeZero q] [NeZero M] [NeZero r]
   (ψ : DirichletCharacter ℂ q)
theorem exact_fixed (hK : K*q^2 ∣ M) (h' : M ∣ q^j)
    (hnm : N.Coprime (M*r)) (hc : Form (N*K) k (combine (ξ,ν₀)) f) :
    ∃ a b : ℕ → ℂ, Tiny a ∧ Tiny b ∧
      ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (M*r)),
        N^2 ∣ Q → Enabled Q M r → α.IsPrimitive →
        AtRoot (localRoot (ξ (-1)) α (M*r) * ψ Q ^4) ((Q*(M*r))^2) k α a b ∧ Matches ψ M r k f a α := by
  have hq : q ∣ M := dvd_trans (dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0)) _) hK
  let ρ := (ψ.changeLevel hq)^2
  have hm := hnm.of_dvd_right (dvd_mul_right M r)
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hK) hm hc
  have h₂ := right_source ψ hK hm hc
  refine ⟨_,_,tiny_seq hnm (pickTest ρ r) (h₁.input r) (h₂.input r),
    tiny_seq hnm (dual 1 (pickTest ρ r)) (h₁.input r) (h₂.input r),?_⟩
  intro Q hQ α h hN he ha
  have hn : N ∣ Q := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hN
  have ht := exact_mirror h hn hnm α (pickTest ρ r) (h₁.input r) (h₂.input r) ha hN
    (pick_zero ρ he) (pick_dual_zero ρ he _)
  have hu : (ρ Q)^2 = ψ Q ^4 := by
    rw [show ρ = (ψ.changeLevel hq)^2 from rfl,MulChar.pow_apply' _ two_ne_zero,
      lift_nat hq h']
    ring
  rw [dual_pick ρ h he,hu,seq_scale] at ht
  refine ⟨ht.pull ?_,fun _ hs => picked α ψ hq hnm h₁ h₂ h' he hs⟩
  have hb : Q.Coprime q := h.of_dvd_right (dvd_trans hq (dvd_mul_right _ _))
  rw [norm_pow,show ‖ψ Q‖ = 1 from ψ.unit_norm_eq_one (ZMod.unitOfCoprime _ hb),one_pow]
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Line.Series
open Goldbach GoldbachSubexp
variable [NeZero Q] (χ : DirichletCharacter ℂ Q)
open GLPrime.Smooth GLPrime.Smooth.Edge GLPrime.Smooth.Smoothed
open Adjoint (params parity)
open Rankin (Growth)
variable {H L F D E : ℂ → ℂ} {U X : ℕ} {z₀ ω : ℂ}
variable [NeZero X] [NeZero U] {a₀ b₀ : ℕ → ℂ}
open Residual
lemma exact_split {α : DirichletCharacter ℂ P} (hp : χ.IsPrimitive) (hk : 2 ≤ k) (hL : regular L)
    (hR : AtRoot ω X k α a₀ b₀)
    (hi : ∀ s : ℂ, 1 < s.re → LSeries (Rankin.tw α a₀) s = ((U:ℂ)^s)⁻¹ * χ.LFunction s * L s)
    (hj : ∀ s : ℂ, 1 < s.re → LSeries (Rankin.tw α⁻¹ b₀) s = (χ⁻¹).LFunction s * H s) :
    ∃ J, ready χ X U k L H J (ω/χ.rootNumber) := by
  obtain ⟨F,hf,hg,hw,he⟩ := hR
  let F₀ := fun s : ℂ => (2:ℂ)^(k+1:ℕ) * (poles χ s * F s)
  have hd : Differentiable ℂ F₀ := ((poles_diff _).mul hf).const_mul _
  have ho : Growth F₀ := (Rankin.growth_const _).mul ((poles_growth _).mul hg)
  have ha (s : ℂ) (hs : 1 < s.re) :
      F₀ s = Xi χ s * leveled χ k (rate X U Q) (L s) s := by
    unfold F₀
    rw [(he s hs).1,forward χ hk hs (hi s hs)]
  obtain ⟨J,hdJ,hgJ,hJ,hJ'⟩ := divide χ hp hd ho (leveled_reg χ hL _) ha
  refine ⟨J,hdJ,hgJ,by rw [norm_div,hw,norm_rootNumber hp,div_one],hJ',
    fun s hs => ?_⟩
  have hu := hJ (1-s)
  have hpole : poles χ (1-s) = poles χ s := by
    by_cases h : χ = 1 <;> simp [poles,Residual.first,poleAt,h]
    ring
  dsimp only [F₀] at hu
  rw [hpole,(he s hs).2,backward (U:=U) χ hk hs (hj s hs),
    Xi_symm χ hp hs,leveled,Adjoint.parity_inv] at hu
  have hz : Xi χ⁻¹ s ≠ 0 := by
    rw [Xi_right _ (by linarith)]
    exact positive_ne _ (by linarith)
  apply mul_left_cancel₀ (mul_ne_zero (Zag.root_ne χ hp) hz)
  rw [← hu,leveled]
  have := Zag.root_ne χ hp
  field_simp
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Balance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open scoped ArithmeticFunction.Moebius
variable {β : DirichletCharacter ℂ P} {φ : DirichletCharacter ℂ B}
variable [NeZero q] [NeZero Q] [NeZero M] [NeZero r]
  {h₀ h₁ : ℕ → ℂ}
open Residual
def joinedRoot (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q) : ℂ :=
  haveI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  (combine (α,ψ.primitiveCharacter)).rootNumber
set_option maxHeartbeats 600000 in
theorem exact_balanced {ω₀ : ℂ} (hc : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hN : N ∣ Q*q)
    (ht : Tiny h₁) (ha : α.IsPrimitive) (hQ : Q.Coprime q) (hv : Enabled Q M r)
    (h : Matches ψ M r k f h₀ α) (hm : AtRoot ω₀ ((Q*(M*r))^2) k α h₀ h₁) :
    let ω := ω₀ / joinedRoot α ψ
    ∃ (W : ℂ → ℂ), ‖ω‖ = 1 ∧
      Residual.Balanced k (archChoice α ψ) (Residual.cost ((Q*(M*r))^2) (M*r) (Q*ψ.conductor))
        (ω * ↑(Real.exp (Real.log (M*r:ℕ) / 2))) (multiplier α M r • Residual.input α ψ k f)
        (tw α⁻¹ (rev ψ r h₁)) W := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  obtain ⟨G,hG,he⟩ := regular_reduced _ (combine_level α ψ) hc hn hN
  have hp := primitive_prod (hQ.of_dvd_right ψ.conductor_dvd_level) ha ψ.primitiveCharacter_isPrimitive
  let φ := combine (α,ψ.primitiveCharacter)
  let H := LSeries (tw α⁻¹ (remove ψ.primitiveCharacter⁻¹ h₁))
  let T := fun s => multiplier α M r * G s
  have hT : regular T := fun s hs => (hG _ hs).const_mul _
  have hr : regular (regularizer r * T) :=
    fun s hs => (Hybrid.regularizer_analytic r s).differentiableAt.mul (hT s hs)
  have hi (s : ℂ) (hs : 1 < s.re) :
      LSeries (tw α h₀) s = ((↑(M*r:ℕ):ℂ)^s)⁻¹ * φ.LFunction s * (regularizer r * T) s := by
    rw [h s hs,Pi.mul_apply]
    unfold T multiplier φ
    rw [he _ hs,← reduced_value (combine (α,ψ)) (combine (α,ψ.primitiveCharacter)) hc hs]
    ring
  have hj (s : ℂ) (hs : 1 < s.re) : LSeries (tw α⁻¹ h₁) s = (φ⁻¹).LFunction s * H s := by
    unfold φ
    rw [combine_inv]
    exact restore α⁻¹ _ ht hs
  obtain ⟨J,hJ⟩ := exact_split φ hp hc.weight hr hm hi hj
  obtain ⟨V,hV⟩ := reduce_ready φ (H:=LSeries (tw α⁻¹ (rev ψ r h₁))) hT hJ
    (fun s hs => adjust_L hv (remove_tiny _ ht) _ hs)
  obtain ⟨W,hW⟩ := balance φ (a₀:=multiplier α M r • Residual.input α ψ k f) hV
    (fun s hs => by unfold T Residual.input; rw [LSeries_smul,he s hs])
  exact ⟨W,hJ.2.2.1,hW⟩
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Precise
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (A mark parity params)
open scoped ArithmeticFunction.Moebius
variable {β : DirichletCharacter ℂ P} {φ : DirichletCharacter ℂ B}
variable [NeZero q] [NeZero Q] [NeZero M] [NeZero r]
  {h₀ h₁ : ℕ → ℂ}
open Residual
def toll (ε₀ : ℂ) (ψ : DirichletCharacter ℂ q) (M r : ℕ) [NeZero M] [NeZero r]
    (α : DirichletCharacter ℂ Q) : ℂ :=
  (localRoot ε₀ α (M*r) * ψ Q ^4 / joinedRoot α ψ) *
    ↑(Real.exp (Real.log (M*r:ℕ) / 2)) / multiplier α M r
def Precise (ε₀ : ℂ) (ψ : DirichletCharacter ℂ q) (k M r : ℕ) [NeZero M] [NeZero r]
    (f g : ℕ → ℂ) (α : DirichletCharacter ℂ Q) :=
  let ω := toll ε₀ ψ M r α
  ‖ω‖ = charge M r ∧ ∀ x t : ℝ,
    sumAt (fun _ => 1) (Residual.input α ψ k f) x t =
      ω * sumAt (transform (params k (archChoice α ψ))) (tw α⁻¹ g)
        (3*Real.log Q + 3*Real.log (M*r:ℕ) - Real.log ψ.conductor - x) (-t)
theorem precise {ε₀ : ℂ} (hc : Form N k ξ f) (hn : ¬HolShift.HasCM f) (hN : N ∣ Q*q)
    (ht : Tiny h₁) (ha : α.IsPrimitive) (hQ : Q.Coprime q) (hv : Enabled Q M r)
    (hu : Q.Coprime (M*r))
    (h : Matches ψ M r k f h₀ α) (hm : AtRoot (localRoot ε₀ α (M*r) * ψ Q ^4) ((Q*(M*r))^2) k α h₀ h₁) :
    Precise ε₀ ψ k M r f (rev ψ r h₁) α := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  obtain ⟨W,hη,hW⟩ := exact_balanced hc hn hN ht ha hQ hv h hm
  rw [exact_cost] at hW
  let m := multiplier α M r
  have hn₀ : m ≠ 0 := norm_ne_zero_iff.mp
    ((mult_norm α hu).trans_ne (Nat.cast_ne_zero.mpr (width_pos M r).ne'))
  unfold Precise toll
  dsimp only
  refine ⟨?_,fun x t => ?_⟩
  · rw [norm_div,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      show ‖multiplier α M r‖ = (width M r:ℝ) from mult_norm _ hu]
    rfl
  have hs : 1 < (3/2:ℂ).re := by norm_num
  have he := hW.sum ((reduced_sum _ _ hc hs).smul _)
    (((rev_norm ψ r ht).twist _).sum hs)
    (by simp [input,reduced_zero]) (by rw [tw,rev_zero,mul_zero]) x t
  rw [scale_sum] at he
  apply mul_left_cancel₀ hn₀
  rw [← mul_assoc (a:=m) (b:=_ / multiplier α M r),mul_div_cancel₀ _ hn₀]
  exact he
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter OGP
open General Rankin
variable {M U B R : ℕ} {g f : ℕ → ℂ} {ξ : DirichletCharacter ℂ N}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
variable {K : ℕ} {ν₀ : DirichletCharacter ℂ K} [NeZero N] [NeZero q] [NeZero M] [NeZero r]
   (ψ : DirichletCharacter ℂ q)
open Residual
theorem reciprocity (hK : K*q^2 ∣ M) (h' : M ∣ q^j) (hd : K ∣ q)
    (hnm : N.Coprime (M*r)) (hc : Form (N*K) k (combine (ξ,ν₀)) f)
    (hn : ¬HolShift.HasCM f) :
    ∃ b : ℕ → ℂ, Tiny b ∧ b 0 = 0 ∧
      ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (M*r)),
        N^2 ∣ Q → Enabled Q M r → α.IsPrimitive →
        Precise (ξ (-1)) ψ k M r f b α := by
  obtain ⟨a,b,ha,hb,he⟩ := exact_fixed ψ hK h' hnm hc
  refine ⟨rev ψ r b,rev_norm ψ r hb,rev_zero ..,?_⟩
  intro Q hQ α h hN hv hp
  obtain ⟨hm,ht⟩ := he Q α h hN hv hp
  have h₁ : Q.Coprime q := h.of_dvd_right (dvd_trans
    (dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) K) hK)
    (dvd_mul_right _ _))
  have h₂ : N*K ∣ Q*q := Nat.mul_dvd_mul
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hN) hd
  exact precise hc hn h₂ hb hp h₁ hv h ht hm
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Family
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
open OGP
open Residual (Duality)
variable [NeZero q] [NeZero R] {g : Seq}
def Family (ε₀ : ℂ) (ψ : DirichletCharacter ℂ q) (k : ℕ) (c : Seq)
    (g : Seq) :=
  Tiny g ∧ g 0 = 0 ∧
    ∀ (Q : ℕ) [NeZero Q] (α : DirichletCharacter ℂ Q) (h : Q.Coprime (q^3*R)),
      level ∣ Q*q → Enabled Q (q^3) R → α.IsPrimitive →
      Precise ε₀ ψ k (q^3) R c g α
lemma universal_aux {L : ℕ} {ξ : DirichletCharacter ℂ L} {c : Seq}
    (hl : L^2 ∣ level) (hc : Form L k ξ c) (hn : ¬HolShift.HasCM c)
    : ∃ ε₀ : ℂ, ‖ε₀‖ = 1 ∧ ∀ ψ : DirichletCharacter ℂ q, ∃ g, Family (R:=R) ε₀ ψ k c g := by
  have hq : q ∣ q^3*R := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  by_cases hex : ∃ Q, level ∣ Q*q ∧ Nat.Coprime Q (q^3*R)
  case neg =>
    exact ⟨1,norm_one,fun _ => ⟨fun _ => 0,Tiny.of_bdd (A:=0) (fun _ _ => by simp),rfl,
      fun Q _ α h hf => False.elim (hex ⟨Q,hf,h⟩)⟩⟩
  obtain ⟨Q,hf,hQ⟩ := hex
  obtain ⟨N,K,hN,hK,rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (hl.trans hf))
  have hw := hQ.of_dvd_left hN
  have hj := hw.of_dvd_right hq
  have : NeZero N := ⟨(Nat.pos_of_mul_pos_right hc.level).ne'⟩
  have : NeZero K := ⟨(Nat.pos_of_mul_pos_left hc.level).ne'⟩
  obtain ⟨⟨ξ',ν⟩,rfl⟩ := (combine_bijective (hj.of_dvd_right hK)).surjective ξ
  have ht : K*q^2 ∣ q^3 := by rw [show q^3=q*q^2 by ring]; exact Nat.mul_dvd_mul hK (dvd_refl _)
  refine ⟨ξ' (-1),ξ'.unit_norm_eq_one (-1),fun ψ => ?_⟩
  obtain ⟨g,hg,hz,ha⟩ := reciprocity ψ ht (dvd_refl (q^3)) hK hw hc hn
  refine ⟨g,hg,hz,fun X _ α h hx => ha X α h ?_⟩
  exact (hj.pow_left 2).dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (dvd_mul_right N K) 2).trans (hl.trans hx))
theorem universal :
    ∃ ε₀ : ℂ, ‖ε₀‖ = 1 ∧ ∀ ψ : DirichletCharacter ℂ q,
      ∃ g, Family (R:=R) ε₀ ψ data.k data.c g :=
  universal_aux (base_level.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) data.form data.nonCM
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open General (combine combine_nat)
open Rankin (gauss phaseSum)
open Residual (archChoice charge)
variable {M H v U : ℕ} {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
  {β : DirichletCharacter ℂ H} {γ : DirichletCharacter ℂ v}
  {ε₀ : ℂ}
variable [NeZero Q] [NeZero q]
def rootSize (Q : ℕ) : ℂ := ↑(Real.sqrt Q)
def gphase (χ : DirichletCharacter ℂ Q) : ℂ := gauss χ / rootSize Q
lemma rootSize_square (Q : ℕ) : rootSize Q ^2 = Q := by
  rw [rootSize,← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),ofReal_natCast]
lemma rootSize_eq (Q : ℕ) : (Q:ℂ) ^ (1/2:ℂ) = rootSize Q := by
  rw [rootSize,Real.sqrt_eq_rpow,ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl
lemma rootSize_mul (Q q : ℕ) : rootSize (Q*q) = rootSize Q * rootSize q := by
  rw [rootSize,rootSize,rootSize,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),ofReal_mul]
lemma gphase_norm (hc : χ.IsPrimitive) : ‖gphase χ‖ = 1 := by
  rw [gphase,norm_div,Rankin.norm_gauss χ hc,rootSize,norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))).ne'
lemma phase_one (χ : DirichletCharacter ℂ Q) : phaseSum χ 1 = gauss χ := by
  simp only [phaseSum,gauss,gaussSum,mul_one,mul_comm]
lemma gphase_pair (χ : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (h : Q.Coprime q) : gphase (combine (χ,ψ)) =
      χ q * ψ Q * (gphase χ * gphase ψ) := by
  rw [gphase,← phase_one,Incline.phase_pair χ ψ h,map_one,map_one,phase_one,phase_one,
    rootSize_mul,gphase,gphase]
  ring
lemma gphase_root (χ : DirichletCharacter ℂ Q) :
    χ.rootNumber = gphase χ / Delta.unitRoot (Adjoint.parity χ) := by
  rw [Delta.root_eq,rootSize_eq,gphase]
  ring
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open General (combine combine_nat)
open Rankin (gauss phaseSum)
open Residual (archChoice charge)
variable {M H v U : ℕ} {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
  {β : DirichletCharacter ℂ H} {γ : DirichletCharacter ℂ v}
  {ε₀ : ℂ}
variable [NeZero Q] [NeZero q] [NeZero M] [NeZero r]
def lowPhase (ψ : DirichletCharacter ℂ q) : ℂ :=
  haveI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  gphase ψ.primitiveCharacter
lemma lowPhase_norm (ψ : DirichletCharacter ℂ q) : ‖lowPhase ψ‖ = 1 := by
  haveI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  exact gphase_norm ψ.primitiveCharacter_isPrimitive
lemma root_pair (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q)
    (h : Q.Coprime q) : joinedRoot α ψ =
      α ψ.conductor * ψ Q * (gphase α * lowPhase ψ) / Delta.unitRoot (archChoice α ψ) := by
  haveI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hu : IsUnit (Q:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr h
  have he : ψ Q = ψ.primitiveCharacter Q := by
    simpa [changeLevel_primitiveCharacter] using
      Rankin.lift_unit ψ.conductor_dvd_level ψ.primitiveCharacter hu
  rw [joinedRoot,gphase_root,gphase_pair α _ (h.of_dvd_right ψ.conductor_dvd_level),he]
  rfl
lemma localRoot_eq (ε₀ : ℂ) (α : DirichletCharacter ℂ Q) (U : ℕ) :
    localRoot ε₀ α U = ε₀ * gphase α ^4 * α U ^4 := by
  rw [localRoot,gphase,div_pow,show rootSize Q ^4 = (Q:ℂ)^2 by
    rw [show 4=2*2 by decide,pow_mul,rootSize_square]]
  ring
lemma toll_aux (z g a b c d p e w : ℂ) (hg : g ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (z*g^4*a^4 * b^4 / (c*b*(g*d)/p)) * e / (w*a) =
      z * (e / w) * p * (g*a*b)^3 / c / d := by
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp
  <;> ring
lemma norm_at (χ : DirichletCharacter ℂ Q) (h : n.Coprime Q) : ‖χ n‖ = 1 :=
  χ.unit_norm_eq_one (ZMod.unitOfCoprime _ h)
lemma ne_at (χ : DirichletCharacter ℂ Q) (h : n.Coprime Q) : χ n ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_at χ h).trans_ne one_ne_zero)
lemma toll_factor (ε₀ : ℂ) (ha : α.IsPrimitive) (h : Q.Coprime q)
    (hu : Q.Coprime (M*r)) (ψ : DirichletCharacter ℂ q) :
    toll ε₀ ψ M r α = ε₀ * ↑(charge M r) * Delta.unitRoot (archChoice α ψ) *
      (gphase α * α (M*r:ℕ) * ψ Q)^3 / α ψ.conductor / lowPhase ψ := by
  rw [toll,localRoot_eq,root_pair α ψ h,Residual.multiplier,charge,ofReal_div,ofReal_natCast]
  exact toll_aux _ _ _ _ _ _ _ _ _ (norm_ne_zero_iff.mp
    ((gphase_norm ha).trans_ne one_ne_zero)) (ne_at _ hu.symm) (ne_at _ h)
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Separate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open General (combine combine_nat)
open Rankin (gauss phaseSum)
open Residual (archChoice charge)
variable {M H v U : ℕ} {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q}
  {β : DirichletCharacter ℂ H} {γ : DirichletCharacter ℂ v}
  {ε₀ : ℂ}
variable [NeZero v] [NeZero H] [NeZero q] [NeZero M] [NeZero r]
def steady (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (M r : ℕ) [NeZero M] [NeZero r] :=
  ↑(charge M r) * (gphase β * β (M*r:ℕ) * ψ H)^3 / β ψ.conductor / lowPhase ψ
def variablePhase (ε₀ : ℂ) (γ : DirichletCharacter ℂ v) (H U : ℕ) :=
  ε₀ * (gphase γ * γ H * γ U)^3
def unitAt (b : Bool) := Delta.unitRoot (!b)
lemma unitAt_norm (b : Bool) : ‖unitAt b‖ = 1 := by
  cases b <;> simp [unitAt, Delta.unitRoot]
lemma variablePhase_norm (hε : ‖ε₀‖ = 1) (hg : γ.IsPrimitive)
    (h : v.Coprime H) (hu : v.Coprime U) :
    ‖variablePhase ε₀ γ H U‖ = 1 := by
  rw [variablePhase,norm_mul,hε,norm_pow,norm_mul,norm_mul,gphase_norm hg,
      norm_at _ h.symm,norm_at _ hu.symm]
  norm_num
lemma recip (γ : DirichletCharacter ℂ v) (h : n.Coprime v) :
    (γ n)⁻¹ = conj (γ n) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_conj,normSq_eq_norm_sq,norm_at _ h]
  simp
set_option maxHeartbeats 600000 in
lemma separate (ε₀ : ℂ) (hb : β.IsPrimitive) (hg : γ.IsPrimitive)
    (h : v.Coprime H) (hq : (v*H).Coprime q) (hu : (v*H).Coprime (M*r))
    (ψ : DirichletCharacter ℂ q) :
    toll ε₀ ψ M r (combine (γ,β)) =
      variablePhase ε₀ γ H (M*r) *
        (steady β ψ M r * unitAt (!archChoice (combine (γ,β)) ψ)) *
      (combine (β,ψ) v ^3 * conj (γ ψ.conductor)) := by
  rw [toll_factor ε₀ (Residual.primitive_prod h hg hb) hq hu ψ,gphase_pair γ β h,
    combine_nat,combine_nat,combine_nat,Nat.cast_mul (α:=ZMod q) v H, map_mul ψ,
    variablePhase,steady,unitAt,Bool.not_not]
  have hd : ψ.conductor.Coprime v :=
    ((hq.of_dvd_left (dvd_mul_right _ _)).of_dvd_right ψ.conductor_dvd_level).symm
  rw [← recip γ hd]
  simp only [div_eq_mul_inv,mul_inv]
  ring
end GLPrime.Eisen.Higher.Priced
end
end

-- Duplex.Circuit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Duplex
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (Indices Face score beams)
open Spectral
open Sampling (Action)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Angles := Bool × Bool
def cross (p : Angles) (u v : Pair) : Face :=
  beams (Spectral.mult p.1) (Spectral.mult p.2) u.1 v.1 u.2 v.2
structure Circuit where
  src : Face → ℂ
  back : Bool → Bool → Face → ℂ
  angle : Bool → Angles
  source : Action src
  target : ∀ n p, Action (back n p)
def Matches (A : Circuit) (F : Face) (G : Bool → Face) : Prop :=
  A.src F = Weyl.average
    (A.back false false (G false)) (A.back true false (G false))
    (A.back false true (G true)) (A.back true true (G true))
def Circuit.law (A : Circuit) : Prop :=
  ∀ u v : Pair, Matches A (beams (fun _ => 1) (fun _ => 1) u.1 v.1 u.2 v.2)
    (fun p => cross (A.angle p) (-u) (-v))
variable {A : Circuit}
theorem Matches.mul {F : Face} {G : Bool → Face} (h : Matches A F G) (c : ℂ) :
    Matches A (scaleBy c F) (fun p => scaleBy c (G p)) := by
  rw [Matches,A.source.scale,h]
  simp only [(A.target _ _).scale,Weyl.average]
  ring
theorem Matches.cancel {c : ℂ} {F : Face} {G : Bool → Face}
    (h : Matches A (scaleBy c F) (fun p => scaleBy c (G p))) (hc : c ≠ 0) :
    Matches A F G := by
  have hx := h.mul c⁻¹
  unfold scaleBy at hx
  simp only [inv_mul_cancel_left₀ hc] at hx
  exact hx
theorem Matches.integrate {H : Pair → Face} {G : Bool → Pair → Face}
    (h : ∀ a, Matches A (H a) (fun p => G p a))
    (hf : BoundedFamily H) (hh : ∀ p, BoundedFamily (G p)) :
    Matches A (addUp H) (fun p => addUp (G p)) := by
  have u (n p : Bool) := (A.target n p).int (hh p)
  rw [Matches,A.source.commute hf,(A.target false false).commute (hh false),
    (A.target true false).commute (hh false),(A.target false true).commute (hh true),
    (A.target true true).commute (hh true),
    ← int_average (u _ _) (u _ _) (u _ _) (u _ _)]
  exact integral_congr_ae (.of_forall fun a => h a)
end GLPrime.Eisen.Higher.Duplex
end
end

end Ogp01AnglesTypicalProof
