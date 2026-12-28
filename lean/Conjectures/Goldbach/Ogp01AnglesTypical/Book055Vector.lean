import Conjectures.Goldbach.Ogp01AnglesTypical.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesTypical.Book054SmoothedMass
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Vector.VAtom
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def cell (d q a N : ℕ) : ℂ :=
  if d^2 ∣ N then d * A d (N/d^2) * phase q (N/d^2) (rep q a) else 0
def atom (K N r : ℕ) :=
  let g := r.gcd K
  cell g (K/g) (r/g) N
variable {v d e g n K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
def project (d e : ℕ) (F : ℕ → ℂ) := ∑ r ∈ range (v*e), χ r * F (d*r)
omit [NeZero v] in
theorem atom_eq {K a n d q : ℕ} (hd : d ≠ 0) (he : K=d*q) (ha : a.Coprime q) :
    atom K n (d*a) = cell d q a n := by
  have hg : (d*a).gcd K = d := by rw [he,Nat.gcd_mul_left,show a.gcd q=1 from ha,mul_one]
  unfold atom
  simp only [hg,he,Nat.gcd_mul_left,show a.gcd q=1 from ha,mul_one,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
omit [NeZero v] in
theorem atom_orbit (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (N : ℕ) :
    project χ d e (atom K N) =
      ∑ g ∈ e.divisors, χ g * ∑ a ∈ units (v*(e/g)), χ a * cell (d*g) (v*(e/g)) a N := by
  rw [project,orbits he χ (fun r => atom K N (d*r))]
  refine sum_congr rfl fun g hg => congrArg (χ g * ·) (sum_congr rfl fun a ha => ?_)
  rw [← mul_assoc,atom_eq (mul_ne_zero hd (Nat.pos_of_mem_divisors hg).ne') _
    (mem_units.mp ha).2]
  rw [hK,mul_assoc d g,mul_left_comm g v,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VLayer
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d e b K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
def layer (D b m N : ℕ) :=
  if D^2 ∣ N then (D:ℂ) * A D (N/D^2) * (mu m * χ⁻¹ m *
    if b/m ∣ N/D^2 then (↑(b/m):ℂ) * (χ (↑(N/D^2/(b/m))) * Rankin.gauss χ⁻¹)
    else 0) else 0
theorem layer_eval [NeZero b] (hp : χ.IsPrimitive) (d N : ℕ) :
    (∑ a ∈ units (v*b), χ a * cell d (v*b) a N) =
      ∑ m ∈ b.divisors, layer χ d b m N := by
  by_cases h : d^2 ∣ N
  · simp only [cell,layer,ite_eq_left h]
    simp_rw [mul_left_comm (χ (_:ℕ)) ((d:ℂ)*A d (N/d^2))]
    rw [← mul_sum,← mul_sum,induced_reverse χ hp]
  simp [cell,layer,h]
theorem projected (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (hp : χ.IsPrimitive) (N : ℕ) :
    project χ d e (atom K N) =
      ∑ m ∈ e.divisors, ∑ g ∈ (e/m).divisors, χ g * layer χ (d*g) (e/g) m N := by
  rw [atom_orbit χ hd he hK]
  apply Eq.trans _ (swap (n:=e) (fun g m => χ g * layer χ (d*g) (e/g) m N))
  refine sum_congr rfl fun g hg => ?_
  have : NeZero (e/g) := ⟨quotient_ne hg⟩
  rw [layer_eval χ hp,mul_sum]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VRegroup
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d e m g : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
def weight (d h m N : ℕ) :=
  (d:ℂ) * h * mu m * χ⁻¹ m * χ (↑(N/(d^2*h))) * Rankin.gauss χ⁻¹
def entry (d h m g N : ℕ) :=
  if d^2*h*g ∣ N then weight χ d h m N *
    A (d*g) (h/g*(N/(d^2*h)/g)) else 0
theorem entry_same (hd : d ≠ 0) (hm : m ∈ e.divisors)
    (hg : g ∈ (e/m).divisors) (N : ℕ) :
    χ g * layer χ (d*g) (e/g) m N = entry χ d (e/m) m g N := by
  let h := e/m
  have he : e/g/m = h/g := by rw [Nat.div_div_eq_div_mul,mul_comm g m,
    ← Nat.div_div_eq_div_mul]
  have hh : 0 < h := Nat.pos_of_ne_zero (quotient_ne hm)
  have hp : 0 < g := Nat.pos_of_mem_divisors hg
  have ht : 0 < d := Nat.pos_of_ne_zero hd
  have hk : 0 < h/g := Nat.pos_of_ne_zero (quotient_ne hg)
  have h₀ : g * (h/g) = h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hx : d^2*h*g = (d*g)^2*(h/g) := by
    calc
      _ = d^2*(g*(h/g))*g := by rw [h₀]
      _ = _ := by ring
  by_cases hN : d^2*h*g ∣ N
  · rw [entry,ite_eq_left hN,weight,layer,he]
    obtain ⟨k,rfl⟩ := hN
    have h₁ : d^2*h*g*k / (d*g)^2 = h/g*k := by
      rw [hx,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    have h₂ : d^2*h*g*k / (d^2*h) = g*k := by
      rw [mul_assoc (d^2*h),Nat.mul_div_cancel_left _ (by positivity)]
    have h₃ : (d*g)^2 ∣ d^2*h*g*k := by rw [hx]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [ite_eq_left h₃,h₁,h₂,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hk,
      Nat.mul_div_cancel_left _ hp,Nat.cast_mul,Nat.cast_mul,map_mul]
    have hw : (↑(e/m):ℂ) = (g:ℂ) * (↑(h/g):ℂ) := by rw [← Nat.cast_mul,h₀]
    rw [hw]
    change _ = _ * A (d*g) (h/g*k)
    ring
  rw [entry,ite_eq_right hN,layer,he]
  rw [hx] at hN
  split
  next hD =>
    have h' : ¬ h/g ∣ N/(d*g)^2 := by
      intro hu
      apply hN
      rw [← Nat.mul_div_cancel' hD]
      exact mul_dvd_mul_left _ hu
    rw [ite_eq_right h'];ring
  ring
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSpectrum
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d h : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
def dilation (d e l m : ℕ) := d^2 * (e/m) * l
def factor (d e l m : ℕ) :=
  mu l * mu m * χ l * χ⁻¹ m * A (d/l) (e/m)
def pure (χ : DirichletCharacter ℂ v) (n : ℕ) := χ n * Sym.coeff 2 n
def piece (d e l m N : ℕ) :=
  (d:ℂ) * (↑(e/m):ℂ) * factor χ d e l m *
    if dilation d e l m ∣ N then pure χ (N/dilation d e l m) else 0
omit [NeZero v] in
theorem common_sum (hd : d ≠ 0) (n : ℕ) (f : ℕ → ℂ) :
    (∑ g ∈ (d.gcd n).divisors, f g) =
      ∑ g ∈ d.divisors, if g ∣ n then f g else 0 := by
  rw [← sum_filter]
  congr 1
  ext g
  have h : d.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd)).ne'
  simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,and_iff_left h,and_iff_left hd]
theorem collect {e m : ℕ} (hd : d ≠ 0) (hm : m ∈ e.divisors) {n : ℕ} (hn : n ≠ 0) :
    (∑ g ∈ (e/m).divisors, entry χ d (e/m) m g (d^2*(e/m)*n)) =
    Rankin.gauss χ⁻¹ * ∑ l ∈ d.divisors, piece χ d e l m (d^2*(e/m)*n) := by
  have hh := quotient_ne hm
  have hp : 0 < d^2*(e/m) := Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hd) hh)
  simp only [entry,piece,dilation,Nat.mul_dvd_mul_iff_left hp,weight,Nat.mul_div_cancel_left _ hp,
    ← Nat.div_div_eq_div_mul]
  rw [← sum_filter]
  have heq : ((e/m).divisors.filter (· ∣ n)) = ((e/m).gcd n).divisors := by
    ext g
    have h : (e/m).gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hh)).ne'
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,and_iff_left h,and_iff_left hh]
  rw [heq,← mul_sum,hecke hd hh hn,common_sum hd,mul_sum,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  by_cases h : l ∣ n
  · rw [ite_eq_left h,ite_eq_left h,factor,pure,
      show χ n = χ l * χ (↑(n/l)) by rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' h]]
    ring
  rw [ite_eq_right h,ite_eq_right h];ring
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VProject
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d e K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
theorem collected {m : ℕ} (hd : d ≠ 0) (hm : m ∈ e.divisors) (N : ℕ) :
    (∑ g ∈ (e/m).divisors, entry χ d (e/m) m g N) =
    Rankin.gauss χ⁻¹ * ∑ l ∈ d.divisors, piece χ d e l m N := by
  by_cases hN : N = 0
  · simp [hN,entry,A_zero,piece,pure]
  by_cases ht : d^2*(e/m) ∣ N
  · obtain ⟨n,rfl⟩ := ht
    exact collect χ hd hm (mul_ne_zero_iff.mp hN).2
  have h (g : ℕ) : ¬ d^2*(e/m)*g ∣ N := fun he => ht ((dvd_mul_right _ _).trans he)
  simp [entry,piece,dilation,h]
theorem project_atom (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (hp : χ.IsPrimitive)
    (N : ℕ) :
    project χ d e (atom K N) =
      Rankin.gauss χ⁻¹ * ∑ m ∈ e.divisors, ∑ l ∈ d.divisors, piece χ d e l m N := by
  rw [projected χ hd he hK hp,mul_sum]
  apply sum_congr rfl
  intro m hm
  exact (sum_congr rfl fun g hg => entry_same χ hd hm hg N).trans (collected χ hd hm N)
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.Marked
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
open GLPrime.Line.Series (divisor_bound)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
namespace Sym
def mark (χ : DirichletCharacter ℂ Q) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨Adjoint.mark χ f,by simp [Adjoint.mark]⟩
theorem mark_apply (χ : DirichletCharacter ℂ Q) (f : ArithmeticFunction ℂ) (n : ℕ) :
    mark χ f n = χ n * f n := mul_comm _ _
theorem coeff_sum (χ : DirichletCharacter ℂ Q) (m : ℕ) (hs : 1 < s.re) :
    LSeriesSummable (mark χ (coeff m)) s :=
  GLPrime.Line.Series.divisor_summable (fun n =>
    (Adjoint.mark_norm χ (coeff m) n).trans (coeff_bound m n)) hs
theorem mark_good (χ : DirichletCharacter ℂ Q) (h : base ∣ Q) :
    ⇑(mark χ (coeff 2)) = Adjoint.mark χ (Adjoint.A data.k data.c) := by
  ext n
  change coeff 2 n * χ n = Adjoint.A data.k data.c n * χ n
  by_cases hn : n.Coprime Q
  · rw [coeff_clean _ (hn.of_dvd_right h),Quartic.coeff_eq]
  rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n Q).mp hn),mul_zero,mul_zero]
def arch2 (χ : DirichletCharacter ℂ Q) := Adjoint.params data.k (Adjoint.parity χ)
def through (h : base ∣ Q) : data.L ∣ Q :=
  (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (base_level.trans h)
theorem formula [NeZero Q] (χ : DirichletCharacter ℂ Q) (hp : χ.IsPrimitive)
    (h : base ∣ Q) (x t : ℝ) :
    sumAt (fun _ => 1) (mark χ (coeff 2)) x t =
      Zag.omega χ (through h) data.ξ * sumAt (transform (arch2 χ))
        (mark χ⁻¹ (coeff 2)) (3*Real.log Q - x) (-t) := by
  have he := base_wide.trans h
  have hh := Nat.le_of_dvd (NeZero.pos Q) he
  let _ : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.mpr (by omega)
  rw [mark_good _ h,mark_good _ h]
  exact Adjoint.smoothed χ _ _ data.form (through h) (base_level.trans h) hp
    (Delta.nonquad hp he) x t
end Sym
end GLPrime.Eisen.Higher
end
end

-- Vector.VPiece
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open GLPrime.Smooth.Smoothed
variable {v d e K l m : ℕ} (χ : DirichletCharacter ℂ v)
def packet (F : ℂ → ℂ) (d e l m : ℕ) (x t : ℝ) :=
  (d:ℂ) * (↑(e/m):ℂ) * factor χ d e l m * Smoothed.raw (dilation d e l m) *
  sumAt F (Sym.mark χ (Sym.coeff 2)) (x-Real.log (dilation d e l m)) t
theorem dilation_pos (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) :
    0 < dilation d e l m := by
  have hd := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl).2
  have he := Nat.pos_of_ne_zero (quotient_ne hm)
  have hh := Nat.pos_of_mem_divisors hl
  unfold dilation
  positivity
theorem piece_sum {F : ℂ → ℂ} (hF : Strip F) (hl : l ∈ d.divisors)
    (hm : m ∈ e.divisors) (x t : ℝ) :
    HasSum (fun N => piece χ d e l m N * sample F x t N)
      (packet χ F d e l m x t) := by
  let z := dilation d e l m
  have hz : 0 < z := dilation_pos hl hm
  have hin : Function.Injective (fun n => z*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hz he
  have h := (sumAt_summable hF (ArithmeticFunction.map_zero (f:=Sym.mark χ (Sym.coeff 2)))
    (Sym.coeff_sum χ 2 (by norm_num)) (x-Real.log z) t).hasSum
  apply (hin.hasSum_iff (f:=fun N => piece χ d e l m N * sample F x t N) (fun n hn => ?_)).mp
  · apply (h.mul_left ((d:ℂ) * (↑(e/m):ℂ) * factor χ d e l m * Smoothed.raw z)).congr_fun
    intro n
    by_cases hn : n = 0
    · simp [hn,piece,pure]
    rw [Function.comp_apply,piece,ite_eq_left (dvd_mul_right z n),Nat.mul_div_cancel_left _ hz,
      Quartic.sample_mul hz (Nat.pos_of_ne_zero hn),pure,Sym.mark_apply]
    ring
  have hz' : ¬ z ∣ n := fun ⟨a,ha⟩ => hn ⟨a,ha.symm⟩
  simp [piece,show ¬dilation d e l m ∣ n from hz']
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VFourier
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v q d e r : ℕ}
theorem mask_project (χ : DirichletCharacter ℂ v) (d e : ℕ) [NeZero e] (F : ℕ → ℂ) :
    project (Quartic.Select.lift e χ) d 1 F =
    ∑ g ∈ e.divisors, (mu g * χ g) * project χ (d*g) (e/g) F := by
  have he (r : ℕ) : Quartic.Select.lift e χ r * F (d*r) =
      ∑ g ∈ e.divisors, if g ∣ r then mu g * (χ r * F (d*r)) else 0 := by
    rw [Quartic.Select.lift,Quartic.lifted_apply χ _ rfl]
    rw [show (if r.Coprime e then χ r else 0) = (if r.Coprime e then (1:ℂ) else 0) * χ r
      by split <;> simp,cop_indicator,mul_assoc,sum_mul]
    exact sum_congr rfl fun g _ => by split <;> simp
  rw [project,mul_one]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  have he : v*e = g*(v*(e/g)) := by rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)]
  rw [← sum_filter,restrict_sum (Nat.pos_of_mem_divisors hg) he,project,mul_sum]
  exact sum_congr rfl fun a _ => by rw [Nat.cast_mul,map_mul,← mul_assoc d g];ring
theorem invert [NeZero q] (hr : r ∈ units q) (d : ℕ) (F : ℕ → ℂ) :
    F (d*r) =
    (q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, conj (χ r) * project χ d 1 F := by
  have hq : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hh := mem_units.mp hr
  apply mul_left_cancel₀ hq
  rw [mul_inv_cancel_left₀ hq]
  simp only [project,mul_one,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,Quartic.orthogonal]
  rw [sum_eq_single r]
  · rw [ite_eq_left ⟨hh.2,Nat.ModEq.refl _⟩]
  · intro a ha h
    have hn : ¬ r ≡ a [MOD q] := fun h' => h (by
      unfold Nat.ModEq at h'
      rwa [Nat.mod_eq_of_lt hh.1,Nat.mod_eq_of_lt (mem_range.mp ha),eq_comm] at h')
    rw [ite_eq_right (fun he => hn he.2),zero_mul]
  · exact fun h => (h (mem_range.mpr hh.1)).elim
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSpan
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open DirichletCharacter
variable {I : Type} (L : Submodule ℂ (I → ℂ)) {K d q : ℕ} (F : I → ℕ → ℂ)
def Spans (K : ℕ) :=
  ∀ (v : ℕ) [NeZero v] (χ : DirichletCharacter ℂ v), χ.IsPrimitive →
    ∀ d e : ℕ, K = d*(v*e) → (fun n => project χ d e (F n)) ∈ L
theorem span_single [NeZero q] (h : Spans L F K) (hd : K = d*q) (χ : DirichletCharacter ℂ q) :
    (fun n => project χ d 1 (F n)) ∈ L := by
  suffices ∀ (v : ℕ) [NeZero v] (ψ : DirichletCharacter ℂ v), ψ.IsPrimitive →
      ∀ (e : ℕ) (he : v*e=q), (fun n => project (changeLevel
        (show v ∣ q by rw [← he];exact dvd_mul_right _ _) ψ) d 1 (F n)) ∈ L by
    have ht := this
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    obtain ⟨e,he⟩ := χ.conductor_dvd_level
    have hu := (by exact changeLevel_primitiveCharacter χ :
      changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ)
    exact (by simpa only [hu] using
      (ht
        _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive e he.symm))
  intro v _ ψ hp e he
  subst q
  have : NeZero e := ⟨(mul_ne_zero_iff.mp (NeZero.ne (v*e))).2⟩
  change (fun n => project (Quartic.Select.lift e ψ) d 1 (F n)) ∈ L
  have heq : (fun n => project (Quartic.Select.lift e ψ) d 1 (F n)) =
      ∑ g ∈ e.divisors, (mu g * ψ g) • (fun n => project ψ (d*g) (e/g) (F n)) := by
    funext n
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mask_project]
  rw [heq]
  refine L.sum_mem fun g hg => L.smul_mem _ (h v ψ hp _ _ ?_)
  rw [hd,mul_assoc d g,mul_left_comm g v,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)]
theorem span_unit [NeZero q] (h : Spans L F K) (hd : K=d*q) {a : ℕ} (ha : a ∈ units q) :
    (fun n => F n (d*a)) ∈ L := by
  have he : (fun n => F n (d*a)) =
      (q.totient:ℂ)⁻¹ • ∑ χ : DirichletCharacter ℂ q, conj (χ a) •
        (fun n => project χ d 1 (F n)) := by
    funext n
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact invert ha d (F n)
  rw [he]
  exact L.smul_mem _ (L.sum_mem fun χ _ => L.smul_mem _ (span_single L F h hd χ))
theorem span (h : Spans L F K) {r : ℕ} (hr : r < K) : (fun n => F n r) ∈ L := by
  have hk : 0 < K := (Nat.zero_le r).trans_lt hr
  have hg := Nat.gcd_pos_of_pos_right r hk
  have hd := Nat.gcd_dvd_right r K
  have : NeZero (K/r.gcd K) := ⟨(Nat.div_pos (Nat.le_of_dvd hk hd) hg).ne'⟩
  have hu : r/r.gcd K ∈ units (K/r.gcd K) :=
    mem_units.mpr ⟨(Nat.div_lt_div_right hg.ne' hd).mpr hr,Nat.coprime_div_gcd_div_gcd hg⟩
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using
    span_unit L F h (Nat.mul_div_cancel' hd).symm hu
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VTest
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d e K : ℕ} (χ : DirichletCharacter ℂ v)
def test (F : ℂ → ℂ) (K : ℕ) (x t : ℝ) (r : ℕ) :=
  ∑' n, atom K n r * sample F x t n
theorem projected_sum [NeZero v] {F : ℂ → ℂ} (hF : Strip F) (hd : d ≠ 0) (he : e ≠ 0)
    (hK : K=d*(v*e)) (hp : χ.IsPrimitive) (x t : ℝ) :
    HasSum (fun n => project χ d e (fun r => atom K n r * sample F x t n))
      (Rankin.gauss χ⁻¹ *
        ∑ m ∈ e.divisors, ∑ l ∈ d.divisors, packet χ F d e l m x t) := by
  have h := hasSum_sum (s:=e.divisors) fun m hm =>
    hasSum_sum (s:=d.divisors) fun l hl => piece_sum χ hF hl hm x t
  refine (h.mul_left (Rankin.gauss χ⁻¹)).congr_fun fun n => ?_
  have hh := congrArg (· * sample F x t n) (project_atom χ hd he hK hp n)
  simp only [project,sum_mul,mul_assoc] at hh
  simpa only [project,mul_assoc] using hh
def absolute : Submodule ℂ (ℕ → ℂ) := {
  carrier := {f | Summable f}
  zero_mem' := summable_zero
  , add_mem' := fun hf hg => Summable.add hf hg
  smul_mem' := fun c _ hf => Summable.mul_left c hf
}
theorem test_sum {F : ℂ → ℂ} (hF : Strip F) {r : ℕ} (hr : r < K) (x t : ℝ) :
    Summable (fun n => atom K n r * sample F x t n) := by
  refine span absolute (fun n a => atom K n a * sample F x t n) (K:=K) ?_ hr
  intro v _ ψ hp d e hK
  have h := mul_ne_zero_iff.mp (hK.symm.trans_ne ((Nat.zero_le r).trans_lt hr).ne')
  exact (projected_sum ψ hF h.1 (mul_ne_zero_iff.mp h.2).2 hK hp x t).summable
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VWave
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d e K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
theorem test_eval {F : ℂ → ℂ} (hF : Strip F) (hd : d ≠ 0) (he : e ≠ 0)
    (hK : K=d*(v*e)) (hp : χ.IsPrimitive) (x t : ℝ) :
    project χ d e (test F K x t) =
      Rankin.gauss χ⁻¹ * ∑ m ∈ e.divisors, ∑ l ∈ d.divisors, packet χ F d e l m x t := by
  have h (r : ℕ) (hr : r ∈ range (v*e)) : d*r < K := by
    rw [hK]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hr) (Nat.pos_of_ne_zero hd)
  have hh := hasSum_sum (s:=range (v*e)) fun r hr =>
    ((test_sum hF (h r hr) x t).hasSum.mul_left (χ r))
  exact hh.unique (projected_sum χ hF hd he hK hp x t)
theorem separate (f g : ℕ → ℂ) (h :
    ∀ v : ℕ, ∀ [NeZero v], ∀ (χ : DirichletCharacter ℂ v), χ.IsPrimitive →
      ∀ d e, K = d*(v*e) → project χ d e f = project χ d e g)
    {r : ℕ} (hr : r < K) : f r = g r := by
  let L : Submodule ℂ (Unit → ℂ) := ⊥
  have hh : Spans L (fun _ a => f a - g a) K := by
    intro v _ ψ hp d e hK
    change _ ∈ (⊥ : Submodule ℂ (Unit → ℂ))
    rw [Submodule.mem_bot]
    funext i
    simp only [project,mul_sub,sum_sub_distrib,Pi.zero_apply]
    exact sub_eq_zero.mpr (h v ψ hp d e hK)
  have hz : (fun _ : Unit => f r-g r) ∈ (⊥ : Submodule ℂ (Unit → ℂ)) :=
    span L _ hh hr
  rw [Submodule.mem_bot] at hz
  exact sub_eq_zero.mp (congrFun hz ())
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VLog
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v K d e l m : ℕ}
theorem flip_dilation (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) :
    dilation d e l m * dilation e d m l = (d*e)^3 := by
  unfold dilation
  calc
    _ = d^2 * e^2 * (l*(d/l)) * (m*(e/m)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hl),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)];ring
theorem flip_log [NeZero v] (hl : l ∈ d.divisors) (hm : m ∈ e.divisors)
    (hK : K=d*(v*e)) (x : ℝ) :
    3*Real.log v-(x-Real.log (dilation d e l m)) =
      3*Real.log K-x-Real.log (dilation e d m l) := by
  have h₁ := dilation_pos hl hm
  have h₂ := dilation_pos hm hl
  have hd := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl).2
  have he := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2
  have hv := NeZero.pos v
  have hh := congrArg (fun n : ℕ => Real.log n) (flip_dilation hl hm)
  simp only [Nat.cast_mul,Nat.cast_pow] at hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at hh
  rw [hK,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  push_cast at hh
  linarith only [hh]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VRad
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def rad (n : ℕ) : ℂ := Real.sqrt n
theorem rad_ne {n : ℕ} (hn : 0 < n) : rad n ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ))).ne'
theorem rad_mul (n m : ℕ) : rad (n*m) = rad n * rad m := by
  rw [rad,rad,rad,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),ofReal_mul]
theorem rad_sq (n : ℕ) : rad n ^ 2 = n := by
  rw [rad,← ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),ofReal_natCast]
theorem rad_square (n : ℕ) : rad (n^2) = n := by rw [sq,rad_mul,← sq,rad_sq]
theorem raw_eq {n : ℕ} (hn : 0 < n) : raw n = (rad n)⁻¹ := by
  have h : 0 < (n:ℝ) := by positivity
  rw [raw,rad,Real.sqrt_eq_rpow,Real.rpow_def_of_pos h,ofReal_exp,← exp_neg]
  push_cast
  congr 1
  ring
variable {d e m l : ℕ}
theorem paid (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) :
    (d:ℂ) * (↑(e/m):ℂ) * raw (dilation d e l m) = rad e / (rad l * rad m) := by
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_divisors.mp hl).2
  have he := rad_ne (Nat.pos_of_ne_zero (quotient_ne hm))
  have hl' := rad_ne (Nat.pos_of_mem_divisors hl)
  have hm' := rad_ne (Nat.pos_of_mem_divisors hm)
  have hh : rad e = rad m * rad (e/m) := by
    rw [← rad_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
  rw [raw_eq (dilation_pos hl hm),dilation,rad_mul,rad_mul,rad_square,hh,
    ← rad_sq (e/m)]
  field_simp
theorem flip_factor {v : ℕ} (χ : DirichletCharacter ℂ v) (d e l m : ℕ) :
    factor χ⁻¹ e d m l = factor χ d e l m := by
  rw [factor,factor,inv_inv,symm (e/m)]
  ring
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VReflect
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v K d e l m : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
def multiplier := data.ξ (-1) * (Delta.unitRoot (Adjoint.parity χ) * χ (-1))
def shift (K : ℕ) (x : ℝ) := 3 * Real.log K - x
theorem root (hp : χ.IsPrimitive) (h : base ∣ v) :
    Zag.omega χ (Sym.through h) data.ξ =
    data.ξ (-1) * Delta.unitRoot (Adjoint.parity χ) * Rankin.gauss χ ^ 3 / rad v ^ 3 := by
  have hl : data.ξ.changeLevel (Sym.through h) (-1) = data.ξ (-1) := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' data.ξ (Sym.through h)
      (show IsCoprime (-1:ℤ) (v:ℤ) from ⟨-1,0,by ring⟩)
  have he : rad v = (v:ℂ)^(1/2:ℂ) := by
    rw [rad,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ v)]
    push_cast
    rfl
  have hv := rad_ne (NeZero.pos v)
  rw [Quartic.Select.scaled _ _ hp,Delta.scalar,hl,← he,← rad_sq v]
  field_simp
theorem scalar (hp : χ.IsPrimitive) (h : base ∣ v)
    (hd : d ≠ 0) (he : e ≠ 0) (hK : K = d*(v*e)) :
    Rankin.gauss χ⁻¹ * rad e * Zag.omega χ (Sym.through h) data.ξ =
      multiplier χ * (e:ℂ) * Rankin.gauss χ / rad K * (Rankin.gauss χ * rad d) := by
  have hv' := rad_ne (NeZero.pos v)
  have hd' := rad_ne (Nat.pos_of_ne_zero hd)
  have he' := rad_ne (Nat.pos_of_ne_zero he)
  have hh := Rankin.gauss_product χ hp
  rw [← rad_sq v] at hh
  rw [root χ hp h,multiplier,hK,rad_mul,rad_mul,← rad_sq e]
  field_simp
  linear_combination (data.ξ (-1)*Delta.unitRoot (Adjoint.parity χ)*Rankin.gauss χ^2) * hh
theorem reflect_packet (hp : χ.IsPrimitive) (h : base ∣ v) (hK : K=d*(v*e))
    (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) (x t : ℝ) :
    Rankin.gauss χ⁻¹ * packet χ (fun _ => 1) d e l m x t =
      multiplier χ * (e:ℂ) * Rankin.gauss χ / rad K *
        (Rankin.gauss χ * packet χ⁻¹ (transform (Sym.arch2 χ)) e d m l (shift K x) (-t)) := by
  have hw := Sym.formula χ hp h (x-Real.log (dilation d e l m)) t
  rw [flip_log hl hm hK] at hw
  have hs := scalar χ hp h (Nat.mem_divisors.mp hl).2 (Nat.mem_divisors.mp hm).2 hK
  rw [packet,packet,hw,shift,flip_factor,
    mul_right_comm _ (factor χ d e l m) (raw _),paid hl hm,
    mul_right_comm _ (factor χ d e l m) (raw _),paid hm hl, mul_comm (rad m) (rad l)]
  linear_combination
    (factor χ d e l m *
      sumAt (transform (Sym.arch2 χ)) (Sym.mark χ⁻¹ (Sym.coeff 2))
        (3*Real.log K-x-Real.log (dilation e d m l)) (-t) /
      (rad l*rad m)) * hs
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VFinite
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def fourier (K : ℕ) (f : ℕ → ℂ) (r : ℕ) :=
  (rad K)⁻¹ * ∑ a ∈ range K, phase K r a * f a
variable {v d e K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
theorem project_fourier (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e))
    (hp : χ.IsPrimitive) (F : ℕ → ℂ) :
    project χ d e (fourier K F) =
      (e:ℂ) * Rankin.gauss χ / rad K * project χ⁻¹ e d F := by
  have : NeZero e := ⟨he⟩
  have hh (a r : ℕ) :
      χ r * ((rad K)⁻¹ * (phase K (d*r) a * F a)) =
      (rad K)⁻¹ * ((χ r * phase (v*e) a r) * F a) := by
    rw [phase_scale hd hK,phase_comm]
    ring
  simp only [project,fourier,mul_sum,hh]
  rw [sum_comm]
  simp_rw [← mul_sum,← sum_mul]
  change (rad K)⁻¹ * (∑ a ∈ range K, bigGauss χ e a * F a) = _
  rw [mul_sum,mul_sum]
  simp_rw [bigGauss_eval χ hp,ite_mul,zero_mul,mul_ite,mul_zero]
  rw [← sum_filter,restrict_sum (Nat.pos_of_ne_zero he)
    (show K=e*(v*d) by rw [hK];ring)]
  exact sum_congr rfl fun a _ => by rw [Nat.mul_div_cancel_left _ (NeZero.pos e)];ring
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VIntertwine
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v d e K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
theorem intertwine (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e))
    (hp : χ.IsPrimitive) (h : base ∣ v) (x t : ℝ) :
    project χ d e (test (fun _ => 1) K x t) =
    multiplier χ * project χ d e (fourier K
      (test (transform (Sym.arch2 χ)) K (shift K x) (-t))) := by
  have hF : Strip (transform (Sym.arch2 χ)) :=
    strip_transform _ (Adjoint.params_bound data.k _)
  rw [test_eval χ one_strip hd he hK hp,project_fourier χ hd he hK hp,
    test_eval χ⁻¹ hF he hd (by rw [hK]; ring) hp.inv,inv_inv,sum_comm]
  have hh (l m : ℕ) (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) :=
    reflect_packet χ hp h hK hl hm x t
  simp only [mul_sum]
  refine sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
  exact (hh l m hl hm).trans (by ring)
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSign
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def opposite (K a : ℕ) := if a = 0 then 0 else K-a
theorem opposite_lt {K a : ℕ} (ha : a < K) : opposite K a < K := by
  unfold opposite
  split <;> omega
theorem opposite_twice {K a : ℕ} (ha : a < K) : opposite K (opposite K a) = a := by
  unfold opposite
  split_ifs <;> omega
theorem opposite_scale {d : ℕ} (hd : d ≠ 0) (K a : ℕ) :
    opposite (d*K) (d*a) = d * opposite K a := by
  simp [opposite,hd,Nat.mul_sub,mul_ite]
theorem opposite_mod (v e : ℕ) {r : ℕ} (hr : r < v*e) :
    (opposite (v*e) r : ZMod v) = - (r:ZMod v) := by
  unfold opposite
  split
  next h => simp [h]
  rw [Nat.cast_sub hr.le,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_sub]
variable {v d e K : ℕ} (χ : DirichletCharacter ℂ v)
theorem project_opposite (hd : d ≠ 0) (hK : K=d*(v*e)) (F : ℕ → ℂ) :
    project χ d e (fun r => F (opposite K r)) = χ (-1) * project χ d e F := by
  rw [project,project,mul_sum]
  symm
  refine sum_bij (fun r _ => opposite (v*e) r)
    (fun _ h => mem_range.mpr (opposite_lt (mem_range.mp h))) ?_ ?_ ?_
  · intro a ha b hb h
    simpa only [opposite_twice (mem_range.mp ha),opposite_twice (mem_range.mp hb)] using
      congrArg (opposite (v*e)) h
  · intro a ha
    exact ⟨_,mem_range.mpr (opposite_lt (mem_range.mp ha)),opposite_twice (mem_range.mp ha)⟩
  intro a ha
  rw [hK,opposite_scale hd,opposite_twice (mem_range.mp ha),opposite_mod _ _ (mem_range.mp ha),
    ← mul_assoc,← map_mul,neg_one_mul]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSum
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def parity (K : ℕ) (F G : ℕ → ℂ) (r : ℕ) :=
  (F r + F (opposite K r))/2 - I * (G r - G (opposite K r))/2
theorem parity_project {v d e K : ℕ} (χ : DirichletCharacter ℂ v) (hd : d ≠ 0)
    (hK : K=d*(v*e)) (F G : ℕ → ℂ) :
    project χ d e (parity K F G) =
      (Delta.unitRoot (Adjoint.parity χ) * χ (-1)) * project χ d e (if χ.Even then F else G) := by
  have he : project χ d e (parity K F G) =
      (project χ d e F + project χ d e (fun r => F (opposite K r)))/2 -
        I*(project χ d e G - project χ d e (fun r => G (opposite K r)))/2 := by
    rw [project,project,project,project,project,← sum_add_distrib,← sum_sub_distrib,mul_sum,
      sum_div,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [parity];ring
  rw [he,project_opposite χ hd hK,project_opposite χ hd hK]
  rcases χ.even_or_odd with h|h
  · rw [ite_eq_left h,show χ (-1) = 1 from h]
    simp [Delta.unitRoot,Adjoint.parity,h]
  rw [ite_eq_right h.not_even,show χ (-1) = -1 from h]
  simp [Delta.unitRoot,Adjoint.parity,h.not_even]
  ring
def arch (p : Bool) := Adjoint.params data.k (!p)
def dual (K : ℕ) (x t : ℝ) (p : Bool) :=
  fourier K (test (transform (arch p)) K (shift K x) (-t))
def answer (K : ℕ) (x t : ℝ) (r : ℕ) :=
  data.ξ (-1) * parity K (dual K x t false) (dual K x t true) r
theorem component {v d e K : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
    (hp : χ.IsPrimitive) (h : base ∣ v) (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e))
    (x t : ℝ) :
    project χ d e (test (fun _ => 1) K x t) = project χ d e (answer K x t) := by
  have hs (F : ℕ → ℂ) : project χ d e (fun r => data.ξ (-1)*F r) =
      data.ξ (-1)*project χ d e F := by
    rw [project,project,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold answer
  rw [hs,parity_project χ hd hK,intertwine χ hd he hK hp h,multiplier,mul_assoc]
  by_cases ha : χ.Even <;> simp [Sym.arch2,ha,dual,arch,Adjoint.parity]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VReversal
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a r : ℕ}
theorem sum_opposite (K : ℕ) (F : ℕ → ℂ) :
    (∑ a ∈ range K, F (opposite K a)) = ∑ a ∈ range K, F a := by
  refine sum_bij (fun a _ => opposite K a)
    (fun _ h => mem_range.mpr (opposite_lt (mem_range.mp h))) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [opposite_twice (mem_range.mp ha),opposite_twice (mem_range.mp hb)] using
      congrArg (opposite K) h
  intro a ha
  exact ⟨_,mem_range.mpr (opposite_lt (mem_range.mp ha)),opposite_twice (mem_range.mp ha)⟩
theorem phase_opposite [NeZero K] (ha : a < K) (hr : r < K) :
    phase K (opposite K r) (opposite K a) = phase K r a := by
  have h (v : ℕ) (h : v < K) : (opposite K v : ZMod K) = - (v:ZMod K) := by
    simpa using opposite_mod K 1 (r:=v) (by simpa)
  rw [phase_std,phase_std,h _ ha,h _ hr,neg_mul_neg]
def reverseAt (K : ℕ) (F : ℕ → ℂ) (r : ℕ) := F (opposite K r)
theorem reverse_fourier [NeZero K] (F : ℕ → ℂ) (hr : r < K) :
    fourier K F (opposite K r) = fourier K (reverseAt K F) r := by
  rw [fourier,fourier,← sum_opposite K (fun a => phase K (opposite K r) a * F a)]
  exact congrArg ((rad K)⁻¹ * ·) (sum_congr rfl fun a ha => by
    rw [phase_opposite (mem_range.mp ha) hr];rfl)
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VUnitary
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K : ℕ} [NeZero K]
theorem phase_sum (a b : ℕ) :
    (∑ r ∈ range K, conj (phase K r a) * phase K r b) =
      if a ≡ b [MOD K] then (K:ℂ) else 0 := by
  have hh (r : ℕ) : conj (phase K r a) * phase K r b =
      ZMod.stdAddChar (((b:ZMod K)-(a:ZMod K))*(r:ZMod K)) := by
    rw [phase_std,phase_std,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hh]
  rw [Sieve.nat_mod_sum (fun r : ZMod K => ZMod.stdAddChar (((b:ZMod K)-(a:ZMod K))*r))]
  split
  next he =>
    have hb : (b:ZMod K) = a := (ZMod.natCast_eq_natCast_iff a b K).mpr he |>.symm
    simp [hb]
  next he =>
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar K (show
      (b:ZMod K)-(a:ZMod K) ≠ 0 from sub_ne_zero.mpr (Ne.symm (mt (ZMod.natCast_eq_natCast_iff a b K).mp he))))
def innerF (K : ℕ) (f g : ℕ → ℂ) :=
  ∑ a ∈ range K, conj (f a) * g a
omit [NeZero K] in
theorem normalized (f g : ℕ → ℂ) (r : ℕ) :
    conj (fourier K f r) * fourier K g r =
    (K:ℂ)⁻¹ * ∑ a ∈ range K, ∑ b ∈ range K,
      conj (phase K r a) * phase K r b * (conj (f a)*g b) := by
  have hr : conj (rad K) = rad K := conj_ofReal _
  rw [fourier,fourier,map_mul,map_inv₀,hr,mul_mul_mul_comm,
    ← mul_inv,← sq,rad_sq,map_sum,sum_mul_sum]
  congr 1
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [map_mul];ring
theorem parseval (f g : ℕ → ℂ) :
    innerF K (fourier K f) (fourier K g) = innerF K f g := by
  simp only [innerF,normalized]
  rw [← mul_sum,sum_comm]
  have hk : (K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  apply mul_left_cancel₀ hk
  rw [mul_inv_cancel_left₀ hk,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  simp_rw [← sum_mul,phase_sum]
  rw [sum_eq_single a]
  · rw [ite_eq_left (Nat.ModEq.refl a)]
  · intro b hb h
    have hn : ¬a ≡ b [MOD K] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)]
      exact Ne.symm h
    rw [ite_eq_right hn,zero_mul]
  exact fun h => (h ha).elim
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VBalance
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K : ℕ} (F G H J : ℕ → ℂ)
theorem fourier_parity [NeZero K] {r : ℕ} (hr : r < K) :
    parity K (fourier K F) (fourier K G) r = fourier K (parity K F G) r := by
  rw [parity,reverse_fourier F hr,reverse_fourier G hr]
  simp only [fourier,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [reverseAt,reverseAt,parity]
  ring
def balanced (K : ℕ) :=
  (innerF K F H + innerF K F (reverseAt K H) +
    innerF K G J - innerF K G (reverseAt K J))/2
theorem inner_parity (K : ℕ) :
    innerF K (parity K F G) (parity K H J) = balanced F G H J K := by
  let B (a : ℕ) := conj (F a)*H a + conj (F a)*H (opposite K a) +
    conj (G a)*J a - conj (G a)*J (opposite K a)
  let C (a : ℕ) := conj (parity K F G a)*parity K H J a
  have hh : (∑ a ∈ range K, (C a + C (opposite K a))) =
      ∑ a ∈ range K, (B a + B (opposite K a))/2 := by
    refine sum_congr rfl fun a ha => ?_
    simp only [B,C,parity,opposite_twice (mem_range.mp ha),map_div₀,map_sub,map_add,
      map_mul,map_ofNat,conj_I]
    ring_nf
    simp [I_sq]
    <;> ring
  simp only [sum_add_distrib,← sum_div,sum_opposite] at hh
  have hb : balanced F G H J K = (∑ a ∈ range K, B a)/2 := by
    simp only [B,balanced,innerF,reverseAt,sum_sub_distrib,sum_add_distrib]
  rw [hb]
  change (∑ a ∈ range K, C a) = _
  linear_combination hh/2
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.Support
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Voronoi
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K v h r a d e : ℕ}
lemma square_coprime {b u z : ℕ} (hz : Squarefree z) (hu : z.Coprime u)
    (h : b^2 ∣ u*z) : z.Coprime b := by
  by_contra hn
  obtain ⟨p,hp,hd,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hw := (hu.of_dvd_left hd).pow_left 2
  have hh := hw.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd hb 2).trans h)
  rw [sq] at hh
  exact hp.ne_one (Nat.isUnit_iff.mp (hz p hh))
lemma passing {l : ℕ} (χ' : DirichletCharacter ℂ v) (hb : base^2 ∣ d*(v*e))
    (hm : m ∈ e.divisors) (hc : N.Coprime base) (h : piece χ' d e l m N ≠ 0) :
    d.Coprime base ∧ e.Coprime base := by
  have ht : dilation d e l m ∣ N := by
    by_contra ha
    exact h (by simp [piece,ha])
  have ht' := hc.of_dvd_left ((dvd_mul_right _ _).trans (show d^2*(e/m)*l ∣ N from ht))
  have hd : d.Coprime base := ht'.of_dvd_left
    ((dvd_pow_self d (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have he : (e/m).Coprime base := ht'.of_dvd_left (dvd_mul_left _ _)
  have hs : Squarefree m := by
    by_contra hw
    exact h (by simp [piece,factor,Quartic.Select.mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hw])
  have hv : m.Coprime v := by
    by_contra hw
    have hc' := MulChar.map_nonunit χ'⁻¹ (mt (ZMod.isUnit_iff_coprime m v).mp hw)
    exact h (by simp [piece,factor,hc'])
  have hz := (hd.symm.pow_left 2).dvd_of_dvd_mul_left hb
  have hm' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  have hw : base^2 ∣ v*m := (he.symm.pow_left 2).dvd_of_dvd_mul_right (by rw [mul_assoc,hm'];exact hz)
  exact ⟨hd,hm' ▸ (square_coprime hs hv hw).mul_left he⟩
lemma clean_level (hb : base^2 ∣ d*(v*e)) (hd : d.Coprime base) (he : e.Coprime base) :
    base ∣ v :=
  he.symm.dvd_of_dvd_mul_right (hd.symm.dvd_of_dvd_mul_left
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hb))
lemma purify {l : ℕ} (χ' : DirichletCharacter ℂ v) (hb : base^2 ∣ d*(v*e))
    (hl : l ∈ d.divisors) (hm : m ∈ e.divisors) :
    (if N.Coprime base then piece χ' d e l m N else 0) =
      if d.Coprime base ∧ e.Coprime base then piece χ' d e l m N else 0 := by
  by_cases h : d.Coprime base ∧ e.Coprime base
  · rw [ite_eq_left h]
    by_cases hc : N.Coprime base
    · rw [ite_eq_left hc]
    rw [ite_eq_right hc]
    symm
    by_cases ht : dilation d e l m ∣ N
    · have hv := clean_level hb h.1 h.2
      have hz : (dilation d e l m).Coprime base :=
        ((h.1.pow_left 2).mul_left (h.2.of_dvd_left (Nat.div_dvd_of_dvd
          (Nat.dvd_of_mem_divisors hm)))).mul_left (h.1.of_dvd_left (Nat.dvd_of_mem_divisors hl))
      have hw : ¬(N/dilation d e l m).Coprime v := fun h' =>
        hc (by simpa only [Nat.mul_div_cancel' ht] using hz.mul_left (h'.of_dvd_right hv))
      simp [piece,pure,ht,MulChar.map_nonunit χ' (mt (ZMod.isUnit_iff_coprime _ _).mp hw)]
    simp [piece,ht]
  rw [ite_eq_right h]
  split
  · next hc => exact by_contra fun hn => h (passing χ' hb hm hc hn)
  rfl
end GLPrime.Eisen.Higher.Voronoi
end
end

-- Vector.Clean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Voronoi
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K v h r a d e : ℕ}
def cleanAtom (K n r : ℕ) := if n.Coprime base then atom K n r else 0
def cleanTest (F : ℂ → ℂ) (K : ℕ) (x t : ℝ) (r : ℕ) :=
  ∑' n, cleanAtom K n r * sample F x t n
lemma clean_sum {F : ℂ → ℂ} (hF : Strip F) (hr : r < K) (x t : ℝ) :
    Summable (fun n => cleanAtom K n r * sample F x t n) := by
  refine Summable.of_norm_bounded (test_sum hF hr x t).norm fun n => ?_
  simp only [cleanAtom]
  split
  · exact le_rfl
  simp only [zero_mul,norm_zero,norm_nonneg]
variable [NeZero v] (χ' : DirichletCharacter ℂ v)
lemma project_clean_atom (hp : χ'.IsPrimitive) (hk : base^2 ∣ K)
    (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (n : ℕ) :
    project χ' d e (cleanAtom K n) =
      if d.Coprime base ∧ e.Coprime base then project χ' d e (atom K n) else 0 := by
  have hh : project χ' d e (cleanAtom K n) =
      if n.Coprime base then project χ' d e (atom K n) else 0 := by
    by_cases h : n.Coprime base <;> simp [h,project,cleanAtom]
  rw [hh,project_atom χ' hd he hK hp]
  rw [hK] at hk
  have h (p : Prop) [Decidable p] :
      (if p then Rankin.gauss χ'⁻¹ * ∑ m ∈ e.divisors, ∑ l ∈ d.divisors, piece χ' d e l m n else 0) =
        Rankin.gauss χ'⁻¹ * ∑ m ∈ e.divisors, ∑ l ∈ d.divisors,
          if p then piece χ' d e l m n else 0 := by by_cases u : p <;> simp [u]
  rw [h,h]
  refine congrArg (_ * ·) (sum_congr rfl fun _ hm => sum_congr rfl fun _ hl => ?_)
  exact purify χ' hk hl hm
lemma projection {F : ℂ → ℂ} (hF : Strip F) (hp : χ'.IsPrimitive) (hk : base^2 ∣ K)
    (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (x t : ℝ) :
    project χ' d e (cleanTest F K x t) =
      if d.Coprime base ∧ e.Coprime base then project χ' d e (test F K x t) else 0 := by
  have h (r : ℕ) (hr : r ∈ range (v*e)) : d*r < K := by
    rw [hK]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hr) (Nat.pos_of_ne_zero hd)
  have ha := (hasSum_sum (s:=range (v*e)) fun r hr =>
    ((clean_sum hF (h r hr) x t).hasSum.mul_left (χ' r))).tsum_eq
  have hb := (hasSum_sum (s:=range (v*e)) fun r hr =>
    ((test_sum hF (h r hr) x t).hasSum.mul_left (χ' r))).tsum_eq
  unfold project cleanTest test
  rw [← ha,← hb]
  have hh (n : ℕ) := congrArg (· * sample F x t n) (project_clean_atom χ' hp hk hd he hK n)
  by_cases hc : d.Coprime base ∧ e.Coprime base
  · rw [ite_eq_left hc]
    exact tsum_congr fun n => by simpa only [project,sum_mul,mul_assoc,ite_eq_left hc] using hh n
  rw [ite_eq_right hc]
  exact (tsum_congr (g:=fun _ => (0:ℂ)) fun n => by
    simpa only [project,sum_mul,mul_assoc,ite_eq_right hc,zero_mul] using hh n).trans tsum_zero
end GLPrime.Eisen.Higher.Voronoi
end
end

-- Vector.Transform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Voronoi
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K v h r a d e : ℕ}
def dualTest (K : ℕ) (x t : ℝ) (p : Bool) :=
  cleanTest (transform (arch p)) K (shift K x) (-t)
theorem arch_strip (p : Bool) : Strip (transform (arch p)) :=
  strip_transform _ (Adjoint.params_bound data.k _)
def dualClean (K : ℕ) (x t : ℝ) (p : Bool) := fourier K (dualTest K x t p)
def response (K : ℕ) (x t : ℝ) (r : ℕ) :=
  data.ξ (-1) * parity K (dualClean K x t false) (dualClean K x t true) r
lemma response_project [NeZero v] (χ' : DirichletCharacter ℂ v) (hp : χ'.IsPrimitive)
    (hk : base^2 ∣ K) (hd : d ≠ 0) (he : e ≠ 0) (hK : K=d*(v*e)) (x t : ℝ) :
    project χ' d e (response K x t) =
      if d.Coprime base ∧ e.Coprime base then project χ' d e (answer K x t) else 0 := by
  have hs (F : ℕ → ℂ) : project χ' d e (fun r => data.ξ (-1)*F r) =
      data.ξ (-1)*project χ' d e F := by
    rw [project,project,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hK' : K=e*(v*d) := by rw [hK];ring
  have hj (p : Bool) : project χ' d e (dualClean K x t p) =
      if d.Coprime base ∧ e.Coprime base then project χ' d e (dual K x t p) else 0 := by
    rw [dualClean,dual,dualTest,project_fourier χ' hd he hK hp,project_fourier χ' hd he hK hp,
      projection χ'⁻¹ (arch_strip p) hp.inv hk he hd hK']
    by_cases h : e.Coprime base ∧ d.Coprime base
    · rw [ite_eq_left h,ite_eq_left h.symm]
    rw [ite_eq_right h,ite_eq_right (mt And.symm h),mul_zero]
  unfold response answer
  rw [hs,hs,parity_project χ' hd hK,parity_project χ' hd hK]
  by_cases ha : χ'.Even <;> simp [ha,hj]
theorem clean_summation [NeZero K] (hk : base^2 ∣ K) (hr : r < K) (x t : ℝ) :
    cleanTest (fun _ => 1) K x t r = response K x t r := by
  refine separate _ _ ?_ hr
  intro v _ χ hp d e hK
  have h := mul_ne_zero_iff.mp (hK.symm.trans_ne (NeZero.ne K))
  have hd := h.1
  have he := (mul_ne_zero_iff.mp h.2).2
  rw [projection χ one_strip hp hk hd he hK,response_project χ hp hk hd he hK]
  split
  · next hu =>
      rw [hK] at hk
      exact component χ hp (clean_level hk hu.1 hu.2) hd he hK x t
  rfl
theorem form [NeZero K] (hk : base^2 ∣ K) (hr : r < K) (x t : ℝ) :
    cleanTest (fun _ => 1) K x t r =
      data.ξ (-1) * fourier K (parity K (dualTest K x t false) (dualTest K x t true)) r := by
  rw [clean_summation hk hr,response,← fourier_parity _ _ hr]
  rfl
end GLPrime.Eisen.Higher.Voronoi
end
end

-- Vector.VPair
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
lemma scalar_cancel (x y : ℂ) : conj (data.ξ (-1)*x) * (data.ξ (-1)*y) = conj x*y := by
  have hh : ‖data.ξ (-1)‖ = 1 := data.ξ.unit_norm_eq_one isUnit_one.neg.unit
  rw [map_mul,mul_mul_mul_comm,conj_mul',hh,ofReal_one,one_pow,one_mul]
theorem pair {K : ℕ} [NeZero K] (hk : base^2 ∣ K) (x t y u : ℝ) :
    innerF K (cleanTest (fun _ => 1) K x t) (cleanTest (fun _ => 1) K y u) =
    balanced (dualTest K x t false) (dualTest K x t true)
      (dualTest K y u false) (dualTest K y u true) K := by
  conv_rhs => rw [← inner_parity,← parseval]
  exact sum_congr rfl fun r hr => by
    rw [form hk (mem_range.mp hr) x t,form hk (mem_range.mp hr) y u,scalar_cancel]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VRows
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {d a q K : ℕ} {F : ℂ → ℂ}
def active (d n : ℕ) := if (d^2*n).Coprime base then A d n else 0
def row (d : ℕ) (F : ℂ → ℂ) (x t : ℝ) (n : ℕ) :=
  active d n * sample F (x-Real.log (d^2 : ℕ)) t n
theorem row_sum (hF : Strip F) (hd : 0 < d) (hK : K=d*q)
    (ha : a ∈ units q) (x t : ℝ) :
    HasSum (fun n => row d F x t n * phase q n (rep q a)) (cleanTest F K x t (d*a)) := by
  have hr := Nat.mul_lt_mul_of_pos_left (mem_units.mp ha).1 hd
  rw [← hK] at hr
  have hz : 0 < d^2 := by positivity
  have hin : Function.Injective (fun n => d^2*n) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hz he
  have ht := (clean_sum hF hr x t).hasSum
  have hu := (hin.hasSum_iff (f:=fun N => cleanAtom K N (d*a) * sample F x t N) (fun n hn => by
    have hz' : ¬ d^2 ∣ n := fun ⟨b,hb⟩ => hn ⟨b,hb.symm⟩
    simp [cleanAtom,atom_eq hd.ne' hK (mem_units.mp ha).2,cell,hz'])).mpr ht
  refine hu.congr_fun fun n => ?_
  rw [Function.comp_apply,cleanAtom,atom_eq hd.ne' hK (mem_units.mp ha).2,cell,
    ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hz,row]
  by_cases ha' : (d^2*n).Coprime base
  swap
  · simp [active,ha']
  rw [active,ite_eq_left ha',ite_eq_left ha']
  by_cases hn : n=0
  · simp [hn,A_zero]
  rw [Quartic.sample_mul hz (Nat.pos_of_ne_zero hn), raw_eq hz,rad_square]
  have hc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VOppositeRows
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {q a K d : ℕ} {F : ℂ → ℂ}
theorem opposite_cast (ha : a < q) : (opposite q a : ZMod q) = - (a:ZMod q) := by
  simpa using opposite_mod q 1 (r:=a) (by simpa)
theorem opposite_units (ha : a ∈ units q) : opposite q a ∈ units q := by
  obtain ⟨hl,h⟩ := mem_units.mp ha
  rw [mem_units,← ZMod.isUnit_iff_coprime,opposite_cast hl]
  exact ⟨opposite_lt hl,((ZMod.isUnit_iff_coprime a q).mpr h).neg⟩
theorem phase_rep_reverse [NeZero q] (ha : a ∈ units q) (n : ℕ) :
    phase q n (rep q (opposite q a)) = conj (phase q n (rep q a)) := by
  have hh : (-(a:ZMod q))⁻¹ = - (a:ZMod q)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [neg_mul_neg]
    exact ZMod.coe_mul_inv_eq_one _ (mem_units.mp ha).2
  rw [phase_std,rep_nat,opposite_cast (mem_units.mp ha).1,hh,
    phase_std,rep_nat,mul_neg,AddChar.map_neg_eq_conj]
def rev (neg : Bool) (z : ℂ) := if neg then conj z else z
def atSign (neg : Bool) (K : ℕ) (f : ℕ → ℂ) :=
  if neg then reverseAt K f else f
theorem signed_row_sum (neg : Bool) (hF : Strip F) (hd : 0 < d) (hK : K=d*q)
    (ha : a ∈ units q) (x t : ℝ) :
    HasSum (fun n => row d F x t n * rev neg (phase q n (rep q a)))
      (atSign neg K (cleanTest F K x t) (d*a)) := by
  cases neg
  · exact row_sum hF hd hK ha x t
  haveI : NeZero q := ⟨((Nat.zero_le a).trans_lt (mem_units.mp ha).1).ne'⟩
  rw [atSign,if_pos rfl,reverseAt, hK,opposite_scale hd.ne']
  exact (row_sum hF hd rfl (opposite_units ha) x t).congr_fun fun n => by
    rw [phase_rep_reverse ha]; rfl
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VFiniteRows
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {q : ℕ}
theorem all_orbits (hq : q ≠ 0) (f : ℕ → ℂ) :
    (∑ r ∈ range q, f r) = ∑ d ∈ q.divisors, ∑ a ∈ units (q/d), f (d*a) := by
  trans ∑ d ∈ q.divisors, ∑ r ∈ range q, if r.gcd q = d then f r else 0
  · rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp [Nat.mem_divisors,hq,Nat.gcd_dvd_right]
  refine sum_congr rfl fun d hd => ?_
  simpa only [one_mul,units,sum_filter] using one_orbit hd 1 f
theorem rep_sum [NeZero q] (f : ℕ → ℂ) :
    (∑ r ∈ units q, f (rep q r)) = ∑ r ∈ units q, f r := by
  refine sum_bij (fun r _ => rep q r) (fun _ h => rep_units h) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [rep_rep ha,rep_rep hb] using congrArg (rep q) h
  intro r h
  exact ⟨_,rep_units h,rep_rep h⟩
def congruent (neg : Bool) (q m n : ℕ) : Prop :=
  if neg then q ∣ m+n else m ≡ n [MOD q]
def biPhase (neg : Bool) (q m n a : ℕ) :=
  conj (phase q m a) * rev neg (phase q n a)
theorem signed_phase [NeZero q] (neg : Bool) (m n : ℕ) :
    (∑ a ∈ range q, biPhase neg q m n a) =
      if congruent neg q m n then (q:ℂ) else 0 := by
  cases neg
  · simpa only [biPhase,rev,congruent,Bool.false_eq_true,ite_false,phase_comm q m,
      phase_comm q n] using phase_sum (K:=q) m n
  have hh (a : ℕ) : biPhase true q m n a = conj (phase q a (m+n)) * phase q a 0 := by
    simp only [biPhase,rev,ite_true,phase_std,← map_mul,Nat.cast_zero,mul_zero,
      AddChar.map_zero_eq_one,mul_one,← AddChar.map_add_eq_mul,Nat.cast_add]
    rw [mul_add,mul_comm _ (m:ZMod q),mul_comm _ (n:ZMod q)]
  simp only [hh,phase_sum,congruent,ite_true,Nat.modEq_zero_iff_dvd]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VBlock
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {q d K : ℕ} {F G : ℂ → ℂ}
def ram (neg : Bool) (q m n : ℕ) :=
  ∑ a ∈ units q, biPhase neg q m n a
def rows (F G : ℂ → ℂ) (x t y u : ℝ) (d : ℕ) (p : ℕ × ℕ) :=
  conj (row d F x t p.1) * row d G y u p.2
def block (neg : Bool) (d q : ℕ) (F G : ℕ → ℂ) :=
  ∑ a ∈ units q, conj (F (d*a)) * atSign neg (d*q) G (d*a)
theorem hermitian_sum {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℕ × ℕ => conj (f p.1) * g p.2) (conj a * b) := by
  have h₁ : HasSum (fun n => conj (f n)) (conj a) := hf.map (conj : ℂ →+* ℂ) continuous_star
  have hs := summable_mul_of_summable_norm h₁.summable.norm hg.summable.norm
  exact h₁.mul hg hs
theorem block_sum (neg : Bool) (hF : Strip F) (hG : Strip G) (hd : 0 < d) (hK : K=d*q)
    [NeZero q] (x t y u : ℝ) :
    HasSum (fun p : ℕ × ℕ => rows F G x t y u d p * ram neg q p.1 p.2)
      (block neg d q (cleanTest F K x t) (cleanTest G K y u)) := by
  unfold block
  rw [← hK]
  have h (a : ℕ) (ha : a ∈ units q) :
      HasSum (fun p : ℕ × ℕ => rows F G x t y u d p * biPhase neg q p.1 p.2 (rep q a))
        (conj (cleanTest F K x t (d*a)) * atSign neg K (cleanTest G K y u) (d*a)) := by
    have h₁ := row_sum hF hd hK ha x t
    have h₂ := signed_row_sum neg hG hd hK ha y u
    refine (hermitian_sum h₁ h₂).congr_fun
      fun p => ?_
    rw [map_mul,rows,biPhase,mul_mul_mul_comm]
  refine (hasSum_sum h).congr_fun fun p => ?_
  rw [← mul_sum,rep_sum (biPhase neg q p.1 p.2)]
  rfl
theorem inner_blocks (neg : Bool) (hK : K ≠ 0) (F G : ℕ → ℂ) :
    innerF K F (atSign neg K G) = ∑ d ∈ K.divisors, block neg d (K/d) F G := by
  rw [innerF,all_orbits hK]
  refine sum_congr rfl fun d hd => ?_
  rw [block,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VDivide
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {q d h : ℕ} {F G : ℂ → ℂ}
theorem ram_sum (neg : Bool) [NeZero q] (m n : ℕ) :
    (∑ a ∈ q.divisors, ram neg (q/a) m n) =
      if congruent neg q m n then (q:ℂ) else 0 := by
  rw [← signed_phase, all_orbits (NeZero.ne q)]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  have hd := (Nat.pos_of_mem_divisors ha).ne'
  have he := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
  rw [biPhase,biPhase,phase_scale_right hd he,phase_scale_right hd he]
def matchRow (neg : Bool) (q : ℕ) (r : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :=
  if congruent neg q p.1 p.2 then r p else 0
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VCongruence
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {h : ℕ} {F G : ℂ → ℂ}
def energy (neg : Bool) (F G : ℂ → ℂ) (x t y u : ℝ) (K : ℕ) :=
  innerF K (cleanTest F K x t) (atSign neg K (cleanTest G K y u))
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VBoth
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Smooth.Smoothed
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K : ℕ} [NeZero K]
theorem pair_reverse (hk : base^2 ∣ K) (x t y u : ℝ) :
    energy true (fun _ => 1) (fun _ => 1) x t y u K =
    balanced (dualTest K x t false) (dualTest K x t true)
      (reverseAt K (dualTest K y u false)) (reverseAt K (dualTest K y u true)) K := by
  conv_rhs => rw [← inner_parity,← parseval]
  unfold energy innerF
  refine sum_congr rfl fun r hr => ?_
  have hl := mem_range.mp hr
  rw [atSign,ite_eq_left rfl,reverseAt,form hk hl x t,
    form hk (opposite_lt hl) y u,reverse_fourier _ hl,scalar_cancel]
  congr 1
omit [NeZero K] in
theorem reverse_twice (F G : ℕ → ℂ) :
    innerF K F (reverseAt K (reverseAt K G)) = innerF K F G := by
  refine sum_congr rfl fun a ha => ?_
  rw [reverseAt,reverseAt,opposite_twice (mem_range.mp ha)]
def reflected (p neg : Bool) (x t y u : ℝ) (K : ℕ) :=
  energy neg (transform (arch p)) (transform (arch p))
    (shift K x) (-t) (shift K y) (-u) K
theorem both (hk : base^2 ∣ K) (neg : Bool) (x t y u : ℝ) :
    energy neg (fun _ => 1) (fun _ => 1) x t y u K =
      (reflected false neg x t y u K + reflected false (!neg) x t y u K +
       reflected true neg x t y u K - reflected true (!neg) x t y u K)/2 := by
  cases neg
  · exact pair hk x t y u
  rw [pair_reverse hk,balanced,reverse_twice,reverse_twice]
  rfl
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Critical.WGap
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def gap (neg : Bool) (m n : ℕ) := if neg then m+n else m-n + (n-m)
def delta (neg : Bool) (s t : ℝ) :=
  if neg then Real.exp (-s) + Real.exp (-t) else |Real.exp (-s) - Real.exp (-t)|
theorem divides (neg : Bool) (q m n : ℕ) :
    congruent neg q m n ↔ q ∣ gap neg m n := by
  cases neg
  · simp only [congruent,gap,Bool.false_eq_true,ite_false]
    rcases le_total m n with h|h
    · rw [Nat.modEq_iff_dvd' h, Nat.sub_eq_zero_of_le h, zero_add]
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' h,Nat.sub_eq_zero_of_le h,add_zero]
  rfl
theorem gap_cast (m n : ℕ) : (↑(gap false m n) : ℝ) = |(m:ℝ)-n| := by
  simp only [gap,Bool.false_eq_true,ite_false]
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
theorem delta_eval (neg : Bool) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (z : ℝ) :
    delta neg (z-Real.log m) (z-Real.log n) = Real.exp (-z) * gap neg m n := by
  have ex (a : ℕ) (ha : a ≠ 0) :
      Real.exp (-(z-Real.log a)) = Real.exp (-z) * a := by
    rw [neg_sub,sub_eq_neg_add,Real.exp_add,Real.exp_log (by positivity)]
  cases neg
  · simp only [delta,ex m hm,ex n hn,Bool.false_eq_true,ite_false,← mul_sub,abs_mul,
      abs_of_pos (Real.exp_pos _),gap_cast]
  simp only [delta,gap,ex m hm,ex n hn,mul_add,ite_true,Nat.cast_add]
theorem gap_zero (m n : ℕ) : gap false m n = 0 ↔ m = n := by
  simp only [gap,Bool.false_eq_true,ite_false]
  omega
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WCell
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Joint := ℝ → ℝ → ℝ → ℂ
def complementary (neg : Bool) (W : Joint) : Joint := fun r s t =>
  if delta neg s t = 0 then 0 else W (Real.log (delta neg s t) - r) s t
def lengthAt (x : ℝ) (b c : ℕ) := x - 3 * (Real.log b + Real.log c)
def height (x : ℝ) (b c d : ℕ) := lengthAt x b c - Real.log (d^2 : ℕ)
def levelArg (t : ℝ) (b c d j : ℕ) :=
  Real.log b + 2*Real.log c + Real.log d + Real.log j - t
def cellAt (W : Joint) (x t : ℝ) (b c d j m n : ℕ) :=
  W (levelArg t b c d j) (height x b c d-Real.log m) (height x b c d-Real.log n)
theorem height_comm (x : ℝ) (b c d : ℕ) : height x c b d = height x b c d := by
  rw [height,lengthAt,add_comm (Real.log c)]
  rfl
theorem complement_arg {g j : ℕ} (hj : j ∈ g.divisors) (x t : ℝ) (b c d : ℕ) :
    Real.log (Real.exp (-height x b c d) * g) - levelArg (x-t) c b d (g/j) =
      levelArg t b c d j := by
  have hg : g ≠ 0 := (Nat.mem_divisors.mp hj).2
  have hm : Real.log g = Real.log j + Real.log (↑(g/j):ℝ) := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hj).ne')
      (Nat.cast_ne_zero.mpr (quotient_ne hj)),← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)]
  rw [Real.log_mul (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr hg),
    Real.log_exp,hm,levelArg,levelArg,height,lengthAt,Nat.cast_pow,Real.log_pow]
  push_cast
  ring
theorem complementary_cell (neg : Bool) (W : Joint) {m n j : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hj : j ∈ (gap neg m n).divisors) (x t : ℝ) (b c d : ℕ) :
    cellAt (complementary neg W) x (x-t) c b d (gap neg m n/j) m n =
      cellAt W x t b c d j m n := by
  have h : gap neg m n ≠ 0 := (Nat.mem_divisors.mp hj).2
  rw [cellAt,complementary,height_comm,delta_eval neg hm hn,
    ite_eq_right (mul_ne_zero (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr h)),
    complement_arg hj]
  rfl
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WSwitch
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Point := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def exchange (neg : Bool) : Point → Point
  | (b,c,d,j,m,n) => if j ∈ (gap neg m n).divisors then (c,b,d,gap neg m n/j,m,n)
                     else (b,c,d,j,m,n)
theorem complement_mem {j g : ℕ} (hj : j ∈ g.divisors) : g/j ∈ g.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hj),(Nat.mem_divisors.mp hj).2⟩
theorem complement_twice {j g : ℕ} (hj : j ∈ g.divisors) : g/(g/j) = j := by
  have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)
  conv_lhs => lhs; rw [← h]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (quotient_ne hj))
theorem exchange_twice (neg : Bool) : Function.Involutive (exchange neg) := by
  rintro ⟨b,c,d,j,m,n⟩
  by_cases h : j ∈ (gap neg m n).divisors
  · simp only [exchange,ite_eq_left h,ite_eq_left (complement_mem h),complement_twice h]
  simp only [exchange,ite_eq_right h]
def switch (neg : Bool) : Point ≃ Point := (exchange_twice neg).toPerm
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WEntry
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def coeff (d m : ℕ) := active d m * raw m
def amp (b c d m n : ℕ) :=
  (b:ℂ)⁻¹ * (c:ℂ)⁻¹ * (d:ℂ)⁻¹ * (conj (coeff d m) * coeff d n)
def entry (neg : Bool) (W : Joint) (x t : ℝ) : Point → ℂ
  | (b,c,d,j,m,n) => if j ≠ 0 ∧ j ∣ gap neg m n then
    amp b c d m n * cellAt W x t b c d j m n else 0
def off (neg : Bool) (W : Joint) (x t : ℝ) : Point → ℂ
  | (b,c,d,j,m,n) => if j ∈ (gap neg m n).divisors then
    amp b c d m n * cellAt W x t b c d j m n else 0
def diag (neg : Bool) (W : Joint) (x t : ℝ) : Point → ℂ
  | (b,c,d,j,m,n) => if j ≠ 0 ∧ gap neg m n = 0 then
    amp b c d m n * cellAt W x t b c d j m n else 0
theorem amp_comm (b c d m n : ℕ) : amp c b d m n = amp b c d m n := by
  rw [amp,amp,mul_comm (c:ℂ)⁻¹]
theorem amp_zero {b c d m n : ℕ} (h : m=0 ∨ n=0) : amp b c d m n = 0 := by
  rcases h with h|h <;> simp [amp,coeff,active,h,A_zero]
theorem entry_split (neg : Bool) (W : Joint) (x t : ℝ) (p : Point) :
    entry neg W x t p = diag neg W x t p + off neg W x t p := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  by_cases hg : gap neg m n = 0
  · simp [entry,diag,off,hg]
  by_cases hj : j = 0
  · simp [entry,diag,off,hj,hg,Nat.mem_divisors]
  simp [entry,diag,off,hj,hg,Nat.mem_divisors]
theorem complement_no_diag (neg : Bool) (W : Joint) (x t : ℝ) (p : Point) :
    diag neg (complementary neg W) x t p = 0 := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  rw [diag]
  split
  next h =>
    by_cases hz : m = 0 ∨ n = 0
    · rw [amp_zero hz,zero_mul]
    obtain ⟨hm,hn⟩ := not_or.mp hz
    rw [cellAt,complementary,delta_eval neg hm hn,h.2]
    simp
  rfl
theorem complement_off (neg : Bool) (W : Joint) (x t : ℝ) (p : Point) :
    off neg (complementary neg W) x (x-t) (switch neg p) = off neg W x t p := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  rw [show switch neg (b,c,d,j,m,n) = exchange neg (b,c,d,j,m,n) from rfl]
  by_cases h : j ∈ (gap neg m n).divisors
  · rw [exchange,ite_eq_left h,off,off,ite_eq_left h,ite_eq_left (complement_mem h),amp_comm]
    by_cases hz : m=0 ∨ n=0
    · rw [amp_zero hz,zero_mul,zero_mul]
    obtain ⟨hm,hn⟩ := not_or.mp hz
    rw [complementary_cell neg W hm hn h]
  rw [exchange,ite_eq_right h,off,off,ite_eq_right h,ite_eq_right h]
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WReflection
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def D (neg : Bool) (W : Joint) (x t : ℝ) := ∑' p, diag neg W x t p
variable {neg : Bool} {W : Joint} {x t : ℝ}
theorem diag_sum (h : Summable (entry neg W x t)) : Summable (diag neg W x t) := by
  let S : Set Point := {p | gap neg p.2.2.2.2.1 p.2.2.2.2.2 = 0}
  refine (h.indicator S).congr ?_
  rintro ⟨b,c,d,j,m,n⟩
  by_cases hg : gap neg m n = 0 <;> simp [S,Set.indicator,entry,diag,hg]
theorem off_sum (h : Summable (entry neg W x t)) : Summable (off neg W x t) := by
  refine (h.sub (diag_sum h)).congr fun p => ?_
  rw [entry_split,add_sub_cancel_left]
theorem switch_entry (neg : Bool) (W : Joint) (x t : ℝ) :
    entry neg (complementary neg W) x (x-t) ∘ switch neg = off neg W x t := by
  funext p
  rw [Function.comp_apply,entry_split,complement_no_diag,zero_add,complement_off]
theorem complement_sum (h : Summable (entry neg W x t)) :
    Summable (entry neg (complementary neg W) x (x-t)) := by
  rw [← (switch neg).summable_iff,switch_entry]
  exact off_sum h
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WLayer
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
abbrev Face := ℝ → ℝ → ℂ
abbrev Indices := ℕ × ℕ
def score (F : Face) (x : ℝ) (d : ℕ) (p : Indices) :=
  let z := x-Real.log (d^2 : ℕ)
  (conj (coeff d p.1) * coeff d p.2) * F (z-Real.log p.1) (z-Real.log p.2)
def cellSum (neg : Bool) (F : Face) (x : ℝ) (d q : ℕ) :=
  ∑' p : Indices, score F x d p * ram neg q p.1 p.2
def layer (neg : Bool) (F : Face) (x : ℝ) (K : ℕ) :=
  ∑ d ∈ K.divisors, cellSum neg F x d (K/d)
def Regular (F : Face) :=
  ∀ x : ℝ, ∀ d : ℕ, 0 < d → Summable (score F x d)
def beams (F G : ℂ → ℂ) (a t b u : ℝ) : Face :=
  fun s v => conj (kernel F (s+a) t) * kernel G (v+b) u
theorem score_beams (F G : ℂ → ℂ) (x a t b u : ℝ) (d : ℕ) :
    score (beams F G a t b u) x d = rows F G (x+a) t (x+b) u d := by
  funext p
  simp only [score,beams,coeff,rows,row,sample,map_mul]
  rw [show x+a-Real.log (↑(d^2):ℝ)-Real.log p.1 =
      x-Real.log (↑(d^2):ℝ)-Real.log p.1+a by ring,
      show x+b-Real.log (↑(d^2):ℝ)-Real.log p.2 =
      x-Real.log (↑(d^2):ℝ)-Real.log p.2+b by ring]
  ring
theorem layer_beams {F G : ℂ → ℂ} (hF : Strip F) (hG : Strip G) (neg : Bool)
    (x a t b u : ℝ) {K : ℕ} [NeZero K] :
    layer neg (beams F G a t b u) x K = Voronoi.energy neg F G (x+a) t (x+b) u K := by
  rw [layer,Voronoi.energy,inner_blocks neg (NeZero.ne K)]
  refine sum_congr rfl fun d hd => ?_
  have : NeZero (K/d) := ⟨quotient_ne hd⟩
  rw [cellSum,score_beams]
  exact (block_sum neg hF hG (Nat.pos_of_mem_divisors hd)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm _ _ _ _).tsum_eq
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WRegular
section
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem unit_phase {q : ℕ} [NeZero q] (n a : ℕ) : ‖phase q n a‖ = 1 := by
  rw [phase_std,ZMod.stdAddChar_apply,Circle.norm_coe]
theorem ram_bound (neg : Bool) {q : ℕ} [NeZero q] (m n : ℕ) :
    ‖ram neg q m n‖ ≤ (units q).card := by
  have h (a : ℕ) : ‖biPhase neg q m n a‖ = 1 := by
    cases neg <;> simp [biPhase,rev,norm_mul,unit_phase]
  exact (norm_sum_le _ _).trans_eq (by simp [h])
variable {F : Face} {q d : ℕ}
theorem Regular.has_cell (hf : Regular F) (hd : 0 < d) (hq : q ≠ 0)
    (neg : Bool) (x : ℝ) :
    HasSum (fun p : Indices => score F x d p * ram neg q p.1 p.2) (cellSum neg F x d q) := by
  have : NeZero q := ⟨hq⟩
  have h := (hf x d hd).norm.mul_right ((units q).card:ℝ)
  refine (h.of_norm_bounded (f:=fun p : Indices => score F x d p * ram neg q p.1 p.2)
    (fun p => ?_)).hasSum
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ram_bound neg p.1 p.2) (norm_nonneg _)
end
end GLPrime.Eisen.Higher.Weyl
end

-- Critical.WWhole
section
namespace GLPrime.BaseCriticalWWhole
end GLPrime.BaseCriticalWWhole
namespace GLPrime.Eisen.Higher.Weyl
open Complex Finset GLPrime.Smooth.Smoothed GLPrime.Eisen.Higher.Voronoi
open scoped Classical Topology ComplexConjugate
noncomputable section
open GLPrime.Smooth
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : Face} {h : ℕ}
def key : Point → ℕ × ℕ
  | (b,c,d,j,_,_) => (c,b*(d*j))
def part (neg : Bool) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) (p : Point) :=
  if key p = k then entry neg W x t p else 0
theorem part_sum {neg : Bool} {W : Joint} {x t : ℝ} (h : Summable (entry neg W x t))
    (k : ℕ × ℕ) : Summable (part neg W x t k) := by
  exact (h.indicator (key ⁻¹' {k})).congr fun p => by
    simp [part,Set.indicator]
end
end GLPrime.Eisen.Higher.Weyl
end

end Ogp01AnglesTypicalProof
