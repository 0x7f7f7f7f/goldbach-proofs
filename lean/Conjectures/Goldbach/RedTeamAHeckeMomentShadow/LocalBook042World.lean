import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook041UnitFlow
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book042World.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- World.Surjective
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
lemma j_at (τ : ℍ) : atPoint τ j = invariant τ := rfl
set_option maxHeartbeats 450000 in
lemma j_onto : Function.Surjective invariant := by
  intro z
  by_contra! hn
  let f := fun τ => invariant τ - z
  have he : ∀ τ, f τ ≠ 0 := fun τ => sub_ne_zero.mpr (hn τ)
  have ho : MDiff f := Registry.invariant_level.hol.sub mdifferentiable_const
  let g := fun τ => (f τ)⁻¹
  have g0 : Leading 1 1 g 1 := by
    have ht : Leading 1 (-1) invariant 1 := lead_j
    have hf : Leading 1 (-1) f 1 := by
      simpa only [f,sub_zero] using ht.sub ((Leading.const z).before (by decide))
    simpa only [g,neg_neg,inv_one] using hf.inv one_ne_zero
  have gh : ∀ A, changeAt A g = g := by
    intro A
    funext τ
    unfold changeAt g f
    rw [show invariant (A⁻¹ • τ) = invariant τ from congrFun (invariant_change A) τ]
  have ha : ∀ A : DM.SL, g ∣[(0:ℤ)] A = g := by
    intro A
    exact Registry.slash_of fun τ => by
      rw [Registry.top,zpow_zero,one_mul]
      simpa only [changeAt,inv_inv] using congrFun (gh A⁻¹) τ
  have ht : Tendsto g atImInfty (𝓝 0) := g0.later (by decide)
  have hv : Registry.Scalar 1 0 g :=
    ⟨Registry.hol_inv ho he,fun A _ => ha A,fun A => by rw [ha];exact Registry.limit_bdd ht⟩
  obtain ⟨w,eq⟩ := hv.constant
  rw [eq] at ht
  have hw0 : w = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  obtain ⟨τ⟩ := (inferInstance : Nonempty ℍ)
  exact inv_ne_zero (he τ) ((congrFun eq τ).trans hw0)
end GLPrime.ModularField
end
end

-- World.Subfield
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
def space {G : Type*} [Group G] (ρ : DM.SL →* G) : Subfield E := {
  carrier := {a | ∀ A : DM.SL, ρ A = 1 → act A a = a}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _
  inv_mem' := by
    intro a ha A h
    rw [map_inv₀,ha A h]
  , add_mem' := by
    intro a b ha hb A h
    rw [map_add,ha A h,hb A h]
  neg_mem' := by
    intro a ha A h
    rw [map_neg,ha A h]
  mul_mem' := by
    intro a b ha hb A h
    rw [map_mul,ha A h,hb A h]
}
abbrev principal (N : ℕ) := space (label N)
abbrev full := space (1 : DM.SL →* Unit)
lemma full_iff : a ∈ full ↔ ∀ A, act A a = a :=
  ⟨fun h A => h A rfl,fun h A _ => h A⟩
lemma full_generated (S : Subfield E) (hc : ∀ z : ℂ, algebraMap ℂ E z ∈ S)
    (hj : liftR j ∈ S) : full ≤ S := by
  have pol : ∀ u : R, Stable u → liftR u ∈ S := by
    intro u hu
    obtain ⟨P,hP⟩ := hu.expression
    rw [← hP]
    clear hP
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => rw [map_add,map_add];exact S.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
        Polynomial.aeval_X,map_mul,map_pow]
      refine S.mul_mem ?_ (S.pow_mem hj _)
      have hh := hc c
      rw [IsScalarTower.algebraMap_apply ℂ R E] at hh
      exact hh
  intro a ha
  obtain ⟨u,v,hv,hs,h⟩ := fraction a
  have hu : Stable u := fun A => (move_iff h hv hs).mp (full_iff.mp ha A)
  have hn : liftR v ≠ 0 := by rw [Ne,← map_zero liftR]; exact liftR_inj.ne hv
  exact (div_eq_iff hn).mpr h.symm ▸ S.div_mem (pol u hu) (pol v hs)
variable {G : Type*} [Group G] {ρ : DM.SL →* G}
lemma act_equal (ha : a ∈ space ρ) (h : ρ A = ρ B) : act A a = act B a := by
  have he := ha (B⁻¹ * A) (by rw [map_mul,map_inv,h,inv_mul_cancel])
  have ht := congrArg (act B) he
  change (act B * act (B⁻¹ * A)) a = _ at ht
  rwa [← map_mul,mul_inv_cancel_left] at ht
lemma full_le (ρ : DM.SL →* G) : full ≤ space ρ :=
  fun _ ha A _ => full_iff.mp ha A
lemma full_c (z : ℂ) : algebraMap ℂ E z ∈ full :=
  full_iff.mpr fun A => act_c A z
lemma full_j : liftR j ∈ full := full_iff.mpr fun A => by rw [act_lift,move_j]
end GLPrime.ModularField
end
end

-- World.Grid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
def reduceRow (N : ℕ) (r : Fin 2 → ℤ) : Fin 2 → ZMod N := (↑) ∘ r
def rotate (A : DM.SL) (α : Fin 2 → ZMod N) : Fin 2 → ZMod N := α ᵥ* DM.reduce N A
lemma reduce_rotate (N : ℕ) (A : DM.SL) (r : Fin 2 → ℤ) :
    reduceRow N (r ᵥ* A) = rotate A (reduceRow N r) := by
  funext j
  simp [rotate,reduceRow,vecMul,dotProduct,Fin.sum_univ_two]
lemma rotate_mul (A B : DM.SL) (α : Fin 2 → ZMod N) :
    rotate B (rotate A α) = rotate (A*B) α := by
  rw [rotate,rotate,rotate,vecMul_vecMul,map_mul];rfl
lemma rotate_one (α : Fin 2 → ZMod N) : rotate 1 α = α := by
  rw [rotate,map_one];exact vecMul_one _
lemma rotate_inj (A : DM.SL) :
    Function.Injective (rotate (N:=N) A) :=
  Function.LeftInverse.injective (g:=rotate A⁻¹) fun x => by
    rw [rotate_mul,mul_inv_cancel,rotate_one]
def pairChange (A : DM.SL) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun r := r ᵥ* A
  invFun r := r ᵥ* (A⁻¹).val
  left_inv r := by
    dsimp only
    rw [vecMul_vecMul]
    change r ᵥ* (A*A⁻¹).val = r
    rw [mul_inv_cancel]
    exact vecMul_one _
  right_inv r := by
    dsimp only
    rw [vecMul_vecMul]
    change r ᵥ* (A⁻¹*A).val = r
    rw [inv_mul_cancel]
    exact vecMul_one _
def grain (α : Fin 2 → ZMod N) (τ : ℍ) (r : Fin 2 → ℤ) : ℂ :=
  if reduceRow N r = α then eisSummand 12 r τ else 0
def raw (α : Fin 2 → ZMod N) (τ : ℍ) := ∑' r, grain α τ r
lemma summable_grain (α : Fin 2 → ZMod N) (τ : ℍ) : Summable (grain α τ) := by
  apply ((summable_eisSummand (k:=12) (by decide) τ).indicator {r | reduceRow N r = α}).congr
  intro r
  simp [Set.indicator,grain]
lemma raw_law (α : Fin 2 → ZMod N) (A : DM.SL) (τ : ℍ) :
    raw α (A • τ) = Registry.top 12 A τ * raw (rotate A α) τ := by
  rw [raw,raw,← (pairChange A).tsum_eq (grain (rotate A α) τ),← tsum_mul_left]
  exact tsum_congr fun r => by
    change grain α (A • τ) r = Registry.top 12 A τ * grain (rotate A α) τ (r ᵥ* A)
    simp only [grain,reduce_rotate,(rotate_inj A).eq_iff,eisSummand_SL2_apply,Registry.top]
    split <;> simp
def lane (α : Fin 2 → ZMod N) (τ : ℍ) (m : ℤ) := ∑' y : ℤ, grain α τ ![m,y]
lemma raw_lanes (α : Fin 2 → ZMod N) (τ : ℍ) :
    raw α τ = lane α τ 0 + (∑' m : ℕ+, lane α τ m) + (∑' m : ℕ+, lane (-α) τ m) := by
  have hs : Summable fun p : ℤ × ℤ => grain α τ ![p.1,p.2] :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_grain α τ)
  have h : raw α τ = ∑' m, lane α τ m := by
    rw [raw,← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    exact hs.tsum_prod
  have ht : Summable (lane α τ) := hs.prod
  rw [h,tsum_int_eq_zero_add_tsum_pnat ht]
  congr 1
  exact tsum_congr fun m => by
    rw [lane,lane,← tsum_comp_neg]
    refine tsum_congr fun y => ?_
    have he : reduceRow N ![-(m:ℤ),-y] = -reduceRow N ![(m:ℤ),y] := by
      funext i; fin_cases i <;> simp [reduceRow]
    simp only [grain,he,neg_eq_iff_eq_neg]
    split
    · simp only [eisSummand,cons_val_zero,cons_val_one,Int.cast_neg,neg_mul,← neg_add]
      norm_num; ring
    rfl
end GLPrime.ModularField
end
end

-- World.Horizontal
section
namespace GLPrime.BaseWorldHorizontal
alias zpow_negBase := zpow_neg
end GLPrime.BaseWorldHorizontal
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
def phase (b : ZMod N) := omegaN N ^ b.val
omit [NeZero N] in
lemma phase_ne (b : ZMod N) : phase b ≠ 0 := pow_ne_zero _ (omega_ne _)
lemma phase_norm (b : ZMod N) : ‖phase b‖ = 1 := by
  rw [phase,norm_pow,(omega_primitive N).norm'_eq_one (NeZero.ne N),one_pow]
lemma phase_inj : Function.Injective (phase (N:=N)) := by
  intro a b h
  have he : omegaN N ^ (a.val:ℤ) = omegaN N ^ (b.val:ℤ) := by
    rw [zpow_natCast,zpow_natCast];exact h
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (Registry.omega_iff _ _).mp he
def fee (N : ℕ) : ℂ := ((-2 * π * Complex.I) ^ 12 / (Nat.factorial 11:ℂ)) / (N:ℂ)^12
lemma fee_ne (N : ℕ) [NeZero N] : fee N ≠ 0 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold fee
  exact div_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero))
    (by exact_mod_cast Nat.factorial_ne_zero _)) (pow_ne_zero _ hn)
def offset (m : ℕ+) (b : ZMod N) (τ : ℍ) : ℍ :=
  ⟨((m:ℕ)* (τ:ℂ) + b.val) / N,by
    simp only [Complex.div_natCast_im,Complex.add_im,Complex.natCast_im,
      Complex.mul_im,Complex.natCast_re,zero_mul,add_zero]
    exact div_pos (mul_pos (Nat.cast_pos.mpr m.prop) τ.im_pos) (Nat.cast_pos.mpr (NeZero.pos N))⟩
lemma at_offset (m : ℕ+) (b : ZMod N) (τ : ℍ) :
    Complex.exp (2 * π * Complex.I * offset m b τ) = phase b * qt N τ ^ (m:ℕ) := by
  unfold phase omegaN Registry.qt Function.Periodic.qParam offset
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  change 2 * (π:ℂ) * Complex.I * (((m:ℕ)*(τ:ℂ)+b.val)/N) = _
  push_cast
  ring
omit [NeZero N] in
lemma row_eq {b m : ℤ} :
    reduceRow N ![m,b] = α ↔ (m:ZMod N) = α 0 ∧ (b:ZMod N) = α 1 := by
  constructor
  · intro he
    exact ⟨congrFun he 0,congrFun he 1⟩
  rintro ⟨h,k⟩
  funext j;fin_cases j <;> assumption
lemma reduce_lane (m : ℕ+) (α : Fin 2 → ZMod N) (τ : ℍ) (h : ((m:ℕ):ZMod N) = α 0) :
    lane α τ m =
      (∑' t : ℤ, 1 / ((offset m (α 1) τ:ℂ) + t)^12) / (N:ℂ)^12 := by
  let s : ℤ → ℤ := fun t => (α 1).val + (N:ℤ)*t
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hi : Function.Injective s := fun _ _ he => mul_left_cancel₀ hn (add_left_cancel he)
  have hz : ∀ b : ℤ, b ∉ Set.range s → grain α τ ![(m:ℤ),b] = 0 := by
    intro b hb
    unfold grain
    apply ite_eq_right;intro he
    have ht : (N:ℤ) ∣ b - (α 1).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
        ZMod.natCast_zmod_val,(row_eq.mp he).2,sub_self]
    obtain ⟨t,ht⟩ := ht
    exact hb ⟨t,by unfold s; rw [← ht];ring⟩
  have ht : Function.support (fun b => grain α τ ![(m:ℤ),b]) ⊆ Set.range s :=
    fun b hb => by_contra fun e => hb (hz b e)
  rw [lane,← hi.tsum_eq ht,← tsum_div_const]
  exact tsum_congr fun t => by
    simp only [grain,row_eq,s,Int.cast_add,Int.cast_natCast,Int.cast_mul,
      ZMod.natCast_self,ZMod.natCast_zmod_val,h,zero_mul,add_zero,and_self,ite_true,
      eisSummand,Matrix.cons_val_zero,Matrix.cons_val_one,GLPrime.BaseWorldHorizontal.zpow_negBase]
    change _ = 1 / ((((m:ℕ)*(τ:ℂ)+(α 1).val)/N)+t)^12 / (N:ℂ)^12
    rw [show (12:ℤ) = (↑(12:ℕ)) by rfl,zpow_natCast,one_div,div_eq_mul_inv,← mul_inv,
      ← mul_pow]
    congr 2
    field_simp
    ring
end GLPrime.ModularField
end
end

-- World.Charge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
def leg (α : Fin 2 → ZMod N) (m d : ℕ) :=
  if (m:ZMod N) = α 0 then (d:ℂ)^11 * phase (α 1)^d else 0
def charge (α : Fin 2 → ZMod N) (n : ℕ) :=
  ∑ r ∈ n.divisorsAntidiagonal, leg α r.1 r.2
def pairTerm (α : Fin 2 → ZMod N) (z : ℂ) (p : ℕ+ × ℕ+) :=
  leg α p.1 p.2 * z ^ (p.1 * p.2 : ℕ)
lemma sum_pairTerm (α : Fin 2 → ZMod N) (hz : ‖z‖ < 1) : Summable (pairTerm α z) := by
  refine Summable.of_norm_bounded (summable_prod_mul_pow 11 hz).norm (fun p => ?_)
  simp only [pairTerm,leg,norm_mul,norm_pow]
  split
  · rw [norm_mul, norm_pow,norm_pow,phase_norm,one_pow,mul_one]
  simp only [norm_zero,zero_mul]
  positivity
lemma charge_sum (α : Fin 2 → ZMod N) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => charge α n * z ^ n)
      (∑' m : ℕ+, ∑' d : ℕ+, pairTerm α z (m,d)) := by
  have hs := sum_pairTerm α hz
  rw [← hs.tsum_prod]
  have h : Summable (pairTerm α z ∘ sigmaAntidiagonalEquivProd) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have hh : HasSum (fun n : ℕ+ => charge α n * z ^ (n:ℕ))
      (∑' p, pairTerm α z p) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq (pairTerm α z)]
    apply h.hasSum.sigma
    intro n
    convert hasSum_fintype _ using 1
    rw [charge,sum_mul,← sum_attach]
    symm
    exact sum_congr rfl fun r _ => by
      change leg α r.val.1 r.val.2 * z^(r.val.1*r.val.2) = _
      rw [(Nat.mem_divisorsAntidiagonal.mp r.property).1]
  simpa [charge] using (hasSum_pnat_iff (f:=fun n => charge α n * z ^ n)).mp hh
lemma lane_fourier (α : Fin 2 → ZMod N) (τ : ℍ) (m : ℕ+) :
    lane α τ m = fee N * ∑' d : ℕ+, pairTerm α (qt N τ) (m,d) := by
  by_cases h : ((m:ℕ):ZMod N) = α 0
  · rw [reduce_lane m α τ h,qExpansion_identity_pnat (k:=11) (by decide),at_offset]
    simp only [fee,pairTerm,leg,h,ite_true,mul_pow,← pow_mul,← mul_assoc,div_mul_eq_mul_div]
  have h0 (y : ℤ) : grain α τ ![(m:ℤ),y] = 0 := by
    simp [grain,row_eq,h]
  simp [lane,h0,pairTerm,leg,h]
end GLPrime.ModularField
end
end

-- World.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
def diskSum (c : ℕ → ℂ) (z : ℂ) := ∑' n, c n * z ^ n
def InDisk (c : ℕ → ℂ) := ∀ z : ℂ, ‖z‖ < 1 → Summable fun n => c n * z ^ n
open Metric
lemma InDisk.series {c : ℕ → ℂ} (h : InDisk c) :
    HasFPowerSeriesOnBall (diskSum c) (.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    lift r to NNReal using hr.ne_top
    let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [norm_mul,mul_comm] using (h r (by simpa using hr)).norm
  · simp
  intro y hy
  rw [← ENNReal.coe_one, eball_coe, NNReal.coe_one,mem_ball_zero_iff] at hy
  simpa [mul_comm,diskSum] using (h y hy).hasSum
lemma InDisk.analytic {c : ℕ → ℂ} (h : InDisk c) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (diskSum c) z := by
  apply h.series.analyticAt_of_mem
  rw [← ENNReal.coe_one,eball_coe,NNReal.coe_one,mem_ball_zero_iff];exact hz
lemma qt_inside [NeZero N] (τ : ℍ) : ‖Registry.qt N τ‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos N)) τ.im_pos
lemma InDisk.hol {c : ℕ → ℂ} (h : InDisk c) (N : ℕ) [NeZero N] :
    MDiff (fun τ => diskSum c (Registry.qt N τ)) := fun τ =>
  (h.analytic (qt_inside _)).differentiableAt.mdifferentiableAt.comp τ (Registry.qt_hol N τ)
end GLPrime.ModularField
end
end

-- Coeff.Small
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
def overBag (A : (Subalgebra ℚ ℂ)) : Subring (PowerSeries ℂ) := {
  carrier := {F | ∀ n, F.coeff n ∈ A}
  zero_mem' n := by simp
  one_mem' n := by rw [PowerSeries.coeff_one]; split <;> simp
  , add_mem' {F G} h g n := by rw [map_add];exact A.add_mem (h n) (g n)
  neg_mem' {F} h n := by rw [map_neg];exact A.neg_mem (h n)
  mul_mem' {F G} h g n := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun i _ => A.mul_mem (h _) (g _)
}
lemma over_iff : F ∈ overBag A ↔ ∀ n, F.coeff n ∈ A := Iff.rfl
lemma over_mono (h : A ≤ B) : overBag A ≤ overBag B :=
  fun _ hf => over_iff.mpr fun n => h (over_iff.mp hf n)
def collected : Subalgebra ℂ (PowerSeries ℂ) := {
  carrier := {F | ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ F ∈ overBag A}
  zero_mem' := ⟨⊥,Subalgebra.fg_bot,zero_mem _⟩
  one_mem' := ⟨⊥,Subalgebra.fg_bot,one_mem _⟩
  , add_mem' := by
    rintro F G ⟨A,hA,h⟩ ⟨B,hB,g⟩
    exact ⟨_,hA.sup hB,add_mem (over_mono le_sup_left h) (over_mono le_sup_right g)⟩
  mul_mem' := by
    rintro F G ⟨A,hA,h⟩ ⟨B,hB,g⟩
    exact ⟨_,hA.sup hB,mul_mem (over_mono le_sup_left h) (over_mono le_sup_right g)⟩
  algebraMap_mem' z := by
    refine ⟨_,Subalgebra.fg_adjoin_finset ({z}:Finset ℂ),over_iff.mpr ?_⟩
    intro n
    change PowerSeries.coeff n (PowerSeries.C z) ∈ _
    rw [PowerSeries.coeff_C]
    split
    · exact Algebra.subset_adjoin (by simp)
    · exact zero_mem _
}
lemma collected_iff : F ∈ collected ↔ ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ F ∈ overBag A := Iff.rfl
lemma gather {ι : Type*} (s : Finset ι) (g : ι → (PowerSeries ℂ)) (h : ∀ i ∈ s, g i ∈ collected) :
    ∃ A : (Subalgebra ℚ ℂ), A.FG ∧ ∀ i ∈ s, g i ∈ overBag A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,Subalgebra.fg_bot,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,hg⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨B,hB,hb⟩ := collected_iff.mp (h i (mem_insert_self _ _))
    refine ⟨_,hA.sup hB,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact over_mono le_sup_right hb
    · exact over_mono le_sup_left (hg j hj)
lemma over_eval (h : ∀ i ∈ U.support, U.coeff i ∈ overBag A) (hf : F ∈ overBag A) :
    U.eval F ∈ overBag A := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  exact (overBag A).sum_mem fun i hi => mul_mem (h i hi) (pow_mem hf i)
end GLPrime.Eisen.Coeff
end
end

-- Coeff.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open PowerSeries (coeff)
lemma leading_mul (h : PowerSeries.X ^ n ∣ F) (g : PowerSeries.X ^ d ∣ G) :
    PowerSeries.coeff (n+d) (F*G) = PowerSeries.coeff n F * PowerSeries.coeff d G := by
  obtain ⟨J,rfl⟩ := h
  obtain ⟨K,rfl⟩ := g
  rw [mul_mul_mul_comm,← pow_add]
  have he (r : ℕ) (H : (PowerSeries ℂ)) : PowerSeries.coeff r (PowerSeries.X^r * H) = PowerSeries.coeff 0 H := by
    simpa using PowerSeries.coeff_X_pow_mul H r 0
  rw [he,he,he,PowerSeries.coeff_zero_eq_constantCoeff,map_mul]
lemma leading_exists (hf : F ≠ 0) :
    ∃ d : ℕ, PowerSeries.X ^ d ∣ F ∧ PowerSeries.coeff d F ≠ 0 := by
  have h : ∃ d : ℕ, PowerSeries.coeff d F ≠ 0 := by
    by_contra! he
    exact hf (PowerSeries.ext fun n => by simp [he])
  exact ⟨Nat.find h, PowerSeries.X_pow_dvd_iff.mpr fun m hm =>
    not_ne_iff.mp (Nat.find_min h hm), Nat.find_spec h⟩
def takeTerms (F : (PowerSeries ℂ)) (n : ℕ) : (PowerSeries ℂ) :=
  PowerSeries.mk (fun i => if i < n then F.coeff i else 0)
lemma take_mem (h : ∀ i < n, F.coeff i ∈ A) : takeTerms F n ∈ overBag A := by
  refine over_iff.mpr fun i => ?_
  rw [takeTerms,PowerSeries.coeff_mk]
  split
  · exact h i ‹_›
  · exact zero_mem _
lemma take_divides (F : (PowerSeries ℂ)) (n : ℕ) : PowerSeries.X^n ∣ takeTerms F n - F := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
  simp [takeTerms,hm]
lemma root_term (hu : U = (Polynomial.X - Polynomial.C F) * V)
    (hv : PowerSeries.X ^ d ∣ V.eval F) (hn : d < n) :
    PowerSeries.coeff (n+d) (U.eval (takeTerms F n)) = -PowerSeries.coeff n F * PowerSeries.coeff d (V.eval F) := by
  let G := takeTerms F n
  have he : PowerSeries.X^n ∣ V.eval G - V.eval F :=
    (take_divides F n).trans (Polynomial.sub_dvd_eval_sub _ _ V)
  have hd : PowerSeries.X^d ∣ V.eval G :=
    by simpa using dvd_add ((pow_dvd_pow _ hn.le).trans he) hv
  have hc : PowerSeries.coeff d (V.eval G) = PowerSeries.coeff d (V.eval F) := by
    have h := PowerSeries.X_pow_dvd_iff.mp he d hn
    rwa [map_sub, sub_eq_zero] at h
  rw [hu,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    leading_mul (take_divides F n) hd,hc,map_sub]
  simp [takeTerms]
end GLPrime.Eisen.Coeff
end
end

-- Coeff.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
lemma root_collected (h : ∀ i ∈ U.support, U.coeff i ∈ collected)
    (hu : U = (Polynomial.X - Polynomial.C F) * V) (hv : V.eval F ≠ 0) :
    F ∈ collected := by
  obtain ⟨A,hA,ha⟩ := gather U.support U.coeff h
  obtain ⟨d,hd,hne⟩ := leading_exists hv
  let α := PowerSeries.coeff d (V.eval F)
  let S : Finset ℂ := insert α⁻¹ ((range (d+1)).image fun i => F.coeff i)
  let B := A ⊔ Algebra.adjoin ℚ (↑S : Set ℂ)
  have hs {w : ℂ} (h : w ∈ S) : w ∈ B :=
    (show Algebra.adjoin ℚ (↑S : Set ℂ) ≤ B from le_sup_right) (Algebra.subset_adjoin h)
  refine collected_iff.mpr ⟨B,hA.sup (Subalgebra.fg_adjoin_finset S),over_iff.mpr ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : d < n
    · have hm : U.eval (takeTerms F n) ∈ overBag B :=
        over_eval (fun i hi => over_mono le_sup_left (ha i hi)) (take_mem ih)
      have hc := over_iff.mp hm (n+d)
      rw [root_term hu hd hn] at hc
      have hz := B.neg_mem (B.mul_mem hc (hs (mem_insert_self _ _)))
      rw [mul_assoc,mul_inv_cancel₀ hne,mul_one,neg_neg] at hz
      exact hz
    · exact hs (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))))
def splitPoly (S : Finset (PowerSeries ℂ)) : Polynomial (PowerSeries ℂ) := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
theorem split_collected (S : Finset (PowerSeries ℂ)) (h : ∀ j : ℕ, S.val.esymm j ∈ collected)
    (hf : F ∈ S) : F ∈ collected := by
  apply root_collected (U:=splitPoly S) (V:=splitPoly (S.erase F))
  · intro i hi
    have hdeg : (splitPoly S).natDegree = S.card := 
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card S.val
    have hle : i ≤ S.val.card := (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans hdeg.le
    change (S.val.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff i ∈ collected
    rw [Multiset.prod_X_sub_C_coeff _ hle]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (h _)
  · exact (mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hf).symm
  · rw [splitPoly,Polynomial.eval_prod]
    apply prod_ne_zero_iff.mpr
    intro y hy
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact sub_ne_zero.mpr (mem_erase.mp hy).1.symm
end GLPrime.Eisen.Coeff
end
end

-- Coeff.Level
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
lemma eisen_collected (hk : 3 ≤ k) (he : Even k) :
    qExpansion 1 (E hk) ∈ collected := by
  let c : ℂ := -(2*k/bernoulli k : ℂ)
  let A := Algebra.adjoin ℚ (({c} : Finset ℂ) : Set ℂ)
  have h : c ∈ A := Algebra.subset_adjoin (by simp)
  refine collected_iff.mpr ⟨A,Subalgebra.fg_adjoin_finset _,over_iff.mpr ?_⟩
  intro m
  rw [EisensteinSeries.E_qExpansion_coeff hk he]
  split
  · exact one_mem _
  · exact A.mul_mem h (A.natCast_mem _)
lemma full_one (f : ModularForm 𝒮ℒ l) : qExpansion 1 f ∈ collected := by
  let φ := qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL
  have h : ⊤ ≤ collected.comap φ := by
    rw [← adjoin_E₄_E₆_eq_top,Algebra.adjoin_le_iff]
    rintro _ (rfl|h)
    · rw [SetLike.mem_coe,Subalgebra.mem_comap]
      simp only [φ,qExpansionAlgHom_apply]
      exact eisen_collected (k:=4) (by decide) (by decide)
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [SetLike.mem_coe,Subalgebra.mem_comap]
      simp only [φ,qExpansionAlgHom_apply]
      exact eisen_collected (k:=6) (by decide) (by decide)
  have hg : φ (DirectSum.of _ l f) ∈ collected := h (show DirectSum.of _ l f ∈ ⊤ from trivial)
  simpa only [φ,qExpansionAlgHom_apply] using hg
open Function.Periodic (qParam)
lemma param_pow [NeZero N] (τ : ℍ) : qParam N τ ^ N = qParam 1 τ := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [qParam,qParam,← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp
def SeriesAt (f : ℍ → ℂ) (F : (PowerSeries ℂ)) (N : ℕ) : Prop :=
  ∀ τ : ℍ, HasSum (fun m => F.coeff m • qParam N τ ^ m) (f τ)
lemma expand_series [NeZero N] (h : SeriesAt f F 1) :
    SeriesAt f (PowerSeries.expand N (NeZero.ne N) F) N := by
  intro τ
  have inj : Function.Injective (N * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left (NeZero.pos N) he
  refine (inj.hasSum_iff fun m hm => ?_).mp ?_
  · have h' : ¬N ∣ m := fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h',zero_smul]
  · simpa only [Function.comp_def,PowerSeries.coeff_expand_mul,pow_mul,param_pow,Nat.cast_one]
      using h τ
end GLPrime.Eisen.Coeff
end
end

-- Coeff.Width
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
lemma expanded_iff [NeZero N] :
    PowerSeries.expand N (NeZero.ne N) F ∈ collected ↔ F ∈ collected := by
  constructor
  · intro h
    obtain ⟨A,hA,hf⟩ := collected_iff.mp h
    refine collected_iff.mpr ⟨A,hA,over_iff.mpr fun i => ?_⟩
    simpa only [PowerSeries.coeff_expand_mul] using over_iff.mp hf (N*i)
  · intro h
    obtain ⟨A,hA,hf⟩ := collected_iff.mp h
    refine collected_iff.mpr ⟨A,hA,over_iff.mpr fun i => ?_⟩
    rw [PowerSeries.coeff_expand]
    split
    · exact over_iff.mp hf _
    · exact zero_mem _
lemma by_series [NeZero N] (ha : AnalyticAt ℂ (cuspFunction N f) 0)
    (hs : SeriesAt f F 1) : qExpansion N f ∈ collected ↔ F ∈ collected := by
  have he : PowerSeries.expand N (NeZero.ne N) F = qExpansion N f :=
    PowerSeries.ext fun n =>
      @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ N f _
        (by exact_mod_cast NeZero.pos N) ha (expand_series hs) n
  rw [← he,expanded_iff]
lemma full_width [NeZero N] (f : ModularForm 𝒮ℒ l) :
    qExpansion N f ∈ collected := by
  have hn : (N:ℝ) ∈ (𝒮ℒ).strictPeriods := by
    simpa using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL N
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f
    (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N) hn
  have hs : SeriesAt f (qExpansion 1 f) 1 := by
    intro τ
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
  exact (by_series ha hs).mpr (full_one f)
end GLPrime.Eisen.Coeff
end
end

-- Coeff.Orbit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
open GLPrime.Registry (Scalar slash_val slash_of limit_bdd)
open DM (label Label lift)
variable {S T : Finset (ℍ → ℂ)} {M L : DM.SL}
lemma same_slash (hf : Scalar N l f) (h : label N M = label N L) :
    f ∣[l] M = f ∣[l] L := by
  have he : label N (M*L⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
  conv_lhs => rw [← inv_mul_cancel_right M L,SlashAction.slash_mul,hf.law _ he]
lemma shifted (hf : Scalar N l f) (M : DM.SL) : Scalar N l (f ∣[l] M) where
  hol := by rw [SL_slash];exact hf.hol.slash _ _
  law := by
    intro L hL
    rw [← SlashAction.slash_mul]
    exact same_slash hf (by rw [map_mul,hL,mul_one])
  bdd := by
    intro L
    rw [← SlashAction.slash_mul]
    exact hf.bdd _
def translates (N : ℕ) [NeZero N] (l : ℤ) (f : ℍ → ℂ) :=
  (univ : Finset (Label N)).image (fun i => f ∣[l] lift i)
lemma translates_iff [NeZero N] (hf : Scalar N l f) :
    g ∈ translates N l f ↔ ∃ M : DM.SL, f ∣[l] M = g := by
  rw [translates,mem_image]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨M,rfl⟩
    exact ⟨label N M,mem_univ _,same_slash hf (DM.label_lift _)⟩
def rightBy (l : ℤ) (M : DM.SL) : (ℍ → ℂ) ↪ (ℍ → ℂ) where
  toFun f := f ∣[l] M
  inj' := by
    intro f g h
    simpa only [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one] using
      congrArg (fun u : ℍ → ℂ => u ∣[l] M⁻¹) h
lemma permutes [NeZero N] (hf : Scalar N l f) (M : DM.SL) :
    (translates N l f).map (rightBy l M) = translates N l f := by
  apply eq_of_subset_of_card_le _ (card_map _).ge
  intro g hg
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hg
  obtain ⟨L,rfl⟩ := (translates_iff hf).mp hx
  exact (translates_iff hf).mpr ⟨L*M,SlashAction.slash_mul _ _ _ _⟩
lemma on_orbit [NeZero N] (hf : Scalar N l f) (hg : g ∈ translates N l f) :
    Scalar N l g := by
  obtain ⟨L,rfl⟩ := (translates_iff hf).mp hg
  exact shifted hf L
end GLPrime.Eisen.Coeff
end
end

-- Coeff.AtCusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {l : ℤ} {f g : ℍ → ℂ} {ι : Type*}
open GLPrime.Registry (Scalar slash_val slash_of limit_bdd)
open DM (label Label lift)
variable {S T : Finset (ℍ → ℂ)} {M L : DM.SL}
def Clean (N : ℕ) (f : ℍ → ℂ) : Prop :=
  AnalyticAt ℂ (cuspFunction N f) 0 ∧ MDiff f ∧ ∃ x : ℂ, Tendsto f atImInfty (𝓝 x)
lemma width_pos [NeZero N] : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
lemma width_strict (N : ℕ) : (N:ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _
lemma clean [NeZero N] (hf : Scalar N l f) : Clean N f :=
  ⟨ModularFormClass.analyticAt_cuspFunction_zero hf.pack width_pos (width_strict N),
    hf.hol,_,ModularFormClass.tendsto_atImInfty hf.pack width_pos (width_strict N)⟩
lemma expansion_injective [NeZero N] (hf : Scalar N l f) (hg : Scalar N l g)
    (he : qExpansion N f = qExpansion N g) : f = g := by
  have hs (u : ℍ → ℂ) (h : Scalar N l u) : SeriesAt u (qExpansion N u) N :=
    fun τ => ModularForm.hasSum_qExpansion h.pack width_pos (width_strict N) τ
  have hh := hs f hf
  rw [he] at hh
  exact funext fun τ => (hh τ).unique (hs g hg τ)
lemma clean_const [NeZero N] (x : ℂ) : Clean N (fun _ => x) := by
  have hh : Tendsto (fun _ : ℍ => x) atImInfty (𝓝 x) := tendsto_const_nhds
  exact ⟨analyticAt_cuspFunction_zero width_pos (fun _ => rfl) mdifferentiable_const
    (limit_bdd hh),mdifferentiable_const,_,hh⟩
lemma Clean.add (hf : Clean N f) (hg : Clean N g) : Clean N (f+g) := by
  obtain ⟨ha,hb,x,hx⟩ := hf
  obtain ⟨hc,hd,y,hy⟩ := hg
  refine ⟨?_,hb.add hd,_,hx.add hy⟩
  rw [cuspFunction_add ha.continuousAt hc.continuousAt]
  exact ha.add hc
lemma Clean.mul (hf : Clean N f) (hg : Clean N g) : Clean N (f*g) := by
  obtain ⟨ha,hb,x,hx⟩ := hf
  obtain ⟨hc,hd,y,hy⟩ := hg
  refine ⟨?_,hb.mul hd,_,hx.mul hy⟩
  rw [cuspFunction_mul ha.continuousAt hc.continuousAt]
  exact ha.mul hc
lemma clean_sum [NeZero N] (S : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ S, Clean N (F i)) :
    Clean N (∑ i ∈ S, F i) ∧ qExpansion N (∑ i ∈ S, F i) = ∑ i ∈ S, qExpansion N (F i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact ⟨clean_const 0,UpperHalfPlane.qExpansion_zero _⟩
  | @insert i s hi ih =>
    have a := h i (mem_insert_self _ _)
    obtain ⟨b,c⟩ := ih (fun _ hh => h _ (mem_insert_of_mem hh))
    rw [sum_insert hi,sum_insert hi,UpperHalfPlane.qExpansion_add a.1 b.1,c]
    exact ⟨a.add b,rfl⟩
lemma clean_prod [NeZero N] (S : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ S, Clean N (F i)) :
    Clean N (∏ i ∈ S, F i) ∧ qExpansion N (∏ i ∈ S, F i) = ∏ i ∈ S, qExpansion N (F i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact ⟨clean_const 1,UpperHalfPlane.qExpansion_one _⟩
  | @insert i s hi ih =>
    have a := h i (mem_insert_self _ _)
    obtain ⟨b,c⟩ := ih (fun _ hh => h _ (mem_insert_of_mem hh))
    rw [prod_insert hi,prod_insert hi,UpperHalfPlane.qExpansion_mul a.1 b.1,c]
    exact ⟨a.mul b,rfl⟩
end GLPrime.Eisen.Coeff
end
end

-- World.Normalized
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
def normalized (α : Fin 2 → ZMod N) (τ : ℍ) := raw α τ / fee N
def zeroLane (α : Fin 2 → ZMod N) := lane α Classical.ofNonempty 0 / fee N
omit [NeZero N] in
lemma lane_const (α : Fin 2 → ZMod N) (τ : ℍ) : lane α τ 0 / fee N = zeroLane α := by
  simp [zeroLane,lane,grain,eisSummand]
omit [NeZero N] in
lemma lane_zero (ha : α 0 ≠ 0) : zeroLane α = 0 := by
  simp [zeroLane,lane,grain,row_eq,Ne.symm ha]
lemma charge_disk (α : Fin 2 → ZMod N) : InDisk (charge α) :=
  fun _ hz => (charge_sum α hz).summable
lemma side_eq (α : Fin 2 → ZMod N) (τ : ℍ) :
    (∑' m : ℕ+, lane α τ m) / fee N = diskSum (charge α) (Registry.qt N τ) := by
  rw [diskSum,(charge_sum α (qt_inside τ)).tsum_eq]
  simp_rw [lane_fourier,tsum_mul_left]
  rw [mul_div_cancel_left₀ _ (fee_ne N)]
lemma normalized_eq (α : Fin 2 → ZMod N) :
    normalized α = fun τ => zeroLane α + diskSum (charge α) (Registry.qt N τ) +
      diskSum (charge (-α)) (Registry.qt N τ) := by
  funext τ
  rw [normalized,raw_lanes,add_div,add_div,lane_const,side_eq,side_eq]
lemma normalized_hol (α : Fin 2 → ZMod N) : MDiff (normalized α) := by
  rw [normalized_eq]
  exact (mdifferentiable_const.add ((charge_disk α).hol N)).add ((charge_disk (-α)).hol N)
lemma normalized_limit (α : Fin 2 → ZMod N) :
    ∃ x, Tendsto (normalized α) atImInfty (𝓝 x) := by
  have h (β : Fin 2 → ZMod N) :=
    ((charge_disk β).analytic (z:=0) (by simp)).continuousAt.tendsto.comp (Registry.qt_zero (N:=N))
  rw [normalized_eq]
  exact ⟨_,(tendsto_const_nhds.add (h α)).add (h (-α))⟩
def arithmetic (α : Fin 2 → ZMod N) := PowerSeries.mk (fun n => charge α n + charge (-α) n)
lemma normalized_sum (ha : α 0 ≠ 0) : SeriesAt (normalized α) (arithmetic α) N := by
  intro τ
  simp only [normalized_eq,lane_zero ha,zero_add]
  have hs (β : Fin 2 → ZMod N) := (charge_disk β _ (qt_inside (N:=N) τ)).hasSum
  simpa only [arithmetic,PowerSeries.coeff_mk,smul_eq_mul,add_mul,diskSum,Registry.qt] using
    (hs α).add (hs (-α))
end GLPrime.ModularField
end
end

-- World.Interpolate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
variable {G : Type*} [Group G] [Fintype G] {ρ : DM.SL →* G}
  {t : G → DM.SL} {S : Subfield E}
lemma trace_full (ht : Function.RightInverse t ρ) (ha : a ∈ space ρ) :
    (∑ g : G, act (t g) a) ∈ full := by
  rw [full_iff]
  intro A
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (ρ A)) _ _ fun g => by
    change (act A * act (t g)) a = act (t (ρ A * g)) a
    rw [← map_mul]
    exact act_equal ha (by rw [map_mul,ht _,ht _])
def still (ρ : DM.SL →* G) (t : G → DM.SL) (g : G) :=
  ∀ x ∈ space ρ, act (t g) x = x
def Separates (ρ : DM.SL →* G) (t : G → DM.SL) (S : Subfield E) :=
  ∀ g, ¬ still ρ t g → ∃ x ∈ space ρ, (x ∈ S ∧ act (t g) x ∈ S) ∧ act (t g) x ≠ x
omit [Fintype G] in
lemma still_one (ht : Function.RightInverse t ρ) : still ρ t 1 :=
  fun _ hx => hx _ (ht 1)
lemma interpolate (ht : Function.RightInverse t ρ) (hs : full ≤ S) (sep : Separates ρ t S) (s : Finset G) :
    ∃ w : G → E, (∀ g, still ρ t g → w g = 1) ∧
      (∀ g ∈ s, ¬ still ρ t g → w g = 0) ∧
      ∀ b ∈ space ρ, (∑ g, w g * act (t g) b) ∈ S := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,fun _ _ => rfl,by simp,fun b hb => by simpa using hs (trace_full ht hb)⟩
  | @insert i s _ ih =>
    obtain ⟨w,hw,h0,h⟩ := ih
    by_cases hi : still ρ t i
    · exact ⟨w,hw,by simpa [hi] using h0,h⟩
    obtain ⟨x,hx,hsx,he⟩ := sep i hi
    let y := act (t i) x
    have hn : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    refine ⟨fun g => w g * (act (t g) x - y) / (x-y),fun g hg => ?_,?_,fun b hb => ?_⟩
    · dsimp only
      rw [hw g hg,hg x hx,one_mul,div_self hn]
    · intro g hg hng
      rcases mem_insert.mp hg with rfl|hg
      · simp [y]
      simp [h0 g hg hng]
    have hy : y ∈ S := hsx.2
    have hx' : x ∈ S := hsx.1
    apply Eq.mp _ (S.div_mem (S.sub_mem (h _ ((space ρ).mul_mem hx hb))
      (S.mul_mem hy (h _ hb))) (S.sub_mem hx' hy))
    congr 1
    rw [mul_sum,← sum_sub_distrib,Finset.sum_div]
    exact sum_congr rfl fun g _ => by rw [map_mul];ring
lemma generate (ht : Function.RightInverse t ρ) (hs : full ≤ S) (ha : a ∈ space ρ)
    (sep : Separates ρ t S) : a ∈ S := by
  obtain ⟨w,hw,h0,h⟩ := interpolate ht hs sep univ
  let D := univ.filter (still ρ t)
  have hd : D.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,still_one ht⟩⟩
  have he : (∑ g, w g * act (t g) a) = (D.card:E) * a := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Eq.trans (sum_subset (filter_subset _ _ : D ⊆ univ) ?_).symm
    · exact sum_congr rfl fun g hg => by
        have hz := (mem_filter.mp hg).2
        rw [hw g hz,hz a ha,one_mul]
    · intro g hg hn
      rw [h0 g hg (fun hh => hn (mem_filter.mpr ⟨hg,hh⟩)),zero_mul]
  have hf := h _ ha
  rw [he] at hf
  have hn : (D.card:E) ≠ 0 := Nat.cast_ne_zero.mpr hd.card_pos.ne'
  have hD : (D.card:E) ∈ S := by simp
  simpa [hn] using S.div_mem hf hD
end GLPrime.ModularField
end
end

-- World.Generator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma normalized_law (α : Fin 2 → ZMod N) (A : DM.SL) (τ : ℍ) :
    normalized α (A • τ) = Registry.top 12 A τ * normalized (rotate A α) τ := by
  rw [normalized,normalized,raw_law,mul_div_assoc]
omit [NeZero N] in
lemma rotate_kernel (α : Fin 2 → ZMod N) (h : label N A = 1) : rotate A α = α := by
  have hh : DM.reduce N A = 1 := congrArg Subtype.val h
  rw [rotate,hh];exact vecMul_one _
lemma scalar (α : Fin 2 → ZMod N) : Registry.Scalar N 12 (normalized α) where
  hol := normalized_hol _
  law A h := Registry.slash_of fun τ => by
    rw [normalized_law,rotate_kernel α h]
  bdd A := by
    rw [show normalized α ∣[(12:ℤ)] A = normalized (rotate A α) from
      Registry.slash_of (normalized_law α A)]
    exact Registry.limit_bdd (normalized_limit _).choose_spec
lemma series_eq (ha : α 0 ≠ 0) : arithmetic α = qExpansion N (normalized α) :=
  PowerSeries.ext fun n =>
    @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ N _ _
      width_pos (clean (scalar α)).1 (normalized_sum ha) n
def stamp (α : Fin 2 → ZMod N) (τ : ℍ) := normalized α τ / discriminant τ
omit [NeZero N] in
lemma stamp_change (α : Fin 2 → ZMod N) (A : DM.SL) :
    changeAt A (stamp α) = stamp (rotate A⁻¹ α) := by
  funext τ
  unfold changeAt stamp
  rw [normalized_law,Registry.slash_val (Registry.Level.delta.law A⁻¹),
    mul_div_mul_left _ _ (Registry.top_ne _ _ _)]
lemma stamp_growth (α : Fin 2 → ZMod N) : Growth (stamp α) := by
  obtain ⟨x,hx⟩ := normalized_limit α
  have hl : Leading 1 0 (normalized α) x := Leading.zero.mpr hx
  have hd := (Registry.Level.delta.lead 1).inv one_ne_zero
  unfold stamp
  simp only [div_eq_mul_inv]
  exact growth_of (hl.mul hd)
lemma stamp_weak (α : Fin 2 → ZMod N) : Weak (stamp α) where
  hol := (normalized_hol _).div Registry.Level.delta.hol discriminant_ne_zero
  orb := (Set.finite_range (stamp (N:=N))).subset (by
    rintro _ ⟨A,rfl⟩;exact ⟨_,(stamp_change α A).symm⟩)
  cusp A := by rw [stamp_change]; exact stamp_growth _
def genR (α : Fin 2 → ZMod N) : R := ⟨stamp α,stamp_weak α⟩
def gen (α : Fin 2 → ZMod N) := liftR (genR α)
lemma act_gen (A : DM.SL) (α : Fin 2 → ZMod N) :
    act A (gen α) = gen (rotate A⁻¹ α) := by
  rw [gen,gen,act_lift];exact congrArg liftR (Subtype.ext (stamp_change α A))
lemma gen_mem (α : Fin 2 → ZMod N) : gen α ∈ principal N := by
  intro A h
  rw [act_gen,rotate_kernel α (show label N A⁻¹ = 1 by rw [map_inv,h,inv_one])]
end GLPrime.ModularField
end
end

-- World.First
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma big_one (hN : 4 ≤ N) : (1 : ZMod N) ≠ -1 := by
  intro h
  have hu : (2:ZMod N) = 0 := by rw [← one_add_one_eq_two,← eq_neg_iff_add_eq_zero];exact h
  have ht : N ∣ 2 := (ZMod.natCast_eq_zero_iff _ N).mp (by norm_num;exact hu)
  have := Nat.le_of_dvd (by decide) ht
  omega
omit [NeZero N] in
lemma first (α : Fin 2 → ZMod N) :
    (arithmetic α).coeff 1 =
      (if 1 = α 0 then phase (α 1) else 0) +
      (if 1 = -α 0 then phase (-α 1) else 0) := by
  simp [arithmetic,charge,leg]
omit [NeZero N] in
lemma first_one (hN : 4 ≤ N) (b : ZMod N) :
    (arithmetic ![1,b]).coeff 1 = phase b := by simp [first,big_one hN]
omit [NeZero N] in
lemma first_neg (α : Fin 2 → ZMod N) : arithmetic (-α) = arithmetic α := by
  simp only [arithmetic,neg_neg,add_comm]
lemma first_shape (hN : 4 ≤ N) (b : ZMod N) (h : (arithmetic α).coeff 1 = phase b)
    (ha : α 0 = 1) : α = ![1,b] := by
  rw [first,ha,ite_eq_left rfl,ite_eq_right (big_one hN),add_zero] at h
  have he := phase_inj h
  funext i;fin_cases i <;> assumption
lemma genR_at (α : Fin 2 → ZMod N) (τ : ℍ) : atPoint τ (genR α) = stamp α τ := rfl
lemma normalized_injective (h : gen α = gen β) : normalized α = normalized β := by
  unfold gen at h
  have hg := liftR_inj h
  funext τ
  have hh := congrArg (atPoint τ) hg
  rw [genR_at,genR_at,stamp,stamp] at hh
  exact (div_left_inj₀ (discriminant_ne_zero τ)).mp hh
lemma identify (hN : 4 ≤ N) (b : ZMod N) (h : gen α = gen ![1,b])
    (ha : α 0 ≠ 0) : α = ![1,b] ∨ α = -![1,b] := by
  have he := normalized_injective h
  have hp : ![(1:ZMod N),b] 0 ≠ 0 := by
    have h1 := big_one hN
    change (1:ZMod N) ≠ 0
    intro eh
    exact h1 (by rw [eh,neg_zero])
  have hh : (arithmetic α).coeff 1 = phase b := by
    rw [series_eq ha,he,← series_eq hp,first_one hN]
  by_cases h1 : 1 = α 0
  · exact Or.inl (first_shape hN b hh h1.symm)
  by_cases h2 : 1 = -α 0
  · exact Or.inr (neg_eq_iff_eq_neg.mp (first_shape (α:=-α) hN b
      (by rw [first_neg,hh]) h2.symm))
  rw [first,ite_eq_right h1,ite_eq_right h2,zero_add] at hh
  exact (phase_ne b hh.symm).elim
end GLPrime.ModularField
end
end

-- World.Available
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma rotate_apply (A : DM.SL) (t : ZMod N) (j : Fin 2) :
    rotate A ![1,t] j = DM.reduce N A 0 j + t * DM.reduce N A 1 j := by
  simp [rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
omit [NeZero N] in
lemma bad_unique (A : DM.SL) {t s : ZMod N} (h : rotate A ![1,t] 0 = 0)
    (g : rotate A ![1,s] 0 = 0) : t = s := by
  rw [rotate_apply] at h g
  have hd := (DM.reduce N A).property
  rw [Matrix.det_fin_two] at hd
  apply sub_eq_zero.mp
  calc
    t - s = (t-s) * 1 := (mul_one _).symm
    _ = _ := by
      rw [← hd]
      linear_combination (t-s) * (DM.reduce N A 1 1) * h -
        (t * DM.reduce N A 1 1 + DM.reduce N A 0 1) * (h-g)
omit [NeZero N] in
lemma available (hN : 4 ≤ N) (A : DM.SL) :
    ∃ t : ZMod N, rotate A ![1,t] 0 ≠ 0 ∧ rotate A ![1,t+1] 0 ≠ 0 := by
  have h := big_one hN
  have h0 : (1:ZMod N) ≠ 0 := fun e => h (by rw [e,neg_zero])
  by_cases h1 : rotate A ![(1:ZMod N),1] 0 = 0
  · refine ⟨-1,fun e => h (bad_unique A h1 e),fun e => h0 ?_⟩
    rw [neg_add_cancel] at e
    exact bad_unique A h1 e
  by_cases h2 : rotate A ![(1:ZMod N),0] 0 = 0
  · refine ⟨1,h1,fun e => h ?_⟩
    exact eq_neg_iff_add_eq_zero.mpr (bad_unique A e h2)
  exact ⟨0,h2,by rwa [zero_add]⟩
end GLPrime.ModularField
end
end

-- World.Sign
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
lemma recover_label (t : ZMod N)
    (h : rotate A ![1,t] = rotate B ![1,t])
    (k : rotate A ![1,t+1] = rotate B ![1,t+1]) :
    label N A = label N B := by
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have ht := congrFun h j
  have ht' := congrFun k j
  rw [rotate_apply,rotate_apply] at ht ht'
  change DM.reduce N A i j = DM.reduce N B i j
  fin_cases i
  · change DM.reduce N A 0 j = DM.reduce N B 0 j
    linear_combination (t+1) * ht - t * ht'
  · change DM.reduce N A 1 j = DM.reduce N B 1 j
    linear_combination ht' - ht
lemma consecutive (A : DM.SL) (t : ZMod N) :
    rotate A ![1,t] 0 * rotate A ![1,t+1] 1 -
      rotate A ![1,t] 1 * rotate A ![1,t+1] 0 = 1 := by
  simp only [rotate_apply]
  have h := (DM.reduce N A).property
  rw [Matrix.det_fin_two] at h
  linear_combination h
lemma rotate_minus (α : Fin 2 → ZMod N) : rotate (-1) α = -α := by
  have h : (DM.reduce N (-1)).val = (-1:Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    ext i j
    rw [DM.reduce_apply]
    fin_cases i <;> fin_cases j <;> simp
  change α ᵥ* (DM.reduce N (-1)).val = _
  rw [h,vecMul_neg,vecMul_one]
lemma rotate_two (hN : 4 ≤ N) (t : ZMod N)
    (h : rotate A ![1,t] = ![1,t] ∨ rotate A ![1,t] = -![1,t])
    (k : rotate A ![1,t+1] = ![1,t+1] ∨ rotate A ![1,t+1] = -![1,t+1]) :
    label N A = 1 ∨ label N A = label N (-1) := by
  have hd := consecutive A t
  rcases h with h|h <;> rcases k with k|k
  · left
    rw [← map_one (label N)]
    exact recover_label t (h.trans (rotate_one _).symm) (k.trans (rotate_one _).symm)
  · rw [h,k] at hd
    simp only [Pi.neg_apply,cons_val_zero,cons_val_one] at hd
    exfalso
    apply big_one hN
    linear_combination -hd
  · rw [h,k] at hd
    simp only [Pi.neg_apply,cons_val_zero,cons_val_one] at hd
    exfalso
    apply big_one hN
    linear_combination -hd
  · exact Or.inr (recover_label t (h.trans (rotate_minus _).symm)
      (k.trans (rotate_minus _).symm))
lemma minus_fixed (a : E) : act (-1) a = a := by
  obtain ⟨u,v,hv,hs,hh⟩ := fraction a
  apply (move_iff hh hv hs).mpr
  have hi : (-1 : DM.SL)⁻¹ = -1 := by
    apply inv_eq_of_mul_eq_one_right
    simp
  apply values
  intro τ
  rw [move_at,hi,ModularGroup.SL_neg_smul,one_smul]
end GLPrime.ModularField
end
end

-- World.Generated
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Matrix EisensteinSeries
open scoped Matrix
variable {α β : Fin 2 → ZMod N} {r : Fin 2 → ℤ}
variable [NeZero N]
open Registry (omegaN omega_primitive omega_ne)
open Eisen.Coeff
omit [NeZero N] in
lemma acts_trivially (ha : a ∈ principal N)
    (h : label N A⁻¹ = 1 ∨ label N A⁻¹ = label N (-1)) : act A a = a := by
  have he : act A⁻¹ a = a := by
    rcases h with h|h
    · exact ha _ h
    exact (act_equal ha h).trans (minus_fixed a)
  have ht := congrArg (act A) he
  change (act A * act A⁻¹) a = act A a at ht
  rw [← map_mul,mul_inv_cancel,map_one] at ht
  exact ht.symm
lemma detects (hN : 4 ≤ N) {S : Subfield E}
    (hs : ∀ α : Fin 2 → ZMod N, α 0 ≠ 0 → gen α ∈ S) :
    Separates (label N) DM.lift S := by
  intro g hg
  by_contra! he
  let A := DM.lift g
  have h0 : (1 : ZMod N) ≠ 0 := fun e => big_one hN (by rw [e,neg_zero])
  have obs (t : ZMod N) (ht : rotate A⁻¹ ![1,t] 0 ≠ 0) :
      rotate A⁻¹ ![1,t] = ![1,t] ∨ rotate A⁻¹ ![1,t] = -![1,t] := by
    have hy : act A (gen ![1,t]) ∈ S := by rw [act_gen];exact hs _ ht
    have he' : act A (gen ![1,t]) = gen ![1,t] := he _ (gen_mem ![1,t]) ⟨hs ![1,t] h0,hy⟩
    rw [act_gen] at he'
    exact identify hN t he' ht
  obtain ⟨t,h,k⟩ := available hN A⁻¹
  exact hg fun _ ha => acts_trivially ha (rotate_two hN t (obs t h) (obs (t+1) k))
theorem principal_generated (hN : 4 ≤ N) {S : Subfield E}
    (hc : ∀ z : ℂ, algebraMap ℂ E z ∈ S) (hj : liftR j ∈ S)
    (hs : ∀ α : Fin 2 → ZMod N, α 0 ≠ 0 → gen α ∈ S) : principal N ≤ S :=
  fun _ ha => generate DM.label_lift (full_generated S hc hj) ha (detects hN hs)
end GLPrime.ModularField
end
end

-- World.Hol
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
section
variable {U V : Type*} [CommRing U] [CommRing V] [IsDomain U] [IsDomain V]
abbrev inc (U : Type*) [CommRing U] := algebraMap U (FractionRing U)
lemma inc_inj (U : Type*) [CommRing U] [IsDomain U] : Function.Injective (inc U) :=
  IsFractionRing.injective U _
lemma inc_ne {x : U} (hx : x ≠ 0) : inc U x ≠ 0 := by
  rw [Ne,← map_zero (inc U)]
  exact (inc_inj _).ne hx
def extend {φ : U →+* V} (h : Function.Injective φ) : FractionRing U →+* FractionRing V :=
  IsFractionRing.lift (g:=(inc V).comp φ) ((inc_inj V).comp h)
lemma extend_inc {φ : U →+* V} (h : Function.Injective φ) (x : U) :
    extend h (inc U x) = inc V (φ x) :=
  IsFractionRing.lift_algebraMap _ _
lemma get_fraction (x : FractionRing U) : ∃ a b : U, b ≠ 0 ∧ inc U a / inc U b = x := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective U x
  exact ⟨a,b,nonZeroDivisors.ne_zero hb,h⟩
end
def holRing : Subalgebra ℂ (ℍ → ℂ) := {
  carrier := {f | MDiff f}
  algebraMap_mem' _ := mdifferentiable_const
  , add_mem' := fun {_ _} a b => MDifferentiable.add a b
  mul_mem' := fun {_ _} a b => MDifferentiable.mul a b
}
abbrev H := ↥holRing
abbrev Mer := FractionRing H
def keep {f : ℍ → ℂ} (hf : MDiff f) : H := ⟨f,hf⟩
def evalH (τ : ℍ) : H →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ => ℂ) τ).comp holRing.val
lemma keep_eval {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) : evalH τ (keep hf) = f τ := rfl
lemma holo (h : H) : MDiff (fun τ => evalH τ h) := h.property
lemma eval_ext {h g : H} (he : ∀ τ, evalH τ h = evalH τ g) : h = g :=
  Subtype.ext (funext he)
instance : IsDomain H := by
  have : NoZeroDivisors H := ⟨by
    intro u v h
    have hh : (fun τ => evalH τ u) * (fun τ => evalH τ v) = 0 := by
      funext τ
      simp only [Pi.mul_apply,← map_mul,h,map_zero,Pi.zero_apply]
    exact ((UpperHalfPlane.mul_eq_zero_iff (holo u) (holo v)).mp hh).imp
      (fun e => Subtype.ext e) (fun e => Subtype.ext e)⟩
  exact NoZeroDivisors.to_isDomain _
def holEmbed : R →+* H := (Subalgebra.inclusion
  (show weakRing ≤ holRing from fun _ hx => Weak.hol hx)).toRingHom
lemma embed_inj : Function.Injective holEmbed :=
  fun _ _ h => Subtype.ext (congrArg (fun z : H => z.val) h)
lemma eval_embed (τ : ℍ) (u : R) : evalH τ (holEmbed u) = atPoint τ u := rfl
def ambient : E →+* Mer := extend embed_inj
lemma ambient_lift (u : R) : ambient (liftR u) = inc H (holEmbed u) := extend_inc embed_inj u
end GLPrime.ModularField
end
end

-- World.Cusp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
def Regular (N : ℕ) (h : H) : Prop :=
  Clean N h.val ∧ ∀ τ : ℍ, h.val ((N:ℝ) +ᵥ τ) = h.val τ
lemma reg_const (N : ℕ) [NeZero N] (z : ℂ) : Regular N (algebraMap ℂ H z) :=
  ⟨clean_const z,fun _ => rfl⟩
omit [NeZero N] in
lemma Regular.add (hf : Regular N h) (hg : Regular N g') : Regular N (h+g') :=
  ⟨hf.1.add hg.1,fun τ => congrArg₂ (·+·) (hf.2 τ) (hg.2 τ)⟩
omit [NeZero N] in
lemma Regular.mul (hf : Regular N h) (hg : Regular N g') : Regular N (h*g') :=
  ⟨hf.1.mul hg.1,fun τ => congrArg₂ (·*·) (hf.2 τ) (hg.2 τ)⟩
lemma Regular.series (hr : Regular N h) :
    SeriesAt h.val (qExpansion N h.val) N := by
  obtain ⟨_,hh,x,hx⟩ := hr.1
  exact UpperHalfPlane.hasSum_qExpansion width_pos (periodic_comp_ofComplex hr.2)
    hh (Registry.limit_bdd hx)
lemma Regular.of_series (hf : SeriesAt h.val F N) : Regular N h := by
  have per : ∀ τ : ℍ, h.val ((N:ℝ) +ᵥ τ) = h.val τ := by
    intro τ
    have hp := hf ((N:ℝ) +ᵥ τ)
    have he : Function.Periodic.qParam N (((N:ℝ) +ᵥ τ : ℍ):ℂ) =
        Function.Periodic.qParam N τ := Registry.qt_period τ
    simp_rw [he] at hp
    exact hp.unique (hf τ)
  have hs := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion width_pos hf
  exact ⟨⟨UpperHalfPlane.analyticAt_cuspFunction_zero width_pos (periodic_comp_ofComplex per)
    (holo h) (Registry.limit_bdd hs),holo h,_,hs⟩,per⟩
lemma series_unique (hf : SeriesAt h.val F N) : F = qExpansion N h.val :=
  PowerSeries.ext fun n =>
    @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ N _ _
      width_pos (Regular.of_series hf).1.1 hf n
def regularRing (N : ℕ) [NeZero N] : Subalgebra ℂ H := {
  carrier := {h | Regular N h}
  algebraMap_mem' := reg_const N
  , add_mem' := Regular.add
  mul_mem' := Regular.mul
}
abbrev ExpRing (N : ℕ) [NeZero N] := ↥(regularRing N)
def extract (N : ℕ) [NeZero N] : ExpRing N →+* (PowerSeries ℂ) where
  toFun h := qExpansion N h.val.val
  map_zero' := UpperHalfPlane.qExpansion_zero _
  map_one' := UpperHalfPlane.qExpansion_one _
  map_add' h g := UpperHalfPlane.qExpansion_add
    (show Regular N h.val from h.property).1.1 (show Regular N g.val from g.property).1.1
  map_mul' h g := UpperHalfPlane.qExpansion_mul
    (show Regular N h.val from h.property).1.1 (show Regular N g.val from g.property).1.1
lemma extract_inj (N : ℕ) [NeZero N] : Function.Injective (extract N) := by
  intro h g he
  have hh : SeriesAt h.val.val (extract N h) N := Regular.series h.property
  have hg : SeriesAt g.val.val (extract N g) N := Regular.series g.property
  rw [he] at hh
  exact Subtype.ext (Subtype.ext (funext fun τ => (hh τ).unique (hg τ)))
end GLPrime.ModularField
end
end

-- World.Chart
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
abbrev PField := FractionRing (PowerSeries ℂ)
def regVal (N : ℕ) [NeZero N] : ExpRing N →+* H :=
  (regularRing N).val.toRingHom
lemma regVal_inj (N : ℕ) [NeZero N] : Function.Injective (regVal N) :=
  fun _ _ e => Subtype.ext e
def merVal (N : ℕ) [NeZero N] : FractionRing (ExpRing N) →+* Mer :=
  extend (regVal_inj N)
def formVal (N : ℕ) [NeZero N] : FractionRing (ExpRing N) →+* PField :=
  extend (extract_inj N)
def Chart (N : ℕ) [NeZero N] (s : Mer) (X : PField) :=
  ∃ d, merVal N d = s ∧ formVal N d = X
variable {X Y Z : PField}
namespace Chart
lemma series (hf : SeriesAt h.val F N) : Chart N (inc H h) (inc (PowerSeries ℂ) F) := by
  let a : ExpRing N := ⟨h,Regular.of_series hf⟩
  refine ⟨inc _ a,extend_inc (regVal_inj N) a,?_⟩
  rw [formVal,extend_inc,series_unique hf]
  rfl
lemma cancel (hx : Chart N s X) (hy : Chart N t Y) : s = t ↔ X = Y := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  rw [(merVal N).injective.eq_iff,(formVal N).injective.eq_iff]
set_option synthInstance.maxHeartbeats 85000 in
lemma add (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s+t) (X+Y) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u+v,map_add _ _ _,map_add _ _ _⟩
lemma mul (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s*t) (X*Y) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u*v,map_mul _ _ _,map_mul _ _ _⟩
lemma inv (hx : Chart N s X) : Chart N s⁻¹ X⁻¹ := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u⁻¹,map_inv₀ _ _,map_inv₀ _ _⟩
set_option synthInstance.maxHeartbeats 85000 in
lemma neg (hx : Chart N s X) : Chart N (-s) (-X) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨-u,map_neg _ _,map_neg _ _⟩
lemma div (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s/t) (X/Y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv];exact hx.mul hy.inv
lemma pow (hx : Chart N s X) (d : ℕ) : Chart N (s^d) (X^d) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^d,map_pow _ _ _,map_pow _ _ _⟩
set_option synthInstance.maxHeartbeats 85000 in
lemma zero : Chart N 0 0 := ⟨0,map_zero _,map_zero _⟩
lemma one : Chart N 1 1 := ⟨1,map_one _,map_one _⟩
lemma ind {P : Mer → PField → Prop} (hx : Chart N s X)
    (basic : ∀ h : H, ∀ F : (PowerSeries ℂ), SeriesAt h.val F N → P (inc H h) (inc (PowerSeries ℂ) F))
    (combine : ∀ s t X Y, P s X → P t Y → P (s/t) (X/Y)) : P s X := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨x,y,_,rfl⟩ := get_fraction u
  simp only [merVal,formVal,map_div₀,extend_inc]
  apply combine
  · exact basic _ _ (Regular.series x.property)
  exact basic _ _ (Regular.series y.property)
end Chart
end GLPrime.ModularField
end
end

-- World.BaseExp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
def fourH := keep Registry.Level.four.hol
def sixH := keep Registry.Level.six.hol
def deltaH := keep Registry.Level.delta.hol
def basicExp (N : ℕ) [NeZero N] (f : ℍ → ℂ) :=
  inc (PowerSeries ℂ) (PowerSeries.expand N (NeZero.ne N) (qExpansion 1 f))
def fourQ (N : ℕ) [NeZero N] := basicExp N E₄
def sixQ (N : ℕ) [NeZero N] := basicExp N E₆
def deltaQ (N : ℕ) [NeZero N] := (fourQ N ^ 3 - sixQ N ^ 2) / 1728
def constQ (z : ℂ) := inc (PowerSeries ℂ) (PowerSeries.C z)
def jQ (N : ℕ) [NeZero N] := fourQ N ^ 3 / deltaQ N
def genQ (α : Fin 2 → ZMod N) := inc (PowerSeries ℂ) (arithmetic α) / deltaQ N
lemma Chart.sub (hx : Chart N s X) (hy : Chart N t Y) : Chart N (s-t) (X-Y) := by
  simp only [sub_eq_add_neg];exact hx.add hy.neg
lemma Chart.nat (n : ℕ) : Chart N n n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact zero
  | succ n ih => simp only [Nat.cast_succ];exact ih.add one
lemma constChart (N : ℕ) [NeZero N] (z : ℂ) :
    Chart N (ambient (algebraMap ℂ E z)) (constQ z) := by
  rw [IsScalarTower.algebraMap_apply ℂ R E,ambient_lift]
  apply Chart.series
  intro τ
  convert hasSum_ite_eq (0:ℕ) z using 1
  funext n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C,hn]
  rfl
lemma basicChart (N : ℕ) [NeZero N] (f : ModularForm 𝒮ℒ l) :
    Chart N (inc H (keep f.holo')) (basicExp N f) := by
  apply Chart.series
  apply expand_series
  intro τ
  simpa only [Nat.cast_one,smul_eq_mul] using!
    ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
lemma fourChart (N : ℕ) [NeZero N] : Chart N (inc H fourH) (fourQ N) :=
  basicChart N E₄
lemma sixChart (N : ℕ) [NeZero N] : Chart N (inc H sixH) (sixQ N) :=
  basicChart N E₆
lemma delta_eq : deltaH * 1728 = fourH^3 - sixH^2 := by
  apply eval_ext
  intro τ
  rw [map_mul,map_ofNat,map_sub,map_pow,map_pow,deltaH,fourH,sixH,
    keep_eval,keep_eval,keep_eval,discriminant_eq_E₄_cube_sub_E₆_sq]
  exact div_mul_cancel₀ _ (by norm_num)
lemma deltaChart (N : ℕ) [NeZero N] : Chart N (inc H deltaH) (deltaQ N) := by
  have hd : inc H deltaH = (inc H fourH^3 - inc H sixH^2) / 1728 := by
    rw [eq_div_iff (by norm_num),← map_pow,← map_pow,← map_sub,← delta_eq,map_mul,map_ofNat]
  rw [hd]
  exact (((fourChart N).pow 3).sub ((sixChart N).pow 2)).div (by
    simpa only [Nat.cast_ofNat] using (Chart.nat (N:=N) 1728))
lemma delta_ne : deltaH ≠ 0 := by
  intro h
  obtain ⟨τ⟩ := (inferInstance : Nonempty ℍ)
  have he := congrArg (evalH τ) h
  rw [deltaH,keep_eval,map_zero] at he
  exact discriminant_ne_zero τ he
end GLPrime.ModularField
end
end

-- World.Quotients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N}
lemma jChart (N : ℕ) [NeZero N] : Chart N (ambient (liftR j)) (jQ N) := by
  have hh : holEmbed j * deltaH = fourH ^ 3 := by
    apply eval_ext
    intro τ
    rw [map_mul,map_pow,eval_embed,j_at,deltaH,fourH,keep_eval,keep_eval,invariant]
    rw [mul_assoc,inv_mul_cancel₀ (discriminant_ne_zero _),mul_one]
  have h : ambient (liftR j) = inc H fourH ^ 3 / inc H deltaH := by
    rw [ambient_lift,eq_div_iff (inc_ne delta_ne),← map_mul,hh,map_pow]
  rw [h]
  exact ((fourChart N).pow 3).div (deltaChart N)
lemma genChart (ha : α 0 ≠ 0) : Chart N (ambient (gen α)) (genQ α) := by
  have hh : holEmbed (genR α) * deltaH = keep (normalized_hol α) := by
    apply eval_ext
    intro τ
    rw [map_mul,eval_embed,genR_at,deltaH,keep_eval,keep_eval,stamp,
      div_mul_cancel₀ _ (discriminant_ne_zero τ)]
  have h : ambient (gen α) = inc H (keep (normalized_hol α)) / inc H deltaH := by
    rw [gen,ambient_lift,eq_div_iff (inc_ne delta_ne),← map_mul,hh]
  rw [h]
  exact (Chart.series (h:=keep (normalized_hol α)) (normalized_sum ha)).div (deltaChart N)
def expressed (N : ℕ) [NeZero N] : Subfield E := {
  carrier := {a | ∃ x, Chart N (ambient a) x}
  one_mem' := ⟨_,by rw [map_one];exact Chart.one⟩
  zero_mem' := ⟨_,by rw [map_zero];exact Chart.zero⟩
  inv_mem' := by
    rintro a ⟨x,h⟩;exact ⟨_,by rw [map_inv₀];exact h.inv⟩
  neg_mem' := by
    rintro a ⟨x,h⟩;exact ⟨_,by rw [map_neg];exact h.neg⟩
  , add_mem' := by
    rintro a b ⟨x,h⟩ ⟨y,g⟩;exact ⟨_,by rw [map_add];exact h.add g⟩
  mul_mem' := by
    rintro a b ⟨x,h⟩ ⟨y,g⟩;exact ⟨_,by rw [map_mul];exact h.mul g⟩
}
lemma expression (hN : 4 ≤ N) (ha : a ∈ principal N) :
    ∃ X, Chart N (ambient a) X :=
  principal_generated (S:=expressed N) hN (fun z => ⟨_,constChart N z⟩) ⟨_,jChart N⟩
    (fun _ h => ⟨_,genChart h⟩) ha
end GLPrime.ModularField
end
end

-- World.Cyclotomic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
def Multiplier (σ : ℂ ≃+* ℂ) (d : ZMod N) := ∀ x : ZMod N, σ (phase x) = phase (x*d)
lemma phase_cast (N : ℕ) [NeZero N] (m : ℕ) : phase (m:ZMod N) = omegaN N ^ m := by
  have h : omegaN N ^ (((m:ZMod N).val):ℤ) = omegaN N ^ (m:ℤ) :=
    (Registry.omega_iff _ _).mpr (by rw [Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val])
  rwa [zpow_natCast,zpow_natCast] at h
lemma multiplier_exists (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) :
    ∃ d : ZMod N, Multiplier σ d := by
  obtain ⟨i,_,hi⟩ := (omega_primitive N).eq_pow_of_pow_eq_one
    (show σ (omegaN N) ^ N = 1 by rw [← map_pow,(omega_primitive N).pow_eq_one,map_one])
  refine ⟨i,fun x => ?_⟩
  rw [show x*(i:ZMod N) = (↑(i*x.val):ZMod N) by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm],phase_cast,phase,map_pow,← hi,pow_mul]
lemma Multiplier.unit (h : Multiplier σ d') : IsUnit d' := by
  have hi : Function.Injective (fun a : ZMod N => a*d') := by
    intro a b he
    apply phase_inj
    apply σ.injective
    change a*d' = b*d' at he
    rw [h a,h b,he]
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp hi) 1
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm];exact hx)
def scaleRow (d : ZMod N) (α : Fin 2 → ZMod N) : Fin 2 → ZMod N :=
  ![α 0,α 1*d]
omit [NeZero N] in
lemma scale_neg (d : ZMod N) (α : Fin 2 → ZMod N) :
    scaleRow d (-α) = -scaleRow d α := by
  funext i;fin_cases i <;> simp [scaleRow]
omit [NeZero N] in
lemma scale_first (d : ZMod N) (α : Fin 2 → ZMod N) : scaleRow d α 0 = α 0 := rfl
omit [NeZero N] in
lemma scale_leg (h : Multiplier σ d') (α : Fin 2 → ZMod N) (m n : ℕ) :
    σ (leg α m n) = leg (scaleRow d' α) m n := by
  simp [leg,scaleRow,apply_ite σ,h (α 1)]
omit [NeZero N] in
lemma scale_charge (h : Multiplier σ d') (α : Fin 2 → ZMod N) (n : ℕ) :
    σ (charge α n) = charge (scaleRow d' α) n := by
  simp only [charge,map_sum,scale_leg h]
omit [NeZero N] in
lemma scale_arithmetic (h : Multiplier σ d') (α : Fin 2 → ZMod N) :
    PowerSeries.map σ.toRingHom (arithmetic α) = arithmetic (scaleRow d' α) := by
  ext n
  simp only [PowerSeries.coeff_map,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    arithmetic,PowerSeries.coeff_mk,map_add,scale_charge h,scale_neg]
end GLPrime.ModularField
end
end

-- World.PowerAction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
def qAct (σ : ℂ ≃+* ℂ) : PField →+* PField :=
  extend (PowerSeries.map_injective σ.toRingHom σ.injective)
lemma qAct_inc (σ : ℂ ≃+* ℂ) (F : (PowerSeries ℂ)) :
    qAct σ (inc (PowerSeries ℂ) F) = inc (PowerSeries ℂ) (PowerSeries.map σ.toRingHom F) := extend_inc _ _
lemma qAct_one (X : PField) : qAct 1 X = X := by
  obtain ⟨u,v,_,rfl⟩ := get_fraction X
  have h (f : (PowerSeries ℂ)) : PowerSeries.map (1 : ℂ ≃+* ℂ).toRingHom f = f := by
    ext n;rw [PowerSeries.coeff_map];rfl
  rw [map_div₀,qAct_inc,qAct_inc,h,h]
lemma qAct_mul (σ ρ : ℂ ≃+* ℂ) (X : PField) :
    qAct (σ*ρ) X = qAct σ (qAct ρ X) := by
  obtain ⟨u,v,_,rfl⟩ := get_fraction X
  have h (f : (PowerSeries ℂ)) : PowerSeries.map (σ*ρ).toRingHom f =
      PowerSeries.map σ.toRingHom (PowerSeries.map ρ.toRingHom f) := by
    ext n;rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map];rfl
  simp only [map_div₀,qAct_inc,h]
lemma qAct_const (σ : ℂ ≃+* ℂ) (z : ℂ) : qAct σ (constQ z) = constQ (σ z) := by
  rw [constQ,qAct_inc,PowerSeries.map_C];rfl
lemma qAct_basic (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (hk : 3 ≤ k) (he : Even k) :
    qAct σ (basicExp N (ModularForm.E hk)) = basicExp N (ModularForm.E hk) := by
  have hf : PowerSeries.map σ.toRingHom (qExpansion 1 (ModularForm.E hk)) =
      qExpansion 1 (ModularForm.E hk) := by
    ext m
    rw [PowerSeries.coeff_map,EisensteinSeries.E_qExpansion_coeff hk he]
    split <;> simp [map_ofNat]
  rw [basicExp,qAct_inc,PowerSeries.map_expand,hf]
lemma qAct_four (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (fourQ N) = fourQ N :=
  qAct_basic N σ (k:=4) (by decide) (by decide)
lemma qAct_six (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (sixQ N) = sixQ N :=
  qAct_basic N σ (k:=6) (by decide) (by decide)
lemma qAct_delta (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (deltaQ N) = deltaQ N := by
  rw [deltaQ,map_div₀,map_sub,map_pow,map_pow,map_ofNat,qAct_four,qAct_six]
lemma qAct_j (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : qAct σ (jQ N) = jQ N := by
  rw [jQ,map_div₀,map_pow,qAct_four,qAct_delta]
lemma qAct_gen (h : Multiplier σ d') (α : Fin 2 → ZMod N) :
    qAct σ (genQ α) = genQ (scaleRow d' α) := by
  rw [genQ,map_div₀,qAct_delta,qAct_inc,scale_arithmetic h];rfl
end GLPrime.ModularField
end
end

-- World.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
def Shift (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (a b : E) :=
  ∃ X, Chart N (ambient a) X ∧ Chart N (ambient b) (qAct σ X)
namespace Shift
lemma transforms (h : Shift N σ a b) (hx : Chart N (ambient a) X) :
    Chart N (ambient b) (qAct σ X) := by
  obtain ⟨_,ht,he⟩ := h
  rwa [(hx.cancel ht).mp rfl]
lemma unique (h : Shift N σ a b) (g : Shift N σ a c) : b = c := by
  obtain ⟨_,ht,he⟩ := h
  exact ambient.injective ((he.cancel (g.transforms ht)).mpr rfl)
lemma comp (h : Shift N σ a b) (g : Shift N ρ b c) : Shift N (ρ*σ) a c := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X,hx,by rw [qAct_mul];exact g.transforms hy⟩
lemma symm (h : Shift N σ a b) : Shift N σ⁻¹ b a := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨_,hy,by rw [← qAct_mul,inv_mul_cancel,qAct_one];exact hx⟩
lemma zero : Shift N σ 0 0 := by
  unfold Shift
  rw [map_zero]
  exact ⟨0,Chart.zero,by rw [map_zero];exact Chart.zero⟩
lemma one : Shift N σ 1 1 := by
  unfold Shift
  rw [map_one]
  exact ⟨1,Chart.one,by rw [map_one];exact Chart.one⟩
lemma add (h : Shift N σ a a') (g : Shift N σ b b') : Shift N σ (a+b) (a'+b') := by
  obtain ⟨X,hx,hy⟩ := h
  obtain ⟨Y,ha,hb⟩ := g
  exact ⟨X+Y,by rw [map_add];exact hx.add ha,by rw [map_add,map_add];exact hy.add hb⟩
lemma mul (h : Shift N σ a a') (g : Shift N σ b b') : Shift N σ (a*b) (a'*b') := by
  obtain ⟨X,hx,hy⟩ := h
  obtain ⟨Y,ha,hb⟩ := g
  exact ⟨X*Y,by rw [map_mul];exact hx.mul ha,by rw [map_mul,map_mul];exact hy.mul hb⟩
lemma inv (h : Shift N σ a b) : Shift N σ a⁻¹ b⁻¹ := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X⁻¹,by rw [map_inv₀];exact hx.inv,by rw [map_inv₀,map_inv₀];exact hy.inv⟩
lemma neg (h : Shift N σ a b) : Shift N σ (-a) (-b) := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨-X,by rw [map_neg];exact hx.neg,by rw [map_neg,map_neg];exact hy.neg⟩
lemma pow (h : Shift N σ a b) (m : ℕ) : Shift N σ (a^m) (b^m) := by
  obtain ⟨X,hx,hy⟩ := h
  exact ⟨X^m,by rw [map_pow];exact hx.pow _,by rw [map_pow,map_pow];exact hy.pow _⟩
lemma const (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (z : ℂ) :
    Shift N σ (algebraMap ℂ E z) (algebraMap ℂ E (σ z)) :=
  ⟨_,constChart N z,by rw [qAct_const];exact constChart _ _⟩
lemma invariant (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) : Shift N σ (liftR j) (liftR j) :=
  ⟨_,jChart N,by rw [qAct_j];exact jChart N⟩
lemma scale (hd : Multiplier σ d') (ha : α 0 ≠ 0) :
    Shift N σ (gen α) (gen (scaleRow d' α)) :=
  ⟨_,genChart ha,by rw [qAct_gen hd];exact genChart (by rw [scale_first];exact ha)⟩
end Shift
end GLPrime.ModularField
end
end

-- World.Respect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
def compatible (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) (A B : DM.SL) : Subfield E := {
  carrier := {a | ∃ b ∈ principal N, Shift N σ a b ∧ Shift N σ (act A a) (act B b)}
  zero_mem' := ⟨0,zero_mem _,Shift.zero,by rw [map_zero,map_zero];exact Shift.zero⟩
  one_mem' := ⟨1,one_mem _,Shift.one,by rw [map_one,map_one];exact Shift.one⟩
  , add_mem' := by
    rintro a c ⟨b,hb,h,x⟩ ⟨d,hd,g,y⟩
    exact ⟨_,(principal N).add_mem hb hd,h.add g,by rw [map_add,map_add];exact x.add y⟩
  mul_mem' := by
    rintro a c ⟨b,hb,h,x⟩ ⟨d,hd,g,y⟩
    exact ⟨_,(principal N).mul_mem hb hd,h.mul g,by rw [map_mul,map_mul];exact x.mul y⟩
  neg_mem' := by
    rintro a ⟨b,hb,h,x⟩
    exact ⟨_,(principal N).neg_mem hb,h.neg,by rw [map_neg,map_neg];exact x.neg⟩
  inv_mem' := by
    rintro a ⟨b,hb,h,x⟩
    exact ⟨_,(principal N).inv_mem hb,h.inv,by rw [map_inv₀,map_inv₀];exact x.inv⟩
}
def Relates (A B : DM.SL) (d : ZMod N) :=
  ∀ α : Fin 2 → ZMod N, α 0 ≠ 0 → rotate A⁻¹ α 0 ≠ 0 ∧
    rotate B⁻¹ (scaleRow d α) = scaleRow d (rotate A⁻¹ α)
lemma compatible_all (hN : 4 ≤ N) (h : Multiplier σ d') (hr : Relates A B d') :
    principal N ≤ compatible N σ A B := by
  apply principal_generated hN
  · intro z
    exact ⟨_,full_le _ (full_c _),Shift.const N σ z,by rw [act_c,act_c]; exact Shift.const N σ z⟩
  · exact ⟨_,full_le _ full_j,Shift.invariant N σ,by
      rw [full_iff.mp full_j A,full_iff.mp full_j B]; exact Shift.invariant N σ⟩
  intro α ha
  obtain ⟨hf,hg⟩ := hr α ha
  exact ⟨_,gen_mem _,Shift.scale h ha,by rw [act_gen,act_gen,hg];exact Shift.scale h hf⟩
lemma transport (hN : 4 ≤ N) (σ : ℂ ≃+* ℂ) (ha : a ∈ principal N) :
    ∃ b ∈ principal N, Shift N σ a b := by
  obtain ⟨d,hd⟩ := multiplier_exists N σ
  have he : Relates 1 1 d := by
    intro α h
    rw [inv_one,rotate_one,rotate_one]
    exact ⟨h,rfl⟩
  obtain ⟨b,hb,h,_⟩ := compatible_all hN hd he ha
  exact ⟨b,hb,h⟩
lemma Shift.action (hs : Shift N σ a b) (hN : 4 ≤ N) (h : Multiplier σ d')
    (hr : Relates A B d') (ha : a ∈ principal N) :
    Shift N σ (act A a) (act B b) := by
  obtain ⟨c,_,hc,he⟩ := compatible_all hN h hr ha
  rwa [hs.unique hc]
end GLPrime.ModularField
end
end

-- World.Triangular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ModularField
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
variable {u v w : R} {a b c : E}
open Eisen.Coeff
variable {h g' : H} {s t : Mer} [NeZero N]
variable {F G : (PowerSeries ℂ)}
variable {X Y Z : PField}
variable {α β : Fin 2 → ZMod N} {σ ρ : ℂ ≃+* ℂ} {d' : ZMod N}
open Registry (omegaN omega_primitive omega_ne)
variable {a' b' c' : E}
lemma triangle (hd : IsUnit d') (hB : B ∈ Gamma0 N) :
    ∃ t : ℤ, Relates (B * (trans t)⁻¹) B d' := by
  let U := DM.reduce N B⁻¹
  have hz : U 1 0 = 0 := Gamma0_mem.mp ((Gamma0 N).inv_mem hB)
  have hu := U.property
  rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at hu
  let x := U 0 1 * (d'⁻¹-1) * U 0 0
  let t : ℤ := x.val
  have ht : (t:ZMod N) = x := by simp [t]
  have he : (U 0 1 + x * U 1 1) * d' = U 0 1 := by
    unfold x
    rw [mul_assoc (U 0 1 * _),hu,mul_one]
    linear_combination U 0 1 * ZMod.inv_mul_of_unit d' hd
  have hi : ∀ i j : Fin 2, DM.reduce N (trans t * B⁻¹) i j =
      ((!![1,x;0,1] : Matrix (Fin 2) (Fin 2) (ZMod N)) * U.val) i j := by
    intro i j
    have hp : (DM.reduce N (trans t)).val = !![1,x;0,1] := by
      ext i j
      rw [DM.reduce_apply]
      fin_cases i <;> fin_cases j <;> simp [DM.trans_eq,ht]
    rw [map_mul];change ((DM.reduce N (trans t)).val * U.val) i j = _
    rw [hp]
  refine ⟨t,fun α ha => ?_⟩
  rw [mul_inv_rev,inv_inv]
  have h₁ (r : Fin 2 → ZMod N) (j : Fin 2) : rotate B⁻¹ r j =
      r 0 * U 0 j + r 1 * U 1 j := by simp [rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_two,U]
  have h₂ (j : Fin 2) : rotate (trans t * B⁻¹) α j =
      α 0 * (U 0 j + x * U 1 j) + α 1 * U 1 j := by
    simp only [rotate,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    rw [hi,hi]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  have hn : α 0 * U 0 0 ≠ 0 := by
    intro h0
    apply ha
    simpa [mul_assoc,hu] using congrArg (· * U 1 1) h0
  constructor
  · simpa only [h₂,hz,mul_zero,add_zero] using hn
  funext j
  rw [h₁]
  fin_cases j
  · simp [scaleRow,h₂,hz]
  change α 0 * U 0 1 + α 1 * d' * U 1 1 = rotate (trans t * B⁻¹) α 1 * d'
  rw [h₂]
  linear_combination -(α 0) * he
end GLPrime.ModularField
end
end

end DeltaShadowAngles
