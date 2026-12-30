import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace HalfSun
variable {q : ℕ} [NeZero q]

def turn (u : ℕ) (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  if u.Coprime q then f ((u:ZMod q)⁻¹ ^ 4 * x) else 0

def walk (S : Finset ℕ) (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ u ∈ S, turn u f x

private def dualWalk (S : Finset ℕ) (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ u ∈ S, if u.Coprime q then f ((u:ZMod q)^4 * x) else 0

private def dotW (f g : ZMod q → ℂ) : ℂ := ∑ x, conj (f x) * g x

lemma mass_nn (f : ZMod q → ℂ) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma dot_mass (f : ZMod q → ℂ) : dotW f f = (mass f:ℂ) := by
  simp only [dotW,mass,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

private lemma shift (S : Finset ℕ) (f g : ZMod q → ℂ) :
    dotW (walk S f) g = dotW f (dualWalk S g) := by
  unfold dotW walk dualWalk turn
  simp only [map_sum,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=S)]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u.Coprime q
  · have h := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hu)
    have e : ∀ x : ZMod q, (u:ZMod q)^4 * ((u:ZMod q)⁻¹ ^ 4 * x) = x :=
      fun x => by rw [←mul_assoc,←mul_pow,h,one_pow,one_mul]
    simp only [ite_eq_left hu]
    refine sum_bij' (fun x _ => (u:ZMod q)⁻¹ ^ 4 * x)
      (fun y _ => (u:ZMod q)^4 * y) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => e x) (fun y _ => ?_) (fun x _ => by rw [e])
    rw [mul_left_comm,e]
  · simp [hu]

omit [NeZero q] in
private lemma comm (S : Finset ℕ) (g : ZMod q → ℂ) :
    dualWalk S (walk S g) = walk S (dualWalk S g) := by
  funext x
  unfold dualWalk walk turn
  have dist (b : Prop) [Decidable b] (F : ℕ → ℂ) :
      (if b then ∑ i ∈ S, F i else 0) = ∑ i ∈ S, if b then F i else 0 := by
    by_cases hb : b <;> simp [hb]
  simp only [dist]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs <;> first | exact rfl | rw [mul_left_comm]

private lemma normal (S : Finset ℕ) (f : ZMod q → ℂ) :
    mass (dualWalk S f) = mass (walk S f) := by
  apply Complex.ofReal_injective
  rw [←dot_mass,←dot_mass,←shift,shift S f (walk S f),comm]
  simp only [dotW]
  rw [show (∑ x, conj (walk S (dualWalk S f) x) * f x) =
      conj (∑ x, conj (f x) * walk S (dualWalk S f) x) from by
        simp [map_sum,mul_comm]]
  change conj (dotW f (walk S (dualWalk S f))) = _
  change conj _ = dotW f (walk S (dualWalk S f))
  rw [←comm,←shift,dot_mass,Complex.conj_ofReal]

private lemma conv_sq (S : Finset ℕ) (f : ZMod q → ℂ) :
    mass (walk S f) ^ 2 ≤ mass f * mass (walk S (walk S f)) := by
  let g := dualWalk S (walk S f)
  have h : mass (walk S f) ≤ ∑ x, ‖f x‖ * ‖g x‖ := by
    calc
      _ = ‖dotW (walk S f) (walk S f)‖ := by
        rw [dot_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nn _)]
      _ = ‖dotW f g‖ := congrArg (fun z : ℂ => ‖z‖) (shift S f (walk S f))
      _ ≤ _ := by simpa only [dotW,Complex.norm_conj,RCLike.norm_conj,norm_mul] using
        (norm_sum_le (univ : Finset (ZMod q)) fun x => conj (f x) * g x)
  apply le_trans (pow_le_pow_left₀ (mass_nn _) h 2)
  rw [←normal S (walk S f)]
  exact sum_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun x => ‖g x‖)

private lemma grows (S : Finset ℕ) (R : ℝ) (hr : 0 < R) (f : ZMod q → ℂ)
    (h : R * mass f < mass (walk S f)) : R * mass (walk S f) < mass (walk S (walk S f)) := by
  have hp := lt_of_le_of_lt (mul_nonneg hr.le (mass_nn _)) h
  apply lt_of_mul_lt_mul_left _ (mass_nn f)
  apply lt_of_lt_of_le _ (conv_sq S f)
  rw [←mul_assoc,mul_comm (mass f),sq]
  exact mul_lt_mul_of_pos_right h hp

theorem interpolate (S : Finset ℕ) (R : ℝ) (hr : 0 < R) (f : ZMod q → ℂ) (k : ℕ) :
    mass (walk S f) ≤ R*mass f + mass ((walk S)^[k+1] f)/R^k := by
  rcases le_or_gt (mass (walk S f)) (R*mass f) with le|gt
  · exact le.trans (le_add_of_nonneg_right (div_nonneg (mass_nn _) (by positivity)))
  have hh : ∀ i : ℕ, R * mass ((walk S)^[i] f) < mass ((walk S)^[i+1] f) := by
    intro i
    induction i with
    | zero => exact gt
    | succ j ih =>
      rw [Function.iterate_succ_apply' _ (j+1), Function.iterate_succ_apply' _ j]
      rw [Function.iterate_succ_apply'] at ih
      exact grows S R hr _ ih
  refine le_add_of_nonneg_of_le (mul_nonneg hr.le (mass_nn _)) ((le_div_iff₀ (by positivity)).mpr ?_)
  induction k with
  | zero => simp
  | succ i ih =>
    refine le_trans ?_ (hh (i+1)).le
    rw [pow_succ',mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih hr.le

omit [NeZero q] in
theorem turn_mul (u v : ℕ) (f : ZMod q → ℂ) (x : ZMod q) :
    turn u (turn v f) x = turn (u*v) f x := by
  unfold turn
  by_cases h : (u*v).Coprime q
  · obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp h
    have hm : ((u:ZMod q)*v)⁻¹ = (v:ZMod q)⁻¹ * (u:ZMod q)⁻¹ := by
      have hh : IsUnit ((u:ZMod q)*v) := by rw [←Nat.cast_mul]; exact (ZMod.isUnit_iff_coprime _ _).mpr h
      apply hh.mul_right_inj.mp
      rw [ZMod.mul_inv_of_unit _ hh,mul_assoc,←mul_assoc (v:ZMod q),
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hv),one_mul,
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hu)]
    simp only [ite_eq_left h,ite_eq_left hv,ite_eq_left hu,Nat.cast_mul,hm,mul_pow,mul_assoc]
  · simp only [ite_eq_right h]
    split_ifs with hu hv
    · exact (h (Nat.coprime_mul_iff_left.mpr ⟨hu,hv⟩)).elim
    all_goals rfl
