import Conjectures.Bsd.PortErStripZeroFree.L079

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/ThetaDivisor/TestRing.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open MeasureTheory
variable {Z : Flow}

def Test (Z : Flow) : Type := flowTestFunctions Z

namespace Test
instance instAddCommGroup : AddCommGroup (Test Z) := inferInstanceAs (AddCommGroup (flowTestFunctions Z))
instance : Module ℝ (Test Z) := inferInstanceAs (Module ℝ (flowTestFunctions Z))
instance : FunLike (Test Z) Z ℝ := ⟨Subtype.val, Subtype.val_injective⟩
instance : PartialOrder (Test Z) := .lift _ DFunLike.coe_injective

def mk (A : Z → ℝ) (h : A ∈ flowTestFunctions Z) : Test Z := ⟨A, h⟩

variable (A B : Test Z)
theorem mem : ⇑A ∈ flowTestFunctions Z := A.2
theorem continuous : Continuous A := flowTestFunctions.continuous A.mem
theorem bdd : IsBdd A := flowTestFunctions.isBdd A.mem

instance instMul : Mul (Test Z) := ⟨fun A B => mk _ (flowTestFunctions.conv A.mem B.mem)⟩
instance : Star (Test Z) := ⟨fun A => mk _ (flowTestFunctions.transpose A.mem)⟩

@[simp] theorem coe_mk (A : Z → ℝ) (h) : ⇑(mk A h) = A := rfl
@[simp] theorem coe_zero : ⇑(0 : Test Z) = 0 := rfl
@[simp] theorem coe_add : ⇑(A + B) = ⇑A + ⇑B := rfl
@[simp] theorem coe_smul (t : ℝ) : ⇑(t • A) = t • ⇑A := rfl
@[simp] theorem coe_mul : ⇑(A * B) = conv A B := rfl
@[simp] theorem coe_star : ⇑(star A) = transpose A := rfl

instance : NonUnitalRing (Test Z) where
  left_distrib A B C := DFunLike.ext' (conv_add A.bdd B.bdd C.bdd)
  right_distrib A B C := DFunLike.ext' (add_conv A.bdd B.bdd C.bdd)
  zero_mul A := DFunLike.ext' (by simp)
  mul_zero A := DFunLike.ext' (by simp)
  mul_assoc A B C := DFunLike.ext' (conv_assoc A.bdd B.bdd C.bdd)

instance : IsScalarTower ℝ (Test Z) (Test Z) := ⟨fun _ _ _ => DFunLike.ext' (by simp)⟩
instance : SMulCommClass ℝ (Test Z) (Test Z) := ⟨fun _ _ _ => DFunLike.ext' (by simp)⟩
instance : StarModule ℝ (Test Z) := ⟨fun _ _ => DFunLike.ext' (by simp)⟩
instance : IsOrderedAddMonoid (Test Z) where add_le_add_left _ _ h C z := add_le_add (h z) (le_refl (C z))

instance : StarRing (Test Z) where
  star_involutive A := DFunLike.ext' (by simp)
  star_mul _ _ := DFunLike.ext' (transpose_conv ..)
  star_add _ _ := DFunLike.ext' (transpose_add ..)

variable {A}
protected theorem smul_nonneg {t : ℝ} (p : 0 ≤ t) (h : 0 ≤ A) : 0 ≤ t • A := fun z => mul_nonneg p (h z)
protected theorem star_nonneg (h : 0 ≤ A) : 0 ≤ star A := transpose_nonneg h
end Test

def μ : Test Z →ₗ[ℝ] ℝ := ⟨⟨fun A => mass A, fun A B => mass_add A.bdd B.bdd⟩, by simp⟩
def ν : Test Z →ₗ[ℝ] ℝ := ⟨⟨fun A => comass A, fun A B => comass_add A.bdd B.bdd⟩, by simp⟩

def sh (z : Z) : Test Z →ₗ[ℝ] Test Z := ⟨⟨fun A => .mk _ (flowTestFunctions.shift A.mem z), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (A B : Test Z) (z : Z)
@[simp] theorem mass_coe : mass A = μ A := rfl
@[simp] theorem comass_coe : comass A = ν A := rfl
@[simp] theorem coe_sh : ⇑(sh z A) = shift z A := rfl
@[simp] theorem μ_star : μ (star A) = ν A := mass_transpose A
@[simp] theorem ν_star : ν (star A) = μ A := comass_transpose A
@[simp] theorem μ_sh : μ (sh z A) = μ A := mass_shift A z
@[simp] theorem ν_sh : ν (sh z A) = Z.exp z * ν A := comass_shift A z
theorem μ_nonneg {A : Test Z} (h : 0 ≤ A) : 0 ≤ μ A := mass_nonneg h
theorem ν_nonneg {A : Test Z} (h : 0 ≤ A) : 0 ≤ ν A := comass_nonneg h
theorem mul_sh : A * sh z B = sh z (A * B) := DFunLike.ext' (conv_shift ..)

theorem sh_mul_star : sh z A * star (sh z B) = Z.exp z • (A * star B) :=
  DFunLike.ext' (by simp [transpose_shift, shift_conv, leftShift₂_leftShift₂])

def HasMean (φ : Test Z) (g : Z → ℝ) (a : ℝ) : Prop := Continuous g ∧ ∫ z, g z * φ z = a

namespace HasMean
variable {φ : Test Z} {g g' : Z → ℝ} {a a' : ℝ}

theorem const (φ : Test Z) (c : ℝ) : HasMean φ (fun _ => c) (c * μ φ) := ⟨continuous_const, integral_const_mul ..⟩
theorem exp (φ : Test Z) : HasMean φ Z.exp (ν φ) := ⟨by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop), rfl⟩

theorem add (h : HasMean φ g a) (k : HasMean φ g' a') : HasMean φ (fun z => g z + g' z) (a + a') := ⟨h.1.add k.1, by
  simp only [add_mul]; rw [integral_add (φ.bdd.continuous_mul h.1).integrable (φ.bdd.continuous_mul k.1).integrable, h.2, k.2]⟩

theorem mul (h : HasMean φ g a) (c : ℝ) : HasMean φ (fun z => c * g z) (c * a) :=
  ⟨h.1.const_mul c, by simp only [mul_assoc, integral_const_mul, h.2]⟩

theorem congr (h : HasMean φ g a) (e : ∀ z, g' z = g z) (e' : a' = a) : HasMean φ g' a' := by rwa [funext e, e']

theorem sum {ι : Type} {s : Finset ι} {g : ι → Z → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, HasMean φ (g i) (a i)) :
    HasMean φ (fun z => ∑ i ∈ s, g i z) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const φ 0
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end HasMean

structure Tr (Z : Flow) where
  τ : (Z → ℝ) → ℝ
  rules : IsTrace τ
  margins : HasMargins τ

abbrev U (Z : Flow) := Unitization ℝ (Test Z)

namespace Tr
variable (T : Tr Z)

def lin : Test Z →ₗ[ℝ] ℝ := ⟨⟨fun A => T.τ A, fun A B => T.rules.add A.mem B.mem⟩, fun t A => T.rules.smul t A.mem⟩
def E (A : Test Z) : ℝ := T.lin (star A * A)

theorem comm : T.lin (A * B) = T.lin (B * A) := T.rules.comm A.mem B.mem
@[simp] theorem lin_star : T.lin (star A) = T.lin A := T.rules.transpose A.mem
theorem E_nonneg : 0 ≤ T.E A := T.rules.nonneg A.mem

theorem abs_lin_le : |T.lin (A * star B)| ≤ T.E A + T.E B := by
  have a := T.E_nonneg (A + B); have b := T.E_nonneg (A - B); have c := T.lin_star (star A * B)
  have := T.E_nonneg A; have := T.E_nonneg B
  simp only [E, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, map_add, map_sub, star_mul, star_star] at *
  rw [T.comm, abs_le]; constructor <;> linarith

def tr : Trace (U Z) where
  t := ⟨⟨fun x => x.fst + T.lin x.snd, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
  one := by simp
  comm x y := by simp [T.comm x.snd]; ring

theorem t_apply (x : U Z) : T.tr.t x = x.fst + T.lin x.snd := rfl
theorem t_star (x : U Z) : T.tr.t (star x) = T.tr.t x := by simp [t_apply]

theorem exists_abs_le (w : U Z) : ∃ C ≥ 0, ∀ A B : Test Z, |T.tr.t (A * star (B : U Z) * w)| ≤ C * (T.E A + T.E B) := by
  obtain ⟨C, h⟩ := T.rules.bounded w.snd.mem
  refine ⟨|w.fst| + (|C| + 1), by positivity, fun A B => ?_⟩
  have h : T.E (w.snd * A) ≤ C * T.E A := h A A.mem
  rw [show T.tr.t (A * star (B : U Z) * w) = w.fst * T.lin (A * star B) + T.lin (w.snd * A * star B) by
    simp [t_apply, T.comm _ w.snd, ← mul_assoc], add_mul]
  refine (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; gcongr; exact T.abs_lin_le ..) ((T.abs_lin_le ..).trans ?_))
  nlinarith [T.E_nonneg A, T.E_nonneg B, le_abs_self C, abs_nonneg C]

def Mean (φ : Test Z) (g : Z → U Z) (x : U Z) : Prop := ∀ w, HasMean φ (fun z => T.tr.t (g z * w)) (T.tr.t (x * w))

theorem mean_sh (φ A : Test Z) : T.Mean φ (fun z => (sh z A : Test Z)) (A * φ) := fun w => by
  have h (A : Test Z) : HasMean φ (fun z => T.lin (sh z A)) (T.lin (A * φ)) := ⟨T.rules.continuous A.mem, T.rules.integral A.mem φ.mem⟩
  refine (((h A).mul w.fst).add (h (w.snd * A))).congr (fun z => ?_) ?_ <;> simp [t_apply, T.comm _ w.snd, mul_sh, ← mul_assoc]

theorem mean_merged (φ A A' B B' : Test Z) : T.Mean φ (fun z => (A + sh z A' : Test Z) * star ((B + sh z B' : Test Z) : U Z))
    (μ φ • (A * star (B : U Z)) + ν φ • (A' * star (B' : U Z)) + A' * (φ * star (B : U Z)) + A * star (φ : U Z) * star (B' : U Z)) := by
  intro w
  have e (x : U Z) : T.tr.t (x * (star (A : U Z) * star w)) = T.tr.t (A * star x * w) := by
    rw [← T.t_star, T.tr.comm _ w]; simp [mul_assoc]
  refine ((((HasMean.const φ (T.tr.t (A * star (B : U Z) * w))).add ((HasMean.exp φ).mul (T.tr.t (A' * star (B' : U Z) * w)))).add
    (T.mean_sh φ A' (star (B : U Z) * w))).add (T.mean_sh φ B' (star (A : U Z) * star w))).congr (fun z => ?_) ?_
  · have := congrArg (fun x : Test Z => (x : U Z)) (sh_mul_star A' B' z)
    simp only [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_smul] at this
    simp only [e, Unitization.inr_add, star_add, add_mul, mul_add, this, map_add, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [mul_assoc]; ring
  · rw [e]; simp only [star_mul, add_mul, map_add, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]; ring

end Tr
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/MarginAlgebra.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open MeasureTheory
variable {Z : Flow} {M M' : Z → ℝ} {a b a' b' t : ℝ} {f g : Test Z}

structure IsBoundedProfile (A : Z → ℝ) : Prop where
  bdd : IsBdd A
  nonneg : 0 ≤ A

theorem isBoundedProfile_of_nonneg (h : 0 ≤ f) : IsBoundedProfile f := ⟨f.bdd, h⟩
theorem IsBoundedProfile.sup (h : IsBoundedProfile M) (k : IsBoundedProfile M') : IsBoundedProfile (M ⊔ M') := ⟨h.1.sup k.1, le_sup_of_le_left h.2⟩
theorem IsBoundedProfile.inf (h : IsBoundedProfile M) (k : IsBoundedProfile M') : IsBoundedProfile (M ⊓ M') := ⟨h.1.inf k.1, le_inf h.2 k.2⟩

theorem IsBoundedProfile.mass_sup (h : IsBoundedProfile M) (k : IsBoundedProfile M') : mass (M ⊔ M') + mass (M ⊓ M') = mass M + mass M' := by
  rw [← mass_add (h.sup k).1 (h.inf k).1, add_comm, inf_add_sup, mass_add h.1 k.1]

theorem degrees_mono (h : DegreesLe M a b) (l : a ≤ a') (l' : b ≤ b') : DegreesLe M a' b' := ⟨h.1, h.2, h.3.trans l, h.4.trans l'⟩

theorem degrees_add (h : DegreesLe M a b) (k : DegreesLe M' a' b') : DegreesLe (M + M') (a + a') (b + b') := by
  refine ⟨h.1.add k.1, ?_, (integral_add h.1 k.1).trans_le (add_le_add h.3 k.3), ?_⟩ <;> simp only [comass, Pi.add_apply, mul_add]
  exacts [h.2.add k.2, (integral_add h.2 k.2).trans_le (add_le_add h.4 k.4)]

theorem degrees_smul (h : DegreesLe M a b) (p : 0 ≤ t) : DegreesLe (t • M) (t * a) (t * b) :=
  ⟨h.1.smul t, by simpa [mul_left_comm] using h.2.const_mul t, by rw [mass_smul]; gcongr; exact h.3, by rw [comass_smul]; gcongr; exact h.4⟩

theorem degrees_transpose (h : DegreesLe M a b) : DegreesLe (transpose M) b a :=
  ⟨by unfold transpose; simpa using h.2.comp_inv, by simpa [transpose, (Z.exp_pos _).ne'] using h.1.comp_inv, by simpa using h.4, by simpa using h.3⟩

theorem degrees_shift (h : DegreesLe M a b) (z) : DegreesLe (shift z M) a (Z.exp z * b) :=
  ⟨h.1.comp_mul_right _, ((h.2.comp_mul_right z⁻¹).const_mul (Z.exp z)).congr (.of_forall fun x => by
    have := Z.exp_pos z; simp [shift]; field_simp), by simpa using h.3, by simpa [Z.exp_pos] using h.4⟩

theorem le_degrees (h : DegreesLe M a b) (k : IsBdd M') (l : M' ≤ M) : mass M' ≤ a ∧ comass M' ≤ b :=
  ⟨(integral_mono k.integrable h.1 l).trans h.3,
    (integral_mono k.integrable_exp h.2 fun z => mul_le_mul_of_nonneg_left (l z) (Z.exp_pos z).le).trans h.4⟩

namespace Tr
variable (T : Tr Z)

def Fits (f : Test Z) (a b : ℝ) : Prop :=
  ∀ η > 0, ∃ (ι : Type) (_ : Finite ι), ∀ ε > 0, ∃ (u : ι → Test Z) (M m : Z → ℝ), DegreesLe M (a - μ f) (b - ν f) ∧ DegreesLe m η η ∧
    (∀ j, 0 ≤ u j ∧ ⇑(u j) ≤ M ∧ T.E (f + u j) ≤ ε) ∧ ∀ z, ∃ j, u j z ≤ m z

theorem exists_fits (h : μ f < a) : ∃ b, T.Fits f a b := by
  obtain ⟨b, h⟩ := T.margins f f.mem _ (sub_pos.2 h)
  refine ⟨b + ν f, fun η p => (h η p).imp fun ι ⟨i, h⟩ => ⟨i, fun ε p => ?_⟩⟩
  obtain ⟨u, M, m, hM, hm, hu, h⟩ := h ε p
  exact ⟨fun j => .mk _ (hu j).1, M, m, by simpa, hm, fun j => (hu j).2, h⟩

theorem fits_zero (p : 0 ≤ a) (q : 0 ≤ b) : T.Fits 0 a b := fun η h => ⟨Unit, inferInstance, fun ε e =>
  have z : DegreesLe (0 : Z → ℝ) 0 0 := by constructor <;> simp
  ⟨0, 0, 0, degrees_mono z (by simpa) (by simpa), degrees_mono z h.le h.le, by simpa [E] using e.le, by simp⟩⟩

namespace Fits
variable {T}

theorem mono (h : T.Fits f a b) (l : a ≤ a') (l' : b ≤ b') : T.Fits f a' b' := fun η p => (h η p).imp fun _ ⟨i, h⟩ => ⟨i, fun ε p =>
  (h ε p).imp fun _ ⟨M, m, hM, h⟩ => ⟨M, m, degrees_mono hM (by linarith) (by linarith), h⟩⟩

theorem add (h : T.Fits f a b) (k : T.Fits g a' b') : T.Fits (f + g) (a + a') (b + b') := fun η p => by
  obtain ⟨ι, _, h⟩ := h _ (half_pos p); obtain ⟨κ, _, k⟩ := k _ (half_pos p)
  refine ⟨ι × κ, inferInstance, fun ε p => ?_⟩
  obtain ⟨u, M, m, hM, hm, hu, h⟩ := h (ε / 6) (by linarith); obtain ⟨v, M', m', kM, km, kv, k⟩ := k (ε / 6) (by linarith)
  refine ⟨fun j => u j.1 + v j.2, M + M', m + m', degrees_mono (degrees_add hM kM) (by simp; linarith) (by simp; linarith),
    by simpa using degrees_add hm km, fun ⟨i, j⟩ => ⟨add_nonneg (hu i).1 (kv j).1, add_le_add (hu i).2.1 (kv j).2.1, ?_⟩,
    fun z => (h z).elim fun i h => (k z).elim fun j k => ⟨(i, j), add_le_add h k⟩⟩
  have x := (hu i).2.2; have y := (kv j).2.2
  rw [add_add_add_comm]; generalize f + u i = A at *; generalize g + v j = B at *
  have := le_of_abs_le (T.abs_lin_le A B); have := le_of_abs_le (T.abs_lin_le B A)
  simp only [E, star_add, add_mul, mul_add, map_add] at *
  linarith [T.comm A (star B), T.comm B (star A)]

theorem map (h : T.Fits f a b) (Φ : Test Z →+ Test Z) (c : Z → ℝ) (e : Z → Z) (hc : 0 ≤ c) (hΦ : ∀ A z, Φ A z = c z * A (e z))
    {C C' : ℝ} (p : 0 < C) (p' : 0 < C') (hE : ∀ A, T.E (Φ A) = C * T.E A)
    (hM : ∀ M, DegreesLe M (a - μ f) (b - ν f) → DegreesLe (fun z => c z * M (e z)) (a' - μ (Φ f)) (b' - ν (Φ f)))
    (hm : ∀ M, ∀ η > 0, DegreesLe M η η → DegreesLe (fun z => c z * M (e z)) (C' * η) (C' * η)) : T.Fits (Φ f) a' b' := by
  refine fun η q => (h _ (div_pos q p')).imp fun ι ⟨i, h⟩ => ⟨i, fun ε r => ?_⟩
  obtain ⟨u, M, m, kM, km, hu, h⟩ := h _ (div_pos r p)
  refine ⟨fun j => Φ (u j), _, _, hM M kM, mul_div_cancel₀ η p'.ne' ▸ hm m _ (div_pos q p') km, fun j => ⟨fun z => ?_, fun z => ?_, ?_⟩,
    fun z => (h (e z)).imp fun j h => (hΦ ..).trans_le (mul_le_mul_of_nonneg_left h (hc z))⟩
  · exact (mul_nonneg (hc z) ((hu j).1 _)).trans_eq (hΦ ..).symm
  · exact (hΦ ..).trans_le (mul_le_mul_of_nonneg_left ((hu j).2.1 _) (hc z))
  · rw [← map_add, hE, ← le_div_iff₀' p]; exact (hu j).2.2

theorem smul (h : T.Fits f a b) (p : 0 ≤ t) : T.Fits (t • f) (t * a) (t * b) := by
  obtain rfl | p := p.eq_or_lt
  · simpa using T.fits_zero le_rfl le_rfl
  exact h.map (smulAddHom ℝ _ t) (fun _ => t) id (fun _ => p.le) (fun _ _ => rfl) (mul_pos p p) p
    (fun A => by simp [E, smul_mul_assoc, mul_smul_comm, mul_assoc])
    (fun M h => degrees_mono (degrees_smul h p.le) (by simp [mul_sub]) (by simp [mul_sub])) fun M _ _ h => degrees_smul h p.le

theorem star (h : T.Fits f a b) : T.Fits (star f) b a :=
  h.map (a' := b) (b' := a) (starAddEquiv (R := Test Z)).toAddMonoidHom (fun z => (Z.exp z)⁻¹) (·⁻¹) (fun z => (inv_pos.2 (Z.exp_pos z)).le) (fun _ _ => rfl) one_pos one_pos
    (fun A => by simp [E, T.comm A]) (fun M h => degrees_mono (degrees_transpose h) (by simp) (by simp))
    fun M _ _ h => degrees_mono (degrees_transpose h) (by simp) (by simp)

theorem shift (h : T.Fits f a b) (z : Z) : T.Fits (sh z f) a (Z.exp z * b) := by
  have p := Z.exp_pos z
  refine h.map (sh z).toAddMonoidHom 1 (· * z⁻¹) zero_le_one (fun _ _ => (one_mul _).symm) p (add_pos p one_pos)
    (fun A => by simp [E, T.comm (Star.star _), sh_mul_star]) (fun M h => ?_) fun M _ _ h => ?_ <;> simp only [Pi.one_apply, one_mul]
  exacts [degrees_mono (degrees_shift h z) (by simp) (by simp [mul_sub]), degrees_mono (degrees_shift h z) (by nlinarith) (by nlinarith)]

theorem exists_ge (h : T.Fits f a b) {ε : ℝ} (p : 0 < ε) : ∃ g, f ≤ g ∧ μ g ≤ a ∧ ν g ≤ b ∧ T.E g ≤ ε := by
  obtain ⟨ι, _, h⟩ := h 1 one_pos; obtain ⟨u, M, m, hM, -, hu, h⟩ := h ε p; obtain ⟨j, -⟩ := h 1
  have := le_degrees hM (u j).bdd (hu j).2.1
  exact ⟨f + u j, le_add_of_nonneg_right (hu j).1, by simp at *; linarith, by simp at *; linarith, (hu j).2.2⟩

theorem le (h : T.Fits f a b) : μ f ≤ a ∧ ν f ≤ b :=
  have ⟨g, l, x, y, _⟩ := h.exists_ge one_pos
  ⟨(mass_mono f.bdd g.bdd l).trans x, (comass_mono f.bdd g.bdd l).trans y⟩

theorem span (h : T.Fits f a b) (n : 0 ≤ f) {w η : ℝ} (pw : 0 < w) (p : 0 < η) : ∃ η' > 0, ∀ ε > 0, ∀ G : (Z → ℝ) → ℝ,
    (∀ A B, IsBoundedProfile A → IsBoundedProfile B → mass (A ⊔ B) ≤ a → G (A ⊓ B) ≤ G A + G B) → (∀ A, IsBoundedProfile A → ⇑f ≤ A → w * (G f - G A) ≤ mass A - μ f) →
    (∀ g, f ≤ g → μ g ≤ a → ν g ≤ b → T.E g ≤ ε → G g ≤ η') → G f ≤ η := by
  obtain ⟨ι, _, h⟩ := h (w * η / 2) (by positivity)
  have := Fintype.ofFinite ι
  refine ⟨η / 2 / (Fintype.card ι + 1), by positivity, fun ε q G sub lip small => ?_⟩
  obtain ⟨u, M, m, hM, hm, hu, h⟩ := h ε q
  have ge (j) : f ≤ f + u j := le_add_of_nonneg_right (hu j).1
  have one (j) := have := le_degrees hM (u j).bdd (hu j).2.1
    small (f + u j) (ge j) (by simp at this ⊢; linarith) (by simp at this ⊢; linarith) (hu j).2.2
  have bound {A M : Z → ℝ} {x y} (k : IsBoundedProfile A) (hM : DegreesLe M x y) (l : A ≤ f + M) : mass A - μ f ≤ x :=
    (mass_sub k.1 f.bdd).symm.trans_le (le_degrees hM (k.1.sub f.bdd) (sub_le_iff_le_add'.2 l)).1
  have up (j) : ⇑(f + u j) ≤ f + M := add_le_add le_rfl (hu j).2.1
  have key (s : Finset ι) (ne : s.Nonempty) : ∃ A, IsBoundedProfile A ∧ ⇑f ≤ A ∧ (∀ j ∈ s, A ≤ ⇑(f + u j)) ∧ G A ≤ s.card * (η / 2 / (Fintype.card ι + 1)) := by
    induction ne using Finset.Nonempty.cons_induction with
    | singleton j => exact ⟨_, isBoundedProfile_of_nonneg (n.trans (ge j)), ge j, by simp, by simpa using one j⟩
    | cons j s _ ne ih =>
      obtain ⟨A, k, l, l', e⟩ := ih; obtain ⟨i, hi⟩ := ne
      have k' := isBoundedProfile_of_nonneg (n.trans (ge j))
      refine ⟨_, k.inf k', le_inf l (ge j), Finset.forall_mem_cons .. |>.2 ⟨inf_le_right, fun j h => inf_le_of_left_le (l' j h)⟩,
        (sub _ _ k k' ?_).trans ?_⟩
      · linarith [bound (k.sup k') hM (sup_le ((l' i hi).trans (up i)) (up j))]
      · rw [Finset.card_cons]; push_cast; linarith [one j]
  obtain ⟨A, k, l, l', e⟩ := key .univ ((h 1).imp fun _ _ => by simp)
  have x := bound k hm fun z => (h z).elim fun j h => (l' j (by simp) z).trans (add_le_add le_rfl h)
  have y : G A ≤ η / 2 := e.trans (by rw [Finset.card_univ, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
  nlinarith [lip A k l]

end Fits
end Tr
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/EulerCharacteristic.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Trace
variable {Z : Flow} (T : Tr Z) {s : Finset ℕ} {w w' : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {f : ℕ → Test Z} {y c : ℕ}

structure Sym (ψ : ℕ → ℕ → Test Z) : Prop where
  nonneg (i j) : 0 ≤ ψ i j
  star (i j) : star (ψ i j) = ψ j i

theorem Sym.μ_eq (h : Sym ψ) (i j) : μ (ψ i j) = ν (ψ j i) := by rw [← h.star, μ_star]
theorem Sym.coe (h : Sym ψ) (i j) : Star.star (ψ i j : U Z) = ψ j i := by rw [← Unitization.inr_star, h.star]

def mat (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℕ → ℕ → U Z :=
  withDiag (fun i j => ψ i j) fun i => w i - ∑ j ∈ s.erase i, μ (ψ i j)

theorem sum_erase_insert {i : ℕ} (hy : y ∉ s) (hi : i ∈ s) (g : ℕ → ℝ) : ∑ j ∈ (insert y s).erase i, g j = g y + ∑ j ∈ s.erase i, g j := by
  rw [erase_insert_of_ne (by grind), sum_insert (by grind)]

theorem mat_insert (hy : y ∉ s) (hw : ∀ i ∈ s, w' i = w i - μ (ψ i y)) (e : ∀ i ∈ s, ∀ j ∈ s, ψ i j = ψ' i j) :
    ∀ i ∈ s, ∀ j ∈ s, mat (insert y s) w ψ i j = mat s w' ψ' i j := fun i hi j hj => by
  simp only [mat, withDiag, sum_erase_insert hy hi, hw i hi, sub_sub, e i hi j hj]
  rw [sum_congr rfl fun j hj => congrArg μ (e i hi j (mem_of_mem_erase hj))]

def Falls (φ : Test Z) (Λ : ℝ) (a : ℝ → ℝ) (b : Z → ℝ → ℝ) : Prop :=
  ∃ r, (∀ z v, b z v = b z 0 + r * v) ∧ ∀ v, HasMean φ (b · v) (a v - r * Λ)

theorem Falls.sum {ι : Type} {s : Finset ι} {φ : Test Z} {Λ} {a : ι → ℝ → ℝ} {b : ι → Z → ℝ → ℝ} (h : ∀ i ∈ s, Falls φ Λ (a i) (b i))
    (c : ι → ℝ) : Falls φ Λ (fun v => ∑ i ∈ s, c i * a i v) fun z v => ∑ i ∈ s, c i * b i z v := by
  choose! r e m using h
  refine ⟨∑ i ∈ s, c i * r i, fun z v => ?_, fun v => (HasMean.sum fun i hi => (m i hi v).mul (c i)).congr (fun _ => rfl) ?_⟩
  · simp only [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i hi => by rw [e i hi z v]; ring
  · simp [sum_mul, mul_sub, mul_assoc]

namespace Tr

def χ (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := T.tr.det s (mat s w ψ)

def euler (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) (f : ℕ → Test Z) (v : ℝ) : ℝ :=
  (v - ∑ i ∈ s, ν (f i)) * T.χ s (fun i => w i - μ (f i)) ψ -
    T.tr.der s (mat s (fun i => w i - μ (f i)) ψ) fun i j => f i * Star.star (f j : U Z)

def hgt (w : ℝ) (A : Test Z) : ℝ := (w - μ A) * ν A + T.E A

theorem χ_insert (hy : y ∉ s) (hw : ∀ i ∈ s, w' i = w i - μ (ψ i y)) (e : ∀ i ∈ s, ∀ j ∈ s, ψ i j = ψ' i j) :
    T.χ (insert y s) w ψ = (w y - ∑ j ∈ s, μ (ψ y j)) * T.χ s w' ψ' - T.tr.der s (mat s w' ψ') fun i j => ψ i y * ψ y j := by
  rw [χ, χ, ← T.tr.det_congr (mat_insert hy hw e), ← T.tr.der_congr (mat_insert hy hw e) fun _ _ _ _ => rfl, mat,
    T.tr.det_withDiag hy, erase_insert hy]

theorem χ_eq_euler (hc : c ∉ s) (h : Sym ψ') (hw : ∀ i ∈ s, w' i = w i) (e : ∀ i ∈ s, ∀ j ∈ s, ψ' i j = ψ i j)
    (hf : ∀ i ∈ s, ψ' i c = f i) : T.χ (insert c s) w' ψ' = T.euler s w ψ f (w' c) := by
  rw [T.χ_insert hc (w' := fun i => w i - μ (f i)) (by simp +contextual [hw, hf]) e, euler,
    sum_congr rfl fun i hi => (h.μ_eq c i).trans (congrArg ν (hf i hi))]
  congr 1
  exact T.tr.der_congr (fun _ _ _ _ => rfl) fun i hi j hj => by rw [← hf i hi, ← hf j hj, h.coe]

theorem euler_eq (s w ψ f v) : T.euler s w ψ f v = T.euler s w ψ f 0 + T.χ s (fun i => w i - μ (f i)) ψ * v := by
  simp only [euler]; ring

theorem euler_zero (w ψ) (h : ∀ i ∈ s, f i = 0) : T.euler s w ψ f 0 = 0 := by
  obtain ⟨u, hu⟩ := T.tr.exists_der s (mat s (fun i => w i - μ (f i)) ψ)
  simp +contextual [euler, hu, h]

theorem χ_affine (hy : y ∈ s) (w ψ) : ∃ a b, ∀ v, T.χ s (update w y v) ψ = a + b * v := by
  obtain ⟨s, h, rfl⟩ : ∃ s', y ∉ s' ∧ insert y s' = s := ⟨s.erase y, by simp, insert_erase hy⟩
  have := fun v : ℝ => T.χ_insert (w := update w y v) (w' := fun i => w i - μ (ψ i y)) (ψ := ψ) h (by grind) fun _ _ _ _ => rfl
  exact ⟨T.χ (insert y s) (update w y 0) ψ, T.χ s (fun i => w i - μ (ψ i y)) ψ, fun v => by simp only [this, update_self]; ring⟩

theorem euler_insert (hy : y ∉ s) (h : Sym ψ) (w : ℕ → ℝ) (f : ℕ → Test Z) :
    let M := mat s (fun i => w i - (μ (f i) + μ (ψ i y))) ψ
    ∃ C, ∀ g v, T.euler (insert y s) w ψ (update f y g) v =
      (v - (ν g + ∑ i ∈ s, ν (f i))) * ((w y - μ g - ∑ j ∈ s, ν (ψ j y)) * T.tr.det s M - T.tr.der s M fun i j => ψ i y * ψ y j) -
      (T.E g * T.tr.det s M + (w y - μ g - ∑ j ∈ s, ν (ψ j y)) * (T.tr.der s M fun i j => f i * Star.star (f j : U Z)) -
        (T.tr.der s M fun i j => ψ i y * (g * Star.star (f j : U Z))) - (T.tr.der s M fun i j => f i * Star.star (g : U Z) * ψ y j) - C) := by
  intro M
  refine ⟨T.tr.der₂ s M (fun i j => f i * Star.star (f j : U Z)) fun i j => ψ i y * ψ y j, fun g v => ?_⟩
  have u : ∀ i ∈ s, update f y g i = f i := fun i hi => update_of_ne (ne_of_mem_of_not_mem hi hy) ..
  have hw : ∀ i ∈ s, w i - (μ (f i) + μ (ψ i y)) = w i - μ (update f y g i) - μ (ψ i y) := fun i hi => by rw [u i hi, sub_sub]
  have m := mat_insert (ψ' := ψ) hy hw fun _ _ _ _ => rfl
  rw [euler, T.χ_insert (ψ' := ψ) hy hw fun _ _ _ _ => rfl, sum_insert hy, sum_congr rfl fun i hi => congrArg ν (u i hi)]
  refine congrArg₂ _ (by simp only [update_self, h.μ_eq y, χ, M]) ?_
  rw [mat, T.tr.der_withDiag hy, ← mat, erase_insert hy]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ (T.tr.det_congr m)) (congrArg₂ _ ?_ (T.tr.der_congr m ?_)))
    (T.tr.der_congr m ?_)) (T.tr.der_congr m ?_)) (T.tr.der₂_congr m ?_ fun _ _ _ _ => rfl)
  · simp [t_apply, E, T.comm g]
  · simp [h.μ_eq y]
  all_goals simp +contextual [u]

theorem falls (hy : y ∉ s) (h : Sym ψ) (w : ℕ → ℝ) (f : ℕ → Test Z) (φ : Test Z) :
    Falls φ (T.hgt (w y) (f y + φ) - T.hgt (w y) (f y))
      (fun v => T.euler (insert y s) w ψ f v - T.euler (insert y s) w ψ (update f y (f y + φ)) v)
      fun z => T.euler s w ψ fun j => f j + sh z (ψ j y) := by
  obtain ⟨C, e⟩ := T.euler_insert hy h w f
  have e' := e (f y); rw [update_eq_self] at e'
  set M := mat s (fun i => w i - (μ (f i) + μ (ψ i y))) ψ with hM
  refine ⟨T.tr.det s M, fun z v => (T.euler_eq ..).trans (by simp [χ, hM]), fun v => ?_⟩
  obtain ⟨u, hu⟩ := T.tr.exists_der s M
  refine (((HasMean.const φ ((v - ∑ i ∈ s, ν (f i)) * T.tr.det s M)).add ((HasMean.exp φ).mul (-(∑ j ∈ s, ν (ψ j y)) * T.tr.det s M))).add
    ((HasMean.sum (s := s) fun i _ => HasMean.sum (s := s) fun j _ => T.mean_merged φ (f i) (ψ i y) (f j) (ψ j y) (u i j)).mul (-1))).congr
    (fun z => ?_) ?_
  · simp only [euler, χ, map_add, μ_sh, ν_sh, ← hM, hu, sum_add_distrib, ← mul_sum]; ring
  · simp only [e, e', hu, hgt, h.coe, map_add, Unitization.inr_add, star_add]
    simp only [add_mul (R := U Z), mul_add (R := U Z), map_add, smul_mul_assoc, map_smul, smul_eq_mul, sum_add_distrib, ← mul_sum]
    ring

theorem exists_error (s w) (ψ : ℕ → ℕ → Test Z) (n : ℕ → ℝ) : ∃ C ≥ 0, ∀ f : ℕ → Test Z, (∀ i ∈ s, 0 ≤ f i ∧ μ (f i) ≤ n i) →
    |T.euler s w ψ f (∑ i ∈ s, ν (f i))| ≤ C * ∑ i ∈ s, T.E (f i) := by
  obtain ⟨C, h⟩ := T.tr.der_le (s := s) (fun i j => ψ i j) (fun (f : ℕ → Test Z) i j => f i * Star.star (f j : U Z))
    (fun f => ∑ i ∈ s, T.E (f i)) (fun i => |w i - ∑ j ∈ s.erase i, μ (ψ i j)| + n i) fun i hi j hj u => by
      obtain ⟨C, p, h⟩ := T.exists_abs_le u
      refine ⟨C * 2, fun f => (h ..).trans ?_⟩
      rw [mul_assoc, two_mul]; gcongr <;> exact single_le_sum (f := fun i => T.E (f i)) (fun _ _ => T.E_nonneg _) ‹_›
  refine ⟨|C|, abs_nonneg C, fun f hf => ?_⟩
  rw [euler, sub_self, zero_mul, zero_sub, abs_neg]
  refine (h f _ fun i hi => ?_).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sum_nonneg fun _ _ => T.E_nonneg _))
  rw [sub_right_comm]
  exact (abs_sub ..).trans (by rw [abs_of_nonneg (μ_nonneg (hf i hi).1)]; linarith [(hf i hi).2])

end Tr
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/RankOneFactors.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter Topology
variable {Z : Flow} {L : Lin} [World L]

structure Layer (δ : ℝ) (z : Z) (χ χ' : Z → ℝ) : Prop where
  left : IsBoundedProfile χ
  right : IsBoundedProfile χ'
  le : χ ≤ χ'
  thin (σ) : χ' σ ≤ χ σ + δ
  near {σ} : χ σ < χ' σ → dist σ z ≤ δ

structure PointEnsembleRules (L : Lin) [World L] (T : Tr Z) where
  (Const Alg : Class L)
  const_neutral : Const ≤ Neutral
  const_alg : Const ≤ Alg
  S : ℕ → Set Site
  disjoint {i j} : i ≠ j → Disjoint (S i) (S j)
  K : ℕ → ℝ → (Z → ℝ) → L.Sub Unit
  Γ : ℕ → ℝ → L.Sub Unit → L.Sub Unit
  alg_K (i w φ) : Alg (K i w φ)
  on_K (i w φ) : On (S i) (K i w φ)
  rk_K (i) {w φ} : 0 < w → IsBoundedProfile φ → w * rk (K i w φ) = max (w - mass φ) 0
  K_sup (i w) {φ ψ} : IsBoundedProfile φ → IsBoundedProfile ψ → K i w (φ ⊔ ψ) = K i w φ ⊓ K i w ψ
  bdl_K (i w) {A : Test Z} : 0 ≤ A → Bdl (K i w A)
  ht_K (i) {w} {A : Test Z} : 0 ≤ A → μ A < w → w * ht (K i w A) = T.hgt w A
  const_Γ (i w A) : Const (Γ i w A)
  on_Γ (i w) {R A} : Alg A → On R A → On (S i ∪ R) (Γ i w A)
  Γ_inf (i w) {A B} : Alg A → Alg B → Γ i w (A ⊓ B) = Γ i w A ⊓ Γ i w B
  Γ_const {i} (w) {X} : Const X → On (S i)ᶜ X → Γ i w X = X
  rk_Γ {i w A} : 0 < w → Alg A → On (S i)ᶜ A → w * rk (Γ i w A) = h0 ⊥ A w
  symm {i j} (w v) {A : Test Z} : i ≠ j → 0 ≤ A → Γ j v (K i w A) = Γ i w (K j v (star A : Test Z))
  leading {y j} (w v z) {ψ f : Test Z} {ε : ℝ} : y ≠ j → 0 ≤ ψ → 0 ≤ f → 0 < ε → ∃ Y, Bdl Y ∧ On (S j) Y ∧
    exc Y (K j v (f + sh z ψ : Test Z)) ≤ ε ∧ ∀ᶠ δ in 𝓝[>] 0, ∀ χ χ', Layer δ z χ χ' → Γ y w (K j v ψ) ⊓ K y w χ ⊓ K j v f ≤ K y w χ' ⊔ Y
  freeze (s : Finset ℕ) {w : ℕ → ℝ} {φ : ℕ → Z → ℝ} {X} : Const X → (∀ i ∈ s, 0 < w i ∧ IsBoundedProfile (φ i)) → ∃ Q : ℕ → L.Sub Unit,
    rk (X ⊓ s.inf fun i => K i (w i) (φ i)) = rk (X ⊓ s.inf Q) ∧ ∀ i ∈ s, Const (Q i) ∧ On (S i) (Q i) ∧
      ∀ A, Alg A → On (S i)ᶜ A → w i * rk (Γ i (w i) A ⊓ Q i) = h0 ⊥ A (w i - mass (φ i))

theorem eventually_add_mul_lt {a b : ℝ} (l : a < b) (c : ℝ) : ∀ᶠ h in 𝓝[>] 0, a + h * c < b :=
  nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))

theorem le_sup_inf {X Q A B : L.Sub Unit} (a : Indep A Q) (b : Indep B Q) (h : X ≤ Q ⊔ A) (k : X ≤ Q ⊔ B) : X ≤ Q ⊔ A ⊓ B := by
  have e : Q.pow Unit = Q := by apply GaussianFoundations.Lin.Sub.ext; intro x; simp
  have := inf_sup_pow a b
  simp only [e, sup_comm _ Q] at this
  exact this ▸ le_inf h k

theorem le_sup_finsetInf {α : Type} {s : Finset α} {X Q : L.Sub Unit} {A : α → L.Sub Unit} (a : ∀ i ∈ s, Indep (A i) Q)
    (h : ∀ i ∈ s, X ≤ Q ⊔ A i) : X ≤ Q ⊔ s.inf A :=
  (inf_induction (p := fun B => Indep B Q ∧ X ≤ Q ⊔ B) (by simp) (fun _ h _ k => ⟨h.1.inf_left k.1, le_sup_inf h.1 k.1 h.2 k.2⟩)
    fun i hi => ⟨a i hi, h i hi⟩).2

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {s : Finset ℕ} {w w' : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {f : ℕ → Test Z} {i j c : ℕ} {v : ℝ}
  {A B : L.Sub Unit} {φ φ' : Z → ℝ}

theorem free_K (h : c ≠ i) (v φ) : On (P.S c)ᶜ (P.K i v φ) := On.compl (P.on_K ..) (P.disjoint h)

theorem free_Γ (h : c ≠ i) (v) (a : P.Alg A) (o : On (P.S c)ᶜ A) : On (P.S c)ᶜ (P.Γ i v A) :=
  On.compl (P.on_Γ i v a o) (Set.disjoint_union_right.2 ⟨P.disjoint h, disjoint_compl_right⟩)

theorem K_anti (i v) (h : IsBoundedProfile φ) (k : IsBoundedProfile φ') (l : φ ≤ φ') : P.K i v φ' ≤ P.K i v φ := by
  rw [← sup_eq_right.2 l, P.K_sup i v h k]; exact inf_le_left

theorem width_mul_excess_le_mass_sub (i) (p : 0 < v) (h : IsBoundedProfile φ) (k : IsBoundedProfile φ') (l : φ ≤ φ') : v * exc (P.K i v φ) (P.K i v φ') ≤ mass φ' - mass φ := by
  rw [excess_of_ge₂ (P.K_anti i v h k l), mul_sub, P.rk_K i p h, P.rk_K i p k]
  have := mass_mono h.1 k.1 l; grind

theorem K_zero (i) (p : 0 < v) : P.K i v 0 = ⊤ :=
  eq_of_le_of_rk_le le_top (by simpa [p.le, p.ne'] using (P.rk_K i p (isBoundedProfile_of_nonneg le_rfl)).ge |> (le_of_mul_le_mul_left (a := v) (b := 1) <| by simpa [p.le] using ·) <| p)

@[simp] theorem Γ_top (i v) : P.Γ i v ⊤ = ⊤ := P.Γ_const v (Class.top _) (Class.top _)
@[simp] theorem Γ_bot (i v) : P.Γ i v ⊥ = ⊥ := P.Γ_const v (Class.bot _) (Class.bot _)

theorem Γ_mono (i v) (a : P.Alg A) (b : P.Alg B) (l : A ≤ B) : P.Γ i v A ≤ P.Γ i v B := by
  rw [← inf_eq_left.2 l, P.Γ_inf i v a b]; exact inf_le_right

theorem Γ_finsetInf (i v) {α : Type} {s : Finset α} {A : α → L.Sub Unit} (a : ∀ j ∈ s, P.Alg (A j)) :
    P.Γ i v (s.inf A) = s.inf fun j => P.Γ i v (A j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => rw [forall_mem_cons] at a; rw [inf_cons, inf_cons, P.Γ_inf i v a.1 (P.Alg.finsetInf a.2), ih a.2]

theorem slopesLe_K (i v) {A : Test Z} (h : 0 ≤ A) : SlopesLe 0 ⊥ (P.K i v A) (-ν A) := by
  obtain e | p := (ν_nonneg h).eq_or_lt
  · simpa [← e] using slopesLe_bot _
  have k : P.K (i + 1) (ν A) (star A : Test Z) = ⊥ := by simpa [p.ne'] using P.rk_K (i + 1) p (isBoundedProfile_of_nonneg (Test.star_nonneg h))
  rw [slopesLe_iff (isSubbundlePair_bot (P.bdl_K i v h)), neg_neg, ← P.rk_Γ p (P.alg_K ..) (P.free_K i.succ_ne_self ..),
    P.symm _ _ i.ne_add_one h, k]
  simp [rk_bot]

def KernelInfimum (s : Finset ℕ) (w : ℕ → ℝ) (φ : ℕ → Z → ℝ) : L.Sub Unit := s.inf fun i => P.K i (w i) (φ i)

theorem bdl_Ks_of_nonneg (w) (h : ∀ i ∈ s, 0 ≤ f i) : Bdl (P.KernelInfimum s w (f ·)) := Bdl.finsetInf fun i hi => P.bdl_K _ _ (h i hi)

theorem on_compl_kernelInfimum (h : c ∉ s) (w φ) : On (P.S c)ᶜ (P.KernelInfimum s w φ) := Class.finsetInf _ fun _ _ => P.free_K (by grind) ..

theorem slopesLe_kernelInfimum (w) (h : ∀ i ∈ s, 0 ≤ f i) : SlopesLe 0 ⊥ (P.KernelInfimum s w (f ·)) (-∑ i ∈ s, ν (f i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using slopesLe_bot _
  | cons j s n ih =>
    rw [forall_mem_cons] at h; rw [KernelInfimum, inf_cons, sum_cons, neg_add]
    exact (adds_sub_sub (P.bdl_K _ _ h.1) (P.bdl_Ks_of_nonneg w h.2) (On.indep_compl (P.on_K ..) (P.on_compl_kernelInfimum n ..))).le (P.slopesLe_K _ _ h.1) (ih h.2)

def D (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : L.Sub Unit :=
  s.inf fun j => (s.erase j).inf fun i => P.Γ j (w j) (P.K i (w i) (ψ i j))

def V (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := (∏ i ∈ s, w i) * rk (P.D s w ψ)

def F (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) (f : ℕ → Test Z) : L.Sub Unit := P.D s w ψ ⊓ P.KernelInfimum s w (f ·)

theorem le_D : A ≤ P.D s w ψ ↔ ∀ j ∈ s, ∀ i ∈ s, i ≠ j → A ≤ P.Γ j (w j) (P.K i (w i) (ψ i j)) := by
  simp only [D, Finset.le_inf_iff, mem_erase]; grind

theorem const_D (s w ψ) : P.Const (P.D s w ψ) := Class.finsetInf _ fun _ _ => Class.finsetInf _ fun _ _ => P.const_Γ ..
theorem isBundle_of_profile (s w ψ) : Bdl (P.D s w ψ) := (P.const_neutral (P.const_D ..)).1

theorem free_D (h : c ∉ s) (w ψ) : On (P.S c)ᶜ (P.D s w ψ) :=
  Class.finsetInf _ fun _ _ => Class.finsetInf _ fun _ _ => P.free_Γ (by grind) _ (P.alg_K ..) (P.free_K (by grind) ..)

theorem alg_F (s w ψ f) : P.Alg (P.F s w ψ f) := P.Alg.inf (P.const_alg (P.const_D ..)) (P.Alg.finsetInf fun _ _ => P.alg_K ..)
theorem free_F (h : c ∉ s) (w ψ f) : On (P.S c)ᶜ (P.F s w ψ f) := Class.inf _ (P.free_D h ..) (P.on_compl_kernelInfimum h ..)
theorem bdl_F_of_nonneg (w ψ) (h : ∀ i ∈ s, 0 ≤ f i) : Bdl (P.F s w ψ f) := Bdl.inf (P.isBundle_of_profile ..) (P.bdl_Ks_of_nonneg w h)

section
variable (hc : c ∉ s) (h : Sym ψ') (hw : ∀ i ∈ s, w' i = w i) (e : ∀ i ∈ s, ∀ j ∈ s, ψ' i j = ψ i j) (hf : ∀ i ∈ s, ψ' i c = f i)
include hc h hw e hf

theorem D_insert : P.D (insert c s) w' ψ' = P.Γ c (w' c) (P.F s w ψ f) := by
  rw [F, KernelInfimum, P.Γ_inf _ _ (P.const_alg (P.const_D ..)) (P.Alg.finsetInf fun _ _ => P.alg_K ..),
    P.Γ_const _ (P.const_D ..) (P.free_D hc ..), P.Γ_finsetInf _ _ fun _ _ => P.alg_K ..]
  have n : ∀ i ∈ s, i ≠ c := by grind
  have k : ∀ j ∈ s, P.Γ j (w j) (P.K c (w' c) (ψ' c j)) = P.Γ c (w' c) (P.K j (w j) (f j)) := fun j hj => by
    rw [P.symm _ _ (n j hj).symm (h.nonneg _ _), h.star, hf j hj]
  refine eq_of_forall_le_iff fun X => ?_
  simp +contextual only [le_D, forall_mem_insert, le_inf_iff, Finset.le_inf_iff, hw, e, hf, k]
  clear * - n; grind

theorem rk_sections (p : 0 < w' c) (a : P.Alg A) (o : On (P.S c)ᶜ A) :
    (∏ i ∈ insert c s, w' i) * rk (P.Γ c (w' c) A ⊓ P.D (insert c s) w' ψ') = (∏ i ∈ s, w i) * h0 ⊥ (A ⊓ P.F s w ψ f) (w' c) := by
  rw [P.D_insert hc h hw e hf, ← P.Γ_inf _ _ a (P.alg_F ..), ← P.rk_Γ p (P.Alg.inf a (P.alg_F ..)) (Class.inf _ o (P.free_F hc ..)),
    prod_insert hc, prod_congr rfl hw]
  ring

theorem V_insert (p : 0 < w' c) : P.V (insert c s) w' ψ' = (∏ i ∈ s, w i) * h0 ⊥ (P.F s w ψ f) (w' c) := by
  simpa [V] using P.rk_sections hc h hw e hf p (Class.top _) (Class.top _)

end

theorem rk_fibre (h : Sym ψ) {φ : ℕ → Z → ℝ} (hφ : ∀ i ∈ s, IsBoundedProfile (φ i) ∧ mass (φ i) < w i) :
    (∏ i ∈ s, w i) * rk (P.D s w ψ ⊓ P.KernelInfimum s w φ) = P.V s (fun i => w i - mass (φ i)) ψ := by
  obtain ⟨Q, e, hQ⟩ := P.freeze s (w := w) (P.const_D s w ψ) fun i hi => ⟨(mass_nonneg (hφ i hi).1.2).trans_lt (hφ i hi).2, (hφ i hi).1⟩
  suffices ∀ t ⊆ s, ∀ u : ℕ → ℝ, (∀ i ∈ s, u i = if i ∈ t then w i else w i - mass (φ i)) →
    (∏ i ∈ s, u i) * rk (t.inf Q ⊓ P.D s u ψ) = P.V s (fun i => w i - mass (φ i)) ψ by
    rw [KernelInfimum, e, inf_comm, this s subset_rfl w (by simp +contextual)]
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ u hu
    have : P.D s u ψ = P.D s (fun i => w i - mass (φ i)) ψ := eq_of_forall_le_iff (by simp +contextual [le_D, hu])
    simp [V, this, prod_congr rfl hu]
  | insert c t hc ih =>
    intro l u hu
    obtain ⟨m, l⟩ := insert_subset_iff.1 l
    obtain ⟨r, n, rfl⟩ : ∃ r, c ∉ r ∧ insert c r = s := ⟨s.erase c, by simp, insert_erase m⟩
    have k : P.Const (t.inf Q) := Class.finsetInf _ fun i hi => (hQ i (l hi)).1
    have o : On (P.S c)ᶜ (t.inf Q) := Class.finsetInf _ fun i hi => On.compl (hQ i (l hi)).2.1 (P.disjoint (ne_of_mem_of_not_mem hi hc).symm)
    have x := P.rk_sections (w := u) (w' := update u c (w c - mass (φ c))) n h (fun i hi => update_of_ne (ne_of_mem_of_not_mem hi n) ..)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) (by simpa using (hφ c m).2) (P.const_alg k) o
    rw [P.Γ_const _ k o, ih l _ (by clear * - hu hc; grind), update_self,
      ← (hQ c m).2.2 _ (P.Alg.inf (P.const_alg k) (P.alg_F ..)) (Class.inf _ o (P.free_F n ..)),
      P.Γ_inf _ _ (P.const_alg k) (P.alg_F ..), P.Γ_const _ k o] at x
    rw [x, P.D_insert n h (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl, prod_insert n, show u c = w c by simp [hu c m],
      inf_insert, inf_assoc, inf_comm]
    ring

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/SlopeLowerBound.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function
variable {Z : Flow} {L : Lin} [World L]

def Adm (s : Finset ℕ) (n : ℕ → ℝ) (f : ℕ → Test Z) : Prop := ∀ i ∈ s, 0 ≤ f i ∧ μ (f i) ≤ n i

theorem Adm.update {s n y} {f : ℕ → Test Z} {g} (h : Adm s n f) (p : 0 ≤ g) (l : μ g ≤ n y) : Adm s n (update f y g) := fun i hi => by
  by_cases e : i = y
  exacts [by simp [*], by simpa [e] using h i hi]

theorem excess_step_le₅ {A B : L.Sub Unit} {a : ℝ} (h : IsSubbundlePair A B) (k : SlopesLe 0 ⊥ A (-a)) {v : ℝ} (l : a ≤ v) :
    (v - a) * exc A (step ⊥ B (-v)) ≤ ht A - rk A * a := by
  have q := isSubbundlePair_bot h.1
  have x := slopesLe_zero.1 k _ (bundle_step q (-v)) bot_le (step_le q _)
  have y := ht_step_le_right q (-v)
  have z := excess_mono₃ (le_refl A) (step_mono q (isSubbundlePair_bot h.2) le_rfl h.3 (-v))
  rw [excess_of_ge₂ (step_le q _)] at z; rw [ht_bot, rk_bot] at x
  nlinarith

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {s : Finset ℕ} {w n n' : ℕ → ℝ} {f : ℕ → Test Z} {y : ℕ} {v C : ℝ} {M : L.Sub Unit}

theorem Ks_eq_erase_inf (h : y ∈ s) (w φ) : P.KernelInfimum s w φ = P.KernelInfimum (s.erase y) w φ ⊓ P.K y (w y) (φ y) := by
  conv_lhs => rw [← insert_erase h, KernelInfimum, inf_insert, inf_comm]
  rfl

theorem Ks_congr_of_eqOn (w) {φ φ' : ℕ → Z → ℝ} (h : ∀ i ∈ s, φ i = φ' i) : P.KernelInfimum s w φ = P.KernelInfimum s w φ' := inf_congr rfl fun i hi => by rw [h i hi]

theorem inf_K_inf {a b m : ℝ} (h : ∀ φ, IsBoundedProfile φ → mass φ ≤ m → rk (M ⊓ P.K y v φ) = a + b * mass φ) {A B : Z → ℝ} (p : IsBoundedProfile A) (q : IsBoundedProfile B)
    (l : mass (A ⊔ B) ≤ m) : M ⊓ P.K y v A ⊔ M ⊓ P.K y v B = M ⊓ P.K y v (A ⊓ B) := by
  refine eq_of_le_of_rk_le (sup_le (inf_le_inf_left _ (P.K_anti _ _ (p.inf q) p inf_le_left))
    (inf_le_inf_left _ (P.K_anti _ _ (p.inf q) q inf_le_right))) ?_
  have e := rk_sup_add_inf (M ⊓ P.K y v A) (M ⊓ P.K y v B)
  have h {φ} (k : IsBoundedProfile φ) (x : φ ≤ A ⊔ B) := h φ k ((mass_mono k.1 (p.sup q).1 x).trans l)
  rw [← inf_inf_distrib_left, ← P.K_sup _ _ p q, h (p.sup q) le_rfl, h p le_sup_left, h q le_sup_right] at e
  rw [h (p.inf q) inf_le_sup]
  linear_combination -e + b * p.mass_sup q

theorem rk_K_eq (y) (p : 0 < v) (φ) (k : IsBoundedProfile φ) (l : mass φ ≤ v) : rk (P.K y v φ) = 1 + -v⁻¹ * mass φ := by
  have := P.rk_K y p k
  rw [max_eq_left (by linarith)] at this; field_simp; linarith

theorem K_inf (y) (h : 0 < v) {A B : Z → ℝ} (p : IsBoundedProfile A) (q : IsBoundedProfile B) (l : mass (A ⊔ B) ≤ v) : P.K y v (A ⊓ B) = P.K y v A ⊔ P.K y v B := by
  simpa using (P.inf_K_inf (M := ⊤) (by simpa only [top_inf_eq] using P.rk_K_eq y h) p q l).symm

theorem slopesGe_of_affine (hM : Bdl M) (pw : ∀ i ∈ s, 0 < w i) (hf : ∀ i ∈ s, 0 ≤ f i ∧ T.Fits (f i) (n i) (n' i)) (hv : ∑ i ∈ s, n' i < v)
    (affine : ∀ g, Adm s n g → ∀ y ∈ s, ∃ a b, ∀ φ, IsBoundedProfile φ → mass φ ≤ n y → rk (M ⊓ P.KernelInfimum (s.erase y) w (g ·) ⊓ P.K y (w y) φ) = a + b * mass φ)
    (hC : 0 ≤ C) (height : ∀ g, Adm s n g → ht (M ⊓ P.KernelInfimum s w (g ·)) - rk (M ⊓ P.KernelInfimum s w (g ·)) * ∑ i ∈ s, ν (g i) ≤ C * ∑ i ∈ s, T.E (g i)) :
    SlopesGe 0 ⊥ (M ⊓ P.KernelInfimum s w (f ·)) (-v) := by
  have b := Bdl.inf hM (P.bdl_Ks_of_nonneg w fun i hi => (hf i hi).1)
  suffices ∀ t ⊆ s, ∀ η > 0, ∃ ε > 0, ∀ g, Adm s n g → (∀ i ∈ s, f i ≤ g i ∧ ν (g i) ≤ n' i ∧ if i ∈ t then g i = f i else T.E (g i) ≤ ε) →
      exc (M ⊓ P.KernelInfimum s w (g ·)) (step ⊥ (M ⊓ P.KernelInfimum s w (f ·)) (-v)) ≤ η by
    refine (step_eq_right (isSubbundlePair_bot b)).1 ((step_le (isSubbundlePair_bot b) _).antisymm (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)))
    refine le_of_forall_gt_imp_ge_of_dense fun η p => (this s subset_rfl η p).elim fun ε h => ?_
    exact h.2 f (fun i hi => ⟨(hf i hi).1, (hf i hi).2.le.1⟩) fun i hi => ⟨le_rfl, (hf i hi).2.le.2, by simp [hi]⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ η p
    obtain ⟨ε, q, l⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 hv) p) (C * s.card)
    refine ⟨ε, q, fun g a h => ?_⟩
    have N := sum_le_sum fun i hi => (h i hi).2.1
    have E := sum_le_card_nsmul s (fun i => T.E (g i)) ε fun i hi => by simpa using (h i hi).2.2
    have k := P.bdl_Ks_of_nonneg w fun i hi => (a i hi).1
    have := (excess_step_le₅ ⟨Bdl.inf hM k, b, inf_le_inf_left _ (inf_mono_fun fun i hi => P.K_anti _ _ (isBoundedProfile_of_nonneg (hf i hi).1) (isBoundedProfile_of_nonneg (a i hi).1) (h i hi).1)⟩
      ((P.slopesLe_kernelInfimum w fun i hi => (a i hi).1).sub inf_le_right) (N.trans hv.le)).trans (height g a)
    rw [nsmul_eq_mul] at E
    by_contra! x
    nlinarith [mul_le_mul_of_nonneg_left E hC]
  | insert y t hy ih =>
    intro l η p
    obtain ⟨m, l⟩ := insert_subset_iff.1 l
    obtain ⟨η', p, H⟩ := (hf y m).2.span (hf y m).1 (pw y m) p
    obtain ⟨ε, q, ih⟩ := ih l η' p
    refine ⟨ε, q, fun g a h => ?_⟩
    obtain ⟨_, _, e⟩ := affine g a y m
    rw [P.Ks_eq_erase_inf m w (g ·), ← inf_assoc, show g y = f y by simpa using (h y m).2.2]
    refine H ε q (fun φ => exc (M ⊓ P.KernelInfimum (s.erase y) w (g ·) ⊓ P.K y (w y) φ) _) (fun A B p q l => ?_) (fun A p l => ?_) fun A l x x' E => ?_
    · rw [← P.inf_K_inf e p q l]; exact excess_sup_le₂ ..
    · refine le_trans (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add.2 (excess_triangle₄ ..)).trans ((excess_inf_inf ..).trans ?_)) (pw y m).le)
        (P.width_mul_excess_le_mass_sub y (pw y m) (isBoundedProfile_of_nonneg (hf y m).1) p l)
      simp
    · have := ih (update g y A) (a.update ((hf y m).1.trans l) x) fun i hi => by
        by_cases e : i = y
        exacts [by simp [e, hy, l, x', E], by simpa [e] using h i hi]
      rwa [P.Ks_eq_erase_inf m w (update g y A ·), P.Ks_congr_of_eqOn (s := s.erase y) (φ' := (g ·)) w (by simp +contextual), update_self, ← inf_assoc] at this

theorem slopesGe_K (y) {A : Test Z} {a b w : ℝ} (p : 0 ≤ A) (h : T.Fits A a b) (l : a < w) (l' : b < v) : SlopesGe 0 ⊥ (P.K y w A) (-v) := by
  have pw : 0 < w := by linarith [μ_nonneg p, h.le.1]
  simpa [KernelInfimum] using P.slopesGe_of_affine (s := {y}) (f := fun _ => A) (w := fun _ => w) (v := v) Bdl.top (fun _ _ => pw) (fun _ _ => ⟨p, h⟩) (by simpa)
    (fun g _ i hi => ⟨1, -w⁻¹, fun φ k x => by simpa [KernelInfimum, mem_singleton.1 hi] using P.rk_K_eq y pw φ k (x.trans l.le)⟩) (inv_pos.2 pw).le
    fun g k => by
      obtain ⟨k, x⟩ := k y (by simp)
      have := P.ht_K y k (x.trans_lt l)
      simp only [KernelInfimum, inf_singleton, top_inf_eq, sum_singleton, P.rk_K_eq y pw _ (isBoundedProfile_of_nonneg k) (x.trans l.le), Tr.hgt, mass_coe] at this ⊢
      field_simp; linarith

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/LayerDescent.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Filter Topology
variable {Z : Flow} {L : Lin} [World L] {ψ φ : Test Z}

theorem exists_test_le_near_and_two_mul_le_far (p : 0 ≤ φ) (z : Z) {δ : ℝ} (h : 0 < δ) :
    ∃ g : Test Z, 0 ≤ g ∧ (∀ σ, δ < dist σ z → 2 * φ σ ≤ g σ) ∧ ∀ᶠ σ in 𝓝 z, g σ ≤ φ σ := by
  obtain ⟨k, one, -, c, r⟩ := exists_continuous_one_zero_of_isCompact φ.bdd.compact isClosed_empty (by simp)
  obtain ⟨B, m, -, b⟩ := flowTestFunctions.dense (A := fun σ => 2 * (dist σ z / δ) * k σ) (by fun_prop) c.mul_left isOpen_univ (by simp) one_half_pos
  refine ⟨.mk _ (flowTestFunctions.mul m φ.mem), fun σ => mul_nonneg ((mul_nonneg (by positivity) (r σ).1).trans (b σ).1) (p σ), fun σ l => ?_, ?_⟩
  · by_cases e : φ σ = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by simpa [one (subset_tsupport _ e), one_le_div h] using l.le) (b σ).1) (p σ)
  · filter_upwards [(flowTestFunctions.continuous m).continuousAt.eventually_lt (continuousAt_const (y := 1)) ((b z).2.trans_lt (by norm_num))] with σ l
    exact mul_le_of_le_one_left (p σ) l.le

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {y : ℕ} {w c a b a' b' : ℝ}

structure Good (y : ℕ) (w c : ℝ) (χ : Z → ℝ) : Prop where
  prof : IsBoundedProfile χ
  bdl : Bdl (P.K y w χ)
  ge : SlopesGe 0 ⊥ (P.K y w χ) (-c)

theorem good (y) (p : 0 ≤ ψ) (h : T.Fits ψ a b) (l : a < w) (l' : b < c) : P.Good y w c ψ := ⟨isBoundedProfile_of_nonneg p, P.bdl_K _ _ p, P.slopesGe_K y p h l l'⟩

theorem spiral (p : 0 ≤ ψ) (q : 0 ≤ φ) (hψ : T.Fits ψ a b) (hφ : T.Fits φ a' b') (lw : a + a' < w) (lc : b + b' < c) (R : (Z → ℝ) → ℝ)
    (H : ∀ z ∈ tsupport φ, ∃ δ > 0, ∀ χ χ', Layer δ z χ χ' → P.Good y w c χ → P.Good y w c χ' → χ' ≤ ⇑(ψ + φ) → R χ ≤ R χ') :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ χ, P.Good y w c χ ∧ ⇑ψ ≤ χ ∧ χ ≤ ⇑(ψ + h • φ) ∧ R χ ≤ R ⇑(ψ + φ) := by
  classical
  choose! δ pδ H using H
  choose! g pg far near using fun z hz => exists_test_le_near_and_two_mul_le_far q z (pδ z hz)
  choose m fit using fun z => T.exists_fits (lt_add_one (μ (g z)))
  obtain ⟨t, ht, cover⟩ := φ.bdd.compact.elim_nhds_subcover _ near
  obtain ⟨C, hC⟩ := φ.bdd.bdd
  have pa := (μ_nonneg q).trans hφ.le.1; have pb := (ν_nonneg q).trans hφ.le.2
  have pw : 0 < w := by linarith [μ_nonneg p, hψ.le.1]
  have q' (σ) : 0 ≤ φ σ := q σ
  filter_upwards [eventually_mem_nhdsWithin, t.eventually_all.2 fun z hz => (eventually_add_mul_lt (pδ z (ht z hz)) (2 * C)).and
    ((eventually_add_mul_lt lw (μ (g z) + 1)).and (eventually_add_mul_lt lc (m z)))] with h (ph : 0 < h) small
  let Reach (x : ℝ) (χ : Z → ℝ) := (P.Good y w c χ ∧ ⇑ψ ≤ χ ∧ χ ≤ ⇑(ψ + φ) ∧ R χ ≤ R ⇑(ψ + φ)) ∧ ∀ σ, χ σ ≤ ψ σ + x * φ σ
  have top {x : ℝ} (l : 1 ≤ x) : ∃ χ, Reach x χ := ⟨_, ⟨P.good y (add_nonneg p q) (hψ.add hφ) lw lc, le_add_of_nonneg_right (a := ψ) q, le_rfl, le_rfl⟩,
    fun σ => by simpa using le_mul_of_one_le_left (q' σ) l⟩
  have round {x : ℝ} (px : 0 ≤ x) (k : ∃ χ, Reach (x + h + h) χ) : ∃ χ, Reach (x + h) χ := by
    obtain l | l := le_total 1 x
    · exact top (by linarith)
    suffices ∀ s ⊆ t, ∃ χ, Reach (x + h + h) χ ∧ ∀ z ∈ s, ∀ σ, χ σ ≤ ψ σ + x * φ σ + h * g z σ by
      obtain ⟨χ, r, k⟩ := this t subset_rfl
      refine ⟨χ, r.1, fun σ => ?_⟩
      by_cases e : φ σ = 0
      · simpa [e] using r.2 σ
      obtain ⟨z, hz, (i : g z σ ≤ φ σ)⟩ := Set.mem_iUnion₂.1 (cover (subset_tsupport _ e))
      nlinarith [k z hz σ]
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using k
    | insert z s _ ih =>
      intro i
      obtain ⟨hz, i⟩ := Finset.insert_subset_iff.1 i
      obtain ⟨χ, ⟨⟨G, lo, hi, r⟩, up⟩, k⟩ := ih i
      obtain ⟨s₁, s₂, s₃⟩ := small z hz
      have pg (σ) : 0 ≤ h * g z σ := mul_nonneg ph.le (pg z (ht z hz) σ)
      have lo' : ψ ≤ ψ + x • φ + h • g z := fun σ => by simp; nlinarith [pg σ, q' σ]
      have G' := P.good (w := w) (c := c) y (p.trans lo') ((hψ.add (hφ.smul px)).add ((fit z).smul ph.le)) (by nlinarith) (by nlinarith)
      have e := P.K_inf y pw G.1 G'.1 ((mass_mono (G.1.sup G'.1).1 (ψ + φ + h • g z).bdd (sup_le (fun σ => (hi σ).trans (le_add_of_nonneg_right (pg σ)))
        fun σ => by simp; nlinarith [q' σ])).trans (((hψ.add hφ).add ((fit z).smul ph.le)).le.1.trans s₂.le))
      have G'' : P.Good y w c (χ ⊓ ⇑(ψ + x • φ + h • g z)) :=
        ⟨G.1.inf G'.1, e ▸ Bdl.sup G.2 G'.2, by simpa only [e, sup_idem] using G.3.sup G'.3 (isSubbundlePair_bot G.2) (isSubbundlePair_bot G'.2)⟩
      refine ⟨_, ⟨⟨G'', le_inf lo lo', inf_le_of_left_le hi, (H z (ht z hz) _ _ ⟨G''.1, G.1, inf_le_left, fun σ => ?_, fun {σ} i => ?_⟩ G'' G hi).trans r⟩,
        fun σ => inf_le_of_left_le (up σ)⟩, (Finset.forall_mem_insert ..).2 ⟨fun σ => inf_le_right, fun z hz σ => inf_le_of_left_le (k z hz σ)⟩⟩
      · refine sub_le_iff_le_add.1 (le_inf (by linarith [pδ z (ht z hz)]) ?_)
        change χ σ - δ z ≤ ψ σ + x * φ σ + h * g z σ
        nlinarith [up σ, pg σ, le_of_abs_le (hC σ)]
      · by_contra! n
        simp at i; nlinarith [up σ, far z (ht z hz) σ n]
  have down (n : ℕ) : (∃ χ, Reach (n * h + h) χ) → ∃ χ, Reach h χ := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, zero_add]; exact id
    | succ n ih => rw [Nat.cast_succ, add_one_mul]; exact fun k => ih (round (by positivity) k)
  obtain ⟨n, l⟩ := exists_nat_ge (1 / h)
  obtain ⟨χ, ⟨G, lo, -, r⟩, up⟩ := down n (top (by linarith [(div_le_iff₀ ph).1 l]))
  exact ⟨χ, G, lo, up, r⟩

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/ImposingZeros.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Filter Topology Function MeasureTheory
variable {Z : Flow} {L : Lin} [World L] {A B Y N N' : L.Sub Unit} {W r : ℝ}

theorem h0_layer {K K' : L.Sub Unit} {u : ℝ} {R} (h : IsSubbundlePair K' K) (g : SlopesGe 0 ⊥ K (-u)) (g' : SlopesGe 0 ⊥ K' (-u)) (b : Bdl Y)
    (_ : On R K) (_ : On R K') (_ : On Rᶜ Y) (l : B ⊓ K ≤ K' ⊔ Y) (v : ℝ) :
    h0 ⊥ (B ⊓ K) (u + v) - h0 ⊥ (B ⊓ K') (u + v) ≤ exc K K' * h0 ⊥ Y v + (h0 ⊥ K u - h0 ⊥ K' u) * rk Y := by
  have e (Q : L.Sub Unit) : Q.pow Unit = Q := by apply GaussianFoundations.Lin.Sub.ext; intro x; simp
  have x := Rules.h0_subadd' (A := B ⊓ K) (isSubbundlePair_bot h.1) bot_le (u + v)
  have y := (adds_layer (isSubbundlePair_bot b) h).symm.h0_le_add (-u) (u + v)
  have z := Rules.h0_mono' (A' := K' ⊔ Y ⊓ K) h.1 le_sup_right
    (sup_le ((le_inf l inf_le_right).trans_eq (sup_inf_assoc_of_le _ h.3)) le_sup_left) (le_refl (u + v))
  rw [inf_assoc, inf_eq_right.2 h.3] at x
  simp only [e, bot_inf_eq, sup_bot_eq, neg_neg, neg_add_cancel_left, rk_bot, (g.quot bot_le).h0_eq h (neg_add_cancel u).ge] at y
  rw [g.h0_eq (isSubbundlePair_bot h.2) (by simp), g'.h0_eq (isSubbundlePair_bot h.1) (by simp), excess_of_ge₂ h.3]
  linarith

theorem eventually_near (A : L.Sub Unit) (v : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ Y, exc Y A ≤ δ → h0 ⊥ Y v < h0 ⊥ A v + ε ∧ rk Y < rk A + ε := by
  obtain ⟨b, h⟩ := Rules.exists_hp_le A v (half_pos p)
  filter_upwards [eventually_add_mul_lt (half_pos p) |b|, eventually_add_mul_lt p 1] with δ x y Y l
  exact ⟨by nlinarith [Rules.h0_le_hp b Y v, Rules.hp_le_hp_add_mul_exc b Y A v, abs_nonneg b], by linarith [rk_le_rk_add_excess Y A]⟩

theorem of_eventually_h0 {d : ℝ} (b : Bdl A) (h : ∀ᶠ v in atTop, W * h0 ⊥ A v = d + r * v) : W * rk A = r ∧ W * ht A = -d := by
  have x : Tendsto (fun v => (W * rk A - r) * v - d) atTop (𝓝 (W * ht A)) :=
    ((Rules.tendsto_sub_h0 b).const_mul W).congr' (h.mono fun v e => by linarith)
  have e : W * rk A - r = 0 := by
    simpa using tendsto_nhds_unique tendsto_const_nhds (((x.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub x).congr
      (f₂ := fun _ => W * rk A - r) fun v => by simp only [comp, id]; ring)
  exact ⟨sub_eq_zero.1 e, by simpa [e, eq_comm] using x⟩

theorem mul_mass_le {χ χ' d : Z → ℝ} {m : ℝ} (a : IsBdd χ) (b : IsBdd χ') (l : χ ≤ χ') (c : Continuous d) (h : ∀ σ, χ σ < χ' σ → m ≤ d σ) :
    m * (mass χ' - mass χ) ≤ (∫ σ, d σ * χ' σ) - ∫ σ, d σ * χ σ := by
  rw [← mass_sub b a, ← mass_smul, ← integral_sub (b.continuous_mul c).integrable (a.continuous_mul c).integrable]
  refine mass_mono ((b.sub a).smul m) ((b.continuous_mul c).sub (a.continuous_mul c)) fun σ => ?_
  obtain e | e := (l σ).eq_or_lt
  · simp [e]
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; nlinarith [h σ e]

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {y : ℕ} {a b a' b' c v : ℝ} {φ : Test Z}

theorem h0_K {w : ℝ} (g : P.Good y w c φ) (l : μ φ < w) : w * h0 ⊥ (P.K y w φ) c = c * (w - μ φ) - T.hgt w φ := by
  have x := P.rk_K y ((μ_nonneg g.1.2).trans_lt l) g.1
  rw [mass_coe, max_eq_left (by linarith)] at x
  rw [g.3.h0_eq (isSubbundlePair_bot g.2) (by simp), ← P.ht_K y g.1.2 l, ← x, ht_bot, rk_bot]; ring

theorem loss_le {ψ : Test Z} {w m : ℝ} {d : Z → ℝ} (p : 0 ≤ ψ) (q : 0 ≤ φ) (hψ : T.Fits ψ a b) (hφ : T.Fits φ a' b') (lw : a + a' < w)
    (lc : b + b' < c) (pW : 0 ≤ W) (hd : HasMean φ d m)
    (H : ∀ ε > 0, ∀ z ∈ tsupport φ, ∃ Y, Bdl Y ∧ On (P.S y)ᶜ Y ∧ W * h0 ⊥ Y v < d z + ε ∧ W * rk Y < r + ε ∧
      ∀ᶠ δ in 𝓝[>] 0, ∀ χ χ', Layer δ z χ χ' → χ' ≤ ⇑(ψ + φ) → B ⊓ P.K y w χ ≤ P.K y w χ' ⊔ Y) :
    w * W * (h0 ⊥ (B ⊓ P.K y w ψ) (c + v) - h0 ⊥ (B ⊓ P.K y w ⇑(ψ + φ)) (c + v)) ≤ m + r * (c * μ φ + (T.hgt w (ψ + φ) - T.hgt w ψ)) := by
  have pa := (μ_nonneg q).trans hφ.le.1; have pb := (ν_nonneg q).trans hφ.le.2
  have pw : 0 < w := by linarith [μ_nonneg p, hψ.le.1]
  let e (χ : Z → ℝ) := w * h0 ⊥ (P.K y w χ) c
  let Φ (χ : Z → ℝ) := w * W * h0 ⊥ (B ⊓ P.K y w χ) (c + v)
  have good (t : ℝ) (h : t ∈ Set.Icc 0 1) : P.Good y w c ⇑(ψ + t • φ) ∧ e ⇑(ψ + t • φ) = c * (w - μ (ψ + t • φ)) - T.hgt w (ψ + t • φ) := by
    have k := hψ.add (hφ.smul h.1)
    have g := P.good (w := w) (c := c) y (add_nonneg p (Test.smul_nonneg h.1 q)) k (by nlinarith [h.2]) (by nlinarith [h.2])
    exact ⟨g, P.h0_K g (by nlinarith [h.2, k.le.1])⟩
  have g₀ := good 0 (by simp); have g₁ := good 1 (by simp)
  rw [zero_smul, add_zero] at g₀; rw [one_smul, map_add] at g₁
  have anti {χ χ'} (x : IsBoundedProfile χ) (x' : IsBoundedProfile χ') (l : χ ≤ χ') : e χ' ≤ e χ :=
    mul_le_mul_of_nonneg_left (Rules.h0_bot_mono (P.K_anti _ _ x x' l) le_rfl) pw.le
  have step {χ χ' Y} (g : P.Good y w c χ) (g' : P.Good y w c χ') (l : χ ≤ χ') (b : Bdl Y) (o : On (P.S y)ᶜ Y) (i : B ⊓ P.K y w χ ≤ P.K y w χ' ⊔ Y) :
      Φ χ - Φ χ' ≤ W * h0 ⊥ Y v * (mass χ' - mass χ) + W * rk Y * (e χ - e χ') := by
    have x := mul_le_mul_of_nonneg_left (h0_layer ⟨g'.2, g.2, P.K_anti _ _ g.1 g'.1 l⟩ g.3 g'.3 b (P.on_K ..) (P.on_K ..) o i v) (mul_nonneg pw.le pW)
    have x' := mul_le_mul_of_nonneg_left (P.width_mul_excess_le_mass_sub y pw g.1 g'.1 l) (mul_nonneg pW (Rules.h0_bot_nonneg Y v))
    simp only [Φ, e]; linarith
  suffices ∀ ε > 0, Φ ψ - Φ ⇑(ψ + φ) ≤ m + ε * μ φ + (r + ε) * (e ψ - e ⇑(ψ + φ)) by
    by_contra! n
    obtain ⟨ε, x, pε⟩ := ((eventually_add_mul_lt n (μ φ + (e ψ - e ⇑(ψ + φ)))).and eventually_mem_nhdsWithin).exists
    have := this ε pε
    simp only [g₀.2, g₁.2, Φ] at this x; linarith
  intro ε pε
  obtain ⟨cd, total⟩ := hd.add (.const φ ε)
  let I (χ : Z → ℝ) := ∫ σ, (d σ + ε) * χ σ
  have total : I ⇑(ψ + φ) = I ψ + (m + ε * μ φ) := by
    simp only [I, Test.coe_add, Pi.add_apply, mul_add, ← total]
    exact integral_add (ψ.bdd.continuous_mul cd).integrable (φ.bdd.continuous_mul cd).integrable
  have sp := P.spiral (y := y) p q hψ hφ lw lc (fun χ => Φ χ + I χ - (r + ε) * e χ) fun z hz => by
    obtain ⟨Y, b, o, x, x', h⟩ := H ε pε z hz
    obtain ⟨δ, ⟨h, pδ⟩, near⟩ := ((h.and eventually_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (eventually_closedBall_subset (continuousAt_const.eventually_lt cd.continuousAt x)))).exists
    refine ⟨δ, pδ, fun χ χ' l g g' up => ?_⟩
    have i : _ ≤ I χ' - I χ := mul_mass_le (m := W * h0 ⊥ Y v) l.1.1 l.2.1 l.le cd fun σ i => (near (l.near i)).le
    linarith [step g g' l.le b o (h χ χ' l up), mul_le_mul_of_nonneg_right x'.le (sub_nonneg.2 (anti l.1 l.2 l.le))]
  let err (t : ℝ) := W * h0 ⊥ (⊤ : L.Sub Unit) v * (t * μ φ) + |W - (r + ε)| * (e ψ - (c * (w - μ (ψ + t • φ)) - T.hgt w (ψ + t • φ)))
  have lim : Tendsto err (𝓝 0) (𝓝 0) := Continuous.tendsto' (by
    simp only [err, Tr.hgt, Tr.E, star_add, star_smul, star_trivial, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul]
    fun_prop) _ _ (by simp [err, g₀.2])
  refine sub_nonpos.1 (ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) ?_)
  filter_upwards [sp, Icc_mem_nhdsGT one_pos] with t ⟨χ, g, lo, up, k⟩ ht
  have i : _ ≤ I χ - I ψ := mul_mass_le (m := 0) ψ.bdd g.1.1 lo cd fun σ i => by
    obtain ⟨Y, -, -, x, -⟩ := H ε pε σ (subset_tsupport _ fun n => i.not_ge (by simpa [n] using up σ))
    exact (mul_nonneg pW (Rules.h0_bot_nonneg ..)).trans x.le
  have x := step g₀.1 g lo Bdl.top (Class.top _) (by simp)
  have x₁ := mul_le_mul_of_nonneg_left (mass_mono g.1.1 (Test.bdd _) up) (mul_nonneg pW (Rules.h0_bot_nonneg (⊤ : L.Sub Unit) v))
  have x₂ := mul_le_mul (le_abs_self (W - (r + ε))) (sub_le_sub_left (anti g.1 (good t ht).1.1 up) (e ψ)) (sub_nonneg.2 (anti g₀.1.1 g.1 lo)) (abs_nonneg _)
  simp only [rk_top, Nat.card_unique, Nat.cast_one, mass_coe, map_add, map_smul, smul_eq_mul] at x x₁
  simp only [err, ← (good t ht).2]
  linarith

variable {s : Finset ℕ} {w : ℕ → ℝ} {ψ : ℕ → ℕ → Test Z} {f : ℕ → Test Z}

theorem impose {α : ℝ → ℝ} {β : Z → ℝ → ℝ} (hy : y ∉ s) (h : Sym ψ) (p : ∀ i ∈ insert y s, 0 ≤ f i) (q : 0 ≤ φ)
    (hf : T.Fits (f y) a b) (hφ : T.Fits φ a' b') (lw : a + a' < w y) {u : ℝ} (lc : b + b' + v < u) (pW : 0 < W)
    (bN : Bdl N') (oN : On (P.S y)ᶜ N') (lN : N ≤ P.K y (w y) ⇑(f y + φ) ⊔ N')
    (falls : Falls φ (T.hgt (w y) (f y + φ) - T.hgt (w y) (f y)) α β)
    (H : ∀ z ∈ tsupport φ, ∀ v' ≥ v, W * h0 ⊥ (N' ⊓ P.F s w ψ fun j => f j + sh z (ψ j y)) v' = β z v') :
    w y * W * (h0 ⊥ (N ⊓ P.F (insert y s) w ψ f) u - h0 ⊥ (N ⊓ P.F (insert y s) w ψ (update f y (f y + φ))) u) ≤ α u := by
  obtain ⟨c, rfl⟩ : ∃ c, u = c + v := ⟨u - v, by ring⟩
  obtain ⟨r, affine, mean⟩ := falls
  obtain ⟨py, p⟩ := (Finset.forall_mem_insert ..).1 p
  have split (g) : N ⊓ P.F (insert y s) w ψ (update f y g) = N ⊓ P.D (insert y s) w ψ ⊓ P.KernelInfimum s w (f ·) ⊓ P.K y (w y) g := by
    rw [F, P.Ks_eq_erase_inf (s.mem_insert_self y), Finset.erase_insert hy, P.Ks_congr_of_eqOn (φ' := (f ·)) w (by grind)]; simp [inf_assoc]
  have split' := split (f y); rw [update_eq_self] at split'
  rw [split, split']
  refine (P.loss_le (r := r) py q hf hφ lw (by linarith) pW.le (mean v) fun ε pε z hz => ?_).trans ?_
  swap
  · linarith [(mean (c + v)).2, (((mean v).add (.const φ (r * c))).congr (g' := (β · (c + v))) (fun z => by linarith [affine z v, affine z (c + v)]) rfl).2]
  have rank := (of_eventually_h0 (Bdl.inf bN (P.bdl_F_of_nonneg w ψ fun j hj => add_nonneg (p j hj) (shift_nonneg (h.nonneg j y) z : 0 ≤ sh z _)))
    ((eventually_ge_atTop v).mono fun v l => (H z hz v l).trans (affine z v))).1
  obtain ⟨η, near, pη⟩ := ((eventually_near (N' ⊓ P.F s w ψ fun j => f j + sh z (ψ j y)) v (div_pos pε pW)).and eventually_mem_nhdsWithin).exists
  obtain ⟨η', pη', small⟩ := exists_pos_mul_lt pη (s.card : ℝ)
  have ne (j) (hj : j ∈ s) : y ≠ j := (ne_of_mem_of_not_mem hj hy).symm
  choose! Y bY oY eY lY using fun j hj => P.leading (w y) (w j) z (ne j hj) (h.nonneg j y) (p j hj) pη'
  have oY (j hj) := On.compl (oY j hj) (P.disjoint (ne j hj))
  have sum (t : Finset ℕ) (A : ℕ → L.Sub Unit) : exc (t.inf Y) (t.inf A) ≤ ∑ j ∈ t, exc (Y j) (A j) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t _ ih => simp only [Finset.inf_cons, Finset.sum_cons]; exact (excess_inf_inf ..).trans (by linarith)
  obtain ⟨x, x'⟩ := near (N' ⊓ (P.D s w ψ ⊓ s.inf Y)) (by
    grw [F, KernelInfimum, excess_inf_inf, excess_inf_inf, sum, Finset.sum_le_card_nsmul _ _ _ eY]; simpa using small.le)
  have cancel := mul_div_cancel₀ ε pW.ne'
  refine ⟨_, Bdl.inf bN (Bdl.inf (P.isBundle_of_profile s w ψ) (Bdl.finsetInf bY)), Class.inf _ oN (Class.inf _ (P.free_D hy ..) (Class.finsetInf _ oY)),
    by linarith [H z hz v le_rfl, mul_lt_mul_of_pos_left x pW], by linarith [mul_lt_mul_of_pos_left x' pW], ?_⟩
  filter_upwards [s.eventually_all.2 lY] with δ lY χ χ' l up
  have i {A : L.Sub Unit} (o : On (P.S y)ᶜ A) : Indep A (P.K y (w y) χ') := (On.indep_compl (P.on_K ..) o).symm
  refine le_sup_inf (i oN) (i (Class.inf _ (P.free_D hy ..) (Class.finsetInf _ oY))) ?_
    (le_sup_inf (i (P.free_D hy ..)) (i (Class.finsetInf _ oY)) ?_ (le_sup_finsetInf (fun j hj => i (oY j hj)) fun j hj => le_trans ?_ (lY j hj χ χ' l)))
  · exact inf_le_of_left_le (inf_le_of_left_le (inf_le_of_left_le (lN.trans (sup_le_sup_right (P.K_anti _ _ l.2 (isBoundedProfile_of_nonneg (add_nonneg py q)) up) _))))
  · exact le_sup_of_le_right (inf_le_of_left_le (inf_le_of_left_le (inf_le_of_right_le
      (P.le_D.2 fun j hj i hi => P.le_D.1 le_rfl j (by simp [hj]) i (by simp [hi])))))
  · rw [inf_right_comm _ (P.K y _ _)]
    exact inf_le_inf_right _ (inf_le_inf (inf_le_of_right_le (P.le_D.1 le_rfl y (by simp) j (by simp [hj]) (ne j hj).symm)) (Finset.inf_le hj))

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/Secant.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {A B M X : L.Sub Unit} {c l : ℕ} {J : Finset ℕ} {w w' : ℕ → ℝ}

theorem PointEnsembleRules.Γ_sup (P : PointEnsembleRules L T) {R} {v : ℝ} (p : 0 < v) (a : P.Alg A) (b : Bdl A) (k : P.Const M) (oA : On R A) (fA : On (P.S c)ᶜ A)
    (oM : On (P.S c ∪ R)ᶜ M) : P.Γ c v A ⊔ M = P.Γ c v (A ⊔ M) := by
  have fM : On (P.S c)ᶜ M := On.mono oM (by simp)
  have m := P.const_alg k; have n := P.const_neutral k
  refine eq_of_le_of_rk_le (sup_le (P.Γ_mono _ _ a (P.Alg.sup a m) le_sup_left)
    ((P.Γ_const v k fM).ge.trans (P.Γ_mono _ _ m (P.Alg.sup a m) le_sup_right))) (le_of_mul_le_mul_left ?_ p)
  have i : Indep A M := On.indep_compl (On.inr oA) oM
  have e : M.pow Unit = M := by apply GaussianFoundations.Lin.Sub.ext; intro x; simp
  have x := ((adds_sup_pow (isSubbundlePair_bot b) n.1).alike_left n (Class.top _)).h0_eq v
  have y := h0_subadd (isSubbundlePair_bot n.1) ⟨n.1, Bdl.sup b n.1, le_sup_right⟩ v
  rw [e, bot_sup_eq] at x
  rw [x, h0_neutral (Class.bot _) n bot_le, max_eq_left p.le, ← P.rk_Γ p a fA] at y
  rw [P.rk_Γ p (P.Alg.sup a m) (Class.sup _ fA fM), (On.indep_compl (P.on_Γ c v a oA) oM).rk_sup]
  simp [rk_bot] at y; linarith

structure Leaves (L : Lin) [World L] (T : Tr Z) extends PointEnsembleRules L T where
  C : Finset ℕ
  f : Test Z
  (width m m' : ℝ)
  nonneg : 0 ≤ f
  fits : T.Fits f m m'
  small : C.card * m < width

namespace Leaves
variable (P : Leaves L T)

def span (J : Finset ℕ) : L.Sub Unit := J.sup fun j => P.K j P.width P.f

def sec (o : Option ℕ) (w : ℕ → ℝ) (c : ℕ) (A : L.Sub Unit) : L.Sub Unit := if some c = o then A else P.Γ c (w c) A

def N (o : Option ℕ) (w : ℕ → ℝ) (J : Finset ℕ) : L.Sub Unit :=
  (J.finsupp fun _ => P.C).inf fun p => P.C.sup fun c => P.sec o w c (P.span {j ∈ J | p j = c})

theorem alg_span (J) : P.Alg (P.span J) := Class.finsetSup _ fun _ _ => P.alg_K ..
theorem bdl_secant_span (J) : Bdl (P.span J) := Class.finsetSup _ fun _ _ => P.bdl_K _ _ P.nonneg
theorem free_span (h : c ∉ J) : On (P.S c)ᶜ (P.span J) := Class.finsetSup _ fun _ _ => P.free_K (by grind) ..

theorem on_span (J) : On (⋃ j ∈ J, P.S j) (P.span J) :=
  Class.finsetSup _ fun j h => On.mono (P.on_K ..) (Set.subset_iUnion₂ (s := fun j _ => P.S j) j h)

theorem mem_N (Q : Class L) {o} (h : ∀ t ⊆ J, Q (P.span t)) (k : ∀ t ⊆ J, ∀ c ∈ P.C, some c ≠ o → Q (P.Γ c (w c) (P.span t))) : Q (P.N o w J) :=
  Q.finsetInf fun _ _ => Q.finsetSup fun c hc => by rw [sec]; split; exacts [h _ (filter_subset ..), k _ (filter_subset ..) c hc ‹_›]

theorem alg_N (o w J) : P.Alg (P.N o w J) := P.mem_N _ (fun _ _ => P.alg_span _) fun _ _ _ _ _ => P.const_alg (P.const_Γ ..)
theorem isBundle_layer (o w J) : Bdl (P.N o w J) := P.mem_N _ (fun _ _ => P.bdl_secant_span _) fun _ _ _ _ _ => (P.const_neutral (P.const_Γ ..)).1

theorem free_N (w) (h : l ∉ J) (k : l ∈ P.C → l = c) : On (P.S l)ᶜ (P.N c w J) :=
  P.mem_N _ (fun _ _ => P.free_span (by grind)) fun _ _ _ _ _ => P.free_Γ (by grind) _ (P.alg_span _) (P.free_span (by grind))

theorem sec_mono (o w c) {J'} (h : J ⊆ J') : P.sec o w c (P.span J) ≤ P.sec o w c (P.span J') := by
  unfold sec; split; exacts [sup_mono h, P.Γ_mono _ _ (P.alg_span _) (P.alg_span _) (sup_mono h)]

@[simp] theorem N_empty (o w) : P.N o w ∅ = ⊥ :=
  le_bot_iff.1 ((inf_le (b := 0) (by simp [mem_finsupp_iff])).trans (by simp [sec, span]))

theorem N_le_insert (o w) (h : l ∉ J) : P.N o w J ≤ P.N o w (insert l J) := Finset.le_inf fun p hp =>
  (inf_le (b := p.erase l) (by simp only [mem_finsupp_iff, Finsupp.support_erase, Finsupp.erase_apply] at *; grind)).trans
    (sup_mono_fun fun c _ => P.sec_mono _ _ _ fun j => by simp only [mem_filter, Finsupp.erase_apply]; grind)

theorem N_insert_le (w) (hc : c ∈ P.C) (h : l ∉ J) (k : l ∉ P.C) : P.N c w (insert l J) ≤ P.K l P.width P.f ⊔ P.N c w J := by
  refine le_sup_finsetInf (fun p _ => (On.indep_compl (P.on_K ..) (Class.finsetSup _ fun i hi => ?_)).symm) fun p hp => ?_
  · have o := P.free_span (J := {j ∈ J | p j = i}) (c := l) (by simp [h])
    rw [sec]; split; exacts [o, P.free_Γ (by grind) _ (P.alg_span _) o]
  refine (inf_le (b := p.update l c) ?_).trans (Finset.sup_le fun i hi => le_trans ?_ (sup_le_sup_left (le_sup hi) _))
  · simp only [mem_finsupp_iff, subset_iff, Finsupp.mem_support_iff, Finsupp.coe_update] at *; grind
  by_cases e : i = c
  · simp only [sec, e, ↓reduceIte]
    exact (sup_mono (s₂ := insert l _) fun j => by simp only [mem_filter, mem_insert, Finsupp.coe_update]; grind).trans_eq sup_insert
  · exact le_sup_of_le_right (P.sec_mono _ _ _ fun j => by simp only [mem_filter, Finsupp.coe_update]; grind)

theorem le_N_insert {o} (J) (h : ∀ c ∈ P.C, X ≤ P.sec o w c (P.K l P.width P.f)) : X ≤ P.N o w (insert l J) := Finset.le_inf fun p hp =>
  have m := (mem_finsupp_iff.1 hp).2 l (by simp)
  le_sup_of_le m (le_trans (by simpa [span] using h _ m) (P.sec_mono (J := {l}) _ _ _ (by simp)))

theorem N_eq_Γ (hc : c ∈ P.C) (d : ∀ j ∈ J, j ∉ P.C) (pos : 0 < w' c) (e : ∀ i ≠ c, w' i = w i) : P.N none w' J = P.Γ c (w' c) (P.N c w J) := by
  rw [N, N, P.Γ_finsetInf _ _ fun _ _ => Class.finsetSup _ fun _ _ => by rw [sec]; split; exacts [P.alg_span _, P.const_alg (P.const_Γ ..)]]
  refine inf_congr rfl fun p _ => ?_
  rw [← insert_erase hc, sup_insert, sup_insert]
  refine Eq.trans (congrArg₂ _ (by simp [sec]) (sup_congr rfl (by simp +contextual [sec, e]))) ((P.Γ_sup (c := c)
    (M := (P.C.erase c).sup fun i => P.Γ i (w i) (P.span {j ∈ J | p j = i})) pos (P.alg_span {j ∈ J | p j = c}) (P.bdl_secant_span _)
    (Class.finsetSup _ fun _ _ => P.const_Γ ..) (P.on_span _) (P.free_span (by grind))
    (Class.finsetSup _ fun i hi => On.compl (P.on_Γ _ _ (P.alg_span _) (P.on_span _)) ?_)).trans
    (congrArg _ (congrArg₂ _ (by simp [sec]) (sup_congr rfl (by simp +contextual [sec])))))
  simp only [← set_biUnion_insert, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  exact fun _ _ _ _ => P.disjoint (by grind)

end Leaves
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/RiemannRoch.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter Topology
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {s : Finset ℕ} {w w' n n' : ℕ → ℝ} {ψ : ℕ → ℕ → Test Z} {f g : ℕ → Test Z} {y : ℕ} {v : ℝ}

def Tr.Wide (T : Tr Z) (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : Prop := Sym ψ ∧ ∃ m : ℕ → ℕ → ℝ,
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → T.Fits (ψ i j) (m i j) (m j i)) ∧ ∀ i ∈ s, ∑ j ∈ s.erase i, m i j < w i

namespace Tr.Wide

theorem mono (h : T.Wide s w ψ) (l : ∀ i ∈ s, w i ≤ w' i) : T.Wide s w' ψ :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i hi => (h.2 i hi).trans_le (l i hi)⟩⟩

theorem pos (h : T.Wide s w ψ) (hy : y ∈ s) : 0 < w y :=
  have ⟨h, _, k, l⟩ := h
  (sum_nonneg fun j hj => (μ_nonneg (h.nonneg y j)).trans (k y hy j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).le.1).trans_lt (l y hy)

theorem room (h : T.Wide s w ψ) : ∃ ε > 0, T.Wide s (fun i => w i - ε) ψ := by
  obtain ⟨h, m, k, l⟩ := h
  obtain ⟨ε, l, p⟩ := ((s.eventually_all.2 fun i hi => eventually_add_mul_lt (l i hi) 1).and eventually_mem_nhdsWithin).exists
  exact ⟨ε, p, h, m, k, fun i hi => by linarith [l i hi]⟩

theorem split (h : T.Wide (insert y s) w ψ) (hy : y ∉ s) : ∃ n n' : ℕ → ℝ, T.Wide s (fun i => w i - n i) ψ ∧
    (∀ i ∈ s, 0 ≤ ψ i y ∧ T.Fits (ψ i y) (n i) (n' i)) ∧ ∑ i ∈ s, n' i < w y := by
  obtain ⟨h, m, k, l⟩ := h
  refine ⟨(m · y), m y, ⟨h, m, fun i hi j hj => k i (by simp [hi]) j (by simp [hj]), fun i hi => ?_⟩,
    fun i hi => ⟨h.nonneg _ _, k i (by simp [hi]) y (by simp) (ne_of_mem_of_not_mem hi hy)⟩, erase_insert hy ▸ l y (by simp)⟩
  linarith [l i (by simp [hi]), sum_erase_insert hy hi (m i)]

theorem width_pos (h : T.Wide s (fun i => w i - n i) ψ) (a : Adm s n f) (i) (hi : i ∈ s) : 0 < w i := by
  linarith [h.pos hi, μ_nonneg (a i hi).1, (a i hi).2]

end Tr.Wide

namespace PointEnsembleRules
variable (P : PointEnsembleRules L T)

def Roch (s : Finset ℕ) : Prop := ∀ ⦃w n n' : ℕ → ℝ⦄ ⦃ψ⦄ ⦃f : ℕ → Test Z⦄ ⦃v⦄, T.Wide s (fun i => w i - n i) ψ →
  (∀ i ∈ s, 0 ≤ f i ∧ T.Fits (f i) (n i) (n' i)) → ∑ i ∈ s, n' i < v →
    SlopesGe 0 ⊥ (P.F s w ψ f) (-v) ∧ ∀ u, (∏ i ∈ s, w i) * (u * rk (P.F s w ψ f) - ht (P.F s w ψ f)) = T.euler s w ψ f u

theorem Roch.h0_eq {P : PointEnsembleRules L T} (H : P.Roch s) (h : T.Wide s (fun i => w i - n i) ψ) (hf : ∀ i ∈ s, 0 ≤ f i ∧ T.Fits (f i) (n i) (n' i))
    (hv : ∑ i ∈ s, n' i < v) : (∏ i ∈ s, w i) * h0 ⊥ (P.F s w ψ f) v = T.euler s w ψ f v := by
  obtain ⟨g, e⟩ := H h hf hv
  rw [← e, g.h0_eq (isSubbundlePair_bot (P.bdl_F_of_nonneg w ψ fun i hi => (hf i hi).1)) (by simp), ht_bot, rk_bot]; ring

def defect (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) (f : ℕ → Test Z) : ℝ := -((∏ i ∈ s, w i) * ht (P.F s w ψ f)) - T.euler s w ψ f 0

section
variable (ih : ∀ t ⊂ s, P.Roch t)
include ih

theorem volume_of_smaller (h : T.Wide s w ψ) : P.V s w ψ = T.χ s w ψ := by
  induction s using Finset.induction_on with
  | empty => simp [V, D, Tr.χ]
  | insert y s hy _ =>
    obtain ⟨n, n', k, hf, hv⟩ := h.split hy
    rw [P.V_insert hy h.1 (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (h.pos (by simp)),
      T.χ_eq_euler hy h.1 (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl, (ih s (ssubset_insert hy)).h0_eq k hf hv]

variable (h : T.Wide s (fun i => w i - n i) ψ)
include h

theorem rk_of_smaller {φ : ℕ → Z → ℝ} (a : ∀ i ∈ s, IsBoundedProfile (φ i) ∧ mass (φ i) ≤ n i) :
    (∏ i ∈ s, w i) * rk (P.D s w ψ ⊓ P.KernelInfimum s w φ) = T.χ s (fun i => w i - mass (φ i)) ψ := by
  rw [P.rk_fibre h.1 fun i hi => ⟨(a i hi).1, by linarith [h.pos hi, (a i hi).2]⟩]
  exact P.volume_of_smaller ih (h.mono fun i hi => by linarith [(a i hi).2])

theorem euler_of_smaller (a : Adm s n f) (v) : T.euler s w ψ f v = T.euler s w ψ f 0 + (∏ i ∈ s, w i) * rk (P.F s w ψ f) * v := by
  rw [T.euler_eq, F, P.rk_of_smaller ih h fun i hi => ⟨isBoundedProfile_of_nonneg (a i hi).1, (a i hi).2⟩]; rfl

theorem tendsto_defect (a : Adm s n f) :
    Tendsto (fun v => (∏ i ∈ s, w i) * h0 ⊥ (P.F s w ψ f) v - T.euler s w ψ f v) atTop (𝓝 (P.defect s w ψ f)) :=
  (((Rules.tendsto_sub_h0 (P.bdl_F_of_nonneg w ψ fun i hi => (a i hi).1)).const_mul _).neg.sub_const _).congr fun v => by
    rw [P.euler_of_smaller ih h a v]; ring

set_option maxHeartbeats 850000 in
theorem defect_le_update (a : Adm s n f) (m : y ∈ s) {φ : Test Z} (q : 0 ≤ φ) (l : μ (f y + φ) ≤ n y) :
    P.defect s w ψ f ≤ P.defect s w ψ (update f y (f y + φ)) := by
  refine le_of_tendsto_of_tendsto (P.tendsto_defect ih h a) (P.tendsto_defect ih h (a.update (add_nonneg (a y m).1 q) l)) ?_
  obtain ⟨t, hy, rfl⟩ : ∃ t, y ∉ t ∧ insert y t = s := ⟨s.erase y, by simp, insert_erase m⟩
  obtain ⟨x, x', k, fit, -⟩ := h.split hy
  obtain ⟨ε, p, k⟩ := k.room
  choose b hb using fun j => T.exists_fits (lt_add_of_pos_right (μ (f j)) p)
  obtain ⟨v, hv⟩ := φ.bdd.compact.bddAbove_image (f := fun z => ∑ j ∈ t, (b j + Z.exp z * x' j))
    (continuous_finsetSum t fun j _ => continuous_const.add (Z.continuous_exp.mul_const (x' j))).continuousOn
  have p' : 0 < (w y - n y) / 3 := div_pos (h.pos m) three_pos
  obtain ⟨c, hf⟩ := T.exists_fits (lt_add_of_pos_right (μ (f y)) p')
  obtain ⟨c', hφ⟩ := T.exists_fits (lt_add_of_pos_right (μ φ) p')
  filter_upwards [eventually_gt_atTop (c + c' + (v + 1))] with u hu
  have := P.impose (N := ⊤) hy h.1 (fun i hi => (a i hi).1) q hf hφ (by rw [map_add] at l; linarith) hu
    (prod_pos (s := t) fun i hi => h.width_pos a i (by simp [hi])) Bdl.top (Class.top _) (by simp) (T.falls hy h.1 w f φ) fun z hz v' l =>
    (top_inf_eq (P.F t w ψ _)).symm ▸ (ih t (ssubset_insert hy)).h0_eq (n := fun j => μ (f j) + ε + x j) (k.mono fun i hi => by linarith [(a i (by simp [hi])).2])
      (fun j hj => ⟨add_nonneg (a j (by simp [hj])).1 (shift_nonneg (fit j hj).1 z), (hb j).add ((fit j hj).2.shift z)⟩) (by linarith [hv ⟨z, hz, rfl⟩])
  simp only [top_inf_eq, prod_insert hy] at this ⊢
  linarith

theorem defect_mono (a : Adm s n f) (b : Adm s n g) (l : ∀ i ∈ s, f i ≤ g i) (e : ∀ i ∉ s, f i = g i) : P.defect s w ψ f ≤ P.defect s w ψ g := by
  suffices ∀ t ⊆ s, P.defect s w ψ f ≤ P.defect s w ψ (t.piecewise g f) by
    convert this s subset_rfl; ext1 i; by_cases hi : i ∈ s <;> simp [*]
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert y t hy k =>
    intro i
    obtain ⟨m, i⟩ := insert_subset_iff.1 i
    simpa [piecewise_insert, hy] using (k i).trans (P.defect_le_update ih h
      (fun j hj => by by_cases e : j ∈ t <;> simp [e, a j hj, b j hj]) m (sub_nonneg.2 (l y m)) (by simpa [hy] using (b y m).2))

theorem defect_nonneg (a : Adm s n f) : 0 ≤ P.defect s w ψ f := by
  refine le_trans ?_ (P.defect_mono ih h (f := s.piecewise 0 f) (fun i hi => by simpa [hi] using (μ_nonneg (a i hi).1).trans (a i hi).2) a
    (fun i hi => by simpa [hi] using (a i hi).1) (by simp +contextual))
  have : P.KernelInfimum s w (s.piecewise 0 f ·) = ⊤ := (Finset.inf_eq_top_iff ..).2 fun i hi => by simpa [hi] using P.K_zero i (h.width_pos a i hi)
  rw [defect, F, this, T.euler_zero w ψ (by simp +contextual), inf_top_eq, (P.const_neutral (P.const_D ..)).2]; simp

end

theorem roch (s : Finset ℕ) : P.Roch s := by
  induction s using Finset.strongInduction with | H s ih => ?_
  intro w n n' ψ f v h hf hv
  have a : Adm s n f := fun i hi => ⟨(hf i hi).1, (hf i hi).2.le.1⟩
  have pW := prod_pos (h.width_pos a)
  obtain ⟨C, pC, hC⟩ := T.exists_error s w ψ n
  have error {g} (a : Adm s n g) : P.defect s w ψ g + (∏ i ∈ s, w i) * (ht (P.F s w ψ g) - rk (P.F s w ψ g) * ∑ i ∈ s, ν (g i)) ≤ C * ∑ i ∈ s, T.E (g i) := by
    rw [defect]; linarith [neg_le_of_abs_le (hC g a), P.euler_of_smaller ih h a (∑ i ∈ s, ν (g i))]
  constructor
  ·
    refine P.slopesGe_of_affine (P.isBundle_of_profile ..) (h.width_pos a) hf hv (fun g a y hy => ?_) (div_nonneg pC pW.le) fun g a => ?_
    · obtain ⟨x, x', e⟩ := T.χ_affine hy (fun i => w i - μ (g i)) ψ
      refine ⟨(x + x' * w y) / ∏ i ∈ s, w i, -x' / ∏ i ∈ s, w i, fun φ p l => ?_⟩
      have := P.rk_of_smaller ih h (φ := update (g ·) y φ) fun i hi => by
        by_cases e : i = y
        exacts [by simp [e, p, l], by simp [e, isBoundedProfile_of_nonneg (a i hi).1, (a i hi).2]]
      rw [P.Ks_eq_erase_inf hy, P.Ks_congr_of_eqOn (φ' := (g ·)) w (by simp +contextual), update_self, ← inf_assoc,
        funext (apply_update (fun i φ => w i - mass φ) (fun i => ⇑(g i)) y φ)] at this
      field_simp; linarith [this.trans (e _)]
    · rw [div_mul_eq_mul_div, le_div_iff₀' pW, ← F]; linarith [error a, P.defect_nonneg ih h a]
  ·
    suffices P.defect s w ψ f = 0 by intro u; rw [defect] at this; linarith [P.euler_of_smaller ih h a u]
    refine (P.defect_nonneg ih h a).antisymm' (le_of_forall_gt fun η p => ?_)
    obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (C * s.card)
    choose! g l x _ E using fun i hi => (hf i hi).2.exists_ge p
    have b : Adm s n (s.piecewise g f) := fun i hi => by simp [hi, x, (a i hi).1.trans (l i hi)]
    have slope := slopesLe_zero.1 (P.slopesLe_kernelInfimum w fun i hi => (b i hi).1) _ (P.bdl_F_of_nonneg w ψ fun i hi => (b i hi).1) bot_le inf_le_right
    have E := sum_le_card_nsmul s (fun i => T.E (s.piecewise g f i)) ε fun i hi => by simp [hi, E]
    rw [ht_bot, rk_bot] at slope; rw [nsmul_eq_mul] at E
    linarith [error b, P.defect_mono ih h a b (by simp +contextual [l]) (by simp +contextual), mul_le_mul_of_nonneg_left slope pW.le,
      mul_le_mul_of_nonneg_left E pC]

theorem volume_eq (h : T.Wide s w ψ) : P.V s w ψ = T.χ s w ψ := P.volume_of_smaller (fun t _ => P.roch t) h

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/LargeWidths.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {c l i : ℕ} {J S s t : Finset ℕ} {w : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {u v B : ℝ}

theorem Sym.add (h : Sym ψ) (k : Sym ψ') : Sym (ψ + ψ') := ⟨fun i j => add_nonneg (h.1 i j) (k.1 i j), by simp [h.2, k.2]⟩

def mergeDivisors (l c : ℕ) (z : Z) (ψ : ℕ → ℕ → Test Z) (i j : ℕ) : Test Z :=
  ψ i j + ((if j = c then sh z (ψ i l) else 0) + star (if i = c then sh z (ψ j l) else 0))

theorem sym_add_star (h : ∀ i j, 0 ≤ ψ i j) : Sym fun i j => ψ i j + star (ψ j i) :=
  ⟨fun _ _ => add_nonneg (h _ _) (Test.star_nonneg (h _ _)), by simp [add_comm]⟩

theorem Sym.symmetric_mergeDivisors (h : Sym ψ) (l c z) : Sym (mergeDivisors l c z ψ) :=
  h.add (sym_add_star (ψ := fun i j => if j = c then sh z (ψ i l) else 0) fun _ _ => by split; exacts [shift_nonneg (h.1 _ _) z, le_rfl])

namespace Leaves
variable (P : Leaves L T)

theorem m_nonneg : 0 ≤ P.m := (μ_nonneg P.nonneg).trans P.fits.le.1
theorem m'_nonneg : 0 ≤ P.m' := (ν_nonneg P.nonneg).trans P.fits.le.2

def couple (S t : Finset ℕ) (i j : ℕ) : Test Z := (if i ∈ S ∧ j ∈ t then P.f else 0) + star (if j ∈ S ∧ i ∈ t then P.f else 0)

theorem sym_couple (S t) : Sym (P.couple S t) :=
  sym_add_star (ψ := fun i j => if i ∈ S ∧ j ∈ t then P.f else 0) fun _ _ => by split; exacts [P.nonneg, le_rfl]

@[simp] theorem couple_empty (t) : P.couple ∅ t = 0 := by funext i j; simp [couple]
@[simp] theorem couple_empty' (S) : P.couple S ∅ = 0 := by funext i j; simp [couple]

theorem couple_insert (h : l ∉ S) (t) : P.couple (insert l S) t = P.couple {l} t + P.couple S t := by
  funext i j; simp only [couple, Pi.add_apply]; rw [add_add_add_comm, ← star_add]
  congr 2 <;> grind

theorem couple_insert' (h : c ∉ t) (S) : P.couple S (insert c t) = P.couple S t + P.couple S {c} := by
  funext i j; simp only [couple, Pi.add_apply]; rw [add_add_add_comm, ← star_add]
  congr 2 <;> grind

def corank (J s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := ∑ S ∈ J.powerset, (-1) ^ S.card * T.χ s w (ψ + P.couple S P.C)

def χJ (J s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ :=
  ∑ S ∈ J.powerset, ((if S = ∅ then 1 else 0) - (-1) ^ S.card) * T.χ s w (ψ + P.couple S P.C)

def WeightedIntersectionRank (J s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := (∏ i ∈ s, w i) * rk (P.N none w J ⊓ P.D s w ψ)

theorem χJ_eq (J s w ψ) : P.χJ J s w ψ = T.χ s w ψ - P.corank J s w ψ := by simp [χJ, corank, sub_mul]

theorem χJ_insert (h : l ∉ J) (s w ψ) :
    P.χJ (insert l J) s w ψ = P.χJ J s w ψ + T.χ s w (ψ + P.couple {l} P.C) - P.χJ J s w (ψ + P.couple {l} P.C) := by
  suffices P.corank (insert l J) s w ψ = P.corank J s w ψ + -P.corank J s w (ψ + P.couple {l} P.C) by simp only [χJ_eq]; linarith
  simp only [corank, sum_powerset_insert h, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun S hS => ?_)
  have : l ∉ S := by grind
  simp [this, P.couple_insert this, add_assoc, pow_succ]

structure Widths (u : ℝ) (w : ℕ → ℝ) : Prop where
  centre {c : ℕ} : c ∈ P.C → u ≤ w c
  leaf {l : ℕ} : l ∉ P.C → w l = P.width

structure Cls (J : Finset ℕ) (B : ℝ) (ψ : ℕ → ℕ → Test Z) : Prop where
  sym : Sym ψ
  free {i j : ℕ} : i ∉ P.C → (j ∈ P.C → i ∈ J) → ψ i j = 0
  leaf {l c : ℕ} : l ∉ P.C → c ∈ P.C → T.Fits (ψ l c) P.m P.m'
  centre {i j : ℕ} : i ∈ P.C → j ∈ P.C → T.Fits (ψ i j) B B

variable {P}

theorem Widths.pos (h : P.Widths u w) (p : 0 < u) (i) : 0 < w i := by
  by_cases e : i ∈ P.C
  exacts [p.trans_le (h.centre e), h.leaf e ▸ (mul_nonneg (Nat.cast_nonneg _) P.m_nonneg).trans_lt P.small]

theorem Widths.update {u'} (h : P.Widths u' w) (k : u ≤ u') (hc : c ∈ P.C) (l : u ≤ v) : P.Widths u (update w c v) :=
  ⟨fun i => by have := h.centre i; grind, fun i => by have := h.leaf i; grind⟩

theorem Cls.mono {J'} (h : P.Cls J B ψ) (l : J' ⊆ J) : P.Cls J' B ψ := ⟨h.1, fun a b => h.2 a fun c => l (b c), h.3, h.4⟩

theorem Cls.couple (h : P.Cls (S ∪ J) B ψ) (d : ∀ l ∈ S, l ∉ P.C ∧ l ∉ J) (ht : t ⊆ P.C) : P.Cls J B (ψ + P.couple S t) where
  sym := h.sym.add (P.sym_couple ..)
  free {i j} a b := by simp [Leaves.couple, h.free (j := j) a (by grind), show i ∉ t by grind]; grind
  leaf {l c} a b := by
    by_cases e : l ∈ S ∧ c ∈ t
    · simpa [Leaves.couple, h.free (j := c) a (by grind), show l ∉ t by grind, e] using P.fits
    · simpa [Leaves.couple, show l ∉ t by grind, e] using h.leaf a b
  centre {i j} a b := by simpa [Leaves.couple, show i ∉ S by grind, show j ∉ S by grind] using h.centre a b

theorem Cls.wide (h : P.Cls J B ψ) (p : 0 ≤ B) (k : P.Widths u w) (l : P.C.card * B + ((s \ P.C) \ J).card * P.m' < u) : T.Wide s w ψ := by
  have m := P.m_nonneg; have m' := P.m'_nonneg
  have sum (r t : Finset ℕ) {x : ℝ} (p : 0 ≤ x) : ∑ j ∈ r, (if j ∈ t then x else 0) ≤ t.card * x := by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]; gcongr; exact inter_subset_right
  let M (i j) := if i ∈ P.C then (if j ∈ P.C then B else 0) + if j ∈ (s \ P.C) \ J then P.m' else 0 else if j ∈ P.C then P.m else 0
  have leaf {i} (j) (hi : i ∈ s) (a : i ∉ P.C) : T.Fits (ψ i j) (M i j) (M j i) := by
    by_cases! b : j ∈ P.C → i ∈ J
    · exact h.free a b ▸ T.fits_zero (by positivity) (by positivity)
    · simpa [M, a, b, hi] using h.leaf a b.1
  refine ⟨h.sym, M, fun i hi j hj _ => ?_, fun i _ => ?_⟩ <;> by_cases a : i ∈ P.C
  · by_cases b : j ∈ P.C
    exacts [by simpa [M, a, b] using h.centre a b, h.sym.star j i ▸ (leaf i hj b).star]
  · exact leaf j hi a
  · simp only [M, a, ↓reduceIte, sum_add_distrib]; grw [sum _ _ p, sum _ _ m', ← k.centre a]; exact l
  · simp only [M, a, ↓reduceIte]; exact (sum _ _ m).trans_lt (k.leaf a ▸ P.small)

theorem Cls.class_mergeDivisors {B'} {z : Z} (h : P.Cls J B ψ) (hl : l ∉ P.C) (hc : c ∈ P.C) (x : P.m' ≤ B') (y : Z.exp z * P.m ≤ B') :
    P.Cls J (B + (B' + B')) (mergeDivisors l c z ψ) := by
  have e {i} (a : i ∉ P.C) (j) : ThetaDivisorTraces.mergeDivisors l c z ψ i j = ψ i j := by simp [ThetaDivisorTraces.mergeDivisors, h.free a (absurd · hl), show i ≠ c by grind]
  have k {i} (a : i ∈ P.C) (j) : T.Fits (if j = c then sh z (ψ i l) else 0) B' B' := by
    split
    exacts [h.sym.star l i ▸ ((h.leaf hl a).star.shift z).mono x y, T.fits_zero (P.m'_nonneg.trans x) (P.m'_nonneg.trans x)]
  exact ⟨h.sym.symmetric_mergeDivisors .., fun a b => e a _ ▸ h.free a b, fun a b => e a _ ▸ h.leaf a b, fun a b => (h.centre a b).add ((k a _).add (k b _).star)⟩

variable (P)

theorem VJ_insert_eq_prod_mul_h0 {w' : ℕ → ℝ} {f : ℕ → Test Z} (hc : c ∈ P.C) (d : ∀ j ∈ J, j ∉ P.C) (n : c ∉ s) (h : Sym ψ') (p : 0 < w' c)
    (hw : ∀ i ≠ c, w' i = w i) (e : ∀ i ≠ c, ∀ j ≠ c, ψ' i j = ψ i j) (hf : ∀ i ≠ c, ψ' i c = f i) :
    P.WeightedIntersectionRank J (insert c s) w' ψ' = (∏ i ∈ s, w i) * h0 ⊥ (P.N c w J ⊓ P.F s w ψ f) (w' c) := by
  have k (i) (hi : i ∈ s) := ne_of_mem_of_not_mem hi n
  rw [WeightedIntersectionRank, P.N_eq_Γ hc d p hw, P.rk_sections n h (fun i hi => hw i (k i hi)) (fun i hi j hj => e i (k i hi) j (k j hj))
    (fun i hi => hf i (k i hi)) p (P.alg_N ..) (P.free_N w (d c · hc) fun _ => rfl)]

def Large (J : Finset ℕ) : Prop :=
  ∀ s, P.C ⊆ s → J ⊆ s → ∀ B ≥ 0, ∀ᶠ u in atTop, ∀ w ψ, P.Widths u w → P.Cls J B ψ → P.WeightedIntersectionRank J s w ψ = P.χJ J s w ψ

set_option maxHeartbeats 2400000 in
theorem stage (ih : P.Large J) (n : l ∉ J) (d : ∀ j ∈ insert l J, j ∉ P.C) (hC : P.C ⊆ s) (hJ : insert l J ⊆ s) (p : 0 ≤ B) (hc : c ∈ P.C) :
    ∀ᶠ u in atTop, ∀ w ψ, P.Widths u w → P.Cls J B ψ → ψ l c = 0 → P.WeightedIntersectionRank (insert l J) s w ψ - P.WeightedIntersectionRank (insert l J) s w (ψ + P.couple {l} {c}) ≤
      P.χJ J s w ψ - P.χJ J s w (ψ + P.couple {l} {c}) := by
  obtain ⟨hl, d'⟩ := (forall_mem_insert ..).1 d
  have ne : c ≠ l := ne_of_mem_of_not_mem hc hl
  obtain ⟨r, nc, nl, rfl⟩ : ∃ r, c ∉ r ∧ l ∉ r ∧ insert c (insert l r) = s := ⟨(s.erase c).erase l, by grind⟩
  have nc' : c ∉ insert l r := by simp [ne, nc]
  obtain ⟨K, hK⟩ := P.f.bdd.compact.bddAbove_image (f := fun z => Z.exp z * P.m) (by have he := Z.continuous_exp; fun_prop)
  have := P.m'_nonneg
  obtain ⟨v, ih, pv⟩ := ((ih (insert c r) (by clear * - hC hl; grind) ((subset_insert_iff_of_notMem n).1 (insert_comm c l r ▸ (subset_insert ..).trans hJ)) (B + (max P.m' K + max P.m' K)) (by positivity)).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_gt_atTop (0 + P.m' + v)] with u hu w ψ k h zero
  have pw := k.pos (by linarith)
  have e₁ (ψ : ℕ → ℕ → Test Z) : ∀ i ≠ c, ∀ j ≠ c, (ψ + P.couple {l} {c}) i j = ψ i j := by simp +contextual [couple]
  have e₂ (ψ : ℕ → ℕ → Test Z) (i) (_ : i ≠ c) : (ψ + P.couple {l} {c}) i c = update (ψ · c) l (ψ l c + P.f) i := by
    by_cases e : i = l <;> simp [couple, e, ne]
  have e₃ (z) (ψ : ℕ → ℕ → Test Z) : ∀ i ≠ c, ∀ j ≠ c, mergeDivisors l c z ψ i j = ψ i j := by simp +contextual [mergeDivisors]
  have e₄ (z) (ψ : ℕ → ℕ → Test Z) : ∀ i ≠ c, mergeDivisors l c z ψ i c = ψ i c + sh z (ψ i l) := by simp +contextual [mergeDivisors]
  have euler {s} {w' : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {f : ℕ → Test Z} (n : c ∉ s) (h : Sym ψ') (hw : ∀ i ≠ c, w' i = w i)
      (e : ∀ i ≠ c, ∀ j ≠ c, ψ' i j = ψ i j) (hf : ∀ i ≠ c, ψ' i c = f i) : T.χ (insert c s) w' ψ' = T.euler s w ψ f (w' c) := by
    apply T.χ_eq_euler n h <;> clear * - n hw e hf <;> grind
  have nS {S} (hS : S ∈ J.powerset) : l ∉ S := fun h => n (mem_powerset.1 hS h)
  have falls := Falls.sum (s := J.powerset) (Λ := T.hgt (w l) (ψ l c + P.f) - T.hgt (w l) (ψ l c)) (fun S hS =>
    (congrArg (fun A => Falls P.f (T.hgt (w l) (A + P.f) - T.hgt (w l) A) _ _) (show (ψ + P.couple S P.C) l c = ψ l c by simp [couple, nS hS, hl])).mp
      (T.falls nl (h.sym.add (P.sym_couple S P.C)) w ((ψ + P.couple S P.C) · c) P.f)) fun S => (if S = ∅ then 1 else 0) - (-1) ^ S.card
  have key := P.impose (N := P.N c w (insert l J)) (w := w) (f := (ψ · c)) nl h.sym (fun _ _ => h.sym.1 _ _) P.nonneg (zero ▸ T.fits_zero le_rfl le_rfl) P.fits
    (by rw [k.leaf hl, zero_add]; exact (le_mul_of_one_le_left P.m_nonneg (by exact_mod_cast card_pos.2 ⟨c, hc⟩)).trans_lt P.small)
    (hu.trans_le (k.centre hc)) (prod_pos (s := r) fun i _ => pw i) (P.isBundle_layer c w J) (P.free_N w n (absurd · hl))
    (by simpa only [zero, zero_add, k.leaf hl] using P.N_insert_le w hc n hl) falls fun z hz v' le => by
      have x := ih _ _ (k.update (by linarith) hc le) (h.class_mergeDivisors hl hc le_sup_left (le_sup_of_le_right (hK ⟨z, hz, rfl⟩)))
      rw [P.VJ_insert_eq_prod_mul_h0 hc d' nc (h.sym.symmetric_mergeDivisors ..) (by simp; linarith) (fun _ h => update_of_ne h ..) (e₃ z ψ) (e₄ z ψ), update_self] at x
      refine x.trans (sum_congr rfl fun S hS => congrArg _ ?_)
      rw [show mergeDivisors l c z ψ + P.couple S P.C = mergeDivisors l c z (ψ + P.couple S P.C) by
          have : ∀ i, P.couple S P.C i l = 0 := by simp [couple, nS hS, hl]
          funext i j; simp only [mergeDivisors, Pi.add_apply, this, add_zero]; exact add_right_comm ..,
        euler nc ((h.sym.add (P.sym_couple ..)).symmetric_mergeDivisors ..) (fun _ h => update_of_ne h ..) (e₃ z _) (e₄ z _), update_self]
  rw [P.VJ_insert_eq_prod_mul_h0 hc d nc' h.sym (pw c) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl,
    P.VJ_insert_eq_prod_mul_h0 hc d nc' (h.sym.add (P.sym_couple ..)) (pw c) (fun _ _ => rfl) (e₁ ψ) (e₂ ψ), ← mul_sub, prod_insert nl, χJ, χJ, ← sum_sub_distrib]
  refine key.trans_eq (sum_congr rfl fun S _ => ?_)
  have sym := h.sym.add (P.sym_couple S P.C)
  rw [add_right_comm ψ, euler nc' (sym.add (P.sym_couple ..)) (fun _ _ => rfl) (e₁ _) (e₂ _),
    euler nc' sym (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl, mul_sub]

theorem D_add_le (s w) (h : Sym ψ) (k : Sym ψ') : P.D s w (ψ + ψ') ≤ P.D s w ψ :=
  inf_mono_fun fun j _ => inf_mono_fun fun i _ => P.Γ_mono _ _ (P.alg_K ..) (P.alg_K ..)
    (P.K_anti _ _ (isBoundedProfile_of_nonneg (h.1 _ _)) (isBoundedProfile_of_nonneg ((h.add k).1 _ _)) (le_add_of_nonneg_right (a := ψ i j) (k.1 i j)))

theorem large (d : ∀ j ∈ J, j ∉ P.C) : P.Large J := by
  induction J using Finset.induction_on with
  | empty => simp [Large, WeightedIntersectionRank, χJ, rk_bot]
  | insert l J n ih =>
    intro s hC hJ B p
    obtain ⟨hl, d'⟩ := (forall_mem_insert ..).1 d
    obtain ⟨m, hJ'⟩ := insert_subset_iff.1 hJ
    filter_upwards [ih d' s hC hJ' B p, P.C.eventually_all.2 fun c => P.stage (ih d') n d hC hJ p, eventually_gt_atTop 0,
      eventually_gt_atTop (P.C.card * B + ((s \ P.C) \ J).card * P.m')] with u ih stage pu hu w ψ k h
    have cls {t} : t ⊆ P.C → P.Cls J B (ψ + P.couple {l} t) := Cls.couple (by simpa) (by simp [n, hl])
    have zero (c) : ψ l c = 0 := h.free hl (by simp)
    have upper (t) (ht : t ⊆ P.C) : P.WeightedIntersectionRank (insert l J) s w ψ - P.WeightedIntersectionRank (insert l J) s w (ψ + P.couple {l} t) ≤
        P.χJ J s w ψ - P.χJ J s w (ψ + P.couple {l} t) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert c t nc x =>
        obtain ⟨hc, ht⟩ := insert_subset_iff.1 ht
        rw [P.couple_insert' nc, ← add_assoc]
        linarith [x ht, stage c hc w _ k (cls ht) (by simp [couple, zero, nc, ne_of_mem_of_not_mem hc hl])]
    have inside : P.D s w (ψ + P.couple {l} P.C) ≤ P.N none w (insert l J) := P.le_N_insert J fun c hc => by
      simpa [sec, couple, zero, hc, hl, k.leaf hl] using
        (P.le_D (ψ := ψ + P.couple {l} P.C) (w := w)).1 le_rfl c (hC hc) l m (ne_of_mem_of_not_mem hc hl).symm
    have full : P.WeightedIntersectionRank (insert l J) s w (ψ + P.couple {l} P.C) = P.V s w (ψ + P.couple {l} P.C) := by rw [WeightedIntersectionRank, inf_eq_right.2 inside]; rfl
    have lower : P.WeightedIntersectionRank J s w ψ + P.V s w (ψ + P.couple {l} P.C) ≤ P.WeightedIntersectionRank (insert l J) s w ψ + P.WeightedIntersectionRank J s w (ψ + P.couple {l} P.C) := by
      have le := P.D_add_le s w h.sym (P.sym_couple {l} P.C)
      simp only [WeightedIntersectionRank, PointEnsembleRules.V, ← mul_add]
      rw [← rk_sup_add_inf, inf_assoc, inf_eq_right.2 le]
      exact mul_le_mul_of_nonneg_left (add_le_add (rk_mono (sup_le (inf_le_inf_right _ (P.N_le_insert _ _ n)) (le_inf inside le))) le_rfl)
        (prod_nonneg fun i _ => (k.pos pu i).le)
    linarith [upper _ subset_rfl, P.χJ_insert n s w ψ, ih w ψ k (h.mono (subset_insert ..)), ih w _ k (cls subset_rfl),
      P.volume_eq ((cls subset_rfl).wide p k hu)]

end Leaves
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/Theta.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter
variable {Z : Flow} {L : Lin} [World L] {T : Tr Z} {c : ℕ} {J S s t : Finset ℕ} {w : ℕ → ℝ}

namespace Leaves
variable (P : Leaves L T)

theorem cls_couple (d : ∀ l ∈ S, l ∉ P.C ∧ l ∉ J) : P.Cls J 0 (P.couple S P.C) := by
  simpa using Cls.couple (P := P) (ψ := 0) ⟨⟨by simp, by simp⟩, by simp, fun _ _ => T.fits_zero P.m_nonneg P.m'_nonneg,
    fun _ _ => T.fits_zero le_rfl le_rfl⟩ d subset_rfl

theorem wide_couple (k : P.Widths (P.C.card * P.m' + 1) w) (h : S ⊆ s \ P.C) (l : S.card ≤ P.C.card) : T.Wide s w (P.couple S P.C) := by
  refine (P.cls_couple (J := (s \ P.C) \ S) (by grind)).wide le_rfl k ?_
  have := P.m'_nonneg
  grw [Finset.sdiff_sdiff_eq_self h, l]; simp

theorem χJ_affine (h : c ∈ s) (J w ψ) : ∃ a b, ∀ v, P.χJ J s (update w c v) ψ = a + b * v := by
  choose a b e using T.χ_affine h w
  simp only [χJ, e, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  exact ⟨_, _, fun _ => rfl⟩

theorem lower (hC : P.C ⊆ s) (ht : t ⊆ P.C) : ∃ u, ∀ w, P.Widths (P.C.card * P.m' + 1) w → (∀ c ∈ P.C, c ∉ t → u ≤ w c) →
    ∀ S ⊆ s \ P.C, S.card + t.card ≤ P.C.card → ∀ J ⊆ (s \ P.C) \ S, P.WeightedIntersectionRank J s w (P.couple S P.C) = P.χJ J s w (P.couple S P.C) := by
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨u, h⟩ := ((s \ P.C).powerset.eventually_all.2 fun J hJ => P.large (J := J) (by grind) s hC (by grind) 0 le_rfl).exists
    exact ⟨u, fun w k l S hS _ J hJ => h J (mem_powerset.2 (hJ.trans sdiff_subset)) w _ ⟨fun i => l _ i (by simp), k.2⟩
      (P.cls_couple (by clear * - hS hJ; grind))⟩
  | insert c t nt ih =>
    obtain ⟨hc, ht⟩ := insert_subset_iff.1 ht
    obtain ⟨u, ih⟩ := ih ht
    refine ⟨u, fun w k big S hS few J hJ => ?_⟩
    obtain ⟨r, nc, rfl⟩ : ∃ r, c ∉ r ∧ insert c r = s := ⟨s.erase c, by simp, insert_erase (hC hc)⟩
    rw [card_insert_of_notMem nt] at few
    have pos : 0 < P.C.card * P.m' + 1 := by have := P.m'_nonneg; positivity
    let F (S) := P.F r w (P.couple S P.C) (P.couple S P.C · c)
    have bF (S) : Bdl (F S) := P.bdl_F_of_nonneg _ _ fun _ _ => (P.sym_couple ..).1 _ _
    have bN (S J) := Bdl.inf (P.isBundle_layer c w J) (bF S)
    have roch {S} (hS : S ⊆ insert c r \ P.C) (l : S.card ≤ P.C.card) : SlopesGe 0 ⊥ (F S) (-w c) ∧
        ∀ v, (∏ i ∈ r, w i) * (v * rk (F S) - Degrees.ht (F S)) = T.χ (insert c r) (update w c v) (P.couple S P.C) := by
      obtain ⟨n, n', h, hf, hv⟩ := (P.wide_couple k hS l).split nc
      refine (P.roch r h hf hv).imp_right fun e v => ?_
      rw [T.χ_eq_euler nc (P.sym_couple ..) (fun i hi => update_of_ne (ne_of_mem_of_not_mem hi nc) ..) (fun _ _ _ _ => rfl) fun _ _ => rfl, update_self]
      exact e v
    have known {S J} (hS : S ⊆ insert c r \ P.C) (l : S.card + t.card ≤ P.C.card) (hJ : J ⊆ (insert c r \ P.C) \ S) (v) :
        (∏ i ∈ r, w i) * (v * rk (P.N c w J ⊓ F S) - Degrees.ht (P.N c w J ⊓ F S)) = P.χJ J (insert c r) (update w c v) (P.couple S P.C) := by
      obtain ⟨a, b, e⟩ := P.χJ_affine (hC hc) J w (P.couple S P.C)
      obtain ⟨x, y⟩ := of_eventually_h0 (W := ∏ i ∈ r, w i) (d := a) (r := b) (bN S J) <| by
        filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (P.C.card * P.m' + 1)] with v x y
        rw [← e, ← ih _ (k.update le_rfl hc y) (by clear * - x big; grind) S hS l J hJ, P.VJ_insert_eq_prod_mul_h0 hc (by clear * - hJ; grind) nc (P.sym_couple ..)
          (by simpa using pos.trans_le y) (fun _ h => update_of_ne h ..) (fun _ _ _ _ => rfl) fun _ _ => rfl, update_self]
      rw [e, ← x]; linarith
    have ge : SlopesGe 0 ⊥ (P.N c w J ⊓ F S) (-w c) := by
      induction J using Finset.induction_on with
      | empty => simpa using SlopesGe.self 0 (⊥ : L.Sub Unit) _
      | insert l J n ge =>
        obtain ⟨hl, hJ'⟩ := insert_subset_iff.1 hJ
        obtain ⟨hl, nS⟩ := mem_sdiff.1 hl
        have hS' := insert_subset hl hS
        have card := card_insert_of_notMem nS
        obtain ⟨m, nC⟩ : l ∈ r ∧ l ∉ P.C := by clear * - hl hc; grind
        have e : P.couple S P.C + P.couple {l} P.C = P.couple (insert l S) P.C := by rw [P.couple_insert nS, add_comm]
        have entry {i} (hi : i ∈ P.C) : P.couple (insert l S) P.C l i = P.f := by simp [couple, hi, nC]
        obtain ⟨g, x⟩ := roch hS' (by omega)
        have le : F (insert l S) ≤ F S := inf_le_inf (e ▸ P.D_add_le r w (P.sym_couple ..) (P.sym_couple ..)) (inf_mono_fun fun i _ =>
          P.K_anti _ _ (isBoundedProfile_of_nonneg ((P.sym_couple ..).1 i c)) (isBoundedProfile_of_nonneg ((P.sym_couple ..).1 i c))
            (e ▸ le_add_of_nonneg_right (a := P.couple S P.C i c) ((P.sym_couple {l} P.C).1 i c)))
        have inside : F (insert l S) ≤ P.N c w (insert l J) := P.le_N_insert J fun i hi => by
          rw [sec, ← k.leaf nC]; split
          · exact entry hc ▸ inf_le_of_right_le (inf_le m)
          · exact entry hi ▸ P.le_D.1 inf_le_left i (mem_of_mem_insert_of_ne (hC hi) (mt (congrArg _) ‹_›)) l m (ne_of_mem_of_not_mem hi nC).symm
        rw [← eq_of_le_of_rk_le (sup_le (inf_le_inf_right _ (P.N_le_insert _ _ n)) (le_inf inside le))]
        · simpa using (ge hJ').sup g (isSubbundlePair_bot (bN ..)) (isSubbundlePair_bot (bF _))
        have y := fun v => P.χJ_insert n (insert c r) (update w c v) (P.couple S P.C)
        simp only [e, ← x, ← known hS (by omega) hJ, ← known hS (by omega) hJ', ← known (J := J) hS' (by omega) (by clear * - hJ' n; grind)] at y
        have z := rk_sup_add_inf (P.N c w J ⊓ F S) (F (insert l S))
        rw [inf_assoc, inf_eq_right.2 le] at z
        refine le_of_mul_le_mul_left (le_of_eq ?_) (prod_pos (s := r) fun i _ => k.pos pos i)
        linear_combination y 1 - y 0 - (∏ i ∈ r, w i) * z
    have x := known hS (by omega) hJ (w c)
    rw [update_eq_self] at x
    rw [← x, P.VJ_insert_eq_prod_mul_h0 hc (by clear * - hJ; grind) nc (P.sym_couple ..) (k.pos pos c) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl,
      ge.h0_eq (isSubbundlePair_bot (bN ..)) (by simp), ht_bot, rk_bot]
    ring

theorem corank_nonneg (k : P.Widths (P.C.card * P.m' + 1) w) (d : ∀ j ∈ J, j ∉ P.C) : 0 ≤ P.corank J (P.C ∪ J) w 0 := by
  obtain ⟨u, h⟩ := P.lower (s := P.C ∪ J) subset_union_left subset_rfl
  have x := h w k (by tauto) ∅ (by simp) (by simp) J (by clear * - d; grind)
  rw [χJ_eq, ← P.volume_eq (P.wide_couple k (by simp) (by simp)), couple_empty] at x
  have : P.WeightedIntersectionRank J (P.C ∪ J) w 0 ≤ P.V (P.C ∪ J) w 0 :=
    mul_le_mul_of_nonneg_left (rk_mono inf_le_right) (prod_nonneg fun i _ => (k.pos (by have := P.m'_nonneg; positivity) i).le)
  linarith

end Leaves

namespace PointEnsembleRules
variable (P : PointEnsembleRules L T)
include P

theorem det_nonneg {f : Test Z} {k : ℕ} (p : 0 ≤ f) (one : k * μ f = 1) : 0 ≤ T.tr.det (range k) fun _ _ => star (f : U Z) * f := by
  refine T.tr.det_const_nonneg _ _ k (ν f) fun b pb => ?_
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt pb (k : ℝ)
  obtain ⟨m', fits⟩ := T.exists_fits (lt_add_of_pos_right (μ f) pε)
  let X : Leaves L T := ⟨P, range k, f, 1 + b, _, m', p, fits, by rw [card_range]; linarith⟩
  refine ⟨k * m' + 1, fun J hJ => (X.corank_nonneg (J := J) (w := fun i => if i < k then k * m' + 1 else 1 + b)
    ⟨by simp +contextual [X], by simp +contextual [X, -not_lt]⟩ (by simpa [X])).trans_eq
    (sum_congr rfl fun S hS => congrArg _ (T.tr.det_congr fun i _ j _ => ?_))⟩
  have hS := mem_powerset.1 hS
  simp only [mat, Trace.withDiag, zero_add, Leaves.couple, X, Trace.star, mem_range]
  by_cases a : i < k
  · have n : i ∉ S := by clear * - a hS hJ; grind
    have e : (range k ∪ J).erase i ∩ S = S := by clear * - n hS; grind
    have e' : j ∈ S ∧ k ≤ j ↔ j ∈ S := and_iff_left_of_imp fun h => hJ j (hS h)
    simp [a, n, apply_ite ν, e, e', apply_ite Unitization.inr, apply_ite (star : U Z → U Z)]
  · have e : {j ∈ (range k ∪ J).erase i | j < k} = range k := by clear * - a; grind
    by_cases n : i ∈ S <;> simp [a, n, apply_ite μ, ← sum_filter, e, one, apply_ite Unitization.inr]

theorem thetaNonneg : ThetaNonneg T.τ := by
  suffices ∀ f : Test Z, 0 ≤ f → ∀ k, 0 ≤ theta (moment T.τ f) k 0 from fun f m => this (.mk f m)
  intro f p k
  have pow (l) : ∃ g : Test Z, ⇑g = (conv (conv (transpose f) f))^[l] (conv (transpose f) f) ∧ (star (f : U Z) * f) ^ (l + 1) = g := by
    induction l with
    | zero => exact ⟨star f * f, by simp⟩
    | succ l ih => exact ih.elim fun g h => ⟨star f * f * g, by rw [iterate_succ_apply', pow_succ', h.2, ← h.1]; simp⟩
  rw [show moment T.τ f = fun l => T.tr.t ((star (f : U Z) * f) ^ (l + 1)) from funext fun l => (pow l).elim fun g h => by
    rw [moment, ← h.1, h.2]; exact (zero_add _).symm, ← T.tr.det_eq_theta _ k (card_range _) (self_mem_range_succ k)]
  simp only [zero_add, pow_one, ite_self]
  obtain rfl | n := eq_or_ne f 0
  · exact (T.tr.det_eq_zero (self_mem_range_succ k) (by simp)).ge
  obtain ⟨z, n⟩ := DFunLike.ne_iff.1 n
  have pos : 0 < μ f := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero f.bdd.compact p n
  obtain ⟨t, pt, e⟩ : ∃ t > 0, (k + 1 : ℕ) * (t * μ f) = 1 := ⟨((k + 1 : ℕ) * μ f)⁻¹, by positivity, by field_simp⟩
  have := P.det_nonneg (k := k + 1) (Test.smul_nonneg pt.le p) (by rwa [map_smul])
  simp only [Unitization.inr_smul, star_smul, star_trivial, smul_mul_smul_comm, T.tr.det_smul] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/Factors.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Filter Topology
open Rules (Square Factor)
variable {Z : Flow} {L : Lin} [World L] {C : Square L Z} {φ : Z → ℝ} {w : ℝ}

def scale (w : ℝ) : Z := Z.real (-Real.log w)

theorem exp_scale (p : 0 < w) : Z.exp (scale w) = w⁻¹ := by simp [scale, Real.exp_neg, Real.exp_log p]

theorem IsBoundedProfile.profile (h : IsBoundedProfile φ) : IsProfile φ := ⟨h.2, h.1.integrable, h.1.compact⟩

theorem pullback_eq (u : Z) (φ) : Z.pullback u φ = Z.adj (Z.shift u (Z.adj φ)) := by rw [Rules.adj_shift, Rules.adj_adj]

theorem shift_pullback (u z : Z) (φ) : Z.shift z (Z.pullback u φ) = Z.pullback u (Z.shift z φ) := by
  ext; simp [Flow.shift, Flow.pullback, mul_assoc]

variable [C.Wide]

theorem fin_pullback (h : C.Fin φ) (u) : C.Fin (Z.pullback u φ) ∧ C.E (Z.pullback u φ) = Z.exp u * C.E φ := by
  obtain ⟨k, e⟩ := h.adj.shift u
  rw [pullback_eq, C.E_adj k.1, e, C.E_adj h.1]; exact ⟨k.adj, rfl⟩

theorem exists_leading [C.Subadditive] {F G : GaussianFoundations.Rules.Factor C} (d : Disjoint F.sites G.sites) {ψ} (h : Rules.IsOpenProfile ψ) (k : C.Fin φ) (z) {ε : ℝ} (p : 0 < ε) :
    ∃ Y, Bdl Y ∧ On G.sites Y ∧ exc Y (G.K (φ + Z.shift z ψ)) ≤ ε ∧
      ∃ δ > 0, ∀ χ α, IsProfile χ → Rules.Thin δ z α → F.Γ (G.K ψ) ⊓ F.K χ ⊓ G.K φ ≤ F.K (χ + α) ⊔ Y := by
  obtain ⟨θ, i, near, -⟩ := h.exists_within (mul_pos G.width_pos p)
  obtain ⟨χ, e, lo, hi⟩ := C.exists_elementary i h
  obtain ⟨δ, q, H⟩ := Factor.leading C hi.adj h.adj
  have fin := (Square.Subadditive.out k (e.fin.shift z).1).1
  refine ⟨_, G.bundle_kernel_of_finite fin, G.on_K _, le_of_mul_le_mul_left ((G.width_mul_excess_kernel_le fin.profile (k.profile.add (h.profile.shift z))).trans ?_) G.width_pos,
    δ, q, fun _ _ a t => by simpa only [Rules.adj_adj, Factor.symm d.symm h] using H d t a k.profile⟩
  rw [sup_eq_right.2 (add_le_add le_rfl fun _ => hi.le h _), Rules.mass_add k.profile (h.profile.shift z),
    Rules.mass_add k.profile (hi.profile.shift z), Rules.mass_shift, Rules.mass_shift]
  linarith [Rules.mass_mono i.profile hi.profile (lo.le e.isOpen)]

theorem exists_pointEnsembleRules [C.Subadditive] [C.Flat] (T : Tr Z) (H : ∀ A : Test Z, 0 ≤ A → C.Fin A ∧ C.E A = T.E A) : Nonempty (PointEnsembleRules L T) := by
  obtain ⟨F, one, d⟩ : ∃ F : ℕ → GaussianFoundations.Rules.Factor C, (∀ i, (F i).width = 1) ∧ ∀ {i j}, i ≠ j → Disjoint (F i).sites (F j).sites := by
    obtain ⟨F, e, h⟩ := Square.Wide.out (C := C) one_pos
    obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty F.countable Set.countable_empty (by simp)
    choose G h using h
    exact ⟨fun i => G (g i), fun i => by simp [(h _).width, e], fun n => by simpa only [(h _).sites] using c.pairwise n⟩
  have sections {i w} {A : L.Sub Unit} (p : 0 < w) (a : C.Alg A) (o : On (F i).sitesᶜ A) (J) :
      w * rk ((F i).Γ (C.tr (scale w) A) ⊓ (F i).van J) = h0 ⊥ A (w - w * C.degree J) := by
    have x := (F i).rk_sections (C.alg_reg (C.alg_tr (scale w) a)) (C.on_tr a o _) le_rfl J
    have y := C.h0_tr a (scale w) (w * (1 - C.degree J))
    rw [(F i).T_width, inf_top_eq, one, one_mul] at x
    rw [exp_scale p, inv_mul_cancel_left₀ p.ne'] at y
    rw [x, y, mul_inv_cancel_left₀ p.ne', mul_one_sub]
  refine ⟨{
    C with
    S i := (F i).sites
    disjoint := d
    K i w φ := (F i).K (Z.pullback (scale w) φ)
    Γ i w A := (F i).Γ (C.tr (scale w) A)
    alg_K i _ _ := (F i).alg_K _
    on_K i _ _ := (F i).on_K _
    bdl_K i _ A p := (F i).bundle_kernel_of_finite (fin_pullback (H A p).1 _).1
    const_Γ i _ _ := (F i).const_Γ _
    on_Γ i _ _ _ a o := (F i).on_Γ Set.subset_union_left (On.inr (C.on_tr a o _))
    Γ_inf i _ _ _ a b := by rw [(C.tr _).map_inf a b, Factor.Γ_inf]
    Γ_const {i} _ _ k o := by rw [C.tr_const _ k, (F i).Γ_const k o]
    rk_Γ p a o := by simpa using sections p a o 0
    rk_K i w φ p h := ?_
    K_sup i w φ ψ h k := ?_
    ht_K i w A p l := ?_
    symm w v A n p := ?_
    leading {y j} w v z ψ f ε n p q pε := ?_
    freeze s w φ X k h := ?_ }⟩
  · have := (F i).rk_K (h.profile.pullback (scale w))
    rw [one, one_mul] at this
    rw [this, mul_max_of_nonneg _ _ p.le, Rules.mass_pullback, exp_scale p, mul_one_sub, mul_inv_cancel_left₀ p.ne', mul_zero]; rfl
  · rw [← (F i).K_sup (h.profile.pullback _) (k.profile.pullback _)]
    exact congrArg _ (funext fun _ => mul_max_of_nonneg _ _ (Z.exp_pos _).le)
  · have pw := (μ_nonneg p).trans_lt l
    obtain ⟨fin, e⟩ := fin_pullback (H A p).1 (scale w)
    have m : Rules.mass (Z.pullback (scale w) A) = w⁻¹ * μ A := by rw [Rules.mass_pullback, exp_scale pw]; rfl
    have n : Rules.comass (Z.pullback (scale w) A) = ν A := by rw [pullback_eq, Rules.comass_adj, Rules.mass_shift, Rules.mass_adj]; rfl
    have pos : 0 < (F i).width - Rules.mass (Z.pullback (scale w) A) := by rwa [one, m, sub_pos, inv_mul_lt_one₀ pw]
    have := tendsto_nhds_unique ((F i).tendsto_defect fin.1 pos.le (by linarith) ((F i).bundle_kernel_inf_truncation fin (by linarith)).1) (Square.Flat.out fin pos)
    rw [add_sub_cancel, (F i).T_width, inf_top_eq, one, one_mul, sub_eq_iff_eq_add, m, n, e, exp_scale pw, (H A p).2] at this
    rw [this, Tr.hgt]; field_simp; ring
  · have h := (fin_pullback (H A p).1 (scale w)).1.1
    rw [Factor.tr_K _ h.profile, Factor.tr_K _ ((isBoundedProfile_of_nonneg (Test.star_nonneg p)).profile.pullback _), Factor.symm (d n) (h.shift _), Rules.adj_shift,
      pullback_eq (scale w), Rules.adj_adj, shift_pullback]; rfl
  · have h := (fin_pullback (H ψ p).1 (scale v)).1.1
    obtain ⟨Y, b, o, e, δ, pδ, k⟩ := exists_leading (d n) (h.shift (scale w)) (fin_pullback (H f q).1 (scale v)).1 ((scale w)⁻¹ * z) pε
    refine ⟨Y, b, o, ?_, ?_⟩
    · convert e using 3; ext; simp [Flow.shift, Flow.pullback, shift, mul_add, mul_assoc]
    filter_upwards [eventually_add_mul_lt pδ 1, eventually_add_mul_lt pδ (Z.exp (scale w))] with η x x' χ χ' l
    rw [Factor.tr_K _ h.profile]
    convert k _ (Z.pullback (scale w) (χ' - χ)) (l.1.profile.pullback (scale w)) ⟨(l.2.profile.sub l.1.profile l.le).pullback _, fun σ => ?_, fun {σ} n => ?_⟩ using 3
    · ext; simp [Flow.pullback, mul_sub]
    · simp only [Flow.pullback, Pi.sub_apply]; nlinarith [l.thin (scale w * σ), Z.exp_pos (scale w)]
    · rw [← dist_mul_left (scale w), mul_inv_cancel_left]
      linarith [l.near ((l.le _).lt_of_ne' (sub_ne_zero.1 (right_ne_zero_of_mul n)))]
  · obtain ⟨y, dom, e, val⟩ := ((C.eventually_dom (C.const_alg k)).and ((C.val_const k).and (s.eventually_all.2 fun i _ => (F i).val_K))).exists
    have val (i hi) := val i hi _ ((h i hi).2.profile.pullback (scale (w i)))
    have dom' := (C.dom y).finsetInf fun i hi => (val i hi).1
    refine ⟨fun i => (F i).van (C.graph y (Z.pullback (scale (w i)) (φ i))), ?_, fun i hi => ⟨(F i).const_van _, (F i).on_van _, fun A a o => ?_⟩⟩
    · rw [← (C.val y).rk_eq ((C.dom y).inf dom dom'), (C.val y).map_inf dom dom', (C.val y).map_finsetInf fun i hi => (val i hi).1, e,
        Finset.inf_congr rfl fun i hi => (val i hi).2]
    · rw [sections (h i hi).1 a o, C.degree_graph y ((h i hi).2.profile.pullback _), Rules.mass_pullback, exp_scale (h i hi).1,
        mul_inv_cancel_left₀ (h i hi).1.ne']; rfl

end GaussianFoundations.Zeros.ThetaDivisorTraces
end
end

-- Zeros/ThetaDivisor/Main.lean
section
namespace GaussianFoundations.Zeros

theorem thetaNonneg {Z : Flow} {L : Lin} [World L] (C : Rules.Square L Z) [C.Wide] [C.Subadditive] [C.Flat] {τ : (Z → ℝ) → ℝ}
    (t : IsTrace τ) (m : HasMargins τ) (h : ∀ A ∈ flowTestFunctions Z, 0 ≤ A → C.Fin A ∧ C.E A = traceSq τ A) : ThetaNonneg τ :=
  (ThetaDivisorTraces.exists_pointEnsembleRules (C := C) ⟨τ, t, m⟩ fun A => h A A.mem).elim ThetaDivisorTraces.PointEnsembleRules.thetaNonneg

end GaussianFoundations.Zeros
end

-- Zeros/EulerProduct/Chebotarev.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
open scoped ContDiff
variable {Z : Flow} {θ : ℕ → Z} {N : ℕ} {φ : ℝ → ℝ} {χ f g : Z → ℂ} {A : Z → ℝ} {u v : ℂ}

def Counts (θ : ℕ → Z) (χ : Z → ℂ) : Prop := ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  (fun x => (∑' p : Nat.Primes, log p.1 * χ (θ p) * f (log p.1 - x)) - exp x * (∫ g, χ g ∂haar Z) * (∫ ξ, exp ξ * f ξ : ℝ))
    =O[atTop] fun x => exp (x / 2)

def Averages (θ : ℕ → Z) (f : Z → ℂ) (v : ℂ) : Prop := ∃ T : ℝ → ℂ, Tendsto T atTop (𝓝 v) ∧
  ∀ᶠ x in atTop, HasSum (fun p : Nat.Primes => (log p.1 / p.1 : ℝ) * f (θ p * Z.real (-x))) (T x)

theorem Averages.add : Averages θ f u → Averages θ g v → Averages θ (fun z => f z + g z) (u + v) :=
  fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, (b.and d).mono fun _ h => by simpa only [mul_add] using h.1.add h.2⟩

theorem Averages.map (L : ℂ →L[ℝ] ℂ) : Averages θ f u → Averages θ (fun z => L (f z)) (L u) :=
  fun ⟨_, a, b⟩ => ⟨_, (L.continuous.tendsto _).comp a, b.mono fun _ h => (h.mapL L).congr_fun fun _ => (L.map_smul _ _).symm⟩

variable (pos : ∀ p : ℕ, p.Prime → N ≤ p → Z.pos (θ p) = log p) (count : ∀ χ ∈ Irr Z, Counts θ χ)
include pos count

theorem averages_span (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (m : χ ∈ Submodule.span ℂ (Irr Z)) :
    Averages θ (fun z => φ (Z.pos z) * χ z) ((∫ ξ, φ ξ : ℝ) * ∫ g, χ g ∂haar Z) := by
  refine And.right (a := Continuous χ) ?_
  induction m using Submodule.span_induction with
  | zero => exact ⟨continuous_const, fun _ => 0, by simp, by simp⟩
  | add χ ψ _ _ a b =>
    obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b
    simp only [Pi.add_def, mul_add]
    rw [integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), mul_add]
    exact ⟨k.add l, a.add b⟩
  | smul c χ _ a => exact ⟨a.1.const_smul c, by simpa [integral_const_mul, mul_left_comm c] using a.2.map (c • .id ℝ ℂ)⟩
  | mem χ m =>
    have T := ((isBigO_refl (fun x => (exp x)⁻¹) _).smul (count χ m (fun ξ => exp (-ξ) * φ ξ) (by fun_prop) c.mul_left)).trans_tendsto
      ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).congr fun x => by simp [← exp_neg, ← exp_add]; ring)
    refine ⟨Irr.continuous m, _, zero_add (M := ℂ) (_ * _) ▸ T.add_const _, ?_⟩
    obtain ⟨L, l⟩ := exists_width c
    filter_upwards [(finite_Iio N).eventually_all.2 fun p _ => (eventually_gt_atTop (Z.pos (θ p) + L)).and (eventually_gt_atTop (log p + L))] with x far
    convert (hasSum_upTo (fun p => log p * χ (θ p) * (exp (-(log p - x)) * φ (log p - x) : ℝ)) (x + L) fun p n => by
      linarith [(l _ (right_ne_zero_of_mul (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul n)))).2]).summable.hasSum.const_smul (exp x)⁻¹ using 1
    · ext p
      have : φ (Z.pos (θ p * Z.real (-x))) = φ (log p.1 - x) := by
        obtain k | k := le_or_gt N p
        · simp [pos p p.2 k, sub_eq_add_neg]
        have zero {ξ} (h : ξ < -L) : φ ξ = 0 := by_contra fun n => (l _ n).1.not_gt h
        rw [Z.pos_mul, Z.pos_real, zero, zero] <;> linarith [far p k]
      rw [this, Irr.comm m, Irr.real_mul m, neg_sub, exp_sub, exp_log (mod_cast p.2.pos)]
      simp; field_simp
    · simp [exp_neg, mul_sub]; field_simp; ring

theorem averages_test (t : A ∈ flowTestFunctions Z) : Averages θ (fun z => (∫ g, A (g * z * (g : Z)⁻¹) ∂haar Z : ℝ)) (∫ z, A z : ℝ) := by
  induction t using flowTestFunctions.induction with
  | gen φ p d c m =>
    have k := polys.continuous m
    have e : ∫ z, ∫ g, p (g * z * (g : Z)⁻¹) ∂haar Z ∂haar Z = ∫ z, p z ∂haar Z := by
      have (g : Z.ker) : ∫ z, p (g * z * (g : Z)⁻¹) ∂haar Z = ∫ z, p z ∂haar Z :=
        (integral_mul_left_eq_self (fun z : Z.ker => p (z * (g : Z)⁻¹)) g).trans (integral_mul_right_eq_self (fun z : Z.ker => p z) g⁻¹)
      rw [integral_integral_swap_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]; simp [this]
    have re {f : Z.ker → ℂ} (c : Continuous f) : ∫ g, (f g).re ∂haar Z = (∫ g, f g ∂haar Z).re := integral_re (integrable_haar c)
    convert (averages_span pos count d c (polys.mean_conj m)).map (Complex.ofRealCLM.comp Complex.reCLM) using 1
    · ext z
      simp only [Z.pos_mul, Z.pos_inv, add_neg_cancel_comm]
      rw [integral_const_mul, re (by fun_prop)]; simp
    · rw [e, integral_pos_mul φ (c := fun z => (p z).re) (by simp [polys.real_mul m]), re (by fun_prop)]; simp
  | add A B a b u v =>
    have := flowTestFunctions.continuous a
    have := flowTestFunctions.continuous b
    convert u.add v using 1
    · ext z; exact mod_cast integral_add (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))
    · exact mod_cast integral_add (flowTestFunctions.isBdd a).integrable (flowTestFunctions.isBdd b).integrable

theorem eventually_lt (k : Continuous A) (c : HasCompactSupport A) (comm : ∀ x y, A (x * y) = A (y * x)) {r : ℝ} (lt : ∫ z, A z < r) :
    ∀ᶠ x in atTop, ∑' p : Nat.Primes, log p.1 / p.1 * A (θ p * Z.real (-x)) < r := by
  obtain ⟨L, l⟩ := (c.image Z.continuous_pos).isBounded.subset_ball 0
  rw [image_subset_iff] at l
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (volume.real (Z.pos ⁻¹' Metric.ball 0 L))
  obtain ⟨B, t, s, le⟩ := flowTestFunctions.dense k c Metric.isOpen_ball l p
  obtain ⟨T, lim, sum⟩ := averages_test pos count t
  have near := (le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (f := fun z => B z - A z) (C := ε)
    ((Z.volume_preimage_pos measurableSet_ball).trans_lt (measure_ball_lt_top (x := 0) (r := L))) fun z _ => abs_le.2 (by constructor <;> linarith [le z]))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => by simp [image_eq_zero_of_notMem_tsupport (n <| l ·), image_eq_zero_of_notMem_tsupport (n <| s ·)],
    integral_sub (flowTestFunctions.isBdd t).integrable (k.integrable_of_hasCompactSupport c)] at near
  filter_upwards [sum, ((Complex.continuous_re.tendsto _).comp lim).eventually_lt_const (u := r) (by rw [Complex.ofReal_re]; linarith)] with x sum
  refine lt_of_le_of_lt (hasSum_le (fun p => ?_) (Summable.hasSum (summable_of_hasFiniteSupport ?_)) (Complex.hasSum_re sum))
  · have := flowTestFunctions.continuous t
    rw [Complex.re_ofReal_mul, Complex.ofReal_re]
    generalize θ p * Z.real (-x) = z
    exact mul_le_mul_of_nonneg_left (le_trans (by simp [comm _ _⁻¹]) (integral_mono (f := fun g : Z.ker => A (g * z * (g : Z)⁻¹))
      (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)) fun _ => (le _).1)) (by positivity)
  · refine (((finite_Iio N).union (upTo (x + L)).finite_toSet).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p n =>
      (lt_or_ge p.1 N).imp_right fun k => mem_upTo.2 ⟨?_, p.2⟩
    have := (le_norm_self _).trans_lt (mem_ball_zero_iff.1 (l (subset_tsupport _ (right_ne_zero_of_mul n))))
    change Z.pos (θ p * Z.real (-x)) < L at this
    rw [Z.pos_mul, Z.pos_real, pos p p.2 k] at this; linarith

theorem chebotarev (A : Z → ℝ) (k : Continuous A) (c : HasCompactSupport A) (comm : ∀ x y, A (x * y) = A (y * x)) :
    Tendsto (fun x => ∑' p : Nat.Primes, log p.1 / p.1 * A (θ p * Z.real (-x))) atTop (𝓝 (∫ z, A z)) :=
  tendsto_order.2 ⟨fun r l => by
    simpa [tsum_neg] using eventually_lt pos count k.neg c.neg (by simpa) (r := -r) (by simpa [integral_neg]), fun _ => eventually_lt pos count k c comm⟩

end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/EulerProduct/Main.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open Filter Topology Set MeasureTheory Zeta Statement
open Complex (I)
variable [Riemann] {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {N n : ℕ} {θ : ℕ → Z}
  (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (frob : Frobenius κ N θ)
include h G int frob

theorem exists_lFunction (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ) {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} (irr : ∀ i, χ i ∈ Irr Z)
    (sum : ∀ z, (π (toKer Z z)).trace = ∑ i, χ i z) :
    ∃ F, IsLFunction (fun p => π (toKer Z (θ p))) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F ∧
      ∀ t : ℝ, analyticOrderNatAt F (1 / 2 - t * I) = ∑ i, S.m (χ i) t := by
  obtain ⟨σ, dim, char, det⟩ := exists_unitaryRep_trace_det_eq π
  obtain ⟨a, m, obeys, zeros, terms⟩ := exists_obeys h G int frob σ irr (by ext; simp [char, sum])
  simp only [dim, char, toKer_coe, integral_trace_eq_finrank, Fintype.card_fin] at obeys
  obtain ⟨F, L, order⟩ := obeys.formula.isLFunction (U := fun p => π (toKer Z (θ p))) fun p hp l s pos =>
    det _ _ ▸ factorAt_unitary (σ.mem_unitary (θ p)) hp (by simpa only [URep.char, map_pow] using terms p hp l) pos
  refine ⟨F, L, fun t => ?_⟩
  rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, analyticOrderNatAt, order]; simp [zeros]

theorem order_eq_m (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ) (irr : (fun z => (π (toKer Z z)).trace) ∈ Irr Z) :
    ∃ F, IsLFunction (fun p => π (toKer Z (θ p))) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F ∧
      ∀ t : ℝ, analyticOrderNatAt F (1 / 2 - t * I) = S.m (fun z => (π (toKer Z z)).trace) t := by
  simpa only [Fintype.sum_unique] using exists_lFunction h G int frob π (ι := Unit) (fun _ => irr) (by simp)

theorem counts (σ : URep Z) : Counts θ σ.char := fun f d c => by
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  obtain ⟨a, m, obeys, -, terms⟩ := exists_obeys h G int frob σ (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨L, l⟩ := exists_width c
  refine (obeys.primes d c).congr' ?_ .rfl
  filter_upwards [(finite_Iio N).eventually_all.2 fun p _ => eventually_gt_atTop (Real.log p + L)] with x far
  congr 2; ext p
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_)
  simpa using terms p p.2 (not_lt.1 fun k => by linarith [far p k, (l _ (Complex.ofReal_ne_zero.1 z)).1]) 1 one_pos

omit h G int frob in
instance : GivesEulerProducts := ⟨fun h G int frob => ⟨fun n π => by
  obtain ⟨σ, -, char, -⟩ := exists_unitaryRep_trace_det_eq π
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  exact (exists_lFunction h G int frob π (fun i => ⟨_, irr i, rfl⟩) (by simp [← char, sum])).imp fun _ => And.left,
  chebotarev (fun p hp l => (frob p hp l).1) (forall_mem_image.2 fun σ _ => counts h G int frob σ)⟩⟩

end GaussianFoundations.Zeros
end
end

