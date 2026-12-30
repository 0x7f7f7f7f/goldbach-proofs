import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof11

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open scoped Matrix.Norms.Operator
open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

def move (g : GLPoints m ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :=
  g.val * X * (g⁻¹).val

theorem moved_deriv (hu : RootMap T U b u) (z : ℂ) (g : GLPoints m ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => move g (u (z*x)).val)
      ((z • move g (velocity u)) * move g (u (z*t)).val) t := by
  have e := ((ray_at hu z t).const_mul g.val).mul_const (g⁻¹).val
  unfold move
  simpa only [Matrix.mul_assoc,smul_mul_assoc,mul_smul_comm,Units.inv_mul,Units.inv_mul_cancel_left] using! e

theorem moved_pair {w : ℂ → GLPoints m ℂ} (hu : RootMap T U b u)
    (hw : RootMap T U (-b) w) (g : GLPoints m ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (h : (move g (velocity u))ᴴ * H = H * move g (velocity w)) (z : ℂ) :
    (move g (u z).val)ᴴ * H = H * move g (w (star z)).val := by
  have e := constant_pair _ _ _ (star z • move g (velocity w)) H
    (moved_deriv hu z g) (fun t => by simpa only [neg_smul] using moved_deriv hw (-star z) g t)
    (by rw [conjTranspose_smul,smul_mul_assoc,h,mul_smul_comm])
    (by simp [move,hu.2.1]) (by simp [move,hw.2.1])
  simp only [Complex.ofReal_one,mul_one] at e
  have he : move g (w (-star z)).val * move g (w (star z)).val = 1 := by
    unfold move
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (w _).val,← Units.val_mul,← hw.2.2.1,neg_add_cancel,hw.2.1]
    simp
  conv => rhs;rw [← e]
  rw [Matrix.mul_assoc _ (move g (w _).val),he,Matrix.mul_one]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (L : TorusCoefficients T) (H : Square m)

theorem off_block (h : ∀ t, Phase t → T.t t ∈ isometries H)
    (a b : ↥L.support) (hab : a ≠ b) : blockForm H (L.coeff a) (L.coeff b) = 0 := by
  obtain ⟨t,ht,e⟩ := phase_sep a.val b.val (fun he => hab (Subtype.ext he))
  have he : (T.t t).valᴴ * H * (T.t t).val = H := h t ht
  have eq := L.block_phase H a b t
  rw [he,e,neg_one_smul] at eq
  have z : (2 : ℂ) • blockForm H (L.coeff a) (L.coeff b) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact eq
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem torus_hermitian (h : ∀ t, Phase t → T.t t ∈ isometries H)
    (t : SplitPoints r ℂ) : (T.t t).valᴴ * H = H * (T.t (barT t)).val := by
  let M := torusCoefficients T
  have e (s : SplitPoints r ℂ) (a : ↥M.support) :
      (T.t s).val * M.coeff a = (wtEval a.val s : ℂ) • M.coeff a := by
    ext i j
    rw [M.left_eigen s i j _ a.property,Matrix.smul_apply,smul_eq_mul,mul_comm]
    rfl
  apply M.block_ext
  intro a b
  have ea : (M.coeff a.val)ᴴ * (T.t t).valᴴ = star (wtEval a.val t : ℂ) • (M.coeff a.val)ᴴ := by
    rw [← conjTranspose_mul,e t a,conjTranspose_smul]
  unfold blockForm
  rw [← Matrix.mul_assoc _ (T.t t).valᴴ,ea,smul_mul_assoc,smul_mul_assoc,
    ← Matrix.mul_assoc _ H (T.t (barT t)).val,Matrix.mul_assoc _ (T.t (barT t)).val,e (barT t) b,mul_smul_comm]
  by_cases hab : a = b
  · subst b
    rw [bar_weight]
    rfl
  have ez := off_block M H h a b hab
  unfold blockForm at ez
  simp only [Matrix.mul_assoc] at ez ⊢
  rw [ez,smul_zero,smul_zero]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

def outer (C : PinnedAction D) (g : absoluteGaloisGroup F) : GLPoints m ℂ :=
  (asGL m).symm (C.lift g).val

theorem move_weight (C : PinnedAction D) (g : absoluteGaloisGroup F)
    (hu : RootMap D.target (neutral B) b u) (t : SplitPoints r ℂ) :
    (D.target.t t).val * move (outer C g) (velocity u) =
      (wtEval (C.chars g b) t : ℂ) • (move (outer C g) (velocity u) * (D.target.t t).val) := by
  obtain ⟨s,hs,he⟩ := C.transport g⁻¹ t
  have hc : (outer C g)⁻¹ * D.target.t t * outer C g = D.target.t s := by
    simp only [outer,dualConj,map_inv,Subgroup.coe_inv,inv_inv] at hs ⊢
    exact hs
  have e : D.target.t t * outer C g = outer C g * D.target.t s := by rw [← hc];group
  have f : (outer C g)⁻¹ * D.target.t t = D.target.t s * (outer C g)⁻¹ := by rw [← hc];group
  have a : (D.target.t s).val * velocity u =
      (wtEval b s : ℂ) • (velocity u * (D.target.t s).val) := by
    have q := congrArg (fun M => M * (D.target.t s).val) (velocity_weight hu s)
    simpa only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,smul_mul_assoc] using q
  unfold move
  have hw := he (C.chars g b)
  rw [map_inv] at hw
  change wtEval ((C.chars g).symm (C.chars g b)) s = _ at hw
  rw [LinearEquiv.symm_apply_apply] at hw
  rw [← hw,← Matrix.mul_assoc,← Matrix.mul_assoc,← Units.val_mul,e,Units.val_mul,
    Matrix.mul_assoc _ (D.target.t s).val,a,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_assoc _ ((outer C g)⁻¹).val,← Units.val_mul,f,Units.val_mul]
  simp only [Matrix.mul_assoc]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

theorem phase_pair (X Y H T : (Matrix (Fin d) (Fin d) ℂ)) (c : ℂ)
    (hx : T * X = c • (X * T)) (hy : T * Y = star c • (Y * T))
    (he : Xᴴ * H = H * Y) :
    Xᴴ * (Tᴴ * H * T) = (Tᴴ * H * T) * Y := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,hx,conjTranspose_smul,
    conjTranspose_mul,smul_mul_assoc,smul_mul_assoc,Matrix.mul_assoc _ Xᴴ H,he,
    Matrix.mul_assoc _ T Y,hy,mul_smul_comm]
  simp only [Matrix.mul_assoc]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

theorem standard_matrix (x : GLPoints m ℂ) :
    matrixOf Matrix.toLinAlgEquiv'.symm x = x.val := by
  change Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' x.val) = _
  exact AlgEquiv.symm_apply_apply _ _

theorem phase_moved {a : Weight r} {x y : ℂ → GLPoints m ℂ}
    (hx : RootMap D.target (neutral B) a x) (hy : RootMap D.target (neutral B) (-a) y)
    (t : SplitPoints r ℂ) (ht : Phase t) (g : absoluteGaloisGroup F)
    (H : Square m) (he : (move (outer C g) (velocity x))ᴴ * H = H * move (outer C g) (velocity y)) :
    (move (outer C g) (velocity x))ᴴ * ((D.target.t t).valᴴ * H * (D.target.t t).val) =
      ((D.target.t t).valᴴ * H * (D.target.t t).val) * move (outer C g) (velocity y) := by
  refine phase_pair _ _ _ _ _ (move_weight C g hx t) ?_ he
  rw [move_weight C g hy t,map_neg,Complex.star_def,← Complex.inv_eq_conj (ht _)]
  simp [wtEval,Finset.prod_inv_distrib]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def RootRelations (H : Square m) : Prop :=
  H.PosDef ∧ ∀ (a : Weight r) (x : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) a x →
    ∃ y : ℂ → GLPoints m ℂ, RootMap D.target (neutral B) (-a) y ∧
      ∀ g, (move (outer C g) (velocity x))ᴴ * H = H * move (outer C g) (velocity y)

theorem pos_add (H : Square m) (h : H.PosDef) (U : GLPoints m ℂ) :
    (H + U.valᴴ * H * U.val).PosDef := by
  apply h.add
  apply h.conjTranspose_mul_mul_same
  intro x y e
  simpa [Matrix.mulVec_mulVec] using congrArg (fun z => (U⁻¹).val *ᵥ z) e

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

variable (C : PinnedAction D) (g : absoluteGaloisGroup F)

theorem outer_inside {x : GLPoints m ℂ} (hx : x ∈ neutral B) :
    outer C g * x * (outer C g)⁻¹ ∈ neutral B := by
  change asGL m _ ∈ B.J
  simp only [outer,map_mul,map_inv,MulEquiv.apply_symm_apply]
  exact B.normal _ (C.lift g).property _ hx

theorem outer_torus (t : SplitPoints r ℂ) (a : Weight r) :
    ∃ s, (outer C g)⁻¹ * D.target.t t * outer C g = D.target.t s ∧
      wtEval (C.chars g a) t = wtEval a s := by
  obtain ⟨s,hs,he⟩ := C.transport g⁻¹ t
  refine ⟨s,?_,?_⟩
  · simp only [outer,dualConj,map_inv,Subgroup.coe_inv,inv_inv] at hs ⊢
    exact hs
  have hw := he (C.chars g a)
  rw [map_inv] at hw
  exact hw.symm.trans (congrArg (fun b => wtEval b s) ((C.chars g).symm_apply_apply a))

theorem outer_root (hu : RootMap D.target (neutral B) b u) :
    RootMap D.target (neutral B) (C.chars g b) (fun z => outer C g * u z * (outer C g)⁻¹) := by
  refine ⟨fun he => hu.1 ((C.chars g).injective (he.trans (map_zero _).symm)),?_,?_,
    fun z => outer_inside C g (hu.2.2.2.1 z),?_,?_,?_⟩
  · simp [hu.2.1]
  · intro x y
    dsimp only
    rw [hu.2.2.1];group
  · have h := reflected_polynomial hu (outer C g)⁻¹
    simpa only [reflectedLine,inv_inv] using h
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate (outer C g)) p,fun z => ?_⟩
    rw [eval_conjugate,show (outer C g)⁻¹ * (outer C g * u z * (outer C g)⁻¹) * outer C g =
      u z by group,hp]
  intro t x
  obtain ⟨s,hs,e⟩ := outer_torus C g t b
  dsimp only
  rw [e,← hu.2.2.2.2.2.2,← hs]
  group

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

def twice (X Y : Square m) := (X*Y-Y*X)*X-X*(X*Y-Y*X)

theorem norm_line (i : SimpleIndex D) :
    twice (velocity (C.pin i.val)) (velocity (A.v i)) = (2 : ℂ) • velocity (C.pin i.val) := by
  unfold twice
  rw [(A.triple i).1,sub_sub_cancel]

theorem move_twice (g : GLPoints m ℂ) (X Y : Square m) (h : twice X Y = (2 : ℂ) • X) :
    twice (move g X) (move g Y) = (2 : ℂ) • move g X := by
  have he := congrArg (coordChange g) h
  unfold twice at he
  simp only [map_sub,map_mul,map_smul] at he
  exact he

theorem scale_twice {X Y : Square m} (hx : X ≠ 0) (a : ℂ)
    (h : twice X Y = (2 : ℂ) • X) (ha : twice X (a • Y) = (2 : ℂ) • X) : a = 1 := by
  have e : twice X (a • Y) = a • twice X Y := by
    simp only [twice,mul_smul_comm,smul_mul_assoc,← smul_sub]
  rw [e,h] at ha
  exact (smul_left_injective ℂ (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hx))
    (ha.trans (one_smul ℂ _).symm)

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

variable (g : absoluteGaloisGroup F) (i : SimpleIndex D)
def shiftedIndex (C : PinnedAction D) (g : absoluteGaloisGroup F) (i : SimpleIndex D) :
    SimpleIndex D := ⟨C.chars g i.val,(C.preserve g _ i.property).1⟩

theorem move_pin :
    move (outer C g) (velocity (C.pin i.val)) = velocity (C.pin (shiftedIndex C g i).val) := by
  unfold move
  rw [velocity_conjugate (pinned_positive (C := C) i)]
  exact congrArg velocity (funext (C.preserve g _ i.property).2)

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

def simpleEquations (H : Square m) : Prop :=
  H.PosDef ∧ ∀ (i : SimpleIndex D) g,
    (move (outer C g) (velocity (C.pin i.val)))ᴴ * H =
      H * move (outer C g) (velocity (A.v i))

def finalGram (C : PinnedAction D) (H : Square m) := pulled Matrix.toLinAlgEquiv'.symm C H

theorem final_pair (H : Square m) (x y : GLPoints m ℂ)
    (h : ∀ g, (dualConj (B := B) (C.lift g) x).valᴴ * H =
        H * (dualConj (B := B) (C.lift g) y).val) :
    x.valᴴ * finalGram C H = finalGram C H * y.val := by
  have e := pulled_pair Matrix.toLinAlgEquiv'.symm C H x y (fun g => by
    rw [standard_matrix,standard_matrix];exact h g)
  rw [standard_matrix,standard_matrix] at e
  exact e

theorem final_torus (C : PinnedAction D) (H : Square m)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H) (t : SplitPoints r ℂ) :
    (D.target.t t).valᴴ * finalGram C H = finalGram C H * (D.target.t (barT t)).val := by
  apply final_pair
  intro g
  obtain ⟨s,he,hf⟩ := torus_transport C g t
  rw [he,hf]
  exact torus_hermitian H ht s

theorem final_simple (H : Square m) (h : simpleEquations A H) (i : SimpleIndex D) (z : ℂ) :
    (C.pin i.val z).valᴴ * finalGram C H = finalGram C H * (A.v i (star z)).val := by
  apply final_pair
  intro g
  exact moved_pair (pinned_positive i) (A.lower i) (outer C g) H (h.2 i g) z

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

def dag (P x : GLPoints m ℂ) := P⁻¹ * star x * P

def dagSource (P : GLPoints m ℂ) (L : Subgroup (GLPoints m ℂ)) : Subgroup (GLPoints m ℂ) where
  carrier := {x | dag P x ∈ L}
  one_mem' := by simp [dag]
  mul_mem' := by
    intro x y hx hy
    have h : dag P (x*y) = dag P y * dag P x := by unfold dag;rw [star_mul];group
    change dag P (x*y) ∈ L
    rw [h]
    exact L.mul_mem hy hx
  inv_mem' := by
    intro x hx
    have h : dag P x⁻¹ = (dag P x)⁻¹ := by unfold dag;rw [star_inv];group
    change dag P x⁻¹ ∈ L
    rw [h]
    exact L.inv_mem hx

theorem dag_eq (P x y : GLPoints m ℂ) (h : x.valᴴ * P.val = P.val * y.val) :
    dag P x = y := by
  apply Units.ext
  change (P⁻¹).val * x.valᴴ * P.val = _
  rw [Matrix.mul_assoc,h,Units.inv_mul_cancel_left]

theorem dag_inv (P : GLPoints m ℂ) (hp : P.val.PosDef) (x : GLPoints m ℂ) :
    dag P (dag P x) = x := by
  have hs : star P = P := Units.ext hp.isHermitian
  unfold dag
  rw [star_mul,star_mul,star_star,star_inv,hs]
  group

theorem dag_closed (H : Square m) (h : simpleEquations A H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H) :
    neutral B ≤ dagSource P (neutral B) := by
  have e (i : SimpleIndex D) (z : ℂ) : dag P (C.pin i.val z) = A.v i (star z) :=
    dag_eq _ _ _ (by rw [hp];exact final_simple A H h i z)
  apply A.generate
  · rintro _ ⟨t,rfl⟩
    change dag P _ ∈ neutral B
    rw [dag_eq P _ (D.target.t (barT t)) (by rw [hp];exact final_torus C H ht t)]
    exact D.target.inside ⟨_,rfl⟩
  · intro i z
    change dag P _ ∈ neutral B
    rw [e]
    exact (A.lower i).2.2.2.1 _
  intro i z
  change dag P _ ∈ neutral B
  have hf : P.val.PosDef := by rw [hp];exact pulled_pos _ _ _ h.1
  have he := e i (star z)
  rw [star_star] at he
  rw [← he,dag_inv P hf]
  exact (pinned_positive i).2.2.2.1 _

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

theorem bar_phase (t : SplitPoints r ℂ) (h : Phase t) : barT t = t⁻¹ := by
  apply character_separate
  intro a
  rw [bar_weight]
  have e : wtEval a t⁻¹ = (wtEval a t)⁻¹ := by
    simp [wtEval,Finset.prod_inv_distrib]
  rw [e]
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  exact (Complex.inv_eq_conj (h a)).symm

theorem final_rotations (C : PinnedAction D) (H : Square m)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H) (i : Fin r) :
    D.target.t (Pi.mulSingle i Reynolds.rotation) ∈ isometries (finalGram C H) := by
  let t : SplitPoints r ℂ := Pi.mulSingle i Reynolds.rotation
  have e : t = lattice Reynolds.rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) := by
    funext j
    by_cases h : j = i <;> simp [t,lattice,h]
  have h : Phase t := by rw [e];exact fun a => rotation_weight a _
  change (D.target.t t).valᴴ * finalGram C H * (D.target.t t).val = _
  rw [final_torus C H ht,bar_phase t h,map_inv,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

theorem all_roots (H : Square m) (h : simpleEquations A H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H)
    (hu : RootMap D.target (neutral B) b u) :
    RootMap D.target (neutral B) (-b) (adjRoot P u) := by
  apply adjRoot_map P hu
  · rw [hp];exact final_rotations C H ht
  exact dag_closed A H h ht P hp (hu.2.2.2.1 (star 1))

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
open Conjectures.GeneralizedRamanujan

def normalized (x y : ℂ → GLPoints m ℂ) : Prop :=
  let E := velocity x
  let N := velocity y
  let Y := E*N-N*E
  E * Y = Y * E - (2 : ℂ) • E ∧ Y * N = N * Y - (2 : ℂ) • N

theorem opposite_exists (hu : RootMap D.target (neutral B) b u) :
    ∃ w, RootMap D.target (neutral B) (-b) w ∧ normalized u w := by
  obtain ⟨v,a,hv,hs⟩ := reductive_triple SolvableNilpotentProducts UnipotentIrreducible D.red hu
  have ha : a ≠ 0 := fun e => hs.h_ne_zero (by rw [e,zero_smul,lie_zero])
  refine ⟨_,scaled_root hv ha,?_⟩
  have he : velocity (fun z => v (a*z)) = a • velocity v := velocity_scale hv _ (fun _ => rfl)
  let E := velocity u
  let N := a • velocity v
  let Y := E*N-N*E
  have hx : Y * E - E * Y = (2 : ℂ) • E := by
    simpa only [LieRing.of_associative_ring_bracket] using hs.lie_h_e_smul ℂ
  have hy : Y * N - N * Y = -((2 : ℂ) • N) := by
    simpa only [LieRing.of_associative_ring_bracket,two_smul] using hs.lie_h_f_nsmul
  unfold normalized
  rw [he]
  change E * Y = Y * E - (2 : ℂ) • E ∧ Y * N = N * Y - (2 : ℂ) • N
  exact ⟨by rw [← hx]; abel,by rw [← neg_eq_iff_eq_neg.mpr hy]; abel⟩

def lines (C : PinnedAction D) : OppositeLines D where
  v i := (opposite_exists (pinned_positive (C := C) i)).choose
  root i := (opposite_exists (pinned_positive (C := C) i)).choose_spec.1

theorem lines_normalized (C : PinnedAction D) (i : SimpleIndex D) :
    normalized (C.pin i.val) ((lines C).v i) :=
  (opposite_exists (pinned_positive (C := C) i)).choose_spec.2

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

def SimpleMetric (C : PinnedAction D) : Prop :=
  ∃ H : Square m, H.PosDef ∧ ∀ i : SimpleIndex D,
    (C.pin i.val 1).valᴴ * H = H * ((lines C).v i 1).val

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (A : TangentForm C)

theorem finite_simple (D : BasedDual G B r) : Finite (SimpleIndex D) := by
  let _ := (finite_rootWeights D).to_subtype
  let f : SimpleIndex D → rootWeights D := fun i => ⟨i.val,by
    obtain ⟨x,hx⟩ := i.property.1
    exact ⟨x,root_enlarge D.definedBorel.1 hx⟩⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (congrArg (fun j : rootWeights D => j.val) e)

def SimpleVelocity (C : PinnedAction D) : Prop :=
  ∃ H : Square m, H.PosDef ∧ ∀ i : SimpleIndex D,
    (velocity (C.pin i.val))ᴴ * H = H * velocity ((lines C).v i)

theorem metric_iff_velocity (C : PinnedAction D) : SimpleMetric C ↔ SimpleVelocity C := by
  constructor
  · rintro ⟨H,hp,h⟩
    have he : RootMetric C (lines C) 1 H := ⟨hp,h⟩
    obtain ⟨P,hP,hG⟩ := root_metric_average C (lines C) 1 H he
    refine ⟨P.val,hP,fun i => ?_⟩
    have e : adjRoot P (C.pin i.val) = (lines C).v i := by
      funext z
      simpa using gram_line_all C (lines C) P 1 hG i z
    have ha := adjRoot_pair P (pinned_positive (C := C) i)
      (by rw [e];exact (lines C).root i)
    rw [e] at ha
    exact ha
  rintro ⟨H,hp,h⟩
  refine ⟨H,hp,fun i => ?_⟩
  have e := moved_pair (pinned_positive (C := C) i) ((lines C).root i) 1 H
    (by simpa only [move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] using h i) 1
  simpa only [move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one,star_one] using e

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

theorem fixed_twice (i : SimpleIndex D) :
    twice (velocity (C.pin i.val)) (velocity ((lines C).v i)) = (2 : ℂ) • velocity (C.pin i.val) := by
  unfold twice
  rw [(lines_normalized C i).1,sub_sub_cancel]

theorem fixed_move (g : absoluteGaloisGroup F) (i : SimpleIndex D) :
    move (outer C g) (velocity ((lines C).v i)) =
      velocity ((lines C).v (shiftedIndex C g i)) := by
  let j := shiftedIndex C g i
  let w := fun z => outer C g * (lines C).v i z * (outer C g)⁻¹
  have hw : RootMap D.target (neutral B) (-j.val) w := by
    have h := outer_root C g ((lines C).root i)
    rw [map_neg] at h
    exact h
  have hj := pinned_positive (C := C) j
  obtain ⟨a,e⟩ := scale_unique_velocity community_criterion hj ((lines C).root j) hw
    ⟨2,by norm_num,fixed_twice C j⟩
  have he : move (outer C g) (velocity ((lines C).v i)) = (a : ℂ) • velocity ((lines C).v j) := by
    unfold move
    rw [velocity_conjugate ((lines C).root i)]
    exact e
  have h := move_twice (outer C g) _ _ (fixed_twice C i)
  rw [move_pin g i,he] at h
  have ha := scale_twice (velocity_nonzero hj) _ (fixed_twice C j) h
  rw [he,ha,one_smul]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def FixedForm (H : Square m) : Prop :=
  H.PosDef ∧ ∀ i : SimpleIndex D, (velocity (C.pin i.val))ᴴ * H =
    H * velocity ((lines C).v i)

theorem fixed_average (h : SimpleVelocity C) :
    ∃ H, FixedForm C H ∧ ∀ t, Phase t → D.target.t t ∈ isometries H := by
  refine phase_fixed D.target (FixedForm C) h ?_
  intro H t hh ht
  refine ⟨pos_add H hh.1 (D.target.t t),fun i => ?_⟩
  have e := phase_moved C (pinned_positive (C := C) i) ((lines C).root i) t ht 1 H
  have f : outer C 1 = 1 := by simp [outer]
  simp only [f,move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] at e
  rw [Matrix.mul_add,Matrix.add_mul,hh.2 i,e (hh.2 i)]

theorem fixed_pair (H : Square m) (h : FixedForm C H) (i : SimpleIndex D) (z : ℂ) :
    (C.pin i.val z).valᴴ * finalGram C H = finalGram C H * ((lines C).v i (star z)).val := by
  apply final_pair
  intro g
  refine moved_pair (pinned_positive (C := C) i) ((lines C).root i) (outer C g) H ?_ z
  rw [move_pin,fixed_move]
  exact h.2 _

theorem fixed_relative (H : Square m) (h : FixedForm C H) (P : GLPoints m ℂ)
    (hp : P.val = finalGram C H) (i : SimpleIndex D) :
    adjRoot P (C.pin i.val) = (lines C).v i := by
  funext z
  change dag P (C.pin i.val (star z)) = _
  apply dag_eq
  rw [hp,fixed_pair C H h,star_star]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

theorem fixed_closed (H : Square m) (h : FixedForm C H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H) :
    Subgroup.closure D.simpleGenerators ≤ dagSource P (neutral B) := by
  have hf : P.val.PosDef := by rw [hp];exact pulled_pos _ _ _ h.1
  apply pin_generates C P hf (fun i => by
    rw [fixed_relative C H h P hp];exact (lines C).root i)
  · rintro _ ⟨t,rfl⟩
    change dag P _ ∈ neutral B
    rw [dag_eq P _ (D.target.t (barT t)) (by rw [hp];exact final_torus C H ht t)]
    exact D.target.inside ⟨_,rfl⟩
  · intro i
    change dag P _ ∈ neutral B
    rw [dag_eq P _ ((lines C).v i (star 1)) (by rw [hp];exact fixed_pair C H h i 1)]
    exact ((lines C).root i).2.2.2.1 _
  intro i
  change dag P (dag P (C.pin i.val (star 1))) ∈ neutral B
  rw [dag_inv P hf]
  exact (pinned_positive (C := C) i).2.2.2.1 _

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def SimpleAlignment : Prop :=
  ∀ (w : Ramanujan.Place F) (q : PlaceLift w)
    (S : StandardLevi (G.group.localPoints w) r) (_ : DualLeviAt C q S) (a b : Weight r),
    SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
      SimpleWeight D.target D.borel b

theorem dag_generators (align : SimpleAlignment C) (H : Square m) (h : FixedForm C H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H) (L : DualLeviAt C p R)
    (x : GLPoints m ℂ) (hx : x ∈ DualLeviGenerators R D) :
    dag P x ∈ DualLeviGenerators R D := by
  rcases hx with ⟨t,rfl⟩|⟨a,b,u,z,hs,hl,hc,hr,rfl⟩
  · rw [dag_eq P _ (D.target.t (barT t)) (by rw [hp];exact final_torus C H ht t)]
    exact Or.inl ⟨_,rfl⟩
  have hi : u (star 1) ∈ D.simpleGenerators :=
    Or.inr ⟨b,u,star 1,align v p R L a b hs hc,hr,rfl⟩
  have he := fixed_closed C H h ht P hp (Subgroup.subset_closure hi)
  refine Or.inr ⟨a,b,adjRoot P u,star z,hs,hl,hc,?_,by simp [adjRoot,dag]⟩
  rcases hr with hu|hu
  · exact Or.inr (adjRoot_map P hu (by rw [hp];exact final_rotations C H ht) he)
  have hn := adjRoot_map P hu (by rw [hp];exact final_rotations C H ht) he
  rw [neg_neg] at hn
  exact Or.inl hn

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

theorem fixed_local_adjoint (align : SimpleAlignment C) (form : SimpleVelocity C)
    (L : DualLeviAt C p R) : AdjointBasis L.frame := by
  obtain ⟨H,h,ht⟩ := fixed_average C form
  let E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Square m := Matrix.toLinAlgEquiv'.symm
  have hpos : (finalGram C H).PosDef := pulled_pos E C H h.1
  obtain ⟨P,hp⟩ := hpos.isUnit
  obtain ⟨Q,hq⟩ := gram_factor _ hpos
  let E' := E.trans (coordChange Q)
  refine ⟨E',adjoint_image _ _ ?_⟩
  let U := adjointSource (coords140 E') L.frame.G
  have hn : L.frame.J ≤ U := by
    rw [L.generated,Subgroup.map_le_iff_le_comap,Subgroup.closure_le]
    intro x hx
    refine ⟨asGL m (dag P x),?_,?_⟩
    · apply L.frame.sub
      rw [L.generated]
      exact ⟨_,Subgroup.subset_closure (dag_generators C align H h ht P hp L x hx),rfl⟩
    have e : x.valᴴ * finalGram C H = finalGram C H * (dag P x).val := by
      rw [← hp]
      exact adjRoot_eq P (fun _ => x) 0
    rw [← standard_matrix x,← standard_matrix (dag P x)] at e
    exact change_pair _ _ _ _ hq e
  intro x hx
  obtain ⟨w,l,rfl⟩ := (L.extended x).mp hx
  apply U.mul_mem (hn l.property)
  refine ⟨(C.lift (p.toGlobal w)⁻¹).val,?_,change_pair _ _ _ _ hq (pulled_lift E C H (p.toGlobal w))⟩
  rw [L.extended]
  exact ⟨w⁻¹,1,by rw [map_inv];simp⟩

theorem aligned_polar (align : SimpleAlignment C) (form : SimpleVelocity C)
    (q : PlaceLift v) : LeviPolar C q :=
  fun _ L => polar_of_adjoint _ (fixed_local_adjoint C align form L)

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

theorem point [IsAlgClosed K] (E : Type) [Field E] [Algebra K E] [Module.Finite K E] :
    Nonempty (E →ₐ[K] K) := ⟨IsAlgClosed.lift⟩

theorem specialize [IsAlgClosed K] (s : Set L) (hs : s.Finite) :
    ∃ A : Subalgebra K L, s ⊆ A ∧ Nonempty (A →ₐ[K] K) := by
  classical
  let A := Algebra.adjoin K s
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨hs.toFinset,by simp [A]⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  obtain ⟨g⟩ := point (K := K) (A ⧸ m)
  exact ⟨A,Algebra.subset_adjoin,⟨g.comp (Ideal.Quotient.mkₐ K m)⟩⟩

def Rel (x : L) (y : K) : Prop := ∃ a : A, a.val = x ∧ f a = y

theorem base (x : K) : Rel f (algebraMap K L x) x :=
  ⟨algebraMap K A x,rfl,f.commutes x⟩

theorem unique {x : L} {y z : K} (h : Rel f x y) (g : Rel f x z) : y = z := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  rw [show b = a from Subtype.ext hb]

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

open Matrix.GeneralLinearGroup

abbrev up (A : Subalgebra K L) := Matrix.GeneralLinearGroup.map (n := Fin n) A.val.toRingHom

theorem up_inj : Function.Injective (up (n := n) A) := by
  intro x y h
  apply Units.ext
  apply Matrix.ext; intro i j
  exact Subtype.ext (congrArg (fun g => g.val i j) h)

theorem lift_matrix (x : GLPoints n L) (hx : ∀ i, entriesInv x i ∈ A) :
    ∃ u : Matrix.GeneralLinearGroup (Fin n) A, up A u = x := by
  let a : Matrix (Fin n) (Fin n) A := fun i j => ⟨x.val i j,hx (true,i,j)⟩
  let b : Matrix (Fin n) (Fin n) A := fun i j => ⟨(x⁻¹).val i j,hx (false,i,j)⟩
  let e : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) L := A.val.toRingHom.mapMatrix
  have he : Function.Injective e := by
    intro c d h
    apply Matrix.ext; intro i j
    exact Subtype.ext (congrArg (fun g => g i j) h)
  have hab : a*b = 1 := by
    apply he
    rw [map_mul,map_one]
    exact x.val_inv
  have hba : b*a = 1 := by
    apply he
    rw [map_mul,map_one]
    exact x.inv_val
  exact ⟨⟨a,b,hab,hba⟩,Units.ext rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

open MvPolynomial
variable {F : Type} [Field F]
abbrev down := Matrix.GeneralLinearGroup.map (n := Fin n) f.toRingHom

def slots (x : Matrix.GeneralLinearGroup (Fin n) A) (i : MatrixSlot n) : A :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

theorem mapped {E : Type} [Field E] (g : A →+* E) (e : F →+* K)
    (x : Matrix.GeneralLinearGroup (Fin n) A) (p : Reg n F) :
    g (eval₂ ((algebraMap K A).comp e) (slots x) p) =
    eval₂ ((g.comp (algebraMap K A)).comp e)
      (entriesInv (Matrix.GeneralLinearGroup.map g x)) p := by
  rw [hom_eval₂]
  have h : (fun i => g (slots x i)) = entriesInv (Matrix.GeneralLinearGroup.map g x) := by
    funext i
    unfold entriesInv slots
    rw [← map_inv]
    split <;> rfl
  rw [h]
  rfl

theorem cut (e : F →+* K) (x : Matrix.GeneralLinearGroup (Fin n) A) (p : Reg n F)
    (h : eval₂ ((algebraMap K L).comp e) (entriesInv (up A x)) p = 0) :
    eval₂ e (entriesInv (down f x)) p = 0 := by
  have ht := mapped A.val.toRingHom e x p
  have hu : A.val.toRingHom.comp (algebraMap K A) = algebraMap K L := rfl
  rw [hu] at ht
  have hz : eval₂ ((algebraMap K A).comp e) (slots x) p = 0 :=
    Subtype.ext ((ht.trans h).trans (map_zero A.val.toRingHom).symm)
  have hd := mapped f.toRingHom e x p
  rw [hz,map_zero,show f.toRingHom.comp (algebraMap K A) = RingHom.id K from
    RingHom.ext (fun y => f.commutes y),RingHom.id_comp] at hd
  exact hd.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

abbrev extendGL (L : Type) [Field L] [Algebra K L] :=
  Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K L)

theorem conjugate (x : Matrix.GeneralLinearGroup (Fin n) A) (y z : GLPoints n K)
    (h : up A x * extendGL L y * (up A x)⁻¹ = extendGL L z) :
    down f x * y * (down f x)⁻¹ = z := by
  let i := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K A)
  have hd (w : GLPoints n K) : down f (i w) = w := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact f.commutes (w.val a b)
  have hu : x * i y * x⁻¹ = i z := by
    apply up_inj
    rw [map_mul,map_mul,map_inv]
    exact h
  have e := congrArg (down f) hu
  rwa [map_mul,map_mul,map_inv,hd,hd] at e

variable {F : Type} [Field F]
open MvPolynomial
theorem transport [IsAlgClosed K] (e : F →+* K) (S : Set (Reg n F))
    (x : GLPoints n L)
    (h : ∀ p ∈ S, eval₂ ((algebraMap K L).comp e) (entriesInv x) p = 0) :
    ∃ u : GLPoints n K, (∀ p ∈ S, eval₂ e (entriesInv u) p = 0) ∧
      ∀ y z : GLPoints n K, x * extendGL L y * x⁻¹ = extendGL L z → u * y * u⁻¹ = z := by
  obtain ⟨B,hB,⟨g⟩⟩ := specialize (K := K) _ (Set.finite_range (entriesInv x))
  obtain ⟨u,rfl⟩ := lift_matrix (A := B) x (fun i => hB ⟨i,rfl⟩)
  exact ⟨down g u,fun p hp => cut g e u p (h p hp),conjugate g u⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

def change (i : K →+* L) (t : SplitPoints r K) : SplitPoints r L :=
  fun j => Units.map i.toMonoidHom (t j)

omit [Algebra K L] in
theorem reflect (i : K →+* L) (a b : Weight r) (t : SplitPoints r K) :
    change i (t * coEval b (wtEval a t)⁻¹) =
      change i t * coEval b (wtEval a (change i t))⁻¹ := by
  funext j
  simp only [change,Pi.mul_apply,coEval,wtEval,map_mul,map_zpow,map_inv,map_prod]

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
open MvPolynomial

theorem equations (j : CompletionEmbedding p) {G : GroupModel F n}
    {H : GroupModel (LocalField v) n} (he : ScalarExtensionAt G H)
    (x : GLPoints n (AlgebraicClosure (LocalField v))) (hx : x ∈ H.geom) :
    ∀ q ∈ G.equations, eval₂ (j.i.comp (algebraMap F (AlgebraicClosure F))) (entriesInv x) q = 0 := by
  intro q hq
  have h := (H.cut _ x).mp hx _ (show MvPolynomial.map (embedLocal v) q ∈ H.equations by
    rw [he];exact ⟨_,hq,rfl⟩)
  rw [eval₂_map] at h
  rw [show j.i.comp (algebraMap F (AlgebraicClosure F)) =
    (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp (embedLocal v)
      from RingHom.ext j.extendsBase]
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
  {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {R : StandardLevi (G.group.localPoints v) r}

theorem coroot (M : DualLeviAt C p R) (a b : Weight r) (h : CorootOf R.torus a b) :
    CorootOf D.source a b := by
  let := M.embedding.i.toAlgebra
  obtain ⟨hab,x,hx,hg⟩ := h
  obtain ⟨u,hu,ht⟩ := transport (algebraMap F (AlgebraicClosure F)) G.group.equations x
    (equations M.embedding M.aligned.1 x hx)
  refine ⟨hab,u,(G.group.cut _ u).mpr hu,fun t => ht _ _ ?_⟩
  have e (s : SplitPoints r (AlgebraicClosure F)) :
      extendGL (AlgebraicClosure (LocalField v)) (D.source.t s) =
        R.torus.t (change M.embedding.i s) := M.aligned.2.2 s
  rw [e,e,reflect,hg]

def PositiveExtension (C : PinnedAction D) : Prop :=
  ∀ (w : Ramanujan.Place F) (q : PlaceLift w)
    (S : StandardLevi (G.group.localPoints w) r) (_ : DualLeviAt C q S) (a : Weight r),
    Positive S.torus S.G.borel.geom a ↔ Positive D.source G.borel.geom a

theorem alignment (h : PositiveExtension C) : PinForm.SimpleAlignment C := by
  intro w q S M a b hs hc
  refine ((D.reversed a b).mp ?_).1
  refine ⟨⟨(h w q S M a).mp hs.1,?_⟩,coroot M a b hc⟩
  rintro ⟨x,y,hx,hy,e⟩
  exact hs.2 ⟨x,y,(h w q S M x).mpr hx,(h w q S M y).mpr hy,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

theorem poly (p : Polynomial L) : ∃ s : Set L, s.Finite ∧
    ∀ B : Subalgebra K L, s ⊆ B → ∃ q : Polynomial B, q.map B.val.toRingHom = p := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro x
    exact ⟨{x},Set.finite_singleton _,fun B h =>
      ⟨Polynomial.C ⟨x,h rfl⟩,by rw [Polynomial.map_C];rfl⟩⟩
  · rintro a b ⟨s,hs,u⟩ ⟨t,ht,v⟩
    refine ⟨s ∪ t,hs.union ht,fun B h => ?_⟩
    obtain ⟨c,hc⟩ := u B (Set.Subset.trans Set.subset_union_left h)
    obtain ⟨d,hd⟩ := v B (Set.Subset.trans Set.subset_union_right h)
    exact ⟨c+d,by rw [Polynomial.map_add,hc,hd]⟩
  intro k x ih
  obtain ⟨s,hs,u⟩ := ih
  refine ⟨s,hs,fun B h => ?_⟩
  obtain ⟨c,hc⟩ := u B h
  exact ⟨c * Polynomial.X,by rw [Polynomial.map_mul,Polynomial.map_X,hc,pow_succ,mul_assoc]⟩

theorem multi {σ : Type} (p : MvPolynomial σ L) : ∃ s : Set L, s.Finite ∧
    ∀ B : Subalgebra K L, s ⊆ B → ∃ q : MvPolynomial σ B, MvPolynomial.map B.val.toRingHom q = p := by
  refine MvPolynomial.induction_on (motive := fun z => ∃ s : Set L, s.Finite ∧
    ∀ B : Subalgebra K L, s ⊆ B → ∃ q : MvPolynomial σ B, MvPolynomial.map B.val.toRingHom q = z) p ?_ ?_ ?_
  · intro x
    exact ⟨{x},Set.finite_singleton _,fun B h =>
      ⟨MvPolynomial.C ⟨x,h rfl⟩,by rw [MvPolynomial.map_C];rfl⟩⟩
  · rintro a b ⟨s,hs,u⟩ ⟨t,ht,v⟩
    refine ⟨s ∪ t,hs.union ht,fun B h => ?_⟩
    obtain ⟨c,hc⟩ := u B (Set.Subset.trans Set.subset_union_left h)
    obtain ⟨d,hd⟩ := v B (Set.Subset.trans Set.subset_union_right h)
    exact ⟨c+d,by rw [map_add,hc,hd]⟩
  rintro a i ⟨s,hs,u⟩
  refine ⟨s,hs,fun B h => ?_⟩
  obtain ⟨c,hc⟩ := u B h
  exact ⟨c * MvPolynomial.X i,by rw [map_mul,MvPolynomial.map_X,hc]⟩

theorem joint [IsAlgClosed K] (P : Fin n → Fin n → Polynomial L)
    (Q : MvPolynomial (Fin n × Fin n) L) :
    ∃ B : Subalgebra K L, Nonempty (B →ₐ[K] K) ∧
      (∃ p : Fin n → Fin n → Polynomial B, ∀ i j, (p i j).map B.val.toRingHom = P i j) ∧
      ∃ q : MvPolynomial (Fin n × Fin n) B, MvPolynomial.map B.val.toRingHom q = Q := by
  choose s hs u using fun i j => poly (K := K) (P i j)
  obtain ⟨t,ht,v⟩ := multi (K := K) Q
  obtain ⟨B,hB,g⟩ := specialize (K := K) _ (ht.union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hs i j))
  refine ⟨B,g,?_,v B (Set.Subset.trans Set.subset_union_left hB)⟩
  have h (i j : Fin n) : s i j ⊆ B :=
    fun _ hx => hB (Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hx⟩⟩))
  choose p hp using fun i j => u i j B (h i j)
  exact ⟨p,hp⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable (u : L → GLPoints n L) (P : Fin n → Fin n → Polynomial A)

theorem curve (hu : ∀ x, (u x)⁻¹ = u (-x))
    (hp : ∀ i j x, (u x).val i j = ((P i j).map A.val.toRingHom).eval x) :
    ∃ w : K → Matrix.GeneralLinearGroup (Fin n) A,
    (∀ x, up A (w x) = u (algebraMap K L x)) ∧
    ∀ x i j, (w x).val i j = (P i j).eval (algebraMap K A x) := by
  have he (x : K) (i j : Fin n) : (u (algebraMap K L x)).val i j =
      A.val.toRingHom ((P i j).eval (algebraMap K A x)) := by
    rw [hp,Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply A.val.toRingHom (algebraMap K A x)
  have hl (x : K) (i j : Fin n) : (u (algebraMap K L x)).val i j ∈ A := by
    rw [he]
    exact Subtype.property _
  have hm (x : K) (s : MatrixSlot n) : entriesInv (u (algebraMap K L x)) s ∈ A := by
    unfold entriesInv
    rw [hu,← map_neg]
    split <;> exact hl _ _ _
  choose w hw using fun x => lift_matrix _ (hm x)
  refine ⟨w,hw,fun x i j => Subtype.ext ?_⟩
  exact (congrArg (fun g => g.val i j) (hw x)).trans (he x i j)

open MvPolynomial

theorem inverse_poly (Q : MvPolynomial (Fin n × Fin n) A)
    (w : K → Matrix.GeneralLinearGroup (Fin n) A)
    (hq : ∀ x : K, eval (fun b => (up A (w x)).val b.1 b.2)
      (MvPolynomial.map A.val.toRingHom Q) = algebraMap K L x) :
    ∀ x, eval (fun b => (down f (w x)).val b.1 b.2) (MvPolynomial.map f.toRingHom Q) = x := by
  intro x
  let g : Fin n × Fin n → A := fun b => (w x).val b.1 b.2
  have h : eval g Q = algebraMap K A x := by
    apply Subtype.ext
    have e := hq x
    rw [eval_map] at e
    exact (eval₂_comp A.val.toRingHom g Q).trans e
  rw [eval_map]
  exact (eval₂_comp f.toRingHom g Q).symm.trans ((congrArg f h).trans (f.commutes x))

theorem forward_poly (q : Polynomial A) (x : K) :
    f (q.eval (algebraMap K A x)) = (q.map f.toRingHom).eval x := by
  rw [Polynomial.eval_map]
  have e := Polynomial.eval₂_at_apply (p := q) f.toRingHom (algebraMap K A x)
  rw [show f.toRingHom (algebraMap K A x) = x from f.commutes x] at e
  exact e.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

theorem cov (t : GLPoints n K) (x y : Matrix.GeneralLinearGroup (Fin n) A)
    (h : extendGL L t * up A x * (extendGL L t)⁻¹ = up A y) :
    t * down f x * t⁻¹ = down f y := by
  let i := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K A)
  have hd : down f (i t) = t := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact f.commutes (t.val a b)
  have hu : i t * x * (i t)⁻¹ = y := by
    apply up_inj
    rw [map_mul,map_mul,map_inv]
    exact h
  have e := congrArg (down f) hu
  rwa [map_mul,map_mul,map_inv,hd] at e

theorem weight (a : Weight r) (t : SplitPoints r K) :
    algebraMap K L (wtEval a t : K) =
      (wtEval a (change (algebraMap K L) t) : L) := by
  have e : Units.map (algebraMap K L).toMonoidHom (wtEval a t) =
      wtEval a (change (algebraMap K L) t) := by simp only [wtEval,change,map_prod,map_zpow]
  exact congrArg Units.val e

variable {H X : Subgroup (GLPoints n K)} {J Y : Subgroup (GLPoints n L)}
  (T : TorusChart r H) (U : TorusChart r J)

def Descends (X : Subgroup (GLPoints n K)) (Y : Subgroup (GLPoints n L)) : Prop :=
  ∀ (B : Subalgebra K L) (g : B →ₐ[K] K) (w : Matrix.GeneralLinearGroup (Fin n) B),
    up B w ∈ Y → down g w ∈ X

def Compatible : Prop := ∀ t, extendGL L (T.t t) = U.t (change (algebraMap K L) t)

theorem specialize_root (ht : Compatible T U) (hd : Descends X Y)
    {a : Weight r} {u : L → GLPoints n L} (hu : RootMap U Y a u)
    (w : K → Matrix.GeneralLinearGroup (Fin n) A)
    (hw : ∀ x, up A (w x) = u (algebraMap K L x))
    (P : Fin n → Fin n → Polynomial A) (hp : ∀ x i j,
      (w x).val i j = (P i j).eval (algebraMap K A x))
    (Q : MvPolynomial (Fin n × Fin n) A)
    (hq : ∀ x, MvPolynomial.eval (fun b => (u x).val b.1 b.2)
      (MvPolynomial.map A.val.toRingHom Q) = x) :
    RootMap T X a (fun x => down f (w x)) := by
  obtain ⟨ha,h0,hadd,hmem,_,_,hc⟩ := hu
  refine ⟨ha,?_,?_,fun x => hd A f _ (by rw [hw];exact hmem _),?_,?_,?_⟩
  · have he : w 0 = 1 := by apply up_inj;rw [hw,map_zero,h0,map_one]
    dsimp only
    rw [he,map_one]
  · intro x y
    have he : w (x+y) = w x * w y := by apply up_inj;rw [map_mul,hw,hw,hw,map_add,hadd]
    dsimp only
    rw [he,map_mul]
  · intro i j
    refine ⟨(P i j).map f.toRingHom,fun x => ?_⟩
    change f ((w x).val i j) = _
    rw [hp,forward_poly]
  · exact ⟨_,inverse_poly f Q w (fun x => by rw [hw];exact hq _)⟩
  intro t x
  apply cov
  rw [hw,hw,ht t,hc,map_mul,weight]

theorem positive_down [IsAlgClosed K] (ht : Compatible T U) (hd : Descends X Y)
    (a : Weight r) (h : Positive U Y a) : Positive T X a := by
  obtain ⟨u,hu⟩ := h
  have ⟨_,h0,hadd,_,hpoly,⟨Q,hq⟩,_⟩ := hu
  choose P hp using hpoly
  obtain ⟨B,⟨g⟩,⟨p,hp'⟩,⟨q,hq'⟩⟩ := joint (K := K) P Q
  have hi (x : L) : (u x)⁻¹ = u (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hadd,add_neg_cancel,h0]
  obtain ⟨w,hw,he⟩ := curve u p hi (fun i j x => by rw [hp'];exact hp i j x)
  exact ⟨_,specialize_root g T U ht hd hu w hw p he q (by rw [hq'];exact hq)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
  {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {R : StandardLevi (G.group.localPoints v) r}

theorem positive_source (M : DualLeviAt C p R) (a : Weight r)
    (h : Positive R.torus R.G.borel.geom a) : Positive D.source G.borel.geom a := by
  let := M.embedding.i.toAlgebra
  have ht : Compatible D.source R.torus := M.aligned.2.2
  refine positive_down D.source R.torus ht ?_ a h
  intro S g x hx
  apply (G.borel.cut _ _).mpr
  intro q hq
  exact cut g (algebraMap F (AlgebraicClosure F)) x q
    (equations M.embedding M.aligned.2.1 _ hx q hq)

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel 
open Matrix hiding zpow_neg zpow_sub
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

omit [Algebra K L] in
theorem exponent [IsAlgClosed K] (a b : ℤ) (h : ∀ u : Kˣ, u ^ a = u ^ b) : a = b := by
  classical
  by_contra hn
  have hpos := Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  let t := Units.mk0 y hy.1
  have ht : t ≠ 1 := fun h => hy.2 (congrArg Units.val h)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : K) hpos
  have he : z ≠ 0 := by
    intro e
    rw [e,zero_pow hpos.ne'] at hz
    exact t.ne_zero hz.symm
  let u := Units.mk0 z he
  have hd : u ^ (a-b) = 1 := by rw [zpow_sub,h u,mul_inv_cancel]
  have hp : u ^ (a-b).natAbs = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total (a-b) 0 with hl|hl
    · rw [abs_of_nonpos hl,zpow_neg,hd,inv_one]
    rw [abs_of_nonneg hl,hd]
  apply ht
  apply Units.ext
  rw [← hz]
  exact congrArg Units.val hp

def restrictChar (a : Weight r) : SplitPoints r K →* L :=
  (algebraMap K L).toMonoidHom.comp (weightCharacter K a)

theorem char_inj [IsAlgClosed K] :
    Function.Injective (restrictChar (K := K) (L := L) (r := r)) := by
  intro a b e
  funext i
  apply exponent (K := K)
  intro u
  apply Units.ext
  let t : SplitPoints r K := fun j => if j = i then u else 1
  have he := DFunLike.congr_fun e t
  have h : weightCharacter K a t = weightCharacter K b t :=
    (algebraMap K L).injective he
  simpa [weightCharacter,wtEval,t,apply_ite] using h

theorem dense [IsAlgClosed K] (g : SplitPoints r L → L) (hg : g ∈ weightSpan L r)
    (he : ∀ t : SplitPoints r K, g (change (algebraMap K L) t) = 0) :
    ∀ t, g t = 0 := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  have e (t : SplitPoints r L) : g t = ∑ a ∈ c.support, c a * weightCharacter L a t := by
    simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hc t).symm
  have hi := (linearIndependent_monoidHom (SplitPoints r K) L).comp _
    (char_inj (K := K) (L := L) (r := r))
  have hz : ∀ a ∈ c.support, c a = 0 := by
    refine linearIndependent_iff'.mp hi c.support c ?_
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [← he t,e]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (c a * ·) (weight (L := L) a t)
  intro t
  rw [e]
  exact Finset.sum_eq_zero fun a h => by rw [hz a h,zero_mul]

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {ι : Type} (S : Subalgebra L (ι → L))
theorem const_mem (x : L) : (fun _ : ι => x) ∈ S := S.algebraMap_mem x

theorem poly_mem (q : Polynomial L) (g : ι → L) (hg : g ∈ S) :
    (fun i => q.eval (g i)) ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact S.add_mem hp hq
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact S.mul_mem (const_mem S c) (S.pow_mem hg k)

theorem mv_mem {σ F : Type} [Field F] (e : F →+* L) (q : MvPolynomial σ F)
    (g : ι → σ → L) (hg : ∀ s, (fun i => g i s) ∈ S) :
    (fun i => MvPolynomial.eval₂ e (g i) q) ∈ S := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C]; exact const_mem S _
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact S.add_mem hp hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact S.mul_mem hp (hg i)

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

def line (L : Type) [Field L] : Subalgebra L (L → L) :=
  { carrier := {g | ∃ p : Polynomial L, ∀ x, g x = p.eval x}, add_mem' := by
      rintro g h ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p+q,fun x => by rw [Pi.add_apply,hp,hq,Polynomial.eval_add]⟩
    algebraMap_mem' c := ⟨Polynomial.C c,fun x => (Polynomial.eval_C).symm⟩
    zero_mem' := ⟨0,fun x => (Polynomial.eval_zero).symm⟩
    one_mem' := ⟨1,fun x => (Polynomial.eval_one).symm⟩
    mul_mem' := by
      rintro g h ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p*q,fun x => by rw [Pi.mul_apply,hp,hq,Polynomial.eval_mul]⟩ }

theorem line_eq [Infinite K] {g h : L → L} (hg : g ∈ line L) (hh : h ∈ line L)
    (e : ∀ x : K, g (algebraMap K L x) = h (algebraMap K L x)) : g = h := by
  obtain ⟨p,hp⟩ := hg
  obtain ⟨q,hq⟩ := hh
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap K L).injective).mono ?_
    rintro _ ⟨x,rfl⟩
    exact (hp _).symm.trans ((e x).trans (hq _))
  funext x
  rw [hp,hq,he]

def modes (L : Type) [Field L] (r : ℕ) : Subalgebra L (SplitPoints r L → L) :=
  { carrier := weightSpan L r, add_mem' := (weightSpan L r).add_mem
    algebraMap_mem' c := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (weightSpan L r).smul_mem c weightSpan.one
    zero_mem' := (weightSpan L r).zero_mem
    one_mem' := weightSpan.one
    mul_mem' := weightSpan.mul }

theorem modes_eq [IsAlgClosed K] {g h : SplitPoints r L → L}
    (hg : g ∈ modes L r) (hh : h ∈ modes L r)
    (e : ∀ x : SplitPoints r K, g (change (algebraMap K L) x) = h (change (algebraMap K L) x)) :
    g = h := by
  funext t
  exact sub_eq_zero.mp (dense (K := K) (g-h) ((modes L r).sub_mem hg hh)
    (fun x => sub_eq_zero.mpr (e x)) t)

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {ι : Type} (S : Subalgebra L (ι → L))
abbrev Mat (n : ℕ) (L : Type) := Matrix (Fin n) (Fin n) L

def Regular (g : ι → Mat n L) := ∀ i j, (fun x => g x i j) ∈ S

theorem constant (x : Mat n L) : Regular S (fun _ => x) := fun _ _ => const_mem S _

theorem product {g h : ι → Mat n L} (hg : Regular S g) (hh : Regular S h) :
    Regular S (fun x => g x * h x) := by
  intro i j
  have e : (fun x => (g x * h x) i j) =
      ∑ k : Fin n, (fun x => g x i k) * (fun x => h x k j) := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,Matrix.mul_apply]
  rw [e]
  exact S.sum_mem (fun k _ => S.mul_mem (hg i k) (hh k j))

theorem compare_line [Infinite K] {g h : L → Mat n L} (hg : Regular (line L) g)
    (hh : Regular (line L) h) (e : ∀ x : K, g (algebraMap K L x) = h (algebraMap K L x)) :
    ∀ x, g x = h x := by
  intro x
  apply Matrix.ext
  intro i j
  exact congrFun (line_eq (K := K) (hg i j) (hh i j) (fun y => by rw [e])) x

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable (g : L → Mat n L)
theorem substitute {ι : Type} (S : Subalgebra L (ι → L)) (hg : Regular (line L) g)
    (h : ι → L) (hh : h ∈ S) : Regular S (fun x => g (h x)) := by
  intro i j
  obtain ⟨p,hp⟩ := hg i j
  simp only [hp]
  exact poly_mem S p h hh

theorem ident : (fun x : L => x) ∈ line L :=
  ⟨Polynomial.X,fun _ => Polynomial.eval_X.symm⟩

theorem add_law [Infinite K] (hg : Regular (line L) g)
    (hm : ∀ x y : K, g (algebraMap K L x + algebraMap K L y) =
      g (algebraMap K L x) * g (algebraMap K L y)) :
    ∀ x y, g (x+y) = g x * g y := by
  have e (y : K) : ∀ x, g (x + algebraMap K L y) = g x * g (algebraMap K L y) := by
    refine compare_line (K := K) (substitute g _ hg (fun x => x + algebraMap K L y) ?_)
      (product _ hg (constant _ _)) (fun x => hm x y)
    exact (line L).add_mem ident (const_mem _ _)
  intro x
  refine compare_line (K := K) (substitute g _ hg (fun y => x+y) ?_)
    (product _ (constant _ _) hg) (fun y => e y x)
  exact (line L).add_mem (const_mem _ _) ident

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable (u : K → GLPoints n K)
def Extended (w : L → GLPoints n L) : Prop :=
  Regular (line L) (fun x => (w x).val) ∧
  (∀ x, w (algebraMap K L x) = extendGL L (u x)) ∧
  w 0 = 1 ∧ ∀ x y, w (x+y) = w x * w y

theorem build [Infinite K] (h0 : u 0 = 1) (hadd : ∀ x y, u (x+y) = u x * u y)
    (hp : ∀ i j, ∃ q : Polynomial K, ∀ x, (u x).val i j = q.eval x) :
    ∃ w : L → GLPoints n L, Extended u w := by
  choose P he using hp
  let g : L → Mat n L := fun x i j => ((P i j).map (algebraMap K L)).eval x
  have hg : Regular (line L) g := fun i j => ⟨(P i j).map (algebraMap K L),fun x => rfl⟩
  have e (x : K) : g (algebraMap K L x) = (extendGL L (u x)).val := by
    apply Matrix.ext
    intro i j
    change ((P i j).map _).eval _ = algebraMap K L ((u x).val i j)
    rw [he,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  have gz : g 0 = 1 := by simpa only [map_zero,h0,map_one,Units.val_one] using e 0
  have law : ∀ x y, g (x+y) = g x * g y := by
    apply add_law (K := K) g hg
    intro x y
    rw [← map_add,e,e,e,hadd,map_mul,Units.val_mul]
  let w : L → GLPoints n L := fun x => ⟨g x,g (-x),
    by rw [← law,add_neg_cancel,gz],by rw [← law,neg_add_cancel,gz]⟩
  exact ⟨w,hg,fun x => Units.ext (e x),Units.ext gz,fun x y => Units.ext (law x y)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

open MvPolynomial
variable {u : K → GLPoints n K} {w : L → GLPoints n L}
theorem eval_up [Infinite K] {σ : Type} (q : MvPolynomial σ K)
    (v : K → σ → K) (g : L → σ → L)
    (hg : ∀ i, (fun z => g z i) ∈ line L)
    (he : ∀ x, g (algebraMap K L x) = (algebraMap K L) ∘ v x)
    (hq : ∀ x, eval (v x) q = x) :
    ∀ x, eval (g x) (MvPolynomial.map (algebraMap K L) q) = x := by
  intro x
  rw [eval_map]
  have h := mv_mem (line L) (algebraMap K L) q g hg
  have e : (fun z => eval₂ (algebraMap K L) (g z) q) = (fun z => z) := by
    apply line_eq (K := K) h ident
    intro y
    rw [he,← eval₂_comp,hq]
  exact congrFun e x

theorem inverse_up [Infinite K] (hw : Extended u w) (q : MvPolynomial (Fin n × Fin n) K)
    (hq : ∀ x, eval (fun i => (u x).val i.1 i.2) q = x) :
    ∀ x, eval (fun i => (w x).val i.1 i.2) (MvPolynomial.map (algebraMap K L) q) = x := by
  apply eval_up q (fun y i => (u y).val i.1 i.2) _ (fun i => hw.1 i.1 i.2) _ hq
  intro y
  dsimp only
  rw [hw.2.1]
  rfl

theorem slots_reg (hw : Extended u w) (s : MatrixSlot n) :
    (fun x => entriesInv (w x) s) ∈ line L := by
  have hi (x : L) : (w x)⁻¹ = w (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hw.2.2.2,add_neg_cancel,hw.2.2.1]
  unfold entriesInv
  split
  · exact hw.1 _ _
  simp only [hi]
  exact substitute _ (line L) hw.1 (fun x => -x) ((line L).neg_mem ident) _ _

variable {F : Type} [Field F]
theorem cut_up [Infinite K] (hw : Extended u w) (e : F →+* K) (q : Reg n F)
    (h : ∀ x, eval₂ e (entriesInv (u x)) q = 0) (x : L) :
    eval₂ ((algebraMap K L).comp e) (entriesInv (w x)) q = 0 := by
  have hr := mv_mem (line L) ((algebraMap K L).comp e) q (fun z => entriesInv (w z)) (slots_reg hw)
  refine congrFun (line_eq (K := K) hr (const_mem _ 0) ?_) x
  intro y
  rw [hw.2.1]
  have he : entriesInv (extendGL L (u y)) = fun s => algebraMap K L (entriesInv (u y) s) := by
    funext s
    unfold entriesInv
    rw [← map_inv]
    split <;> rfl
  rw [he,← hom_eval₂,h,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {u : K → GLPoints n K} {w : L → GLPoints n L}
  {H : Subgroup (GLPoints n K)} {J : Subgroup (GLPoints n L)}
  (T : TorusChart r H) (U : TorusChart r J)

theorem covariance_up [IsAlgClosed K] (ht : Compatible T U) (hw : Extended u w)
    (a : Weight r)
    (he : ∀ t x, T.t t * u x * (T.t t)⁻¹ = u ((wtEval a t : K) * x)) :
    ∀ t x, U.t t * w x * (U.t t)⁻¹ = w ((wtEval a t : L) * x) := by
  have hx (t : SplitPoints r K) : ∀ x,
      (extendGL L (T.t t)).val * (w x).val * ((extendGL L (T.t t))⁻¹).val =
        (w (algebraMap K L (wtEval a t : K) * x)).val := by
    refine compare_line (K := K) (product _ (product _ (constant _ _) hw.1) (constant _ _))
      (substitute _ _ hw.1 (fun x => algebraMap K L (wtEval a t : K) * x)
        ((line L).mul_mem (const_mem _ _) ident)) ?_
    intro x
    rw [← map_mul,hw.2.1,hw.2.1,← he,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul]
  intro t x
  have hl : Regular (modes L r) (fun s => (U.t s).val) :=
    fun i j => (U.regular i j).span_mem
  have hr : Regular (modes L r) (fun s => ((U.t s)⁻¹).val) := by
    simp only [← map_inv]
    exact fun i j => (U.regular i j).inv_mem
  have l := product _ (product _ hl (constant _ (w x).val)) hr
  have hm : (fun s : SplitPoints r L => (wtEval a s : L)) ∈ modes L r :=
    Submodule.subset_span ⟨a,rfl⟩
  have m := substitute _ (modes L r) hw.1 (fun s => (wtEval a s : L) * x)
    ((modes L r).mul_mem hm (const_mem _ x))
  apply Units.ext
  apply Matrix.ext
  intro i j
  refine congrFun (modes_eq (K := K) (l i j) (m i j) ?_) t
  intro s
  dsimp only
  rw [← ht s,← weight,hx]

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization

namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable {F : Type} [Field F] {v : Ramanujan.Place F} {p : PlaceLift v}
  {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {R : StandardLevi (G.group.localPoints v) r}

open MvPolynomial

theorem positive_target (M : DualLeviAt C p R) (a : Weight r)
    (h : Positive D.source G.borel.geom a) : Positive R.torus R.G.borel.geom a := by
  let := M.embedding.i.toAlgebra
  have ht : Compatible D.source R.torus := M.aligned.2.2
  obtain ⟨u,ha,h0,hm,hu,hp,⟨q,hq⟩,htor⟩ := h
  obtain ⟨w,hw⟩ := build (L := AlgebraicClosure (LocalField v)) u h0 hm hp
  refine ⟨w,ha,hw.2.2.1,hw.2.2.2,?_,hw.1,⟨_,inverse_up hw q hq⟩,
    covariance_up D.source R.torus ht hw a htor⟩
  intro x
  apply (R.G.borel.cut _ _).mpr
  intro z hz
  rw [M.aligned.2.1] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [eval₂_map,← show M.embedding.i.comp (algebraMap F (AlgebraicClosure F)) =
    (algebraMap (LocalField v) (AlgebraicClosure (LocalField v))).comp (embedLocal v)
      from RingHom.ext M.embedding.extendsBase]
  exact cut_up hw _ y (fun b => (G.borel.cut _ _).mp (hu b) y hy) x

theorem extension (C : PinnedAction D) : PositiveExtension C :=
  fun _ _ _ M a => ⟨positive_source M a,positive_target M a⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Specialization
