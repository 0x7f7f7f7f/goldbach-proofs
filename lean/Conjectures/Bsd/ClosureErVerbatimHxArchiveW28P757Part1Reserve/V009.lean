import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28P757Part1Reserve.V008
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Module.Pi

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
/- Explicit proof references from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf, adapted to the pinned declarations. -/

-- OAI.NumberTheory.RankCircuits.HX.Finite
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX

variable {G : Scale} {C : HX G} {X Y Z : C.Obj}

variable {s : Obs G}

example (U V : X.Sub) : LeAt s U V ↔ s.Vanish (U.leak V) := Obj.Sub.leAt_iff_vanish

example {U V : X.Sub} (h : U ≤ V) (x y : X.El s) (hx : (U).contains (x)) (hy : (V).contains (y)) :
    (V).contains (x + y) :=
  V.add_mem (h hx) hy

example (f : (Hom X Y)) (g : (Hom X Z)) :
    (Hom.fst Y Z).comp (f.pair g) = f := by
  apply Hom.ext; intro t; simp

example (f : (Hom X Y)) : f.graph.vert = ⊥ := by
  apply Obj.Sub.ext; intro t; simp [eq_comm]

example (f : (Hom X Y)) (U : X.Sub) (x : X.El s) :
    (U).contains (x) → (f.image U).contains (f x) := f.mem_image_of_mem

example (R : ((Obj.prod X Y)).Sub) (S : ((Obj.prod Y Z)).Sub) :
    (S.after R).dom ≤ R.dom := by
  intro t x
  simp [Obj.Sub.mem_relImage, Obj.mem_hull, Hom.mem_image, Descends.mem_push, Obj.Sub.mem_sup, Zone.mem_sup, Obj.Sub.mem_range, Obj.Sub.mem_relPreimage, Hom.mem_range, Obj.Sub.mem_after, Zone.mem_image, Obj.Sub.mem_dom]
  rintro _ y h _
  exact ⟨y,h⟩

example (f : (Hom X Y)) (g : (Hom X Z)) (V : ((Obj.prod Y Z)).Sub) :
    (f.pair g).preimage V = (g.pair f).preimage V.inv := by
  apply Obj.Sub.ext; intro t; simp

example (f : (Hom X Y)) (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = U.leak (f.preimage V) := f.leak_image U V

example (U : X.Sub) : U.proj.comp U.inc = 0 := by apply Hom.ext; intro t; simp

example (U : X.Sub) : U.inc.ker = ⊥ := U.inc_injective.ker

example :
    Legal (fun (A B : C.Obj) (f : (Hom A B)) (U : A.Sub) (V : B.Sub) =>
      (V ⊓ f.image U).dim + V.leak (f.image U)) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Scale.legal_add J_4) (Plot.app (Plot.app (Obj.Sub.legal_dim J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_inf J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3))))) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J_4) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) ‹Plot x_4›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3)) (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3)) (Plot.reindex ‹Plot x_3› r_3)))

example {I : Obj.{0}} [Testable I] (U : I → X.Sub) (hU : Legal U)
    (y : ∀ i, (U i).quo.El s) (hy : Legal y) :
    ∃ x : I → X.El s, Legal x ∧ ∀ i, (U i).proj (x i) = y i :=
  Hom.lift_range (hX := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hY := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_quo J) (legal_auto X J)) (Plot.app (hU J) ‹Plot x›))
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_proj J) (legal_auto X J)) (Plot.app (hU J) ‹Plot x›)) (hy := by exact fun I => hy I) (fun i => (U i).proj) y (by simp [Hom.Surjective.range])

end

-- OAI.NumberTheory.RankCircuits.Lens.Projector
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA HX Growth

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {p q : (Hom X X)}
variable {s : Obs G} {x : X.El s} {U : X.Sub}

def Projector (p : (Hom X X)) : Prop := p.comp p = p

namespace Projector

theorem twice (h : p.Projector) (x : X.El s) : p (p x) = p x := by simpa using Hom.congr h x

theorem mem_range (h : p.Projector) : (p.range).contains (x) ↔ p x = x := by
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨y,rfl⟩; exact h.twice y, fun e => ⟨_,e⟩⟩

theorem fixed (h : p.Projector) (hx : (p.image U).contains (x)) : p x = x :=
  h.mem_range.mp (p.image_le_range U hx)

theorem inf_range (h : p.Projector) (U : X.Sub) : U ⊓ p.range ≤ p.image U := by
  intro s x hx; obtain ⟨hx,e⟩ := Obj.Sub.mem_inf.mp hx
  exact Hom.mem_image.mpr ⟨_,hx,h.mem_range.mp e⟩

theorem inf_image (h : p.Projector) (U : X.Sub) : U ⊓ p.image U = U ⊓ p.range :=
  le_antisymm (inf_le_inf_left U (p.image_le_range U)) (le_inf inf_le_left (h.inf_range U))

theorem image_of_le (h : p.Projector) (hu : U ≤ p.range) : p.image U = U := by
  apply le_antisymm
  · intro s x hx; obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
    rwa [h.mem_range.mp (hu hy)]
  · exact le_trans (le_inf le_rfl hu) (h.inf_range U)

theorem compl (h : p.Projector) : (id X - p).Projector := by
  unfold Projector; apply Hom.ext; intro t; simp [h.twice]

theorem range_compl (h : p.Projector) : (id X - p).range = p.ker := by
  apply Obj.Sub.ext; intro t
  simp [h.compl.mem_range]

theorem ker_compl (h : p.Projector) : (id X - p).ker = p.range := by
  apply Obj.Sub.ext; intro t
  simp [h.mem_range, sub_eq_zero,eq_comm]

theorem leak (h : p.Projector) (U : X.Sub) : (p.image U).leak U =
    (p.image U).dim + ((id X - p).image U).dim - U.dim := by
  rw [Obj.Sub.leak, inf_comm, h.inf_image, ← h.ker_compl]
  rw [← (id X - p).dim_inf_ker_add_image U]
  abel

theorem le_sup_compl (_ : p.Projector) (U : X.Sub) :
    U ≤ p.image U ⊔ (id X - p).image U := by
  intro s x hx
  exact Obj.Sub.mem_sup.mpr ⟨_, p.mem_image_of_mem hx, _, (id X - p).mem_image_of_mem hx, by simp⟩

theorem inf_compl (h : p.Projector) (U V : X.Sub) :
    p.image U ⊓ (id X - p).image V = ⊥ := by
  apply bot_unique
  intro s x hx
  obtain ⟨hx,hy⟩ := Obj.Sub.mem_inf.mp hx
  have g := (id X - p).image_le_range V hy
  rw [h.range_compl, Hom.mem_ker] at g
  exact Obj.Sub.mem_bot.mpr ((h.fixed hx).symm.trans g)

end Projector
end OAI.NumberTheory.RankCircuits.HX.Hom
end
end

-- OAI.NumberTheory.RankCircuits.Lens.Radial
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth

variable {G : Scale} {kx : Sig G} {C : HX G kx}

abbrev RadialView (X : C.Obj) := (fixed Real) → ((Hom X X))

namespace RadialView
variable {X Y : C.Obj}

def slice (P : RadialView X) (l r : (fixed Real)) : (Hom X X) := P r - P l

def prod (P : RadialView X) (Q : RadialView Y) : RadialView ((Obj.prod X Y)) :=
  fun y => (P y).prod (Q y)

theorem legal_slice : Legal (@slice G kx C) := by unfold slice; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_sub J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.app (Plot.reindex (Plot.reindex a_1 r_1) r_2) a_3)) (Plot.app (Plot.reindex (Plot.reindex a_1 r_1) r_2) (Plot.reindex a_2 r_2))
theorem legal_prod : Legal (@prod G kx C) := by unfold prod; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_4) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3)) (Plot.app (Plot.reindex (Plot.reindex a_2 r_2) r_3) a_4)) (Plot.app (Plot.reindex a_3 r_3) a_4)

structure On (P : RadialView X) (a b : (fixed Real)) : Prop where
  legal : Legal P
  comp (x y : (fixed Real)) : (P x).comp (P y) = P (min x y)
  left : P a = 0
  right : P b = Hom.id X

namespace On
variable {P : RadialView X} {Q : RadialView Y} {a b l r : (fixed Real)} {s : Obs G}

theorem comp_apply (h : P.On a b) (x y : (fixed Real)) (z : X.El s) :
    P x (P y z) = P (min x y) z := by simpa using Hom.congr (h.comp x y) z

theorem proj (h : P.On a b) (x : (fixed Real)) : (P x).Projector := by
  simpa [Hom.Projector] using h.comp x x

theorem of_le (h : P.On a b) (e : l ≤ a) : P l = 0 := by
  apply Hom.ext; intro z; simpa [h.left,min_eq_left e] using (h.comp_apply l a z).symm

theorem of_ge (h : P.On a b) (e : b ≤ r) : P r = Hom.id X := by
  simpa [h.right,min_eq_right e] using h.comp r b

theorem prod (h : P.On a b) (g : Q.On a b) : (P.prod Q).On a b := by
  have hP := h.legal; have := g.legal
  refine ⟨by exact fun I => (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod I) (legal_auto X I) :) (legal_auto Y I) :) (hP I) :) (this I) :), ?_, ?_, ?_⟩
  · intro x y; apply Hom.ext; intro t; apply Obj.El.ext <;> simp [RadialView.prod,h.comp_apply,g.comp_apply]
  · apply Hom.ext; intro t; apply Obj.El.ext <;> simp [RadialView.prod,h.left,g.left]
  · apply Hom.ext; intro t; apply Obj.El.ext <;> simp [RadialView.prod,h.right,g.right]

theorem comm (h : P.On a b) (x y : (fixed Real)) : (P x).comp (P y) = (P y).comp (P x) := by
  rw [h.comp,h.comp,min_comm]

theorem prefix_slice (h : P.On a b) (x l r : (fixed Real)) :
    (P x).comp (P.slice l r) = P.slice (min x l) (min x r) := by
  apply Hom.ext; intro t; simp [slice,h.comp_apply]

theorem comm_slice (h : P.On a b) (x l r : (fixed Real)) :
    (P x).comp (P.slice l r) = (P.slice l r).comp (P x) := by
  apply Hom.ext; intro t; simp [slice,h.comp_apply,min_comm x]

theorem slice_proj (h : P.On a b) (e : l ≤ r) :
    (P.slice l r).Projector := by
  unfold Hom.Projector; apply Hom.ext; intro t; simp [slice,h.comp_apply,min_eq_left e,min_eq_right e]

theorem split_left (h : P.On a b) {m : (fixed Real)} (e : l ≤ m) (f : m ≤ r) :
    (P m).comp (P.slice l r) = P.slice l m := by
  rw [h.prefix_slice,min_eq_right e,min_eq_left f]

theorem split_right (h : P.On a b) {m : (fixed Real)} (e : l ≤ m) (f : m ≤ r) :
    (Hom.id X - P m).comp (P.slice l r) = P.slice m r := by
  apply Hom.ext; intro z
  simp [slice,h.comp_apply,min_eq_right e,min_eq_left f]

theorem slice_left (h : P.On a b) (x : (fixed Real)) : P.slice a x = P x := by
  simp [slice,h.left]

theorem slice_all (h : P.On a b) : P.slice a b = Hom.id X := by
  rw [h.slice_left,h.right]

theorem prefix_before (h : P.On a b) {x : (fixed Real)} (e : x ≤ l) (f : x ≤ r) :
    (P x).comp (P.slice l r) = 0 := by
  rw [h.prefix_slice,min_eq_left e,min_eq_left f,slice,sub_self]

theorem prefix_after (h : P.On a b) {x : (fixed Real)} (e : l ≤ x) (f : r ≤ x) :
    (P x).comp (P.slice l r) = P.slice l r := by
  rw [h.prefix_slice,min_eq_right e,min_eq_right f]

theorem range_slice (h : P.On a b) (e : l ≤ r) :
    (P.slice l r).range = (P l).ker ⊓ (P r).range := by
  apply Obj.Sub.ext; intro z
  rw [(h.slice_proj e).mem_range,Obj.Sub.mem_inf,Hom.mem_ker,(h.proj _).mem_range]
  constructor
  · intro hz
    exact ⟨by simpa [hz] using Hom.congr (h.prefix_before le_rfl e) z,
      by simpa [hz] using Hom.congr (h.prefix_after e le_rfl) z⟩
  · rintro ⟨zl,zr⟩
    simp [slice,zl,zr]

end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Analytic
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Filter ShelfModel Lift

universe u
def hexp (x : Hy ℝ) : Hy ℝ := Lift.map Real.exp x
def hlog (x : Hy ℝ) : Hy ℝ := Lift.map Real.log x

def hcOfReal (x : Hy ℝ) : Hy ℂ := Lift.map Complex.ofReal x
instance : CoeHTCT (Hy ℝ) (Hy ℂ) := ⟨hcOfReal⟩

abbrev hcOfRealHom : Hy ℝ →+* Hy ℂ where
  toFun := hcOfReal
  map_zero' := (rep_map Complex.ofReal (pz .first)).unique (pz .first)
  map_one' := (rep_map Complex.ofReal (po .first)).unique (po .first)
  map_add' x y := by
    obtain ⟨_,_,_,hx,hy⟩ := pair_rep_hy x y
    exact ((rep_map Complex.ofReal (pa hx hy)).eq_iff
      (pa (rep_map Complex.ofReal hx) (rep_map Complex.ofReal hy))).mpr
        (Eventually.of_forall fun _ => Complex.ofReal_add _ _)
  map_mul' x y := by
    obtain ⟨_,_,_,hx,hy⟩ := pair_rep_hy x y
    exact ((rep_map Complex.ofReal (pm hx hy)).eq_iff
      (pm (rep_map Complex.ofReal hx) (rep_map Complex.ofReal hy))).mpr
        (Eventually.of_forall fun _ => Complex.ofReal_mul _ _)

def hre (x : Hy ℂ) : Hy ℝ := Lift.map Complex.re x
def him (x : Hy ℂ) : Hy ℝ := Lift.map Complex.im x
def hiComplex : Hy ℂ := std Complex.I
def hconj (x : Hy ℂ) : Hy ℂ := Lift.map (starRingEnd ℂ) x
def hnorm {α : Type u} [Norm α] (x : Hy α) : Hy ℝ := Lift.map (fun a : α => ‖a‖) x
def hcexp (x : Hy ℂ) : Hy ℂ := Lift.map Complex.exp x
def hclog (x : Hy ℂ) : Hy ℂ := Lift.map Complex.log x

instance : SMul (Hy ℝ) (Hy ℂ) := ⟨Lift.map₂ (fun (x : ℝ) (y : ℂ) => x • y)⟩
instance : Algebra (Hy ℝ) (Hy ℂ) where
  algebraMap := hcOfRealHom
  commutes' _ _ := mul_comm _ _
  smul_def' x y := by
    obtain ⟨_,_,_,hx,hy⟩ := pair_rep_hy x y
    exact ((rep_map₂ (fun (a : ℝ) (b : ℂ) => a • b) hx hy).eq_iff
      (pm (rep_map Complex.ofReal hx) hy)).mpr
        (Eventually.of_forall fun i => Algebra.smul_def _ _)

@[simp] theorem halgebraMap_complex (x : Hy ℝ) : algebraMap (Hy ℝ) (Hy ℂ) x = ↑x := rfl
@[simp] theorem hcOfReal_inj {x y : Hy ℝ} : (x : Hy ℂ) = ↑y ↔ x = y := hcOfRealHom.injective.eq_iff
@[simp] theorem hcOfReal_zero : hcOfReal 0 = 0 := map_zero hcOfRealHom
@[simp] theorem hcOfReal_one : hcOfReal 1 = 1 := map_one hcOfRealHom
@[simp] theorem hcOfReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    hcOfReal (ofNat(n)) = ofNat(n) := map_ofNat hcOfRealHom n

@[simp] theorem hcOfReal_natCast (n : ℕ) :
    hcOfReal ↑n = ↑n := map_natCast hcOfRealHom n

@[simp] theorem hcOfReal_hnatCast (n : Hy ℕ) :
    hcOfReal ↑n = ↑n := by
  obtain ⟨j,a,h⟩ := exists_rep_hy n
  exact ((rep_map Complex.ofReal (phnat h)).eq_iff (phnat h)).mpr
    (Eventually.of_forall fun i => by simp)

@[simp] theorem hcOfReal_intCast (n : ℤ) :
    hcOfReal ↑n = ↑n := map_intCast hcOfRealHom n

@[simp] theorem hcOfReal_hintCast (n : Hy ℤ) :
    hcOfReal ↑n = ↑n := by
  obtain ⟨j,a,h⟩ := exists_rep_hy n
  exact ((rep_map Complex.ofReal (phint h)).eq_iff (phint h)).mpr
    (Eventually.of_forall fun i => by simp)

@[simp] theorem hcOfReal_ratCast (n : ℚ) :
    hcOfReal ↑n = ↑n := map_ratCast hcOfRealHom n

@[simp] theorem hcOfReal_hratCast (n : Hy ℚ) :
    hcOfReal ↑n = ↑n := by
  obtain ⟨j,a,h⟩ := exists_rep_hy n
  exact ((rep_map Complex.ofReal (phrat h)).eq_iff (phrat h)).mpr
    (Eventually.of_forall fun i => by simp)

@[simp] theorem hcOfReal_add (x y : Hy ℝ) :
    hcOfReal (x + y) = (x : Hy ℂ) + ↑y := map_add hcOfRealHom x y

@[simp] theorem hcOfReal_mul (x y : Hy ℝ) :
    hcOfReal (x * y) = (x : Hy ℂ) * ↑y := map_mul hcOfRealHom x y

@[simp] theorem hcOfReal_sub (x y : Hy ℝ) :
    hcOfReal (x - y) = (x : Hy ℂ) - ↑y := map_sub hcOfRealHom x y

@[simp] theorem hcOfReal_div (x y : Hy ℝ) :
    hcOfReal (x / y) = (x : Hy ℂ) / ↑y := map_div₀ hcOfRealHom x y

@[simp] theorem hcOfReal_neg (x : Hy ℝ) : hcOfReal (-x) = -(x : Hy ℂ) := map_neg hcOfRealHom x
@[simp] theorem hcOfReal_pow (x : Hy ℝ) (n : ℕ) :
    hcOfReal (x ^ n) = (x : Hy ℂ) ^ n := map_pow hcOfRealHom x n

end OAI.NumberTheory.RankCircuits.NSA
end

-- OAI.NumberTheory.RankCircuits.Square.RowHt
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open Real NumberField

variable {K α ι κ ρ : Type*} [Field K]

def logMax (f : α → ℝ) := log (max 1 (⨆ a, f a))
theorem logMax_nonneg (f : α → ℝ) : 0 ≤ logMax f :=
  log_nonneg (le_max_left ..)
theorem logMax_le [Finite α] {f : α → ℝ} {r : ℝ} :
    logMax f ≤ r ↔ 0 ≤ r ∧ ∀ a, f a ≤ exp r := by
  rw [logMax, log_le_iff_le_exp (by positivity), max_le_iff, one_le_exp_iff]
  rcases isEmpty_or_nonempty α with h | h
  · simp [(exp_pos r).le]
  · rw [ciSup_le_iff (Set.finite_range f).bddAbove]

def house (x : K) := logMax (fun σ : Arch K => ‖σ x‖)

def Integral (A : Matrix ι κ K) := ∀ i j, IsIntegral ℤ (A i j)

def rowHt (A : Matrix ι κ K) :=
  logMax fun z : Arch K × ι => ∑' j, ‖z.1 (A z.2 j)‖

theorem house_nonneg (x : K) : 0 ≤ house x := logMax_nonneg _
theorem rowHt_nonneg (A : Matrix ι κ K) : 0 ≤ rowHt A := logMax_nonneg _

section Integral

variable {A B : Matrix ι κ K}

theorem integral_zero : Integral (0 : Matrix ι κ K) :=
  fun _ _ => isIntegral_zero

theorem Integral.add (ha : Integral A) (hb : Integral B) : Integral (A+B) :=
  fun i j => (ha i j).add (hb i j)

theorem Integral.neg (ha : Integral A) : Integral (-A) :=
  fun i j => (ha i j).neg

theorem Integral.smul (ha : Integral A) {x : K} (hx : IsIntegral ℤ x) : Integral (x • A) :=
  fun i j => hx.mul (ha i j)

theorem Integral.mul [Fintype κ] {B : Matrix κ ρ K} (ha : Integral A) (hb : Integral B) :
    Integral (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsIntegral.sum _ (fun l _ => (ha i l).mul (hb l j))

theorem integral_one [DecidableEq ι] : Integral (1 : Matrix ι ι K) := by
  intro i j; rw [Matrix.one_apply]; split
  exact isIntegral_one
  exact isIntegral_zero

end Integral

variable [NumberField K]

theorem house_le {x : K} {r : ℝ} :
    house x ≤ r ↔ 0 ≤ r ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r :=
  logMax_le

theorem le_house (σ : Arch K) (x : K) : ‖σ x‖ ≤ exp (house x) :=
  (house_le.mp le_rfl).2 σ

theorem house_zero : house (0 : K) = 0 :=
  le_antisymm (by simp [house_le]) (house_nonneg _)

theorem house_one : house (1 : K) = 0 :=
  le_antisymm (by simp [house_le]) (house_nonneg _)

theorem house_mul (x y : K) :
    house (x*y) ≤ house x + house y := by
  refine house_le.mpr ⟨add_nonneg (house_nonneg _) (house_nonneg _),fun σ => ?_⟩
  rw [map_mul, norm_mul, exp_add]
  exact mul_le_mul (le_house ..) (le_house ..) (norm_nonneg _) (exp_pos _).le

variable [Finite ι]

theorem rowHt_le [Fintype κ] {A : Matrix ι κ K} {r : ℝ} :
    rowHt A ≤ r ↔ 0 ≤ r ∧ ∀ (σ : Arch K) i, ∑ j, ‖σ (A i j)‖ ≤ exp r := by
  simp only [rowHt,logMax_le,tsum_fintype,Prod.forall]

theorem le_rowHt [Fintype κ] (A : Matrix ι κ K) (σ : Arch K) (i : ι) :
    ∑ j, ‖σ (A i j)‖ ≤ exp (rowHt A) :=
  (rowHt_le.mp le_rfl).2 σ i

theorem rowHt_mul [Fintype κ] [Finite ρ] (A : Matrix ι κ K) (B : Matrix κ ρ K) :
    rowHt (A * B) ≤ rowHt A + rowHt B := by
  cases nonempty_fintype ρ
  refine rowHt_le.mpr ⟨add_nonneg (rowHt_nonneg _) (rowHt_nonneg _),fun σ i => ?_⟩
  simp only [Matrix.mul_apply,map_sum,map_mul,exp_add]
  apply (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans
  rw [Finset.sum_comm]
  simp only [norm_mul, ← Finset.mul_sum]
  apply (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_rowHt ..) (norm_nonneg _)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_rowHt ..) (exp_pos _).le

theorem rowHt_one [DecidableEq ι] : rowHt (1 : Matrix ι ι K) = 0 := by
  cases nonempty_fintype ι
  apply le_antisymm _ (rowHt_nonneg _)
  simp [rowHt_le,Matrix.one_apply, apply_ite]

variable [Finite κ] (A B : Matrix ι κ K)

theorem rowHt_zero : rowHt (0 : Matrix ι κ K) = 0 := by
  cases nonempty_fintype κ
  exact le_antisymm (by simp [rowHt_le]) (rowHt_nonneg _)

theorem rowHt_neg : rowHt (-A) = rowHt A := by
  cases nonempty_fintype κ
  exact eq_of_forall_ge_iff fun r => by simp [rowHt_le]

theorem rowHt_add :
    rowHt (A+B) ≤ max (rowHt A) (rowHt B) + 1 := by
  cases nonempty_fintype κ
  apply rowHt_le.mpr
  refine ⟨add_nonneg (le_max_of_le_left (rowHt_nonneg _)) zero_le_one, fun σ i => ?_⟩
  simp only [Matrix.add_apply,map_add]
  apply (Finset.sum_le_sum fun j _ => norm_add_le ..).trans
  rw [Finset.sum_add_distrib,exp_add]
  exact calc
    _ ≤ exp (rowHt A) + exp (rowHt B) := add_le_add (le_rowHt ..) (le_rowHt ..)
    _ ≤ exp (max (rowHt A) (rowHt B)) * 2 := by
      rw [mul_two]; exact add_le_add (exp_le_exp.mpr (le_max_left ..)) (exp_le_exp.mpr (le_max_right ..))
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le

theorem rowHt_smul (x : K) :
    rowHt (x • A) ≤ house x + rowHt A := by
  cases nonempty_fintype κ
  apply rowHt_le.mpr
  refine ⟨add_nonneg (house_nonneg _) (rowHt_nonneg _), fun σ i => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul,map_mul,norm_mul,← Finset.mul_sum,exp_add]
  exact mul_le_mul (le_house ..) (le_rowHt ..) (by positivity) (exp_pos _).le

end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Square.RowPrice
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open Real NumberField

variable {K α ι κ ρ : Type*} [Field K]

structure Clear (A : Matrix ι κ K) (b : K) (r : ℝ) : Prop where
  ne : b ≠ 0
  whole : IsIntegral ℤ b
  integral : Integral (b • A)
  house : Square.house b ≤ r
  row : rowHt (b • A) ≤ r

def commonPrice (A : α → Matrix ι κ K) :=
  sInf {r | ∃ b, ∀ i, Clear (A i) b r}

def rowPrice (A : Matrix ι κ K) :=
  commonPrice (fun (_ : Unit) => A)

variable {A B : Matrix ι κ K} {a b : K} {r s : ℝ}

theorem Clear.nonneg (h : Clear A b r) : 0 ≤ r :=
  (house_nonneg _).trans h.house

theorem Clear.mono (h : Clear A b r) (hrs : r ≤ s) : Clear A b s :=
  {h with house := h.house.trans hrs, row := h.row.trans hrs}

theorem commonPrice_le [Nonempty α] {F : α → Matrix ι κ K} (h : ∀ i, Clear (F i) b r) :
    commonPrice F ≤ r :=
  csInf_le ⟨0,fun _ ⟨_,e⟩ => (e (Classical.arbitrary α)).nonneg⟩ ⟨b,h⟩

theorem Clear.rowPrice_le (h : Clear A b r) : rowPrice A ≤ r :=
  commonPrice_le fun _ => h

variable [NumberField K]

theorem Integral.clear (h : Integral A) : Clear A 1 (rowHt A) :=
  ⟨one_ne_zero,isIntegral_one,by simpa,by rw [house_one]; exact rowHt_nonneg _,by simp⟩

theorem Integral.rowPrice_le (h : Integral A) : rowPrice A ≤ rowHt A :=
  h.clear.rowPrice_le

variable [Finite ι]

theorem Clear.mul [Fintype κ] [Finite ρ] {B : Matrix κ ρ K}
    (h : Clear A a r) (h' : Clear B b s) : Clear (A * B) (a*b) (r+s) := by
  have e : (a*b) • (A * B) = (a • A) * (b • B) := by simp [mul_smul]; rw [smul_comm]
  exact ⟨mul_ne_zero h.ne h'.ne,h.whole.mul h'.whole,e.symm ▸ h.integral.mul h'.integral,
    (house_mul ..).trans (add_le_add h.house h'.house),
    e.symm ▸ (rowHt_mul ..).trans (add_le_add h.row h'.row)⟩

section
variable [Finite κ]

theorem Clear.neg (h : Clear A b r) : Clear (-A) b r :=
  ⟨h.ne,h.whole,by rw [smul_neg]; exact h.integral.neg,h.house,by rw [smul_neg,rowHt_neg]; exact h.row⟩

theorem Clear.add (h : Clear A a r) (h' : Clear B b s) :
    Clear (A+B) (a*b) (r+s+1) := by
  have e : (a*b) • (A+B) = b • (a • A) + a • (b • B) := by
    rw [mul_smul, smul_add, smul_add, smul_comm]
  refine ⟨mul_ne_zero h.ne h'.ne, h.whole.mul h'.whole,
    e.symm ▸ (h.integral.smul h'.whole).add (h'.integral.smul h.whole),
    (house_mul ..).trans ((add_le_add h.house h'.house).trans (le_add_of_nonneg_right zero_le_one)),?_⟩
  rw [e]
  apply (rowHt_add ..).trans
  gcongr
  exact max_le ((rowHt_smul ..).trans ((add_le_add h'.house h.row).trans (add_comm s r).le))
    ((rowHt_smul ..).trans (add_le_add h.house h'.row))

variable [Finite α]

private theorem commonClear_nonempty (F : α → Matrix ι κ K) :
    {r | ∃ b, ∀ i, Clear (F i) b r}.Nonempty := by
  obtain ⟨⟨b,hb⟩,h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K))
      (fun z : α × ι × κ => F z.1 z.2.1 z.2.2)
  have b_ne : (b : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  refine ⟨⨆ i, max (house (b:K)) (rowHt ((b:K) • F i)), (b:K), fun i => ?_⟩
  have le := le_ciSup (Set.finite_range (fun i => max (house (b:K)) (rowHt ((b:K) • F i)))).bddAbove i
  refine ⟨b_ne,b.property,fun j k => ?_,(max_le_iff.mp le).1,(max_le_iff.mp le).2⟩
  obtain ⟨a,ha⟩ := h (i,j,k)
  change (a:K) = ((b:K) • F i) j k at ha
  rw [← ha]
  exact a.property

theorem commonPrice_exists {F : α → Matrix ι κ K} (h : commonPrice F < r) :
    ∃ b, ∀ i, Clear (F i) b r := by
  obtain ⟨_,⟨b,e⟩,lt⟩ := exists_lt_of_csInf_lt (commonClear_nonempty _) h
  exact ⟨b,fun i => (e i).mono lt.le⟩

theorem rowPrice_exists (h : rowPrice A < r) : ∃ b, Clear A b r := by
  obtain ⟨b,hb⟩ := commonPrice_exists h
  exact ⟨b,hb ()⟩

variable [Nonempty α] (F G : α → Matrix ι κ K)

theorem commonPrice_nonneg : 0 ≤ commonPrice F :=
  le_csInf (commonClear_nonempty _) (fun _ ⟨_,e⟩ => (e (Classical.arbitrary α)).nonneg)

theorem rowPrice_nonneg (A : Matrix ι κ K) : 0 ≤ rowPrice A :=
  commonPrice_nonneg _

theorem commonPrice_add :
    commonPrice (fun i => F i + G i) ≤ commonPrice F + commonPrice G + 1 := by
  refine le_of_forall_pos_le_add fun ε h => ?_
  obtain ⟨_,f⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice F) (half_pos h))
  obtain ⟨_,g⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice G) (half_pos h))
  exact (commonPrice_le (fun i => (f i).add (g i))).trans_eq (by ring)

theorem rowPrice_add (A B : Matrix ι κ K) :
    rowPrice (A+B) ≤ rowPrice A + rowPrice B + 1 :=
  commonPrice_add (fun (_:Unit) => A) (fun _ => B)

theorem commonPrice_neg : commonPrice (fun i => -F i) = commonPrice F := by
  have le (F : α → Matrix ι κ K) : commonPrice (fun i => -F i) ≤ commonPrice F :=
    le_csInf (commonClear_nonempty _) (fun _ ⟨_,e⟩ => commonPrice_le (fun i => (e i).neg))
  apply le_antisymm (le F)
  simpa using le (fun i => -F i)

theorem rowPrice_neg (A : Matrix ι κ K) : rowPrice (-A) = rowPrice A :=
  commonPrice_neg (fun (_:Unit) => A)

omit [NumberField K] [Finite ι] [Finite κ] in
theorem commonPrice_const (α : Type*) [Nonempty α] (A : Matrix ι κ K) :
    commonPrice (fun (_:α) => A) = rowPrice A := by
  simp [rowPrice,commonPrice]

theorem rowPrice_zero : rowPrice (0 : Matrix ι κ K) = 0 :=
  le_antisymm (integral_zero.rowPrice_le.trans_eq rowHt_zero) (rowPrice_nonneg _)

end

theorem rowPrice_one [DecidableEq ι] : rowPrice (1 : Matrix ι ι K) = 0 :=
  le_antisymm (integral_one.rowPrice_le.trans_eq rowHt_one) (rowPrice_nonneg _)

variable [Fintype κ] [Finite ρ]

theorem commonPrice_mul [Finite α] [Nonempty α] (F : α → Matrix ι κ K) (G : α → Matrix κ ρ K) :
    commonPrice (fun i => F i * G i) ≤ commonPrice F + commonPrice G := by
  refine le_of_forall_pos_le_add fun ε h => ?_
  obtain ⟨_,f⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice F) (half_pos h))
  obtain ⟨_,g⟩ := commonPrice_exists (lt_add_of_pos_right (commonPrice G) (half_pos h))
  exact (commonPrice_le (fun i => (f i).mul (g i))).trans_eq (by ring)

theorem rowPrice_mul (A : Matrix ι κ K) (B : Matrix κ ρ K) :
    rowPrice (A * B) ≤ rowPrice A + rowPrice B :=
  commonPrice_mul (fun (_:Unit) => A) (fun _ => B)

end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Square.Fields
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open scoped NumberField

structure StationField where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [gal : IsGalois ℚ K]

instance (s : StationField) : Field s.K := s.field
instance (s : StationField) : NumberField s.K := s.nf
instance (s : StationField) : IsGalois ℚ s.K := s.gal

abbrev NF := Hy StationField
abbrev HPri := Hy Nat.Primes

namespace NF

def K (k : NF) : Obj.{0} :=
  readType ((_ : PUnit.{1}) × (StationField)) (fun ρ => ρ.2.K) (push _ _ (fixed StationField) empty k)

set_option maxHeartbeats 1500000 in
theorem rep_K {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (K k) (fun i => (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

def O (k : NF) : Obj.{0} :=
  readType ((_ : PUnit.{1}) × (StationField)) (fun ρ => 𝓞 ρ.2.K) (push _ _ (fixed StationField) empty k)

set_option maxHeartbeats 1500000 in
theorem rep_O {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (O k) (fun i => 𝓞 (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

def Gal (k : NF) : Obj.{0} :=
  readType ((_ : PUnit.{1}) × (StationField)) (fun ρ => ρ.2.K ≃ₐ[ℚ] ρ.2.K) (push _ _ (fixed StationField) empty k)

set_option maxHeartbeats 1500000 in
theorem rep_Gal {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (Gal k) (fun i => (ak i).K ≃ₐ[ℚ] (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

def arch (k : NF) : Obj.{0} :=
  readType ((_ : PUnit.{1}) × (StationField)) (fun ρ => Arch ρ.2.K) (push _ _ (fixed StationField) empty k)

set_option maxHeartbeats 1500000 in
theorem rep_arch {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (arch k) (fun i => Arch (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

def mat (k : NF) (I J : Obj.{0}) : Obj.{0} :=
  readType ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0)) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J)

set_option maxHeartbeats 1500000 in
theorem rep_mat {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ) :
    Rep j (mat k I J) (fun i => Matrix (aI i) (aJ i) (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ)

def fin (k : NF) (p : HPri) : Obj.{0} :=
  readType ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes)) (fun ρ => FinEmb ρ.1.2.K ρ.2) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p)

set_option maxHeartbeats 1500000 in
theorem rep_fin {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {p : Hy Nat.Primes} {ap : (i : Sample) → Nat.Primes} (hp : Rep j p ap) :
    Rep j (fin k p) (fun i => FinEmb (ak i).K (ap i)) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hp)

instance (k : NF) : HFinite k.Gal := by
  obtain ⟨j,a,h⟩ := exists_rep_hy k
  exact ⟨(rep_finite (rep_Gal h)).mpr (Eventually.of_forall fun _ => inferInstance)⟩
instance (k : NF) : Nonempty k.Gal := by
  obtain ⟨j,a,h⟩ := exists_rep_hy k
  exact (tr_nonempty _ _ (rep_Gal h)).mpr (Eventually.of_forall fun _ => ⟨AlgEquiv.refl⟩)
instance (k : NF) : HFinite k.arch := by
  obtain ⟨j,a,h⟩ := exists_rep_hy k
  exact ⟨(rep_finite (rep_arch h)).mpr (Eventually.of_forall fun _ => inferInstance)⟩
instance (k : NF) (p : HPri) : HFinite (k.fin p) := by
  obtain ⟨_,_,_,hk,hp⟩ := pair_rep_hy k p
  exact ⟨(rep_finite (rep_fin hk hp)).mpr (Eventually.of_forall fun _ => inferInstance)⟩

def fieldZero (k : NF) : K k :=
  Prog.read ((_ : PUnit.{1}) × (StationField)) (fun ρ => ρ.2.K) (fun ρ => (0 : ρ.2.K)) (push _ _ (fixed StationField) empty k) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) (rep_K hk))

set_option maxHeartbeats 1500000 in
theorem rep_fieldZero {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (fieldZero k) (fun i => (0 : (ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

instance (k : NF) : Zero (K k) := ⟨fieldZero k⟩

def fieldOne (k : NF) : K k :=
  Prog.read ((_ : PUnit.{1}) × (StationField)) (fun ρ => ρ.2.K) (fun ρ => (1 : ρ.2.K)) (push _ _ (fixed StationField) empty k) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) (rep_K hk))

set_option maxHeartbeats 1500000 in
theorem rep_fieldOne {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (fieldOne k) (fun i => (1 : (ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

instance (k : NF) : One (K k) := ⟨fieldOne k⟩

def fieldAdd {k : NF} (x y : K k) : K k :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 + ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    obtain ⟨r2, ay, hy⟩ := (rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_fieldAdd {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax)
    {y : K k} {ay : (i : Sample) → (ak i).K} (hy : Rep j y ay) :
    Rep j (fieldAdd x y) (fun i => (ax i) + (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx) hy)

instance (k : NF) : Add (K k) := ⟨fieldAdd⟩

def fieldSub {k : NF} (x y : K k) : K k :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 - ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    obtain ⟨r2, ay, hy⟩ := (rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_fieldSub {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax)
    {y : K k} {ay : (i : Sample) → (ak i).K} (hy : Rep j y ay) :
    Rep j (fieldSub x y) (fun i => (ax i) - (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx) hy)

instance (k : NF) : Sub (K k) := ⟨fieldSub⟩

def fieldNeg {k : NF} (x : K k) : K k :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K)) (fun ρ => ρ.1.2.K) (fun ρ => -ρ.2) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hx) (rep_K (hk.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_fieldNeg {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax) :
    Rep j (fieldNeg x) (fun i => -(ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx)

instance (k : NF) : Neg (K k) := ⟨fieldNeg⟩

def fieldMul {k : NF} (x y : K k) : K k :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 * ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    obtain ⟨r2, ay, hy⟩ := (rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_fieldMul {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax)
    {y : K k} {ay : (i : Sample) → (ak i).K} (hy : Rep j y ay) :
    Rep j (fieldMul x y) (fun i => (ax i) * (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx) hy)

instance (k : NF) : Mul (K k) := ⟨fieldMul⟩

def fieldInv {k : NF} (x : K k) : K k :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K)) (fun ρ => ρ.1.2.K) (fun ρ => ρ.2⁻¹) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hx) (rep_K (hk.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_fieldInv {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax) :
    Rep j (fieldInv x) (fun i => (ax i)⁻¹) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx)

instance (k : NF) : Inv (K k) := ⟨fieldInv⟩

def fieldDiv {k : NF} (x y : K k) : K k :=
  Prog.read ((ρ : ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ => ρ.1.1.2.K) (fun ρ => ρ.1.2 / ρ.2) (push _ _ (K k) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) y) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    obtain ⟨r2, ay, hy⟩ := (rep_K (hk.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hx.reidx r2)) hy) (rep_K ((hk.reidx r1).reidx r2)))

set_option maxHeartbeats 1500000 in
theorem rep_fieldDiv {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax)
    {y : K k} {ay : (i : Sample) → (ak i).K} (hy : Rep j y ay) :
    Rep j (fieldDiv x y) (fun i => (ax i) / (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx) hy)

instance (k : NF) : Div (K k) := ⟨fieldDiv⟩

def matrixZero (k : NF) (I J : Obj.{0}) : mat k I J :=
  Prog.read ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0)) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (fun ρ => (0 : Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) (mat k I J) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hk.reidx r1).reidx r2)) (hI.reidx r2)) hJ) (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ))

set_option maxHeartbeats 1500000 in
theorem rep_matrixZero {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ) :
    Rep j (matrixZero k I J) (fun i => (0 : Matrix (aI i) (aJ i) (ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ)

instance (k : NF) (I J : Obj.{0}) : Zero (mat k I J) := ⟨matrixZero k I J⟩

def matrixOne (k : NF) (I : Obj.{0}) : mat k I I :=
  Prog.read ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0)) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => (letI := Classical.typeDecidableEq ρ.2; (1 : Matrix ρ.2 ρ.2 ρ.1.2.K))) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) (mat k I I) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hI) (rep_mat (hk.reidx r1) hI hI))

set_option maxHeartbeats 1500000 in
theorem rep_matrixOne {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI) :
    Rep j (matrixOne k I) (fun i => (letI := Classical.typeDecidableEq (aI i); (1 : Matrix (aI i) (aI i) (ak i).K))) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI)

instance (k : NF) (I : Obj.{0}) : One (mat k I I) := ⟨matrixOne k I⟩

def matrixAdd {k : NF} {I J : Obj.{0}} (x y : mat k I J) : mat k I J :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2+ρ.2) (push _ _ (mat k I J) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) y) (mat k I J) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, ax, hx⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (((hI.reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4)))

set_option maxHeartbeats 1500000 in
theorem rep_matrixAdd {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {x : mat k I J} {ax : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hx : Rep j x ax)
    {y : mat k I J} {ay : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hy : Rep j y ay) :
    Rep j (matrixAdd x y) (fun i => (ax i)+(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hx) hy)

instance (k : NF) (I J : Obj.{0}) : Add (mat k I J) := ⟨matrixAdd⟩

def matrixSub {k : NF} {I J : Obj.{0}} (x y : mat k I J) : mat k I J :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2-ρ.2) (push _ _ (mat k I J) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) y) (mat k I J) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, ax, hx⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (((hI.reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4)))

set_option maxHeartbeats 1500000 in
theorem rep_matrixSub {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {x : mat k I J} {ax : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hx : Rep j x ax)
    {y : mat k I J} {ay : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hy : Rep j y ay) :
    Rep j (matrixSub x y) (fun i => (ax i)-(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hx) hy)

instance (k : NF) (I J : Obj.{0}) : Sub (mat k I J) := ⟨matrixSub⟩

def matrixNeg {k : NF} {I J : Obj.{0}} (x : mat k I J) : mat k I J :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => -ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) (mat k I J) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, ax, hx⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hJ.reidx r3)) hx) (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)))

set_option maxHeartbeats 1500000 in
theorem rep_matrixNeg {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {x : mat k I J} {ax : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hx : Rep j x ax) :
    Rep j (matrixNeg x) (fun i => -(ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hx)

instance (k : NF) (I J : Obj.{0}) : Neg (mat k I J) := ⟨matrixNeg⟩

def matrixSMul {k : NF} {I J : Obj.{0}} (x : K k) (y : mat k I J) : mat k I J :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (push _ _ (mat k I J) (push _ _ (K k) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) x) y) (mat k I J) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, ax, hx⟩ := (rep_K ((hk.reidx r1).reidx r2)).exists_rep x
    obtain ⟨r4, ay, hy⟩ := (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hx.reidx r4)) hy) (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) (((hI.reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4)))

set_option maxHeartbeats 1500000 in
theorem rep_matrixSMul {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax)
    {y : mat k I J} {ay : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hy : Rep j y ay) :
    Rep j (matrixSMul x y) (fun i => (ax i) • (ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hx) hy)

instance (k : NF) (I J : Obj.{0}) : SMul (K k) (mat k I J) := ⟨matrixSMul⟩

def mmul {k : NF} {I J L : Obj.{0}} (A : mat k I J) (B : mat k J L) (h : IsHFinite J) : mat k I L :=
  Prog.read { ρ : ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.1.2 } (fun ρ => Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.1.1.1.2.K) (fun ρ => (letI := ρ.2; letI := Fintype.ofFinite ρ.1.1.1.1.2; ρ.1.1.2 * ρ.1.2)) (assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.1.2) (IsHFinite J) (push _ _ (mat k J L) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) L) A) B) h) (mat k I L) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, aL, hL⟩ := (rep_std r2.stage (Type 0)).exists_rep L
    obtain ⟨r4, aA, hA⟩ := (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep A
    obtain ⟨r5, aB, hB⟩ := (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4) (hL.reidx r4)).exists_rep B
    obtain ⟨r6, _, ah⟩ := reindex_of_eventually ((rep_finite (((hJ.reidx r3).reidx r4).reidx r5)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.1.2) (IsHFinite J) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r6.stage)) ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) (((((hI.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((hJ.reidx r3).reidx r4).reidx r5).reidx r6)) (((hL.reidx r4).reidx r5).reidx r6)) ((hA.reidx r5).reidx r6)) (hB.reidx r6))) (rep_mat ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((((hI.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((hL.reidx r4).reidx r5).reidx r6)))

set_option maxHeartbeats 1500000 in
theorem rep_mmul {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {L : Obj.{0}} {aL : (i : Sample) → Type 0} (hL : Rep j L aL)
    {A : mat k I J} {aA : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hA : Rep j A aA)
    {B : mat k J L} {aB : (i : Sample) → Matrix (aJ i) (aL i) (ak i).K} (hB : Rep j B aB)
    (h : IsHFinite J) (ah : ∀ i, Finite (aJ i)) :
    Rep j (mmul A B h) (fun i => (letI := (ah i); letI := Fintype.ofFinite (aJ i); (aA i) * (aB i))) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.1.2) (IsHFinite J) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hL) hA) hB))

instance (k : NF) (I J L : Obj.{0}) [h : HFinite J] :
    HMul (k.mat I J) (k.mat J L) (k.mat I L) := ⟨fun x y => mmul x y h.out⟩

def entry {k : NF} {I J : Obj.{0}} (A : mat k I J) (irow : I) (icol : J) : K k :=
  Prog.read ((ρ : ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2))) × (ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.1.2.K) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ J (push _ _ I (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A) irow) icol) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, aA, hA⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
    obtain ⟨r4, airow, hirow⟩ := (((hI.reidx r2).reidx r3)).exists_rep irow
    obtain ⟨r5, aicol, hicol⟩ := (((hJ.reidx r3).reidx r4)).exists_rep icol
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r5.stage)) (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ((((hI.reidx r2).reidx r3).reidx r4).reidx r5)) (((hJ.reidx r3).reidx r4).reidx r5)) ((hA.reidx r4).reidx r5)) (hirow.reidx r5)) hicol) (rep_K (((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)))

set_option maxHeartbeats 1500000 in
theorem rep_entry {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {A : mat k I J} {aA : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hA : Rep j A aA)
    {irow : I} {airow : (i : Sample) → (aI i)} (hirow : Rep j irow airow)
    {icol : J} {aicol : (i : Sample) → (aJ i)} (hicol : Rep j icol aicol) :
    Rep j (entry A irow icol) (fun i => (aA i) (airow i) (aicol i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hA) hirow) hicol)

instance {k : NF} {I J : Obj.{0}} : CoeFun (k.mat I J) (fun _ => I → J → k.K) := ⟨entry⟩

def scalar {k : NF} (I : Obj.{0}) (x : k.K) : k.mat I I := x • 1

def Whole {k : NF} (x : K k) : Prop :=
  readProp ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K)) (fun ρ => IsIntegral ℤ ρ.2) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x)


def home {k : NF} (x : K k) : fixed Real :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (StationField))) × (ρ.2.K)) (fun ρ => ℝ) (fun ρ => house ρ.2) (push _ _ (K k) (push _ _ (fixed StationField) empty k) x) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, ax, hx⟩ := (rep_K hk).exists_rep x
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hx) (rep_std r1.stage Real))

set_option maxHeartbeats 1500000 in
theorem rep_home {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax) :
    Rep j (home x) (fun i => house (ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hx)

def OK {k : NF} {I J : Obj.{0}} (A : mat k I J) : Prop :=
  readProp ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ => Integral ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A)

set_option maxHeartbeats 1500000 in
theorem rep_OK {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {A : mat k I J} {aA : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hA : Rep j A aA) :
    Tr j (OK A) (fun i => Integral (aA i)) :=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hA)

def ht {k : NF} {I J : Obj.{0}} (A : mat k I J) : fixed Real :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ => ℝ) (fun ρ => rowHt ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, aA, hA⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hJ.reidx r3)) hA) (rep_std r3.stage Real))

set_option maxHeartbeats 1500000 in
theorem rep_ht {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {A : mat k I J} {aA : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hA : Rep j A aA) :
    Rep j (ht A) (fun i => rowHt (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hA)

def price {k : NF} {I J : Obj.{0}} (A : mat k I J) : fixed Real :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Matrix ρ.1.2 ρ.2 ρ.1.1.2.K)) (fun ρ => ℝ) (fun ρ => rowPrice ρ.2) (push _ _ (mat k I J) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) A) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, aA, hA⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r3.stage)) (((hk.reidx r1).reidx r2).reidx r3)) ((hI.reidx r2).reidx r3)) (hJ.reidx r3)) hA) (rep_std r3.stage Real))

set_option maxHeartbeats 1500000 in
theorem rep_price {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {A : mat k I J} {aA : (i : Sample) → Matrix (aI i) (aJ i) (ak i).K} (hA : Rep j A aA) :
    Rep j (price A) (fun i => rowPrice (aA i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hA)

def total {k : NF} {I J P : Obj.{0}} (f : Arr P (mat k I J)) : fixed Real :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (Type 0))) × (ρ.2 → Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => ℝ) (fun ρ => commonPrice ρ.2) (push _ _ (Arr P (mat k I J)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) J) P) f) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
    obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
    obtain ⟨r3, aP, hP⟩ := (rep_std r2.stage (Type 0)).exists_rep P
    obtain ⟨r4, af, hf⟩ := (rep_arr hP (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3))).exists_rep f
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r4.stage)) ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) (((hI.reidx r2).reidx r3).reidx r4)) ((hJ.reidx r3).reidx r4)) (hP.reidx r4)) hf) (rep_std r4.stage Real))

set_option maxHeartbeats 1500000 in
theorem rep_total {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {J : Obj.{0}} {aJ : (i : Sample) → Type 0} (hJ : Rep j J aJ)
    {P : Obj.{0}} {aP : (i : Sample) → Type 0} (hP : Rep j P aP)
    {f : Arr P (mat k I J)} {af : (i : Sample) → (aP i) → Matrix (aI i) (aJ i) (ak i).K} (hf : Rep j f af) :
    Rep j (total f) (fun i => commonPrice (af i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hJ) hP) hf)

def fullCore {k : NF} {I : Obj.{0}} (A : mat k I I) (h : IsHFinite I) : Prop :=
  readProp { ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Matrix ρ.2 ρ.2 ρ.1.2.K)) // Finite ρ.1.2 } (fun ρ => (letI := ρ.2; letI := Fintype.ofFinite ρ.1.1.2; Function.Injective ρ.1.2.mulVec)) (assumeProof ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => Finite ρ.1.2) (IsHFinite I) (push _ _ (mat k I I) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) A) h)

set_option maxHeartbeats 1500000 in
theorem rep_fullCore {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {A : mat k I I} {aA : (i : Sample) → Matrix (aI i) (aI i) (ak i).K} (hA : Rep j A aA)
    (h : IsHFinite I) (ah : ∀ i, Finite (aI i)) :
    Tr j (fullCore A h) (fun i => (letI := (ah i); letI := Fintype.ofFinite (aI i); Function.Injective (aA i).mulVec)) :=
  tr_readProp { ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Matrix ρ.2 ρ.2 ρ.1.2.K)) // Finite ρ.1.2 } (fun ρ => (letI := ρ.2; letI := Fintype.ofFinite ρ.1.1.2; Function.Injective ρ.1.2.mulVec)) (assumeProof ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => Finite ρ.1.2) (IsHFinite I) (push _ _ (mat k I I) (push _ _ (fixed (Type 0)) (push _ _ (fixed StationField) empty k) I) A) h) _ (models_assumeProof ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => Finite ρ.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hI) hA))

def Full {k : NF} {I : Obj.{0}} [h : HFinite I] (A : k.mat I I) : Prop := fullCore A h.out

def nz (k : NF) (n : fixed Int) : K k :=
  Prog.read ((_ : ((_ : PUnit.{1}) × (StationField))) × (Int)) (fun ρ => ρ.1.2.K) (fun ρ => (ρ.2 : ρ.1.2.K)) (push _ _ (fixed Int) (push _ _ (fixed StationField) empty k) n) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, an, hn⟩ := (rep_std j Int).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hn) (rep_K (hk.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_nz {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {n : Hy Int} {an : (i : Sample) → Int} (hn : Rep j n an) :
    Rep j (nz k n) (fun i => ((an i) : (ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hn)

def nn (k : NF) (n : fixed Nat) : K k :=
  Prog.read ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat)) (fun ρ => ρ.1.2.K) (fun ρ => (ρ.2 : ρ.1.2.K)) (push _ _ (fixed Nat) (push _ _ (fixed StationField) empty k) n) (K k) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, an, hn⟩ := (rep_std j Nat).exists_rep n
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hn) (rep_K (hk.reidx r1)))

set_option maxHeartbeats 1500000 in
theorem rep_nn {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {n : Hy Nat} {an : (i : Sample) → Nat} (hn : Rep j n an) :
    Rep j (nn k n) (fun i => ((an i) : (ak i).K)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hn)

variable {k : NF} {I J : Obj.{0}}

theorem price_nonneg [i : HFinite I] [j0 : HFinite J] (A : k.mat I J) : 0 ≤ price A := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
  obtain ⟨r3, aA, hA⟩ := (rep_mat ((hk.reidx r1).reidx r2) (hI.reidx r2) hJ).exists_rep A
  have hk := (((hk.reidx r1).reidx r2).reidx r3)
  have hI := ((hI.reidx r2).reidx r3)
  have hJ := (hJ.reidx r3)
  apply (ple (pz _) (rep_price hk hI hJ hA)).mpr
  filter_upwards [(rep_finite hI).mp i.out, (rep_finite hJ).mp j0.out] with n hn hn'
  exact rowPrice_nonneg _

set_option maxHeartbeats 1500000 in
theorem price_mul [i : HFinite I] [j0 : HFinite J] {L : Obj.{0}} [l : HFinite L]
    (A : k.mat I J) (B : k.mat J L) :
    price (A * B) ≤ price A + price B := by
  obtain ⟨j, ak, hk⟩ := exists_rep_hy k
  obtain ⟨r1, aI, hI⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, aJ, hJ⟩ := (rep_std r1.stage (Type 0)).exists_rep J
  obtain ⟨r3, aL, hL⟩ := (rep_std r2.stage (Type 0)).exists_rep L
  obtain ⟨r4, aA, hA⟩ := (rep_mat (((hk.reidx r1).reidx r2).reidx r3) ((hI.reidx r2).reidx r3) (hJ.reidx r3)).exists_rep A
  obtain ⟨r5, aB, hB⟩ := (rep_mat ((((hk.reidx r1).reidx r2).reidx r3).reidx r4) ((hJ.reidx r3).reidx r4) (hL.reidx r4)).exists_rep B
  obtain ⟨r6, _, ah⟩ := reindex_of_eventually ((rep_finite (((hJ.reidx r3).reidx r4).reidx r5)).mp j0.out)
  have hk := ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hI := (((((hI.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)
  have hJ := ((((hJ.reidx r3).reidx r4).reidx r5).reidx r6)
  have hL := (((hL.reidx r4).reidx r5).reidx r6)
  have hA := ((hA.reidx r5).reidx r6)
  have hB := (hB.reidx r6)
  have m := rep_mmul hk hI hJ hL hA hB j0.out ah
  apply (ple (rep_price hk hI hL m)
    (pa (rep_price hk hI hJ hA) (rep_price hk hJ hL hB))).mpr
  filter_upwards [(rep_finite hI).mp i.out, (rep_finite hL).mp l.out] with n hn hn'
  have := ah n
  letI := Fintype.ofFinite (aJ (r3 (r4 (r5 (r6 n)))))
  exact rowPrice_mul _ _

end NF
end OAI.NumberTheory.RankCircuits.Square
end

-- OAI.NumberTheory.RankCircuits.Square.Kit
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open Module Real NumberField Classical

variable (K : Type) [Field K] [NumberField K]

def scaleCost := 2 + log (finrank ℚ K) + rdLog K

variable {K}

def harMat (b : Basis (Arch K) ℤ (𝓞 K)) : Matrix (Arch K) (Arch K) ℝ :=
  Matrix.of fun i j => har i (b j)

variable (K)

structure Kit where
  b : Basis (Arch K) ℤ (𝓞 K)
  inv : Matrix (Arch K) (Arch K) ℝ
  inv_mul : inv * harMat b = 1
  cost : ℝ
  nonneg : 0 ≤ cost
  forward (i j) : |harMat b i j| ≤ exp cost
  back (i j) : |inv i j| ≤ exp cost

def Calibrates : Prop :=
  ∃ d : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ k : Kit K, k.cost ≤ scaleCost K ^ d

variable {K}

namespace Kit

abbrev fwd (k : Kit K) := harMat k.b
variable (k : Kit K)

theorem mul_inv : k.fwd * k.inv = 1 := mul_eq_one_comm.mp k.inv_mul

theorem arch_bound (i j : Arch K) : ‖i (k.b j)‖ ≤ exp k.cost :=
  norm_le_har (k.forward _ _) (k.forward _ _)

theorem fwd_mulVec (x : 𝓞 K) :
    k.fwd.mulVec (fun i => k.b.repr x i) = fun i => har i x := by
  funext i
  change ∑ j, har i (k.b j) * _ = _
  conv => rhs; rw [← k.b.sum_repr x, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem inv_mulVec (x : 𝓞 K) :
    k.inv.mulVec (fun i => har i x) = fun i => (k.b.repr x i : ℝ) := by
  rw [← k.fwd_mulVec x, Matrix.mulVec_mulVec, k.inv_mul, Matrix.one_mulVec]

theorem har_size {x : 𝓞 K} {B : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ B) (i : Arch K) :
    |har i x| ≤ finrank ℚ K * (exp k.cost * B) := by
  rw [show har i x = _ from (congrFun (k.fwd_mulVec x) i).symm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  convert Finset.sum_le_card_nsmul _ _ (exp k.cost * B) (fun j _ => ?_) using 1
  · simp [Arch, Embeddings.card]
  · rw [abs_mul]
    exact mul_le_mul (k.forward i j) (h j) (abs_nonneg _) (exp_nonneg _)

theorem arch_size {x : 𝓞 K} {B : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ B) (i : Arch K) :
    ‖i x‖ ≤ finrank ℚ K * (exp k.cost * B) :=
  norm_le_har (k.har_size h i) (k.har_size h _)

theorem coord_size {x : 𝓞 K} {B : ℝ} (h : ∀ i, |har i x| ≤ B) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ finrank ℚ K * (exp k.cost * B) := by
  rw [show (k.b.repr x i : ℝ) = _ from (congrFun (k.inv_mulVec x) i).symm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  convert Finset.sum_le_card_nsmul _ _ (exp k.cost * B) (fun j _ => ?_) using 1
  · simp [Arch, Embeddings.card]
  · rw [abs_mul]
    exact mul_le_mul (k.back i j) (h j) (abs_nonneg _) (exp_nonneg _)

theorem repr_size {x : 𝓞 K} {B : ℝ} (h : ∀ i : Arch K, ‖i x‖ ≤ B) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ finrank ℚ K * (exp k.cost * (2 * B)) :=
  k.coord_size (fun j => le_trans (abs_har_le ..) (mul_le_mul_of_nonneg_left (h _) (by norm_num))) i

end Kit
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Square.HPrime
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.ShelfModel Filter
abbrev hPrimes : NSA.Obj := fixed Nat.Primes
abbrev HPrime : Type := hPrimes
namespace HPrime
variable (p : HPrime)
def nat : Hy ℕ := Lift.map (fun q : Nat.Primes => q.val) p
def num : Hy ℝ := p.nat
def log : Hy ℝ := hlog p.num

theorem nat_two_le : 2 ≤ p.nat := by
  obtain ⟨j,a,h⟩ := exists_rep_hy p
  exact (ple (rep_std j (2 : ℕ)) (Lift.rep_map (fun q : Nat.Primes => q.val) h)).mpr
    (Eventually.of_forall fun i => (a i).2.two_le)
theorem num_two_le : 2 ≤ p.num := by
  have v := (hnatCast_le (α := ℝ)).mpr p.nat_two_le
  change hnatCast (std (2 : ℕ)) ≤ (p.num : Hy ℝ) at v
  rw [hnatCast_std] at v
  simpa using v

theorem nat_pos : 0 < p.nat := lt_of_lt_of_le (by norm_num) p.nat_two_le
theorem num_pos : 0 < p.num := lt_of_lt_of_le (by norm_num) p.num_two_le

theorem log_bounds : 1/2 ≤ p.log ∧ p.log ≤ p.num := by
  obtain ⟨j,a,h⟩ := exists_rep_hy p.num
  have h2 := (ple (rep_std j (2 : ℝ)) h).mp p.num_two_le
  have he := Lift.rep_map Real.log h
  constructor
  · rw [show (1/2 : Hy ℝ) = std (1/2 : ℝ) from (std_div _ _).symm]
    apply (ple (rep_std j _) he).mpr
    filter_upwards [h2] with i hi
    have t : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    exact t.trans (Real.log_le_log (by norm_num) hi)
  · apply (ple he h).mpr
    filter_upwards [h2] with i hi
    exact Real.log_le_self (by linarith)

theorem log_pos : 0 < p.log := lt_of_lt_of_le (by norm_num) p.log_bounds.1
end HPrime
end OAI.NumberTheory.RankCircuits
end

-- OAI.NumberTheory.RankCircuits.Square.Roof
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

structure Roof (G : Scale) where
  h : Scale
  r : Scale
  gaps : ⊥ < r ∧ r < h ∧ h < G
  bar : (fixed Real)
  bar_bounds : 0 < bar ∧ r.Mod bar
  primes : HFinset hPrimes
  [small : r.Light primes]
  pays : HFinset hPrimes
  only {p} : p ∈ pays → p ∈ primes

namespace Roof

variable {G : Scale} (t : Roof G)

theorem gaps_r :
    Much 2 1 t.r.v ∧ Much t.r.v 1 t.h.v ∧ Much t.h.v 1 G.v := by
  exact ⟨by simpa only [Scale.v_bot] using (Scale.lt_def.mp t.gaps.1), t.gaps.2⟩

theorem gaps_h :
    Much t.h.v 1 G.v ∧ Much t.r.v 1 t.h.v ∧ Much 2 1 t.r.v := ⟨t.gaps.2.2, t.gaps.2.1, t.gaps_r.1⟩

instance roofSmall : t.r.Light t.primes := t.small

instance primes_light : G.Light t.primes :=
  ⟨(t.r.light_mod t.primes).mono (le_trans t.gaps.2.1.le t.gaps.2.2.le)⟩

theorem pays_subset : t.pays ⊆ t.primes := fun _ => t.only

instance pays_small : t.r.Light t.pays := Scale.light_of_subset t.pays_subset
instance pays_light : G.Light t.pays := Scale.light_of_subset t.pays_subset

end Roof
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Scene
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

abbrev FloorSpace (E : Type) := WithLp 2 (ℝ × E)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

structure Scene where
  Y : Type
  [zero : Zero Y]
  [scale : SMul ℝ Y]
  IsApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (E → Y) → Prop
  map_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → a 0 = 0
  map_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → ∀ {t : ℝ}, 0 ≤ t →
      ∀ v, a (t • v) = t • a v
  sub {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {a : E → Y} : IsApt a →
      ∀ f : F →ₗᵢ[ℝ] E, IsApt (a ∘ f)
  cover (y : Y) : ∃ a : ℝ → Y, IsApt a ∧ ∃ x, a x = y

namespace Scene

instance (S : Scene) : Zero S.Y := S.zero
instance (S : Scene) : SMul ℝ S.Y := S.scale

abbrev Site (S : Scene) := ℝ × S.Y

structure Apt (S : Scene) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  y : E → S.Y
  property : S.IsApt y

variable {S : Scene}

def core (S : Scene) (r : ℝ) : S.Site := (r, 0)

def shift (r : ℝ) (x : S.Site) : S.Site := (x.1 + r, x.2)

def up (E : Type) [Zero E] : FloorSpace E := WithLp.toLp 2 (1,0)

abbrev xy {E : Type} (r : ℝ) (v : E) : FloorSpace E := WithLp.toLp 2 (r,v)

namespace Apt

def site (a : S.Apt E) (v : FloorSpace E) : S.Site := (v.fst, a.y v.snd)

def sub (a : S.Apt E) (f : F →ₗᵢ[ℝ] E) : S.Apt F :=
  ⟨a.y ∘ f, S.sub a.property f⟩

@[simp] theorem y_zero (a : S.Apt E) : a.y 0 = 0 := S.map_zero a.property

theorem y_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.y (t • v) = t • a.y v :=
  S.map_smul a.property ht _

@[simp] theorem site_zero (a : S.Apt E) : a.site 0 = 0 :=
  Prod.ext rfl a.y_zero

theorem site_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.site (t • v) = t • a.site v :=
  Prod.ext rfl (a.y_smul ht _)

theorem site_xy (a : S.Apt E) (r v) : a.site (xy r v) = (r,a.y v) := rfl

@[simp] theorem site_xy_zero (a : S.Apt E) (r) : a.site (xy r 0) = S.core r :=
  Prod.ext rfl a.y_zero

theorem site_shift (a : S.Apt E) (v r) :
    a.site (v + r • up E) = shift r (a.site v) := by
  simp [site, up, shift]

end Apt

omit [FiniteDimensional ℝ E] in
@[simp] theorem smul_up (r : ℝ) : r • up E = xy r 0 := by
  simp [xy, up, ← WithLp.toLp_smul]

theorem exists_y (y : S.Y) : ∃ (a : S.Apt ℝ) (v : ℝ), a.y v = y := by
  obtain ⟨a, h, v, hv⟩ := S.cover y
  exact ⟨⟨a,h⟩,v,hv⟩

theorem exists_site (x : S.Site) : ∃ (a : S.Apt ℝ), ∃ v, a.site v = x := by
  obtain ⟨a, v, hv⟩ := exists_y x.2
  exact ⟨a, xy x.1 v, Prod.ext rfl hv⟩

instance : Nonempty (S.Apt ℝ) := ⟨(exists_y (0:S.Y)).choose⟩

@[simp] theorem core_zero : S.core 0 = 0 := rfl

@[simp] theorem shift_core (r s : ℝ) : shift r (S.core s) = S.core (s+r) := rfl

@[simp] theorem shift_zero (x : S.Site) : shift 0 x = x := Prod.ext (add_zero _) rfl

theorem shift_shift (r s : ℝ) (x : S.Site) :
    shift s (shift r x) = shift (r+s) x :=
  Prod.ext (add_assoc ..) rfl

theorem smul_core {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t • S.core s = S.core (t*s) := by
  let a : S.Apt ℝ := Classical.ofNonempty
  rw [← a.site_xy_zero, ← a.site_smul ht, ← a.site_xy_zero]
  simp [xy, ← WithLp.toLp_smul]

theorem smul_shift (t r : ℝ) (x : S.Site) :
    t • shift r x = shift (t*r) (t • x) :=
  Prod.ext (mul_add ..) rfl

@[simp] theorem one_smul_site (x : S.Site) : (1:ℝ) • x = x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul zero_le_one, one_smul]

@[simp] theorem zero_smul_site (x : S.Site) : (0:ℝ) • x = 0 := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul le_rfl, zero_smul, a.site_zero]

theorem mul_smul_site {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S.Site) :
    (s*t) • x = s • t • x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul (mul_nonneg hs ht), mul_smul, a.site_smul hs, a.site_smul ht]

inductive Step : S.Site → S.Site → ℝ → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) : Step (a.site p) (a.site q) (dist p q)

theorem Step.nonneg {x y : S.Site} {r} (h : Step x y r) : 0 ≤ r := by
  cases h; exact dist_nonneg

theorem Step.refl (x : S.Site) : Step x x 0 := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa using apt a v v

theorem Step.symm {x y : S.Site} {r} (h : Step x y r) : Step y x r := by
  cases h with
  | apt a p q =>
    rw [dist_comm]
    exact apt a q p

inductive Mix (t : ℝ) : S.Site → S.Site → S.Site → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) :
      Mix t (a.site p) (a.site q) (a.site ((1-t) • p + t • q))

theorem Mix.refl (t : ℝ) (x : S.Site) : Mix t x x x := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa [← add_smul] using apt (t:=t) a v v

theorem Step.horiz (y : S.Y) (p q : ℝ) : Step (p,y) (q,y) (dist p q) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  have := apt a (xy p v) (xy q v)
  rw [WithLp.prod_dist_eq_of_L2] at this
  simpa [Apt.site, xy, Real.sqrt_sq dist_nonneg] using this

theorem Step.core (p q : ℝ) : Step (S.core p) (S.core q) (dist p q) :=
  Step.horiz 0 p q

theorem Mix.horiz (y : S.Y) (t p q : ℝ) : Mix t (p,y) (q,y) ((1-t)*p+t*q,y) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  simpa [Apt.site, xy, ← add_mul] using apt (t:=t) a (xy p v) (xy q v)

theorem Mix.core (t p q : ℝ) :
    Mix t (S.core p) (S.core q) (S.core ((1-t)*p+t*q)) :=
  Mix.horiz 0 t p q

end Scene

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Solo
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

open Filter ShelfModel Transfer Transfer.Prog
private theorem testPoint {α : Type*} [Unique α] : Testable (fixed α) := by
  refine ⟨inferInstance, 0, ?_⟩
  obtain ⟨j,a,h⟩ := exists_rep_hy horizonN
  have hc := rep_hcard (rep_std j α)
  apply (tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_empty (j := j)) hc) h)).mpr
  exact Eventually.of_forall fun _ => by simp

def Solo : Obj.{0} := fixed Unit
def solo : Solo := std ()

instance : Testable Solo := by
  unfold Solo
  exact testPoint

abbrev Probe.solo : Probe :=
  ⟨fixed PUnit, testPoint⟩

end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.NSA.Pocket
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
open Growth

class Pocket (G : Scale) : Prop where
  gap' : Much G.v 1 (hlog horizonH)

end OAI.NumberTheory.RankCircuits.NSA.Scale
end
end
-- OAI.NumberTheory.RankCircuits.Config.Syntax
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

theorem Band.ext {x y : Band} (a : x.a = y.a) (b : x.b = y.b) : x = y := by
  cases x; cases y; cases a; cases b; rfl

theorem Band.pos' (b : Band) : 0 < b.b := b.pos.trans b.lt

def Band.rate (b : Band) : ℝ := Real.log ((b.a+b.b)^2 / (4*b.a*b.b))

variable {S : Scene} {K α β γ : Type} [Field K]

structure Record (S : Scene) (α : Type) where
  site : S.Site
  eqv : Setoid α

structure Sensor (K α : Type) [Field K] where
  band : Band
  read : α → 𝓞 K
  center : ℝ
  size : ℝ

def Sensor.plus (x : Sensor K α) := x.center + x.size
def Sensor.minus (x : Sensor K α) := x.center - x.size

structure Config (S : Scene) (K α : Type) [Field K] where
  records : Multiset (Record S α)
  sensors : Multiset (Sensor K α)

namespace Config

theorem ext {x y : Config S K α} (a : x.records = y.records) (b : x.sensors = y.sensors) : x = y := by
  cases x; cases y; cases a; cases b; rfl

instance : Zero (Config S K α) := ⟨⟨0,0⟩⟩
instance : Add (Config S K α) :=
  ⟨fun x y => ⟨x.records+y.records, x.sensors+y.sensors⟩⟩

@[simp] theorem records_zero : (0 : Config S K α).records = 0 := rfl
@[simp] theorem sensors_zero : (0 : Config S K α).sensors = 0 := rfl
@[simp] theorem records_add (x y : Config S K α) :
    (x+y).records = x.records + y.records := rfl
@[simp] theorem sensors_add (x y : Config S K α) :
    (x+y).sensors = x.sensors + y.sensors := rfl

instance : AddCommMonoid (Config S K α) :=
  { zero_add _ := by apply Config.ext <;> simp
  , add_zero _ := by apply Config.ext <;> simp
  , add_assoc _ _ _ := by apply Config.ext <;> simp [add_assoc]
  , add_comm _ _ := by apply Config.ext <;> simp [add_comm]
  , nsmul := nsmulRec }

def Sep (x : Config S K α) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.eqv.r a b) → a = b

def Good (x : Config S K α) : Prop :=
  ∀ z ∈ x.sensors, 0 ≤ z.size

structure Valid (x : Config S K α) : Prop where
  sep : x.Sep
  good : x.Good

def Holds (x : Config S K α) (p : S.Site) {B : Type*} (f : α → B) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.site = p → r.eqv.r a b) → f a = f b

def record (p : S.Site) {B : Type*} (f : α → B) : Config S K α :=
  ⟨{⟨p,Setoid.ker f⟩},0⟩

def sensor (z : Sensor K α) : Config S K α :=
  ⟨0,{z}⟩

abbrev mask (b : Band) (f : α → 𝓞 K) (c s : ℝ) : Config S K α :=
  sensor ⟨b,f,c,s⟩

def map (r : Record S α → Record S β) (z : Sensor K α → Sensor K β) :
    Config S K α →+ Config S K β where
  toFun x := ⟨x.records.map r, x.sensors.map z⟩
  map_zero' := by simp; rfl
  map_add' _ _ := by apply Config.ext <;> simp

def pull (f : α → β) : Config S K β →+ Config S K α :=
  map (fun r => ⟨r.site,r.eqv.comap f⟩)
    (fun z => ⟨z.band,z.read ∘ f,z.center,z.size⟩)

def prod (x : Config S K α) (y : Config S K β) : Config S K (α × β) :=
  pull Prod.fst x + pull Prod.snd y

def shift (c : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := Scene.shift c r.site})
    (fun z => {z with center := z.center + c})

def scale (t : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := t • r.site})
    (fun z => {z with center := t * z.center, size := t * z.size})

inductive Mix (t : ℝ) : Config S K α → Config S K α → Config S K α → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | record {p q m} {B : Type} (f : α → B) : Scene.Mix t p q m →
      Mix t (Config.record p f) (Config.record q f) (Config.record m f)
  | mask {b f c s c' s'} :
      Mix t (Config.mask b f c s) (Config.mask b f c' s')
        (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s'))

end Config

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Band
private theorem p743_exists_between {x y : ℝ} (h : x < y) : ∃ z, x < z ∧ z < y := exists_between h

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Band

variable (I J : Band)

def region (I : Band) : Set ℝ := Set.Ioo I.a I.b

instance : Membership ℝ Band := ⟨fun I x => x ∈ I.region⟩

theorem mem {x : ℝ} : x ∈ I ↔ I.a < x ∧ x < I.b := Iff.rfl

theorem mem_region {x : ℝ} : x ∈ I.region ↔ x ∈ I := Iff.rfl

theorem positive {I : Band} {x : ℝ} (h : x ∈ I) : 0 < x :=
  I.pos.trans ((I.mem).mp h).1

def Inside : Prop := J.a < I.a ∧ I.b < J.b

def ell := Real.log (I.b/I.a)

def mu := I.a⁻¹ - I.b⁻¹

theorem ell_pos : 0 < I.ell :=
  Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem mu_pos : 0 < I.mu :=
  sub_pos.mpr ((inv_lt_inv₀ I.pos' I.pos).mpr I.lt)

theorem ell_eq : I.ell = Real.log I.b - Real.log I.a :=
  Real.log_div I.pos'.ne' I.pos.ne'

def scale (t : ℝ) : Band :=
  if h : 0 < t then
    ⟨t*I.a,t*I.b,mul_pos h I.pos,mul_lt_mul_of_pos_left I.lt h⟩
  else I

variable {s t : ℝ}

theorem a_scale (h : 0 < t) : (I.scale t).a = t*I.a := by
  rw [scale, dite_eq_left h]

theorem b_scale (h : 0 < t) : (I.scale t).b = t*I.b := by
  rw [scale, dite_eq_left h]

theorem ell_scale (h : 0 < t) : (I.scale t).ell = I.ell := by
  rw [ell, ell, b_scale _ h, a_scale _ h,
    mul_div_mul_left _ _ h.ne']

theorem mu_scale (h : 0 < t) : (I.scale t).mu = I.mu / t := by
  rw [mu, mu, b_scale _ h, a_scale _ h, mul_inv_rev, mul_inv_rev, ← sub_mul,
    ← div_eq_mul_inv]

theorem scale_mul (h : 0 < t) (h' : 0 < s) :
    I.scale (t*s) = (I.scale s).scale t := by
  apply Band.ext
  · rw [a_scale _ (mul_pos h h'), a_scale _ h, a_scale _ h', mul_assoc]
  · rw [b_scale _ (mul_pos h h'), b_scale _ h, b_scale _ h', mul_assoc]

theorem mul_mem_scale (h : 0 < t) (x : ℝ) :
    t*x ∈ I.scale t ↔ x ∈ I := by
  rw [mem, mem, a_scale _ h, b_scale _ h,
    mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]

@[simp] theorem scale_one : I.scale 1 = I := by
  apply Band.ext
  · rw [a_scale _ zero_lt_one, one_mul]
  · rw [b_scale _ zero_lt_one, one_mul]

open scoped Pointwise in
theorem region_scale (h : 0 < t) : (I.scale t).region = t • I.region := by
  ext x
  obtain ⟨x,rfl⟩ : ∃ y, x = t • y :=
    ⟨_,(smul_inv_smul₀ h.ne' x).symm⟩
  rw [Set.smul_mem_smul_set_iff₀ h.ne']
  exact I.mul_mem_scale h x

instance : HasSubset Band := ⟨fun I J => ∀ ⦃x : ℝ⦄, x ∈ I → x ∈ J⟩

variable {I J} {K : Band}

theorem subset_region : I ⊆ J ↔ I.region ⊆ J.region := Iff.rfl

theorem subset_iff : I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b :=
  Set.Ioo_subset_Ioo_iff I.lt

theorem Inside.subset (h : I.Inside J) : I ⊆ J :=
  subset_iff.mpr ⟨h.1.le,h.2.le⟩

theorem Inside.trans_superset (h : I.Inside J) (h' : J ⊆ K) : I.Inside K :=
  ⟨(subset_iff.mp h').1.trans_lt h.1,h.2.trans_le (subset_iff.mp h').2⟩

theorem Inside.trans_subset (h : I.Inside J) (h' : K ⊆ I) : K.Inside J :=
  ⟨h.1.trans_le (subset_iff.mp h').1,(subset_iff.mp h').2.trans_lt h.2⟩

theorem Inside.trans (h : I.Inside J) (h' : J.Inside K) : I.Inside K :=
  h.trans_superset h'.subset

theorem scale_inside_scale (h : 0 < t) :
    (I.scale t).Inside (J.scale t) ↔ I.Inside J := by
  simp [Inside, a_scale _ h, b_scale _ h, mul_lt_mul_iff_right₀ h]

theorem Inside.exists_between (h : I.Inside J) :
    ∃ K, I.Inside K ∧ K.Inside J := by
  obtain ⟨c,hc,hci⟩ := p743_exists_between h.1
  obtain ⟨d,hid,hd⟩ := p743_exists_between h.2
  exact ⟨⟨c,d,J.pos.trans hc,hci.trans (I.lt.trans hid)⟩,⟨hci,hid⟩,⟨hc,hd⟩⟩

theorem exists_inside {x : ℝ} (h : x ∈ I) :
    ∃ K : Band, K.Inside I ∧ x ∈ K := by
  obtain ⟨c,hc,hcx⟩ := p743_exists_between h.1
  obtain ⟨d,hxd,hd⟩ := p743_exists_between h.2
  exact ⟨⟨c,d,I.pos.trans hc,hcx.trans hxd⟩,⟨hc,hd⟩,hcx,hxd⟩

end OAI.NumberTheory.RankCircuits.Band
end
end

-- OAI.NumberTheory.RankCircuits.Square.Stamp
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth Filter NSA.Lift NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2*a

def Stamp.m (s : Stamp) (n : ℕ) : ℕ := ⌈n * s.t⌉₊

instance : LE Stamp := ⟨fun s v => s.toBand ⊆ v.toBand ∧ s.t ≤ v.t⟩

instance : Inhabited Stamp := ⟨⟨⟨1,2,by norm_num, by norm_num⟩, 1, by norm_num, by norm_num⟩⟩

abbrev HB := Hy Band


theorem Stamp.ext {s u : Stamp} (a : s.a = u.a) (b : s.b = u.b) (t : s.t = u.t) : s = u := by
  have h : s.toBand = u.toBand := Band.ext a b
  cases s; cases u; cases h; cases t; rfl

def HB.a (I : HB) : Hy ℝ := Lift.map Band.a I
def HB.b (I : HB) : Hy ℝ := Lift.map Band.b I
def HB.ell (I : HB) : Hy ℝ := Lift.map Band.ell I
instance : Membership (Hy ℝ) HB :=
  ⟨fun I x => Truth (Lift.map₂ (fun (q : Band) (r : ℝ) => r ∈ q) I x)⟩
instance : HasSubset HB :=
  ⟨fun I J => Truth (Lift.map₂ (fun (q r : Band) => q ⊆ r) I J)⟩

namespace HB

def mkCore (a b : Hy ℝ) (h : 0 < a ∧ a < b) : fixed Band :=
  Prog.read { ρ : ((_ : ((_ : PUnit.{1}) × (ℝ))) × (ℝ)) // 0 < ρ.1.2 ∧ ρ.1.2 < ρ.2 } (fun ρ => Band) (fun ρ => Band.mk ρ.1.1.2 ρ.1.2 ρ.2.1 ρ.2.2) (assumeProof ((_ : ((_ : PUnit.{1}) × (ℝ))) × (ℝ)) (fun ρ => 0 < ρ.1.2 ∧ ρ.1.2 < ρ.2) (0 < a ∧ a < b) (push _ _ (fixed Real) (push _ _ (fixed Real) empty a) b) h) (fixed Band) (by
    obtain ⟨j, aa, ha⟩ := exists_rep_hy a
    obtain ⟨r1, ab, hb⟩ := (rep_std j Real).exists_rep b
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually ((tr_and _ _ _ _ (plt (pz r1.stage) (ha.reidx r1)) (plt (ha.reidx r1) hb)).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_ : ((_ : PUnit.{1}) × (ℝ))) × (ℝ)) (fun ρ => 0 < ρ.1.2 ∧ ρ.1.2 < ρ.2) (0 < a ∧ a < b) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((ha.reidx r1).reidx r2)) (hb.reidx r2))) (rep_std r2.stage Band))

set_option maxHeartbeats 1500000 in
theorem rep_mkCore {j : Stage}
    {a : Hy Real} {aa : (i : Sample) → ℝ} (ha : Rep j a aa)
    {b : Hy Real} {ab : (i : Sample) → ℝ} (hb : Rep j b ab)
    (h : 0 < a ∧ a < b) (ah : ∀ i, 0 < (aa i) ∧ (aa i) < (ab i)) :
    Rep j (mkCore a b h) (fun i => Band.mk (aa i) (ab i) (ah i).1 (ah i).2) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_ : ((_ : PUnit.{1}) × (ℝ))) × (ℝ)) (fun ρ => 0 < ρ.1.2 ∧ ρ.1.2 < ρ.2) (0 < a ∧ a < b) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) ha) hb))

def mk (a b : Hy ℝ) (ha : 0 < a) (hab : a < b) : HB := mkCore a b ⟨ha,hab⟩

@[simp] theorem a_mk (a b : Hy ℝ) (ha : 0 < a) (hab : a < b) : (mk a b ha hab).a = a := by
  obtain ⟨_,_,_,h1,h2⟩ := pair_rep_hy a b
  obtain ⟨r,_,h⟩ := reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz _) h1) (plt h1 h2)).mp ⟨ha,hab⟩)
  exact (rep_map Band.a (rep_mkCore (h1.reidx r) (h2.reidx r) ⟨ha,hab⟩ h)).unique (h1.reidx r)

@[simp] theorem b_mk (a b : Hy ℝ) (ha : 0 < a) (hab : a < b) : (mk a b ha hab).b = b := by
  obtain ⟨_,_,_,h1,h2⟩ := pair_rep_hy a b
  obtain ⟨r,_,h⟩ := reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz _) h1) (plt h1 h2)).mp ⟨ha,hab⟩)
  exact (rep_map Band.b (rep_mkCore (h1.reidx r) (h2.reidx r) ⟨ha,hab⟩ h)).unique (h2.reidx r)

theorem ext {I J : HB} (ha : I.a = J.a) (hb : I.b = J.b) : I = J := by
  obtain ⟨_,_,_,hi,hj⟩ := pair_rep_hy I J
  apply (hi.eq_iff hj).mpr
  filter_upwards [((rep_map Band.a hi).eq_iff (rep_map Band.a hj)).mp ha,
    ((rep_map Band.b hi).eq_iff (rep_map Band.b hj)).mp hb] with i h k
  exact Band.ext h k

theorem a_pos (I : HB) : 0 < I.a := by
  obtain ⟨j,a,h⟩ := exists_rep_hy I
  exact (plt (pz j) (rep_map Band.a h)).mpr (Eventually.of_forall fun i => (a i).pos)

theorem b_pos (I : HB) : 0 < I.b := by
  obtain ⟨j,a,h⟩ := exists_rep_hy I
  exact (plt (pz j) (rep_map Band.b h)).mpr (Eventually.of_forall fun i => (a i).pos')

theorem ell_pos (I : HB) : 0 < I.ell := by
  obtain ⟨j,a,h⟩ := exists_rep_hy I
  exact (plt (pz j) (rep_map Band.ell h)).mpr (Eventually.of_forall fun i => (a i).ell_pos)

theorem mem {I : HB} {x : Hy ℝ} : x ∈ I ↔ I.a < x ∧ x < I.b := by
  obtain ⟨_,_,_,hi,hx⟩ := pair_rep_hy I x
  exact (rep_truth (rep_map₂ (fun (q : Band) (r : ℝ) => r ∈ q) hi hx)).trans
    (tr_and _ _ _ _ (plt (rep_map Band.a hi) hx) (plt hx (rep_map Band.b hi))).symm
theorem subset {I J : HB} : I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b := by
  obtain ⟨_,_,_,hi,hj⟩ := pair_rep_hy I J
  apply (tr_iff _ _ _ _ (rep_truth (rep_map₂ (fun (q r : Band) => q ⊆ r) hi hj))
    (tr_and _ _ _ _ (ple (rep_map Band.a hj) (rep_map Band.a hi))
      (ple (rep_map Band.b hi) (rep_map Band.b hj)))).mpr
  exact Eventually.of_forall fun _ => Band.subset_iff

theorem lt (I : HB) : I.a < I.b := by
  obtain ⟨_,a,h⟩ := exists_rep_hy I
  exact (plt (rep_map Band.a h) (rep_map Band.b h)).mpr (Eventually.of_forall fun i => (a i).lt)
def Apart (I J : HB) := I.b ≤ J.a ∨ J.b ≤ I.a
def scale (I : HB) (c : Hy ℝ) : HB := Lift.map₂ Band.scale I c
end HB

abbrev Slot := Hy Stamp
namespace Slot

def I (s : Slot) : HB := Lift.map Stamp.toBand s
def t (s : Slot) : Hy ℝ := Lift.map Stamp.t s
abbrev a (s : Slot) := s.I.a
abbrev b (s : Slot) := s.I.b
abbrev ell (s : Slot) := s.I.ell
def mu (s : Slot) : Hy ℝ := s.t * s.ell
def nu (s : Slot) : Hy ℝ := s.t * (s.a⁻¹ - s.b⁻¹)
def m (s : Slot) (n : Hy ℕ) : Hy ℕ := Lift.map₂ Stamp.m s n

instance : LE Slot := ⟨fun s v => Truth (Lift.map₂ (fun (q r : Stamp) => q ≤ r) s v)⟩
def Apart (s v : Slot) : Prop := s.I.Apart v.I
instance : Inhabited Slot := ⟨std default⟩

def Mod (g : Scale) (s : Slot) := g.Mod s.a ∧ g.Mod s.a⁻¹ ∧ g.Mod s.t
def Good (g : Scale) (s : Slot) := Mod g s ∧ g.Mod s.t⁻¹ ∧ g.Mod s.ell⁻¹
def self (s : Slot) := s.t * s.nu * hlog (2/s.ell)

def mkCore (J : HB) (t : Hy ℝ) (h : 0 < t ∧ J.b ≤ 2*J.a) : fixed Stamp :=
  Prog.read { ρ : ((_ : ((_ : PUnit.{1}) × (Band))) × (ℝ)) // 0 < ρ.2 ∧ ρ.1.2.b ≤ 2*ρ.1.2.a } (fun ρ => Stamp) (fun ρ => Stamp.mk ρ.1.1.2 ρ.1.2 ρ.2.1 ρ.2.2) (assumeProof ((_ : ((_ : PUnit.{1}) × (Band))) × (ℝ)) (fun ρ => 0 < ρ.2 ∧ ρ.1.2.b ≤ 2*ρ.1.2.a) (0 < t ∧ J.b ≤ 2*J.a) (push _ _ (fixed Real) (push _ _ (fixed Band) empty J) t) h) (fixed Stamp) (by
    obtain ⟨j, aJ, hJ⟩ := exists_rep_hy J
    obtain ⟨r1, sampleT, ht⟩ := (rep_std j Real).exists_rep t
    obtain ⟨r2, _, ah⟩ := reindex_of_eventually ((tr_and _ _ _ _ (plt (pz r1.stage) ht) (ple (rep_map Band.b (hJ.reidx r1)) (pm (rep_std r1.stage (2 : ℝ)) (rep_map Band.a (hJ.reidx r1))))).mp h)
    exact fits _ _ _ _ _ _ (models_assumeProof ((_ : ((_ : PUnit.{1}) × (Band))) × (ℝ)) (fun ρ => 0 < ρ.2 ∧ ρ.1.2.b ≤ 2*ρ.1.2.a) (0 < t ∧ J.b ≤ 2*J.a) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r2.stage)) ((hJ.reidx r1).reidx r2)) (ht.reidx r2))) (rep_std r2.stage Stamp))

set_option maxHeartbeats 1500000 in
theorem rep_mkCore {j : Stage}
    {J : HB} {aJ : (i : Sample) → Band} (hJ : Rep j J aJ)
    {t : Hy Real} {sampleT : (i : Sample) → ℝ} (ht : Rep j t sampleT)
    (h : 0 < t ∧ J.b ≤ 2*J.a) (ah : ∀ i, 0 < (sampleT i) ∧ (aJ i).b ≤ 2*(aJ i).a) :
    Rep j (mkCore J t h) (fun i => Stamp.mk (aJ i) (sampleT i) (ah i).1 (ah i).2) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((_ : ((_ : PUnit.{1}) × (Band))) × (ℝ)) (fun ρ => 0 < ρ.2 ∧ ρ.1.2.b ≤ 2*ρ.1.2.a) (0 < t ∧ J.b ≤ 2*J.a) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hJ) ht))

def mk (J : HB) (t : Hy ℝ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : Slot := mkCore J t ⟨ht,h⟩

@[simp] theorem I_mk (J : HB) (t : Hy ℝ) (ht : 0 < t) (h : J.b ≤ 2*J.a) :
    (mk J t ht h).I = J := by
  obtain ⟨j,_,_,hi,hx⟩ := pair_rep_hy J t
  obtain ⟨r,_,e⟩ := reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz j) hx) (ple (rep_map Band.b hi)
      (pm (rep_std j (2 : ℝ)) (rep_map Band.a hi)))).mp ⟨ht,h⟩)
  exact (rep_map Stamp.toBand (rep_mkCore (hi.reidx r) (hx.reidx r) ⟨ht,h⟩ e)).unique (hi.reidx r)

@[simp] theorem t_mk (J : HB) (t : Hy ℝ) (ht : 0 < t) (h : J.b ≤ 2*J.a) :
    (mk J t ht h).t = t := by
  obtain ⟨j,_,_,hi,hx⟩ := pair_rep_hy J t
  obtain ⟨r,_,e⟩ := reindex_of_eventually
    ((tr_and _ _ _ _ (plt (pz j) hx) (ple (rep_map Band.b hi)
      (pm (rep_std j (2 : ℝ)) (rep_map Band.a hi)))).mp ⟨ht,h⟩)
  exact (rep_map Stamp.t (rep_mkCore (hi.reidx r) (hx.reidx r) ⟨ht,h⟩ e)).unique (hx.reidx r)

theorem ext {s u : Slot} (h : s.I = u.I) (e : s.t = u.t) : s = u := by
  obtain ⟨_,_,_,hs,hu⟩ := pair_rep_hy s u
  apply (hs.eq_iff hu).mpr
  filter_upwards [((rep_map Stamp.toBand hs).eq_iff (rep_map Stamp.toBand hu)).mp h,
    ((rep_map Stamp.t hs).eq_iff (rep_map Stamp.t hu)).mp e] with i hi ht
  exact Stamp.ext (congrArg Band.a hi) (congrArg Band.b hi) ht

variable (s : Slot)

theorem le_def (v : Slot) : s ≤ v ↔ s.I ⊆ v.I ∧ s.t ≤ v.t := by
  obtain ⟨_,_,_,hs,hv⟩ := pair_rep_hy s v
  exact (rep_truth (rep_map₂ (fun (q r : Stamp) => q ≤ r) hs hv)).trans
    (tr_and _ _ _ _ (rep_truth (rep_map₂ (fun (q r : Band) => q ⊆ r)
      (rep_map Stamp.toBand hs) (rep_map Stamp.toBand hv))) (ple (rep_map Stamp.t hs) (rep_map Stamp.t hv))).symm

theorem t_pos : 0 < s.t := by
  obtain ⟨j,a,h⟩ := exists_rep_hy s
  exact (plt (pz j) (rep_map Stamp.t h)).mpr (Eventually.of_forall fun i => (a i).t_pos)

theorem a_pos : 0 < s.a := s.I.a_pos
theorem b_pos : 0 < s.b := s.I.b_pos
theorem lt : s.a < s.b := s.I.lt
theorem ell_pos : 0 < s.ell := s.I.ell_pos
theorem b_le : s.b ≤ 2*s.a := by
  obtain ⟨j,a,h⟩ := exists_rep_hy s
  have hi := rep_map Stamp.toBand h
  exact (ple (rep_map Band.b hi) (pm (rep_std j (2 : ℝ)) (rep_map Band.a hi))).mpr
    (Eventually.of_forall fun i => (a i).b_le)
private theorem b_le' : s.I.b ≤ 2*s.I.a := s.b_le

theorem ell_lt : s.I.ell < 1 := by
  obtain ⟨j,a,h⟩ := exists_rep_hy s
  apply (plt (rep_map Band.ell (rep_map Stamp.toBand h)) (po j)).mpr
  apply Eventually.of_forall
  intro i
  apply (Real.log_le_log (div_pos (a i).pos' (a i).pos)
    ((div_le_iff₀ (a i).pos).2 (a i).b_le)).trans_lt
  exact (Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)).trans_le (by norm_num)

theorem mu_pos : 0 < s.mu := mul_pos s.t_pos s.ell_pos

theorem nu_pos : 0 < s.nu := by
  unfold nu
  exact mul_pos s.t_pos (sub_pos.mpr ((inv_lt_inv₀ s.b_pos s.a_pos).mpr s.lt))

theorem nu_bounds : s.mu / s.b ≤ s.nu ∧ s.nu ≤ s.mu / s.a := by
  simp only [mu,nu,mul_div_assoc]
  obtain ⟨j,a,h⟩ := exists_rep_hy s
  have hi := rep_map Stamp.toBand h
  have ha := rep_map Band.a hi
  have hb := rep_map Band.b hi
  have he := rep_map Band.ell hi
  have hv := ps (pii ha) (pii hb)
  constructor
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    apply (ple (pd he hb) hv).mpr
    apply Eventually.of_forall
    intro i
    apply (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos (a i).pos' (a i).pos))
      (a i).pos'.le).trans_eq
    field_simp [(a i).pos'.ne',(a i).pos.ne']
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    apply (ple hv (pd he ha)).mpr
    apply Eventually.of_forall
    intro i
    apply le_trans _ (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos (a i).pos' (a i).pos))
      (a i).pos.le)
    apply le_of_eq
    field_simp [(a i).pos'.ne',(a i).pos.ne']

theorem self_bounds :
    s.t * s.nu / 2 ≤ s.self ∧ s.self ≤ s.t * (s.t * 2 / s.a) := by
  have h : 2 < 2/s.ell := (lt_div_iff₀ s.ell_pos).2 (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left s.ell_lt (by norm_num : (0 : Hy ℝ) < 2))
  obtain ⟨j,a,e⟩ := exists_rep_hy (2/s.ell)
  have h2 := (plt (rep_std j (2 : ℝ)) e).mp h
  have ht := (mul_pos s.t_pos s.nu_pos).le
  unfold self
  constructor
  · have g : 1/2 ≤ hlog (2/s.ell) := by
      apply (ple (pd (po j) (rep_std j (2 : ℝ))) (rep_map Real.log e)).mpr
      filter_upwards [h2] with i hi
      apply le_trans _ (Real.log_le_log (by norm_num) hi.le)
      norm_num [one_div]
      simpa [show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left g ht
  · apply calc
      _ ≤ s.t * s.nu * (2/s.ell) := mul_le_mul_of_nonneg_left ?_ ht
      _ ≤ s.t * (s.mu / s.a) * (2/s.ell) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.nu_bounds.2 s.t_pos.le)
          (div_pos (by norm_num) s.ell_pos).le
      _ = _ := ?_
    · apply (ple (rep_map Real.log e) e).mpr
      filter_upwards [h2] with i hi
      exact Real.log_le_self (by linarith)
    · unfold mu; field_simp [s.ell_pos.ne']

theorem self_pos : 0 < s.self :=
  lt_of_lt_of_le (div_pos (mul_pos s.t_pos s.nu_pos) (by norm_num)) s.self_bounds.1

theorem m_bounds (n : Hy ℕ) : (n:Hy ℝ) * s.t ≤ s.m n ∧ (s.m n : Hy ℝ) < (n:Hy ℝ) * s.t + 1 := by
  obtain ⟨j,a,b,hs,hn⟩ := pair_rep_hy s n
  have ht := pm (phnat (α := ℝ) hn) (rep_map Stamp.t hs)
  have hm := phnat (α := ℝ) (rep_map₂ Stamp.m hs hn)
  exact ⟨(ple ht hm).mpr (Eventually.of_forall fun _ => Nat.le_ceil _),
    (plt hm (pa ht (po j))).mpr (Eventually.of_forall fun i =>
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (a i).t_pos.le))⟩

end Slot
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Square.Station
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog

namespace NF

def kits (k : NF) : Obj.{0} :=
  readType ((_ : PUnit.{1}) × (StationField)) (fun ρ => Kit ρ.2.K) (push _ _ (fixed StationField) empty k)

set_option maxHeartbeats 1500000 in
theorem rep_kits {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak) :
    Rep j (kits k) (fun i => Kit (ak i).K) :=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk)

def kitCost (k : NF) (w : kits k) : fixed Real :=
  Prog.read ((ρ : ((_ : PUnit.{1}) × (StationField))) × (Kit ρ.2.K)) (fun ρ => ℝ) (fun ρ => ρ.2.cost) (push _ _ (kits k) (push _ _ (fixed StationField) empty k) w) (fixed Real) (by
    obtain ⟨j, ak, hk⟩ := exists_rep_hy k
    obtain ⟨r1, aw, hw⟩ := (rep_kits hk).exists_rep w
    exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := r1.stage)) (hk.reidx r1)) hw) (rep_std r1.stage Real))

set_option maxHeartbeats 1500000 in
theorem rep_kitCost {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {w : kits k} {aw : (i : Sample) → Kit (ak i).K} (hw : Rep j w aw) :
    Rep j (kitCost k w) (fun i => (aw i).cost) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hw)

def dg (k : NF) : Hy ℝ := Lift.map (fun k : StationField => (Module.finrank ℚ k.K : ℝ)) k

def rd (k : NF) : Hy ℝ := Lift.map (fun k : StationField => rdLog k.K) k

def Ram (k : NF) (p : HPrime) : Prop :=
  readProp ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes)) (fun ρ => (ρ.2.val : ℤ) ∣ NumberField.discr ρ.1.2.K) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p)


def complexCore (k : NF) : Prop :=
  readProp ((_ : PUnit.{1}) × (StationField)) (fun ρ => NumberField.IsTotallyComplex ρ.2.K) (push _ _ (fixed StationField) empty k)


variable (k : NF)

theorem dg_ge : 1 ≤ k.dg := by
  obtain ⟨j,a,h⟩ := exists_rep_hy k
  apply (ple (po j) (Lift.rep_map (fun k : StationField => (Module.finrank ℚ k.K : ℝ)) h)).mpr
  apply Eventually.of_forall
  intro i
  exact_mod_cast Module.finrank_pos

theorem rd_nonneg : 0 ≤ k.rd := by
  obtain ⟨j,a,h⟩ := exists_rep_hy k
  exact (ple (pz j) (Lift.rep_map (fun k : StationField => rdLog k.K) h)).mpr (Eventually.of_forall fun i => rdLog_nonneg _)

theorem cost_nonneg (w : k.kits) : 0 ≤ k.kitCost w := by
  obtain ⟨j,a,h⟩ := exists_rep_hy k
  obtain ⟨r,b,e⟩ := (rep_kits h).exists_rep w
  exact (ple (pz r.stage) (rep_kitCost (h.reidx r) e)).mpr (Eventually.of_forall fun i => (b i).nonneg)
end NF

structure Ambient where
  k : NF
  kit : k.kits
  complex : k.complexCore
  K0 : (fixed Real)
  bound_K0 : 1 ≤ K0 ∧ Grow 2 K0 1

structure Settings where
  G : Scale
  sharp : Scale
  sharp_ge : G ≤ sharp
  h : Scale
  r : Scale
  bar : (fixed Real)
  u : Scale
  gaps : ⊥ < u ∧ (Much u.v 1 bar) ∧ 0 < bar ∧ r.Mod bar ∧ r < h ∧ h < G
  n : (fixed Nat)
  T : (fixed Nat)
  bounds : (Much sharp.v 1 (T : (fixed Real))) ∧ (Much sharp.v ((T : (fixed Real))^4) (n : (fixed Real)))
  L : Obj.{0}
  [finite : HFinite L]
  [nonempty : Nonempty L]
  primes : HFinset hPrimes
  [small : u.Light primes]
  log_mod (p : HPrime) : p ∈ primes → u.Mod p.log
  q : HPrime
  q_mem : q ∈ primes
  roomy : Bool := false

namespace Settings

variable (z : Settings)


instance u_small : z.u.Light z.primes := z.small
instance L_finite : HFinite z.L := z.finite
instance L_nonempty : Nonempty z.L := z.nonempty

theorem ur : z.u < z.r := fun e => z.gaps.2.1 (Grow.change z.gaps.2.2.2.1 e)
theorem rG : z.r < z.G := z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2

instance r_small : z.r.Light z.primes :=
  ⟨(z.u.light_mod z.primes).mono z.ur.le⟩

instance g_small : z.G.Light z.primes :=
  ⟨(z.u.light_mod z.primes).mono (z.ur.trans z.rG).le⟩

abbrev roof : Roof z.G :=
  ⟨z.h, z.r, ⟨z.gaps.1.trans z.ur, z.gaps.2.2.2.2⟩, z.bar,
    ⟨z.gaps.2.2.1,z.gaps.2.2.2.1⟩, z.primes, z.primes, id⟩

abbrev Has (p : HPrime) := p ∈ z.primes

theorem on_u : Much 2 1 z.u.v ∧ Much z.u.v 1 z.bar := by
  exact ⟨by simpa only [Scale.v_bot] using (Scale.lt_def.mp z.gaps.1), z.gaps.2.1⟩

theorem on_r :
    Grow z.r.v z.r.v 1 ∧ z.r.Mod z.bar := ⟨Scale.le_def.mp le_rfl,z.gaps.2.2.2.1⟩

theorem on_h :
    Much z.h.v 1 z.G.v ∧ z.r < z.h := z.gaps.2.2.2.2.symm

theorem on_G :
    Much 2 1 z.G.v ∧ z.h < z.G ∧ z.G ≤ z.sharp := by
  exact ⟨by simpa only [Scale.v_bot] using
    (Scale.lt_def.mp ((z.gaps.1.trans z.ur).trans z.rG)), z.gaps.2.2.2.2.2, z.sharp_ge⟩

theorem on_sharp :
    Much 2 1 z.sharp.v ∧ z.G ≤ z.sharp := by
  exact ⟨by simpa only [Scale.v_bot] using
    (Scale.lt_def.mp (((z.gaps.1.trans z.ur).trans z.rG).trans_le z.sharp_ge)), z.sharp_ge⟩

theorem on_n : ((n z : (fixed Real)) > 0) ∧ Much z.sharp.v ((z.T : (fixed Real))^4) (z.n : (fixed Real)) := by
  refine ⟨lt_of_le_of_ne ?_ (Much.nonzero z.bounds.2).symm, z.bounds.2⟩
  obtain ⟨j,a,h⟩ := exists_rep_hy z.n
  exact (ple (pz j) (phnat (α := ℝ) h)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)

theorem on_p (p : HPrime) : z.Has p → z.u.Mod p.log := z.log_mod _

theorem n_pos : 0 < z.n := by
  apply (hnatCast_lt (α := ℝ)).mp
  rw [hnatCast_zero]
  exact z.on_n.1

end Settings

structure Fits (a : Ambient) (s : Settings) : Prop where
  log_dg : s.u.Mod (hlog a.k.dg)
  rd : s.u.Mod a.k.rd
  kit : s.u.Mod (a.k.kitCost a.kit)
  ram (p : HPrime) : a.k.Ram p → s.Has p

structure Params extends Ambient, Settings where
  fits : Fits toAmbient toSettings

namespace Params

variable (z : Params)

abbrev mat := z.k.mat z.L z.L

def ent : (fixed Real) := z.k.dg * (hcard z.L) * z.n

def area : (fixed Real) := z.ent * z.n

end Params

theorem Settings.lge (z : Settings) : 1 ≤ (hcard z.L : (fixed Real)) := by

  obtain ⟨j,a,h⟩ := exists_rep_hy z.L
  apply (ple (po j) (phnat (α := ℝ) (rep_hcard h))).mpr
  filter_upwards [(rep_finite h).mp z.finite.out, (tr_nonempty _ _ h).mp z.nonempty] with i hf hn
  exact_mod_cast Nat.card_pos

end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Guards
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth


theorem gaps_mid {G H : Scale} (h : G < H) :
    Much (G.mid H).v 1 H.v ∧ Much G.v 1 (G.mid H).v :=
  (Scale.mid_gap h).symm

namespace Params
variable (z : Params)

theorem bar_below : BelowHorizon z.bar :=
  fun e => z.r.below (Grow.change e z.gaps.2.2.2.1)
theorem start_gap : z.u < Scale.of z.bar z.bar_below :=
  lt_of_not_ge fun h => z.gaps.2.1 (Scale.of_le.mp h)
def basic := z.u.mid (Scale.of z.bar z.bar_below)
def bigger := z.basic.mid (Scale.of z.bar z.bar_below)

def d := bif z.roomy then z.bigger else z.basic

private theorem bar_gap {G : Scale} (h : G < Scale.of z.bar z.bar_below) :
    Much G.v 1 z.bar :=
  fun e => h (Scale.of_le.mpr e)

theorem gaps_basic :
    z.u < z.basic ∧ Much z.basic.v 1 z.bar :=
  ⟨(Scale.mid_gap z.start_gap).1, z.bar_gap (Scale.mid_gap z.start_gap).2⟩

theorem gaps_bigger :
    z.basic < z.bigger ∧ Much z.bigger.v 1 z.bar := by
  have h : z.basic < Scale.of z.bar z.bar_below := (Scale.mid_gap z.start_gap).2
  exact ⟨(Scale.mid_gap h).1, z.bar_gap (Scale.mid_gap h).2⟩

theorem basic_le : z.basic ≤ z.d := by
  unfold d
  cases z.roomy
  · exact le_rfl
  · exact z.gaps_bigger.1.le

def floorWide := (z.u.mid z.basic).v

def slotCap := (z.u.mid (z.u.mid z.basic)).v


theorem gaps_d :
    z.u < z.d ∧ Much z.d.v 1 z.bar := by
  unfold d
  cases z.roomy
  · exact z.gaps_basic
  · exact ⟨z.gaps_basic.1.trans z.gaps_bigger.1,z.gaps_bigger.2⟩

theorem gaps_floorWide :
    1 < z.floorWide ∧ Much z.u.v 1 z.floorWide ∧ Much z.floorWide 1 z.d.v := by
  have w := Scale.mid_gap z.gaps_basic.1
  have h : z.u.mid z.basic < z.basic := w.2
  exact ⟨one_lt_two.trans_le (z.u.mid z.basic).two_le, w.1, h.trans_le z.basic_le⟩

theorem gaps_slotCap :
    1 < z.slotCap ∧ Much z.u.v 1 z.slotCap ∧ Much z.slotCap 1 z.floorWide := by
  have h : z.u < z.u.mid z.basic := z.gaps_floorWide.2.1
  exact ⟨one_lt_two.trans_le (z.u.mid (z.u.mid z.basic)).two_le, Scale.mid_gap h⟩

def Live (s : Slot) :=
  s.b ≤ z.slotCap ∧ s.a⁻¹ ≤ z.slotCap ∧ s.t ≤ z.slotCap

theorem b_le (s : Slot) : s.I.b ≤ 2 * s.a := s.b_le

private theorem bound_lt {G H : Scale} {x : Hy ℝ} (h : G.Mod x) (e : G < H) : x < H.v := by
  have k := Much.abs_lt (Grow.trans_much h (Scale.lt_def.mp e))
  rw [abs_of_pos H.v_pos] at k
  exact (le_abs_self x).trans_lt k

theorem live {s : Slot} (hs : s.Mod z.u) : z.Live s := by
  have e : z.u < z.u.mid (z.u.mid z.basic) := z.gaps_slotCap.2.1
  have h2 : z.u.Mod 2 := by
    rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]
    exact z.u.mod_one.add z.u.mod_one
  exact ⟨s.b_le.trans (bound_lt (h2.mul hs.1) e).le, (bound_lt hs.2.1 e).le,
    (bound_lt hs.2.2 e).le⟩

variable {z}

theorem Live.mono {s t : Slot} (hs : z.Live s) (e : t ≤ s) : z.Live t := by
  obtain ⟨u,v⟩ := (Slot.le_def ..).mp e
  obtain ⟨a,b⟩ := HB.subset.mp u
  exact ⟨b.trans hs.1,(inv_anti₀ s.a_pos a).trans hs.2.1,v.trans hs.2.2⟩


private theorem cap_mod (z : Params) : z.d.Mod z.slotCap := by
  have g : z.u.mid (z.u.mid z.basic) < z.u.mid z.basic := z.gaps_slotCap.2.2
  have h : z.u.mid z.basic < z.d := z.gaps_floorWide.2.2
  exact Scale.le_def.mp (g.trans h).le

theorem Live.mod {s : Slot} (hs : z.Live s) : s.Mod z.d :=
  ⟨z.cap_mod.of_between s.a_pos.le (s.lt.le.trans hs.1),
    z.cap_mod.of_between (inv_pos.mpr s.a_pos).le hs.2.1,
    z.cap_mod.of_between s.t_pos.le hs.2.2⟩

def Width (z : Params) (x : (fixed Real)) := 0 ≤ x ∧ z.d.Mod x

def Wide (z : Params) (x : (fixed Real)) :=
  z.Width x ∧ z.floorWide ≤ x

theorem Live.mu {s : Slot} (hs : z.Live s) : z.Width s.mu :=
  ⟨s.mu_pos.le, hs.mod.2.2.mul (z.d.mod_one.of_between s.ell_pos.le s.ell_lt.le)⟩
theorem Live.lt {s : Slot} (hs : z.Live s) : s.mu < z.floorWide := by
  have h : z.slotCap < z.floorWide :=
    Scale.v_strictMono (show z.u.mid (z.u.mid z.basic) < z.u.mid z.basic from z.gaps_slotCap.2.2)
  exact (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans_lt (hs.2.2.trans_lt h)

theorem Wide.width {x} (hw : z.Wide x) : z.Width x := hw.1

theorem width_zero (z : Params) : z.Width 0 := ⟨le_rfl,z.d.mod_zero⟩

def Dyad (z : Params) (s : Slot) :=
  ∃ k : (fixed Nat), s.m z.n = 2 ^ k

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
