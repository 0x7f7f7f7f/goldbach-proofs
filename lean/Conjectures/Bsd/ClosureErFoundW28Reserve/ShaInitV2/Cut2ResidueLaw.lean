import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Sqrt
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Saturation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.ResidueLaw,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   W2's default chart records exact values. The original residue presentation
   allows any moderate lift. The latter is available in the ResidueLaw scope. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)

variable {G : Scale} {I : Obj.{0}}

namespace ExactResidue

theorem plot_iff {J : Probe} {x : J → G.R} :
    Plot x ↔ Plot (fun i => (x i).val) := by
  constructor
  · rintro ⟨w,hw,h⟩
    change ∀ i, G.Mod (w i) ∧ (x i).val = w i at h
    rw [show (fun i => (x i).val) = w from funext fun i => (h i).2]
    exact (plot_internal _).mpr hw
  · intro h
    exact ⟨_,h.internal,fun i => ⟨(x i).mod,rfl⟩⟩

theorem legal_val : Legal (fun x : G.R => x.val) :=
  legal_fun fun _ _ hx => plot_iff.mp hx

theorem legal_iff {f : I → G.R} :
    Legal f ↔ Legal (fun i => (f i).val) :=
  ⟨fun h => legal_fun fun _ _ hx => plot_iff.mp (h.map hx),
   fun h => legal_fun fun _ _ hx => plot_iff.mpr (h.map hx)⟩

instance exactAllLegal (G : Scale) : AllLegal G.R :=
  ⟨fun x _ => plot_iff.mpr (legal_auto x.val).plot⟩

theorem legal_binary {f : G.R → G.R → G.R} (g : ℝ → ℝ → ℝ)
    (e : ∀ x y, (f x y).val = hyMap₂ g x.val y.val) : Legal f := by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r y hy
  apply plot_iff.mpr
  simp only [e]
  exact Lift.plot_map₂ g (plot_iff.mp (hx.reindex r)) (plot_iff.mp hy)

theorem legal_add : Legal (fun x y : G.R => x+y) := legal_binary (· + ·) (fun _ _ => rfl)
theorem legal_sub : Legal (fun x y : G.R => x-y) := legal_binary (· - ·) (fun _ _ => rfl)
theorem legal_mul : Legal (fun x y : G.R => x*y) := legal_binary (· * ·) (fun _ _ => rfl)
theorem legal_max : Legal (fun x y : G.R => max x y) := legal_binary max (fun _ _ => rfl)
theorem legal_min : Legal (fun x y : G.R => min x y) := legal_binary min (fun _ _ => rfl)

theorem legal_sqrt : Legal (fun x : G.R => x.sqrt) := by
  apply legal_fun
  intro J x hx
  apply plot_iff.mpr
  simp only [W1.Scale.R.val_sqrt]
  exact Lift.plot_map Real.sqrt (plot_iff.mp hx)

theorem liftRes {f : I → G.R} [Testable I] (hf : Legal f) :
    ∃ g : Arr I HReal, (∀ i, G.Mod (g i)) ∧ f = fun i => G.res (g i) := by
  obtain ⟨g,hg⟩ := (legal_iff.mp hf).internal
  exact ⟨g,fun i => by rw [← congrFun hg i]; exact (f i).mod,
    funext fun i => by rw [← congrFun hg i, W1.Scale.res_val]⟩

end ExactResidue

namespace ResidueLaw

/-- The coefficient section need not be an internal family in this chart. -/
scoped instance (priority := 1100) law (G : Scale) :
    Law G.R (Space.witness (internalSpace Dyn.{0})) :=
  Law.present (fun x : Hy ℝ => fun y : G.R => G.Mod x ∧ y = G.res x)

theorem plot_iff {J : Probe} {x : J → G.R} :
    Plot x ↔ ∃ w : J → Hy ℝ, Plot w ∧ ∀ i, G.Mod (w i) ∧ x i = G.res (w i) :=
  plot_present (fun _ (a : Hy ℝ) (b : G.R) => G.Mod a ∧ b = G.res a) x

scoped instance (priority := 1100) allLegal (G : Scale) : AllLegal G.R :=
  ⟨fun x _ => plot_iff.mpr ⟨_,(legal_auto x.val).plot,fun _ => ⟨x.mod,(G.res_val x).symm⟩⟩⟩

theorem legal_res_of_mod {f : I → Hy ℝ} (hf : Legal f) (hm : ∀ i, G.Mod (f i)) :
    Legal (fun i => G.res (f i)) :=
  legal_fun fun _ _ hx => plot_iff.mpr ⟨_,hf.map hx,fun _ => ⟨hm _,rfl⟩⟩

theorem liftRes [ht : Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : Arr I HReal, (∀ i, G.Mod (g i)) ∧ f = fun i => G.res (g i) := by
  obtain ⟨w,hw,h⟩ := plot_iff.mp (hf.map (plot_id ⟨I,ht⟩))
  obtain ⟨g,rfl⟩ := hw.internal
  exact ⟨g,fun i => (h i).1,funext fun i => (h i).2⟩

theorem legal_of_approx {f : I → G.R} (g : I → Hy ℝ) (hg : Legal g)
    (h : ∀ i, G.EqMod (g i) (f i).val) : Legal f :=
  legal_fun fun _ r hr => plot_iff.mpr ⟨_,hg.map hr,fun i =>
    ⟨Growth.AlmostEq.bounded (h (r i)) (f (r i)).mod,(W1.Scale.res_eq (h (r i))).symm⟩⟩

theorem approxRes [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : Arr I HReal, ∀ i, G.EqMod (g i) (f i).val := by
  obtain ⟨g,h,rfl⟩ := liftRes hf
  exact ⟨g,fun i => W1.Scale.res_approx (h i)⟩

def res' (G : Scale) (x : Hy ℝ) (_h : G.Mod x) := G.res x

theorem legal_res' : Legal (res' G) :=
  legal_fun fun _ _ hx => plot_fun fun _ r h _ =>
    plot_iff.mpr ⟨_,hx.reindex r,fun i => ⟨h i,rfl⟩⟩

theorem legal_binary {f : G.R → G.R → G.R} (g : Hy ℝ → Hy ℝ → Hy ℝ) (lg : Legal g)
    (h : ∀ x y, G.Mod x → G.Mod y →
      G.Mod (g x y) ∧ G.res (g x y) = f (G.res x) (G.res y)) : Legal f := by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r y hy
  obtain ⟨a,ha,ea⟩ := plot_iff.mp (hx.reindex r)
  obtain ⟨b,hb,eb⟩ := plot_iff.mp hy
  refine plot_iff.mpr ⟨_,(lg.map ha).app hb, fun i => ?_⟩
  rw [(ea i).2, (eb i).2]
  exact (h _ _ (ea i).1 (eb i).1).imp id Eq.symm

theorem legal_add : Legal (fun x y : G.R => x+y) :=
  legal_binary (· + ·) (Lift.legal_map₂ (fun x y : ℝ => x+y))
    fun _ _ h k => ⟨h.add k, W1.Scale.res_add h k⟩

theorem legal_sub : Legal (fun x y : G.R => x-y) :=
  legal_binary (· - ·) (Lift.legal_map₂ (fun x y : ℝ => x-y))
    fun _ _ h k => ⟨h.sub k, W1.Scale.res_sub h k⟩

theorem legal_mul : Legal (fun x y : G.R => x*y) :=
  legal_binary (· * ·) (Lift.legal_map₂ (fun x y : ℝ => x*y))
    fun _ _ h k => ⟨h.mul k, W1.Scale.res_mul h k⟩

theorem legal_max : Legal (fun x y : G.R => max x y) :=
  legal_binary max (Lift.legal_map₂ (fun x y : ℝ => max x y))
    fun _ _ h k => ⟨h.max k, W1.Scale.res_max h k⟩

theorem legal_min : Legal (fun x y : G.R => min x y) :=
  legal_binary min (Lift.legal_map₂ (fun x y : ℝ => min x y))
    fun _ _ h k => ⟨h.min k, W1.Scale.res_min h k⟩

theorem legal_neg : Legal (fun x : G.R => -x) := by
  simp_rw [← zero_sub]
  exact legal_sub.app (legal_auto _)

theorem legal_abs : Legal (fun x : G.R => |x|) :=
  legal_fun fun _ _ hx => (legal_max.map hx).app (legal_neg.map hx)

theorem legal_pow (n : ℕ) : Legal (fun x : G.R => x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact legal_fun fun _ _ _ => (legal_auto _).plot
  | succ n ih =>
    simp only [pow_succ]
    exact legal_fun fun _ _ hx => (legal_mul.map (ih.map hx)).app hx

theorem legal_div_const (y : G.R) : Legal (fun x : G.R => x/y) := by
  simp_rw [div_eq_mul_inv]
  exact legal_fun fun _ _ hx => (legal_mul.map hx).app (legal_auto y⁻¹).plot

def invNZ (x : G.R) (_h : x ≠ 0) : G.R := x⁻¹

theorem legal_invNZ : Legal (invNZ (G:=G)) := by
  apply legal_fun
  intro J x hx
  apply plot_fun
  intro K r h _
  obtain ⟨a,ha,e⟩ := plot_iff.mp (hx.reindex r)
  refine plot_iff.mpr ⟨_,Lift.plot_map (fun t : ℝ => t⁻¹) ha, fun i => ?_⟩
  have hi : ¬ G.Tiny (a i) := by
    intro ht
    apply h i
    rw [(e i).2]
    apply W1.Scale.res_eq
    change G.Tiny (a i - (0 : G.R).val)
    rwa [W1.Scale.R.val_zero, sub_zero]
  change G.Mod (a i)⁻¹ ∧ (x (r i))⁻¹ = G.res (a i)⁻¹
  rw [(e i).2, W1.Scale.res_inv (e i).1 hi]
  exact ⟨ScaleExt.mod_inv_of_nontiny hi,rfl⟩

theorem legal_sqrt : Legal (fun x : G.R => x.sqrt) := by
  apply legal_fun
  intro J x hx
  obtain ⟨a,ha,e⟩ := plot_iff.mp hx
  refine plot_iff.mpr ⟨_,Lift.plot_map Real.sqrt ha,fun i => ?_⟩
  rw [(e i).2]
  exact ⟨(e i).1.sqrt,(W1.Scale.res_sqrt (e i).1).symm⟩

end ResidueLaw
end Conjectures.Bsd.ShaInitialV2.W2
