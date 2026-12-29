import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

open scoped Classical

namespace CosetIntegral
noncomputable section

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V] [Module ℂ V]
variable {S : Set (AddSubgroup W)} {L K U : AddSubgroup W} {s : Finset W}

private def Reps (L K : AddSubgroup W) (s : Finset W) : Prop :=
  (∀ y ∈ s, y ∈ L) ∧ (∀ x ∈ L, ∃! y : W, y ∈ s ∧ x - y ∈ K)

private def Good (S : Set (AddSubgroup W)) : Prop :=
  ∀ L ∈ S, ∀ M ∈ S, L ⊓ M ∈ S ∧ ∃ s : Finset W, Reps L (L ⊓ M) s

private def box (L : AddSubgroup W) (a : W) (v : V) : W → V :=
  fun x => if x - a ∈ L then v else 0

private def C (S : Set (AddSubgroup W)) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Submodule.span ℂ {f : W → V | ∃ L ∈ S, ∃ (a : W) (v : V), f = box L a v}

private def D (S : Set (AddSubgroup W)) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Submodule.span ℂ {h : W → V | ∃ (f : C S V) (a : W), h = fun x => f.val (x + a) - f.val x}

private theorem box_mem (hL : L ∈ S) (a : W) (v : V) : box L a v ∈ C S V :=
  Submodule.subset_span ⟨L, hL, a, v, rfl⟩

private theorem box_add (L : AddSubgroup W) (a : W) (v w : V) :
    box L a (v + w) = box L a v + box L a w := by
  funext x
  by_cases h : x - a ∈ L <;> simp [box, h]

private theorem box_sub (L : AddSubgroup W) (a : W) (v w : V) :
    box L a (v - w) = box L a v - box L a w := by
  funext x
  by_cases h : x - a ∈ L <;> simp [box, h]

private theorem box_smul (L : AddSubgroup W) (a : W) (r : ℂ) (v : V) :
    box L a (r • v) = r • box L a v := by
  funext x
  by_cases h : x - a ∈ L <;> simp [box, h]

private theorem box_zero (L : AddSubgroup W) (a : W) :
    box L a (0 : V) = 0 := by
  funext x
  simp [box]

private theorem card_ne (hs : Reps L K s) : (s.card : ℂ) ≠ 0 := by
  obtain ⟨y,⟨hy,_⟩,_⟩ := hs.2 0 L.zero_mem
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y, hy⟩).ne'

private theorem refine_box (hKL : K ≤ L) (hs : Reps L K s) (a : W) (v : V) :
    box L a v = ∑ y ∈ s, box K (a + y) v := by
  funext x
  rw [Finset.sum_apply]
  simp only [box, ← sub_sub]
  by_cases hx : x - a ∈ L
  · obtain ⟨y, ⟨hy, hyK⟩, hu⟩ := hs.2 _ hx
    rw [if_pos hx, Finset.sum_eq_single_of_mem y hy, if_pos hyK]
    intro z hz hne
    exact if_neg (fun e => hne (hu z ⟨hz,e⟩))
  · rw [if_neg hx]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    apply if_neg
    intro e
    apply hx
    simpa only [sub_add_cancel] using L.add_mem (hKL e) (hs.1 y hy)

-- At a fixed subgroup K the total on the quotient is unambiguous. No
-- measure or topology on V is needed, since all supports here are finite.
private def Mass (K : AddSubgroup W) (f : W → V) (v : V) : Prop :=
  ∃ p : (W ⧸ K) → V, Function.HasFiniteSupport p ∧
    (∀ x : W, f x = p (x : W ⧸ K)) ∧ (∑ᶠ x, p x) = v

variable {f g : W → V} {v w : V}

private theorem Mass.unique (hf : Mass K f v) (hg : Mass K f w) : v = w := by
  obtain ⟨p,_,hp,rfl⟩ := hf
  obtain ⟨q,_,hq,rfl⟩ := hg
  have e : p = q := by
    funext y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (hp x).symm.trans (hq x)
  rw [e]

private theorem mass_zero (K : AddSubgroup W) : Mass K (0 : W → V) 0 := by
  refine ⟨0, Function.hasFiniteSupport_fun_zero, fun _ => rfl, ?_⟩
  simp

private theorem Mass.add (hf : Mass K f v) (hg : Mass K g w) : Mass K (f + g) (v + w) := by
  obtain ⟨p,hp,e,rfl⟩ := hf
  obtain ⟨q,hq,d,rfl⟩ := hg
  refine ⟨p + q, hp.add hq, ?_, finsum_add_distrib hp hq⟩
  intro x
  simp only [Pi.add_apply, e, d]

private theorem Mass.scale (hf : Mass K f v) (r : ℂ) : Mass K (r • f) (r • v) := by
  obtain ⟨p,hp,e,rfl⟩ := hf
  refine ⟨fun x => r • p x, ?_, ?_, (smul_finsum' r hp).symm⟩
  · exact hp.fun_comp (g := fun x : V => r • x) (smul_zero r)
  · intro x
    simp only [Pi.smul_apply, e]

private theorem Mass.diff (hf : Mass K f v) (a : W) :
    Mass K (fun x => f (x + a) - f x) 0 := by
  obtain ⟨p,hp,e,_⟩ := hf
  let u := Equiv.addRight (a : W ⧸ K)
  have hq : Function.HasFiniteSupport (fun x => p (u x)) := hp.fun_comp_of_injective u.injective
  refine ⟨fun x => p (u x) - p x, hq.sub hp, ?_, ?_⟩
  · intro x
    exact congrArg₂ (fun x y : V => x - y) (e (x + a)) (e x)
  · rw [finsum_sub_distrib hq hp, finsum_comp_equiv u, sub_self]

private theorem mass_single (K : AddSubgroup W) (a : W) (v : V) : Mass K (box K a v) v := by
  let p := fun x : W ⧸ K => if x = (a : W ⧸ K) then v else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · apply (Set.finite_singleton (a : W ⧸ K)).subset
    intro x hx
    change p x ≠ 0 at hx
    by_contra h
    exact hx (if_neg h)
  · intro x
    simp only [p, box, QuotientAddGroup.eq_iff_sub_mem]
  · rw [finsum_eq_single p (a : W ⧸ K) (fun _ h => if_neg h)]
    simp [p]

private theorem mass_sum (K : AddSubgroup W) (a : W) (v : V) (s : Finset W) :
    Mass K (∑ y ∈ s, box K (a + y) v) ((s.card : ℂ) • v) := by
  induction s using Finset.induction_on with
  | empty => simpa using (mass_zero (V := V) K)
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul, add_comm ((s.card : ℂ) • v)]
    exact (mass_single K (a + y) v).add ih

private theorem mass_box (hKL : K ≤ L) (hs : Reps L K s) (a : W) (v : V) :
    Mass K (box L a v) ((s.card : ℂ) • v) := by
  rw [refine_box hKL hs]
  exact mass_sum K a v s

-- A finite combination of boxes descends to every sufficiently fine quotient.
private theorem small_C (hU : U ∈ S) (hS : Good S) (hf : f ∈ C S V) :
    ∃ L ∈ S, ∀ K ∈ S, K ≤ L → ∃ v, Mass K f v := by
  unfold C at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L,hL,a,v,rfl⟩ := hx
    refine ⟨L, hL, ?_⟩
    intro K hK hKL
    obtain ⟨s,hs⟩ := (hS L hL K hK).2
    rw [inf_eq_right.mpr hKL] at hs
    exact ⟨_, mass_box hKL hs a v⟩
  | zero => exact ⟨U, hU, fun K _ _ => ⟨0, mass_zero K⟩⟩
  | add x y _ _ ix iy =>
    obtain ⟨L,hL,hx⟩ := ix
    obtain ⟨M,hM,hy⟩ := iy
    refine ⟨L ⊓ M, (hS L hL M hM).1, ?_⟩
    intro K hK hKM
    obtain ⟨v,hv⟩ := hx K hK (hKM.trans inf_le_left)
    obtain ⟨w,hw⟩ := hy K hK (hKM.trans inf_le_right)
    exact ⟨v + w, hv.add hw⟩
  | smul r x _ ix =>
    obtain ⟨L,hL,hx⟩ := ix
    refine ⟨L,hL,?_⟩
    intro K hK hKL
    obtain ⟨v,hv⟩ := hx K hK hKL
    exact ⟨_,hv.scale r⟩

private theorem small_D (hU : U ∈ S) (hS : Good S) (hf : f ∈ D S V) :
    ∃ L ∈ S, ∀ K ∈ S, K ≤ L → Mass K f 0 := by
  unfold D at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,a,rfl⟩ := hx
    obtain ⟨L,hL,hu⟩ := small_C hU hS u.property
    refine ⟨L,hL,?_⟩
    intro K hK hKL
    obtain ⟨v,hv⟩ := hu K hK hKL
    exact hv.diff a
  | zero => exact ⟨U,hU,fun K _ _ => mass_zero K⟩
  | add x y _ _ ix iy =>
    obtain ⟨L,hL,hx⟩ := ix
    obtain ⟨M,hM,hy⟩ := iy
    refine ⟨L ⊓ M, (hS L hL M hM).1, ?_⟩
    intro K hK hKM
    simpa only [add_zero] using
      (hx K hK (hKM.trans inf_le_left)).add (hy K hK (hKM.trans inf_le_right))
  | smul r x _ ix =>
    obtain ⟨L,hL,hx⟩ := ix
    refine ⟨L,hL,?_⟩
    intro K hK hKL
    simpa only [smul_zero] using (hx K hK hKL).scale r

private theorem unique_value (hU : U ∈ S) (hS : Good S)
    (hv : f - box U 0 v ∈ D S V) (hw : f - box U 0 w ∈ D S V) : v = w := by
  have hd := (D S V).sub_mem hw hv
  rw [sub_sub_sub_cancel_left, ← box_sub] at hd
  obtain ⟨L,hL,he⟩ := small_D hU hS hd
  obtain ⟨hk,s,hs⟩ := hS U hU L hL
  have h := (mass_box inf_le_left hs 0 (v - w)).unique (he _ hk inf_le_right)
  apply sub_eq_zero.mp
  simpa only [inv_smul_smul₀ (card_ne hs), smul_zero] using
    congrArg (fun x : V => (s.card : ℂ)⁻¹ • x) h

-- All the small boxes in a partition represent the same class.
private theorem balance (hK : K ∈ S) (hKL : K ≤ L) (hs : Reps L K s) (a : W) (v : V) :
    box L a v - (s.card : ℂ) • box K 0 v ∈ D S V := by
  rw [refine_box hKL hs, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.subset_span
  refine ⟨⟨box K 0 v, box_mem hK 0 v⟩, -(a + y), ?_⟩
  funext x
  simp [box, sub_eq_add_neg]

private theorem exists_value (hU : U ∈ S) (hS : Good S) (hf : f ∈ C S V) :
    ∃ v, f - box U 0 v ∈ D S V := by
  unfold C at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L,hL,a,v,rfl⟩ := hx
    obtain ⟨hK,s,hs⟩ := hS L hL U hU
    obtain ⟨t,ht⟩ := (hS U hU L hL).2
    rw [inf_comm U L] at ht
    let w := (t.card : ℂ)⁻¹ • ((s.card : ℂ) • v)
    have hw : (t.card : ℂ) • w = (s.card : ℂ) • v := smul_inv_smul₀ (card_ne ht) _
    have hd := (D S V).sub_mem (balance hK inf_le_left hs a v)
      (balance hK inf_le_right ht 0 w)
    rw [← box_smul, ← box_smul, hw, sub_sub_sub_cancel_right] at hd
    exact ⟨w,hd⟩
  | zero =>
    refine ⟨0, ?_⟩
    rw [box_zero, sub_zero]
    exact (D S V).zero_mem
  | add x y _ _ ix iy =>
    obtain ⟨v,hv⟩ := ix
    obtain ⟨w,hw⟩ := iy
    refine ⟨v + w, ?_⟩
    rw [box_add, ← sub_add_sub_comm]
    exact (D S V).add_mem hv hw
  | smul r x _ ix =>
    obtain ⟨v,hv⟩ := ix
    refine ⟨r • v, ?_⟩
    rw [box_smul, ← smul_sub]
    exact (D S V).smul_mem r hv

private def push (g : W ≃+ W) (T : V ≃ₗ[ℂ] V) (f : W → V) : W → V :=
  fun x => T (f (g.symm x))

private theorem push_box (g : W ≃+ W) (T : V ≃ₗ[ℂ] V) (L : AddSubgroup W) (a : W) (v : V) :
    push g T (box L a v) = box (L.map g.toAddMonoidHom) (g a) (T v) := by
  funext x
  simp only [push, box, AddSubgroup.mem_map_equiv, map_sub, g.symm_apply_apply]
  by_cases h : g.symm x - a ∈ L <;> simp [h]

private theorem push_sub (g : W ≃+ W) (T : V ≃ₗ[ℂ] V) (f h : W → V) :
    push g T (f - h) = push g T f - push g T h := by
  funext x
  simp [push]

private theorem push_C (g : W ≃+ W) (T : V ≃ₗ[ℂ] V)
    (hg : ∀ L ∈ S, L.map g.toAddMonoidHom ∈ S) (hf : f ∈ C S V) :
    push g T f ∈ C S V := by
  unfold C at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L,hL,a,v,rfl⟩ := hx
    rw [push_box]
    exact box_mem (hg _ hL) _ _
  | zero =>
    have h : push g T 0 = 0 := by funext x; simp [push]
    rw [h]
    exact (C S V).zero_mem
  | add x y _ _ ix iy =>
    have h : push g T (x + y) = push g T x + push g T y := by funext z; simp [push]
    rw [h]
    exact (C S V).add_mem ix iy
  | smul r x _ ix =>
    have h : push g T (r • x) = r • push g T x := by funext z; simp [push]
    rw [h]
    exact (C S V).smul_mem r ix

private theorem push_D (g : W ≃+ W) (T : V ≃ₗ[ℂ] V)
    (hg : ∀ L ∈ S, L.map g.toAddMonoidHom ∈ S) (hf : f ∈ D S V) :
    push g T f ∈ D S V := by
  unfold D at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,a,rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨⟨push g T u.val, push_C g T hg u.property⟩,g a,?_⟩
    funext z
    simp [push]
  | zero =>
    have h : push g T 0 = 0 := by funext x; simp [push]
    rw [h]
    exact (D S V).zero_mem
  | add x y _ _ ix iy =>
    have h : push g T (x + y) = push g T x + push g T y := by funext z; simp [push]
    rw [h]
    exact (D S V).add_mem ix iy
  | smul r x _ ix =>
    have h : push g T (r • x) = r • push g T x := by funext z; simp [push]
    rw [h]
    exact (D S V).smul_mem r ix

private theorem compare_boxes {M : AddSubgroup W} {t : Finset W}
    (hK : U ⊓ M ∈ S) (hs : Reps U (U ⊓ M) s) (ht : Reps M (U ⊓ M) t) (v : V) :
    (s.card : ℂ) • box M 0 v - box U 0 ((t.card : ℂ) • v) ∈ D S V := by
  have h₁ := (D S V).smul_mem (s.card : ℂ) (balance hK inf_le_right ht 0 v)
  have h₂ := (D S V).smul_mem (t.card : ℂ) (balance hK inf_le_left hs 0 v)
  rw [smul_sub, smul_comm (s.card : ℂ) (t.card : ℂ)] at h₁
  rw [smul_sub] at h₂
  have he := (D S V).sub_mem h₁ h₂
  rw [sub_sub_sub_cancel_right] at he
  rw [box_smul]
  exact he

private theorem build (V : Type*) [AddCommGroup V] [Module ℂ V]
    (hU : U ∈ S) (hS : Good S) :
    ∃ I : C S V →ₗ[ℂ] V, ∀ f : C S V, f.val - box U 0 (I f) ∈ D S V := by
  have h : ∀ f : C S V, ∃ v, f.val - box U 0 v ∈ D S V :=
    fun f => exists_value hU hS f.property
  let I := fun f : C S V => (h f).choose
  have hI : ∀ f : C S V, f.val - box U 0 (I f) ∈ D S V := fun f => (h f).choose_spec
  refine ⟨{ toFun := I, map_add' := ?_, map_smul' := ?_ }, hI⟩
  · intro f g
    apply unique_value hU hS (hI (f + g))
    change f.val + g.val - box U 0 (I f + I g) ∈ D S V
    rw [box_add, ← sub_add_sub_comm]
    exact (D S V).add_mem (hI f) (hI g)
  · intro r f
    apply unique_value hU hS (hI (r • f))
    change r • f.val - box U 0 (r • I f) ∈ D S V
    rw [box_smul, ← smul_sub]
    exact (D S V).smul_mem r (hI f)

private theorem main (V : Type*) [AddCommGroup V] [Module ℂ V] (hU : U ∈ S) (hS : Good S) :
    ∃! I : C S V →ₗ[ℂ] V,
      Function.Surjective I ∧
      (∀ (v : V) (f : C S V), f.val = box U 0 v → I f = v) ∧
      (∀ f : C S V, (I f = 0 ↔ f.val ∈ D S V)) ∧
      ∀ (g : W ≃+ W) (T : V ≃ₗ[ℂ] V),
        (∀ L ∈ S, L.map g.toAddMonoidHom ∈ S) →
        let M := U.map g.toAddMonoidHom
        ∀ (s t : Finset W), Reps U (U ⊓ M) s → Reps M (U ⊓ M) t →
          ∀ f : C S V, ∃ h : C S V, h.val = (fun x => T (f.val (g.symm x))) ∧
            (s.card : ℂ) • I h = (t.card : ℂ) • T (I f) := by
  obtain ⟨I,hI⟩ := build V hU hS
  have norm : ∀ (v : V) (f : C S V), f.val = box U 0 v → I f = v := by
    intro v f he
    apply unique_value hU hS (hI f)
    rw [he, sub_self]
    exact (D S V).zero_mem
  refine ⟨I, ⟨?_,norm,?_,?_⟩,?_⟩
  · intro v
    exact ⟨⟨_, box_mem hU 0 v⟩, norm v _ rfl⟩
  · intro f
    constructor
    · intro hf
      simpa only [hf, box_zero, sub_zero] using hI f
    · intro hf
      apply unique_value hU hS (hI f)
      rwa [box_zero, sub_zero]
  · intro g T hg M s t hs ht f
    let h : C S V := ⟨push g T f.val, push_C g T hg f.property⟩
    refine ⟨h, rfl, ?_⟩
    rw [← map_smul]
    apply unique_value hU hS (hI ((s.card : ℂ) • h))
    have hd := push_D g T hg (hI f)
    rw [push_sub, push_box, map_zero] at hd
    have hex := (D S V).add_mem ((D S V).smul_mem (s.card : ℂ) hd)
      (compare_boxes (hS _ hU _ (hg _ hU)).1 hs ht (T (I f)))
    rw [smul_sub, sub_add_sub_cancel] at hex
    exact hex
  · intro J hJ
    apply LinearMap.ext
    intro f
    let b : C S V := ⟨box U 0 (I f), box_mem hU 0 (I f)⟩
    have hzero : J (f - b) = 0 := (hJ.2.2.1 _).mpr (hI f)
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.trans (hJ.2.1 _ b rfl)

end
end CosetIntegral

theorem Conjectures.LanglandsBridges.CosetCoinvariantModulus : (by
  classical
  exact
    ∀ (W V : Type*) [AddCommGroup W] [AddCommGroup V] [Module ℂ V]
      (S : Set (AddSubgroup W)) (U : AddSubgroup W),
      let reps := fun (L P : AddSubgroup W) (s : Finset W) =>
        (∀ y ∈ s, y ∈ L) ∧ (∀ x ∈ L, ∃! y : W, y ∈ s ∧ x - y ∈ P)
      U ∈ S →
      (∀ L ∈ S, ∀ M ∈ S,
        L ⊓ M ∈ S ∧ ∃ s : Finset W, reps L (L ⊓ M) s) →
      let box := fun (L : AddSubgroup W) (a : W) (v : V) (x : W) =>
        if x - a ∈ L then v else 0
      let C := Submodule.span ℂ
        {f : W → V | ∃ L ∈ S, ∃ (a : W) (v : V), f = box L a v}
      let D := Submodule.span ℂ
        {h : W → V | ∃ (f : C) (a : W), h = fun x => f.val (x + a) - f.val x}
      ∃! I : C →ₗ[ℂ] V,
        Function.Surjective I ∧
        (∀ (v : V) (f : C), f.val = box U 0 v → I f = v) ∧
        (∀ f : C, (I f = 0 ↔ f.val ∈ D)) ∧
        ∀ (g : W ≃+ W) (T : V ≃ₗ[ℂ] V),
          (∀ L ∈ S, L.map g.toAddMonoidHom ∈ S) →
          let M := U.map g.toAddMonoidHom
          ∀ (s t : Finset W), reps U (U ⊓ M) s → reps M (U ⊓ M) t →
            ∀ f : C, ∃ h : C,
              h.val = (fun x => T (f.val (g.symm x))) ∧
              (s.card : ℂ) • I h = (t.card : ℂ) • T (I f)) := by
  intro W V _ _ _ S U reps hU hS
  exact CosetIntegral.main V hU hS
