import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Packing

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Expansion by the actual cuts of a skeleton. Points of the skeleton
can be relabelled, allowing comparison in the same index sets. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open scoped Classical

variable {ι : Type} {K : Type} [AddCommMonoid K]

abbrev over (s : Multiset ι) (f : ι → K) := (s.map f).sum

theorem over_congr {s : Multiset ι} {f g : ι → K} (h : ∀ i ∈ s, f i = g i) :
    over s f = over s g := congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem over_zero {s : Multiset ι} {f : ι → K} (h : ∀ i ∈ s, f i = 0) :
    over s f = 0 := (over_congr h).trans Multiset.sum_map_zero

theorem over_filter (s : Multiset ι) (p : ι → Prop) [DecidablePred p] (f : ι → K)
    (h : ∀ i ∈ s, ¬p i → f i = 0) : over s f = over (s.filter p) f := by
  have hz : over (s.filter (fun i => ¬p i)) f = 0 := by
    apply over_zero
    intro i hi
    obtain ⟨h₁,h₂⟩ := Multiset.mem_filter.mp hi
    exact h _ h₁ h₂
  conv_lhs => rw [← Multiset.filter_add_not p s]
  unfold over at hz ⊢
  rw [Multiset.map_add, Multiset.sum_add,hz,add_zero]

theorem over_map {α : Type} (s : Multiset ι) (g : ι → α) (f : α → K) :
    over (s.map g) f = over s (fun a => f (g a)) := by rw [over, Multiset.map_map]; rfl

theorem over_bind {α : Type} (s : Multiset ι) (g : ι → Multiset α) (f : α → K) :
    over (s.bind g) f = over s (fun a => over (g a) f) := by
  rw [over, Multiset.map_bind, Multiset.sum_bind]

theorem over_hom {F T : Type} [AddCommMonoid T] [FunLike F K T] [AddMonoidHomClass F K T]
    (g : F) (s : Multiset ι) (f : ι → K) :
    g (over s f) = over s (fun i => g (f i)) := by
  rw [over, map_multiset_sum, Multiset.map_map]; rfl

theorem over_coeff (s : Multiset ι) (f : ι → R[X]) (j : ℕ) :
    (over s f).coeff j = over s (fun i => (f i).coeff j) := over_hom (lcoeff R j) _ _

def body (ρ : RTree → RTree) (s : Bag) : R[X] := (s.map fun r => (ρ r).L).prod

def sealed (ρ : RTree → RTree) (m : Multiset Bag) : R :=
  (m.map fun s => closeP (body ρ s)).prod

def weight (ρ : RTree → RTree) (a : State) := body ρ a.1 * C (sealed ρ a.2)

variable {ρ : RTree → RTree} {s t : Bag} {m : Multiset Bag} {b : ℕ}

@[simp] theorem body_zero (ρ : RTree → RTree) : body ρ 0 = 1 := by simp [body]
@[simp] theorem body_single (ρ : RTree → RTree) (a : RTree) : body ρ {a} = (ρ a).L := by
  simp [body]
theorem body_add (ρ : RTree → RTree) (s t : Bag) :
    body ρ (s+t) = body ρ s * body ρ t := by simp [body]
theorem body_cons (ρ : RTree → RTree) (a : RTree) (s : Bag) :
    body ρ (a ::ₘ s) = (ρ a).L * body ρ s := by simp [body]
theorem body_const (A : RTree) (s : Bag) : body (fun _ => A) s = A.L ^ s.card := by
  rw [body, Multiset.map_const', Multiset.prod_replicate]
@[simp] theorem sealed_zero (ρ : RTree → RTree) : sealed ρ 0 = 1 := by simp [sealed]
theorem sealed_cons (ρ : RTree → RTree) (s : Bag) (m : Multiset Bag) :
    sealed ρ (s ::ₘ m) = closeP (body ρ s) * sealed ρ m := by simp [sealed]
theorem sealed_add (ρ : RTree → RTree) (s t : Multiset Bag) :
    sealed ρ (s+t) = sealed ρ s * sealed ρ t := by simp [sealed]

namespace Pack

def realize (ρ : RTree → RTree) : Pack → RTree
  | atom A => ρ A
  | join P Q => graftR (P.realize ρ) (Q.realize ρ)

theorem realize_id (P : Pack) : P.realize id = P.flat := by
  induction P <;> simp_all [realize,flat]

theorem realize_ref (P : Pack) (B : RTree) :
    P.realize (fun _ => B) = decorate B P.shape := by
  induction P <;> simp_all [realize,shape]

theorem seal_close (ρ : RTree → RTree) (a : State) :
    closeP (weight ρ a) = sealed ρ (close a) := by
  rw [weight, mul_comm, closeP_C_mul, close, sealed_cons, mul_comm]

theorem weight_merge (ρ : RTree → RTree) (a c : State) :
    weight ρ (keep a c) + weight ρ (drop a c) =
      weight ρ a * (weight ρ c + C (closeP (weight ρ c))) := by
  rw [seal_close]
  simp only [weight, keep, drop, body_add, sealed_add, map_mul]
  ring

theorem realize_L (ρ : RTree → RTree) (P : Pack) :
    (P.realize ρ).L = over P.cuts (weight ρ) := by
  induction P with
  | atom A => simp [realize, cuts, over, weight]
  | join P Q hp hq =>
    rw [realize, L_graftR, D_eq, ← closeP_L, hp, hq, cuts, over_bind]
    simp only [over_bind, over, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, weight_merge, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_right, Multiset.sum_map_add, map_multiset_sum, Multiset.map_map,
      Function.comp_def]

theorem realize_U (ρ : RTree → RTree) (P : Pack) :
    (P.realize ρ).U = over P.cuts (fun a => sealed ρ (close a)) := by
  rw [← closeP_L, realize_L, over_hom]
  exact over_congr fun a _ => seal_close ρ a

end Pack
end StanleyRed.Decoration
