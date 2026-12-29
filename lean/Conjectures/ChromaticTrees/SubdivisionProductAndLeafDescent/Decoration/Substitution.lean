import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mark
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Reroot

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! The rooted product, its substitution on cut sums and its left inverse. -/
noncomputable section
namespace StanleyRed
open Polynomial
namespace RTree

theorem total_children (x : RTree) : total x.children + 1 = x.order := by
  rw [← order_node, node_children]

theorem total_add (s t : Multiset RTree) : total (s+t) = total s + total t := by
  simp [total]

/-- Replace each skeleton vertex by a copy of B, keeping its root as port. -/
def decorate (B : RTree) : RTree → RTree := fold (fun s => node (s + B.children))

theorem decorate_node (B : RTree) (s : Multiset RTree) :
    decorate B (node s) = node (s.map (decorate B) + B.children) :=
  fold_node _ _

@[simp] theorem decorate_single (B : RTree) : decorate B (node 0) = B := by
  simp [decorate_node]

@[simp] theorem decorate_graftR (B x y : RTree) :
    decorate B (graftR x y) = graftR (decorate B x) (decorate B y) := by
  conv_rhs => arg 1; rw [← node_children x, decorate_node]
  simp [graftR, decorate_node]

theorem graft_induction {motive : RTree → Prop} (h : motive (node 0))
    (k : ∀ x y, motive x → motive y → motive (graftR x y)) (x : RTree) : motive x := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => exact h
    | cons a s hs =>
      simpa [graftR] using k (node s) a
        (hs (fun y hy => ih _ (Multiset.mem_cons_of_mem hy))) (ih a (by simp))

theorem order_decorate (B x : RTree) : (decorate B x).order = B.order * x.order := by
  induction x using graft_induction with
  | h => simp
  | k x y hx hy => rw [decorate_graftR, order_graftR, hx, hy, order_graftR, Nat.mul_add]

theorem ReRoot.decorate {x y : RTree} (h : ReRoot x y) (B : RTree) :
    ReRoot (RTree.decorate B x) (RTree.decorate B y) := by
  induction h with
  | refl => exact .refl _
  | move => rw [decorate_graftR, decorate_graftR]; exact .move _ _
  | trans _ _ a b => exact a.trans b

end RTree

namespace Decoration
open RTree

def q (B : RTree) (j : ℕ) := closeP (B.L ^ j)
def theta (B : RTree) : R →ₐ[ℚ] R := MvPolynomial.aeval (q B)
def plug (B : RTree) : R[X] →+* R[X] := eval₂RingHom (C.comp (theta B).toRingHom) B.L

@[simp] theorem theta_p (B : RTree) (i : ℕ) : theta B (p i) = q B i :=
  MvPolynomial.aeval_X _ _
@[simp] theorem plug_C (B : RTree) (a : R) : plug B (C a) = C (theta B a) := eval₂_C _ _
@[simp] theorem plug_X (B : RTree) : plug B X = B.L := eval₂_X _ _

theorem closeP_plug (B : RTree) (f : R[X]) : closeP (plug B f) = theta B (closeP f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, plug_C, map_pow, plug_X, closeP_C_mul,
      closeP_C_mul_X_pow, map_mul, theta_p]
    rfl

@[simp] theorem L_single : (node 0).L = X := by simp [L_eq]

theorem plug_L (B x : RTree) : plug B x.L = (decorate B x).L := by
  induction x using graft_induction with
  | h => simp
  | k a t ha ht =>
    rw [L_graftR, map_mul, ha, D_eq, map_add, plug_C, ht, ← closeP_L,
      ← closeP_plug, ht, closeP_L, ← D_eq, decorate_graftR, L_graftR]

theorem decorate_U (B x : RTree) : (decorate B x).U = theta B x.U := by
  rw [← closeP_L, ← plug_L, closeP_plug, closeP_L]

/-- The projection keeps multiples of b and divides their indices by b. -/
def project (b : ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if b ∣ i then p (i/b) else 0

@[simp] theorem project_p (b i : ℕ) :
    project b (p i) = if b ∣ i then p (i/b) else 0 := MvPolynomial.aeval_X _ _

theorem closeP_congr {S : Type} [CommRing S] (φ : R →+* S) {f g : R[X]}
    (h : f.map φ = g.map φ) : φ (closeP f) = φ (closeP g) := by
  let n := max f.natDegree g.natDegree + 1
  rw [closeP_sum f (n := n) (by unfold n; omega),
      closeP_sum g (n := n) (by unfold n; omega), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ← coeff_map, ← coeff_map (p:=g), h]

theorem closeP_power {S : Type} [CommRing S] (φ : R →+* S) {f : R[X]} {m : ℕ}
    (h : f.map φ = X ^ m) : φ (closeP f) = φ (p m) := by
  have h' := closeP_congr φ (g := X ^ m) (by rw [h, Polynomial.map_pow, map_X])
  rwa [closeP_X_pow] at h'

theorem isolated_L {S : Type} [CommRing S] (φ : R →+* S) (x : RTree)
    (kill : ∀ i, 0 < i → i < x.order → φ (p i) = 0) :
    x.L.map φ = X ^ x.order := by
  induction x using graft_induction with
  | h => simp
  | k x y hx hy =>
    rw [order_graftR] at kill
    have hx' := hx fun i hi hil => kill i hi (by omega)
    have hy' := hy fun i hi hil => kill i hi (by omega)
    have hu : φ y.U = 0 := by
      rw [← closeP_L, closeP_power φ hy', kill _ y.order_pos (by have := x.order_pos; omega)]
    rw [L_graftR, Polynomial.map_mul, hx', D_eq, Polynomial.map_add, hy', map_C, hu,
      map_zero, add_zero, order_graftR, pow_add]

theorem project_L (b : ℕ) (x : RTree) (h : x.order ≤ b) :
    x.L.map (project b).toRingHom = X ^ x.order := by
  apply isolated_L
  intro i hi hix
  change project b (p i) = _
  rw [project_p, ite_eq_right (fun hd => (show i < b by omega).not_ge (Nat.le_of_dvd hi hd))]

@[simp] theorem project_q (B : RTree) (i : ℕ) :
    project B.order (q B i) = p i := by
  have hm : (B.L ^ i).map (project B.order).toRingHom = X ^ (B.order*i) := by
    rw [Polynomial.map_pow, project_L _ _ le_rfl, pow_mul]
  change (project B.order).toRingHom (closeP _) = _
  rw [closeP_power _ hm]
  change project B.order (p (B.order*i)) = _
  rw [project_p, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ B.order_pos]

theorem project_theta (B : RTree) (f : R) : project B.order (theta B f) = f := by
  have e : (project B.order).comp (theta B) = AlgHom.id ℚ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change project B.order (theta B (p i)) = p i
    rw [theta_p, project_q]
  exact DFunLike.congr_fun e f

theorem project_decorate (B x : RTree) : project B.order (decorate B x).U = x.U := by
  rw [decorate_U, project_theta]

/-- Only positive indices occur in the subalgebra test. -/
def AlgebraOf (B : RTree) : Subalgebra ℚ R :=
  Algebra.adjoin ℚ (Set.range fun i : ℕ => q B (i + 1))

theorem test_of_member (B : RTree) {u : R} (h : u ∈ AlgebraOf B) :
    theta B (project B.order u) = u := by
  unfold AlgebraOf at h
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    rw [project_q, theta_p]
  | algebraMap => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

open Cuts
open scoped Classical

theorem theta_U_mem (B x : RTree) : theta B x.U ∈ AlgebraOf B := by
  obtain ⟨G,hG⟩ := exists_model x
  rw [← hG.cut_U, cutU, map_sum]
  refine Subalgebra.sum_mem _ (fun s _ => ?_)
  rw [mon, map_prod]
  refine Subalgebra.prod_mem _ (fun c hc => ?_)
  obtain ⟨u,hu⟩ := mem_blocks.mp hc
  have hc' : 0 < c.card := Finset.card_pos.mpr ⟨u, by rw [← hu]; exact mem_block.mpr .rfl⟩
  rw [theta_p]
  exact Algebra.subset_adjoin (s:=Set.range fun i : ℕ => q B (i+1))
    ⟨c.card-1, congrArg (q B) (Nat.sub_add_cancel hc')⟩

theorem decorate_mem (B x : RTree) : (decorate B x).U ∈ AlgebraOf B := by
  rw [decorate_U]
  exact theta_U_mem B x

theorem decorated_U_iff (B x y : RTree) :
    (decorate B x).U = (decorate B y).U ↔ x.U = y.U := by
  constructor
  · intro h
    rw [← project_decorate B x, h, project_decorate]
  intro h
  rw [decorate_U, decorate_U, h]

end Decoration
end StanleyRed
