import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M01
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

-- === StanleyM3.Disjoint.Reflect ===
section
/-! A chord direction determines an affine reflection of the conic.
Centering at the common barycenter gives a determinant-minus-one
linear transformation. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

namespace Pencil
variable (P : Pencil)

def top (d : V) : ℚ :=
  det P.F.dir d * det P.G.dir d - P.q * (det P.H.dir d * det P.J.dir d)

def mid (x d : V) : ℚ := P.dif x x d

theorem second (x d : V) (c : ℚ) : P.dif x (x+c • d) d = P.mid x d + c * P.top d := by
  simp only [mid,dif,shift,out_cons,out_nil,val_add,top];ring

theorem mid_smul (x d : V) (c : ℚ) : P.mid x (c • d) = c * P.mid x d := by
  simp only [mid,dif,shift,det_scale];ring

theorem top_smul (d : V) (c : ℚ) : P.top (c • d) = c^2 * P.top d := by
  simp only [top,det_scale];ring

theorem change (x d : V) (c : ℚ) :
    P.eval (x+c • d) = P.eval x + c * P.dif x (x+c • d) d := by
  rw [eval,eval,shift_gap (a:=c) (x:=x) (u:=d) rfl,shift_gap (a:=c) (x:=x) (u:=d) rfl,dif]
  ring

theorem right (h : P.on x y u) (he : y=x+c • u) : P.eval y=0 := by
  rw [he,P.change,← he,h.1,h.2,mul_zero,zero_add]

def reflect (d x : V) := x + (-(P.mid x d / P.top d)) • d

theorem reflect_eq (ht : P.top d ≠ 0) (he : y=x+c • d)
    (hd : P.dif x y d = 0) : P.reflect d x = y := by
  rw [he,P.second] at hd
  rw [reflect,he,show -(P.mid x d / P.top d) = c by field_simp;linear_combination -hd]

theorem reflect_same (x d : V) (hc : c ≠ 0) : P.reflect (c • d) x = P.reflect d x := by
  rw [reflect,reflect,P.mid_smul,P.top_smul,smul_smul]
  by_cases ht : P.top d = 0
  · simp [ht]
  rw [show - (c * P.mid x d / (c^2 * P.top d))*c = -(P.mid x d/P.top d) by field_simp]

def step (d : V) : V →ₗ[ℚ] ℚ where
  toFun x := -(P.mid x d-P.mid 0 d)/P.top d
  map_add' := by
    intro x y
    simp only [mid,dif,shift,out_cons,out_nil,val,det_add,det_zero];ring
  map_smul' := by
    intro a x
    simp only [mid,dif,shift,out_cons,out_nil,val,det_scale,det_zero,
      RingHom.id_apply,smul_eq_mul];ring

theorem step_dir (hd : P.top d ≠ 0) : P.step d d = -2 := by
  change -(P.mid d d-P.mid 0 d)/P.top d = _
  have h : P.mid d d-P.mid 0 d = 2 * P.top d := by
    simp only [mid,dif,shift,out_cons,out_nil,val,det_zero,top];ring
  rw [h];field_simp

def turn (d : V) : V →ₗ[ℚ] V := LinearMap.id + (P.step d).smulRight d

theorem turn_apply (d x : V) : P.turn d x = x+(P.step d x) • d := rfl

theorem affine (d x : V) : P.reflect d x = P.turn d x + P.reflect d 0 := by
  rw [reflect,turn_apply,reflect,zero_add,add_assoc,← add_smul]
  rw [show P.step d x + -(P.mid 0 d / P.top d) = -(P.mid x d / P.top d) by
    change -(P.mid x d-P.mid 0 d)/P.top d + _ = _
    ring]

theorem turn_invol (hd : P.top d ≠ 0) : Function.Involutive (P.turn d) := by
  intro x
  rw [turn_apply,turn_apply,map_add,map_smul,smul_eq_mul,P.step_dir hd,add_assoc,
    ← add_smul,show P.step d x + (P.step d x + P.step d x * -2) = 0 by ring,zero_smul,add_zero]

theorem turn_det (hd : P.top d ≠ 0) (x y : V) : det (P.turn d x) (P.turn d y) = -det x y := by
  have h : det d y • x + det x d • y = det x y • d := by
    ext <;> simp [det] <;> ring
  have he := congrArg (P.step d) h
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,P.step_dir hd] at he
  simp only [turn_apply,det_add,add_det,det_scale,scale_det,det_self]
  linear_combination he

end Pencil

def center (A : Fin m → V) := (m:ℚ)⁻¹ • ∑ i, A i
def normed (A : Fin m → V) (i : Fin m) := A i - center A

structure Reflection (A B : Fin m → V) (d : V) (L : V →ₗ[ℚ] V) : Prop where
  det_neg : ∀ x y, det (L x) (L y) = -det x y
  invol : Function.Involutive L
  to_other : ∀ i, ∃ j, L (normed A i) = normed B j
  from_other : ∀ j, ∃ i, L (normed B j) = normed A i
  dir : ∀ i j, det d (B j-A i) = 0 → A i ≠ B j → L (normed A i) = normed B j

namespace Config
variable (g : Config A B D a)
include g

theorem pencil (i j : Fin m) : ∃ P : Pencil, P.top (D i j) ≠ 0 ∧
    ∀ k, P.on (A k) (B k) (D k k) := by
  by_cases he : i = j
  · subst j
    obtain ⟨j,hj,_⟩ := third g.size i i
    obtain ⟨q,hq,hp⟩ := g.conic hj.symm
    refine ⟨_,?_,hp⟩
    simpa only [Pencil.top,design,axis,line,det_self,zero_mul,zero_sub,neg_ne_zero]
      using mul_ne_zero hq (mul_ne_zero (g.clean i j i hj) (g.col i j i hj))
  obtain ⟨q,_,hp⟩ := g.conic he
  refine ⟨_,?_,hp⟩
  simpa only [Pencil.top,design,axis,line,det_self,zero_mul,mul_zero,sub_zero]
    using mul_ne_zero (g.clean i i j he) (g.col j j i (Ne.symm he))

theorem reflects {P : Pencil} (hp : ∀ k, P.on (A k) (B k) (D k k))
    (ht : P.top d ≠ 0) (hd : d ≠ 0) (he : det d (D i j) = 0) :
    P.reflect d (A i) = B j := by
  obtain ⟨c,hc,hv⟩ := parallel_nonzero hd (g.nz i j) he
  rw [← P.reflect_same (A i) d hc,← hv]
  have hn : P.top (D i j) ≠ 0 := by rw [hv,P.top_smul]; exact mul_ne_zero (pow_ne_zero _ hc) ht
  by_cases hij : i=j
  · subst j
    exact P.reflect_eq hn (g.gap i) (hp i).2
  have hm : B j=A i+(1:ℚ) • D i j := by rw [one_smul,g.node i j (g.off _ _ hij)];abel
  apply P.reflect_eq hn hm
  have h := P.right (hp j) (g.gap j)
  rw [hm,P.change,← hm,(hp i).1,zero_add,one_mul] at h
  exact h

theorem matching (hd : d ≠ 0) (hc : incidence d D) :
    ∃ p : Equiv.Perm (Fin m), ∀ i, det d (D i (p i)) = 0 := by
  obtain ⟨i,j,h⟩ := hc
  choose p hp using fun k => count_exists (F := D k) (d := d)
    (by rw [g.rows d hd k i];exact count_pos h)
  have hi : Function.Injective p := by
    intro u v he
    by_contra huv
    have hx := hp u
    rw [he] at hx
    exact g.col _ _ _ huv (trans hd hx (hp v))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩

theorem centers : center A = center B := by
  rw [center,center,g.moments.sum_eq (by have := g.size; omega) g.gap]

theorem mirror (i j : Fin m) : ∃ L, Reflection A B (D i j) L ∧
    ∀ k l, det (D i j) (D k l) = 0 → L (normed A k) = normed B l := by
  let d := D i j
  have hd := g.nz i j
  obtain ⟨P,ht,hp⟩ := g.pencil i j
  obtain ⟨p,hp'⟩ := g.matching hd ⟨i,j,det_self _⟩
  have hh : P.turn d (center A) + P.reflect d 0 = center B := by
    have he (k) := g.reflects hp ht hd (hp' k)
    have hu := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun k _ =>
      (P.affine d _).symm.trans (he k))
    simp only [Finset.sum_add_distrib,← map_sum,sum_const,card_univ,Fintype.card_fin] at hu
    rw [Equiv.sum_comp p B] at hu
    rw [center,center,map_smul,← hu,smul_add,← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by have := g.size; omega : m ≠ 0))]
  have hv (k l) (he : det d (D k l)=0) :
      P.turn d (normed A k) = normed B l := by
    rw [normed,normed,map_sub,← hh,← g.reflects hp ht hd he,P.affine,add_sub_add_right_eq_sub]
  refine ⟨P.turn d,⟨P.turn_det ht,P.turn_invol ht,fun k => ⟨p k,hv _ _ (hp' k)⟩,
    ?_,?_⟩,hv⟩
  · intro l
    obtain ⟨k,rfl⟩ := p.surjective l
    exact ⟨k,by rw [← hv _ _ (hp' _),P.turn_invol ht]⟩
  intro k l h he
  exact hv _ _ (by rw [g.node _ _ he]; exact h)
end Config

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Motion ===
section
/-! Trace of a rational symmetry. An integral lattice generated by a
finite orbit is preserved by the rotation and its inverse. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

def tr (L : V →ₗ[ℚ] V) := (L (1,0)).1 + (L (0,1)).2

theorem decomp (L : V →ₗ[ℚ] V) (x : V) : L x = x.1 • L (1,0) + x.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem trace_eq (hd : ∀ x y, det (L x) (L y) = det x y) (x : V) :
    L (L x) + x = tr L • L x := by
  have h := hd (1,0) (0,1)
  simp only [det,one_mul,zero_mul,sub_zero] at h
  rw [decomp L (L x),decomp L x,tr]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  · linear_combination -x.1 * h
  linear_combination -x.2 * h

def Preserves (L : V →ₗ[ℚ] V) (A : Fin m → V) :=
  ∃ p : Equiv.Perm (Fin m), ∀ i, L (A i) = A (p i)

theorem Preserves.at_point (h : Preserves L A) (i : Fin m) : ∃ j, L (A i) = A j := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,hp i⟩

theorem Preserves.comp (h : Preserves L A) (g : Preserves M A) : Preserves (L.comp M) A := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,hr⟩ := g
  exact ⟨r.trans p,fun i => by rw [LinearMap.comp_apply,hr,hp];rfl⟩

theorem orbit_integer (ha : Preserves L A) (hx : A i ≠ 0)
    (hd : ∀ x y, det (L x) (L y) = det x y) : ∃ n : ℤ, (n:ℚ) = tr L := by
  let S := Submodule.span ℤ (Set.range A)
  have hv (k) : A k ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hh : S ≠ ⊥ := (Submodule.ne_bot_iff S).mpr ⟨_,hv i,hx⟩
  have hg : IsIntegral ℤ (tr L) := by
    apply isIntegral_of_smul_mem_submodule S hh (Submodule.fg_span (Set.finite_range A))
    intro x h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      obtain ⟨p,hp⟩ := ha
      obtain ⟨u,rfl⟩ := p.surjective j
      rw [← hp,← trace_eq hd,hp,hp]
      exact S.add_mem (hv _) (hv _)
    | zero => rw [smul_zero];exact S.zero_mem
    | add x y _ _ h g => rw [smul_add];exact S.add_mem h g
    | smul a x _ ih => rw [smul_comm];exact S.smul_mem a ih
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hg
  exact ⟨n,by simpa using hn⟩

theorem preserves_of_maps (ha : Function.Injective A) (hl : Function.Injective L)
    (he : ∀ i, ∃ j, L (A i) = A j) : Preserves L A := by
  choose f hf using he
  have h : Function.Injective f := fun i j hij =>
    ha (hl (by rw [hf,hf,hij]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h),hf⟩

structure Motion (A B : Fin m → V) (L : V →ₗ[ℚ] V) : Prop where
  area : ∀ x y, det (L x) (L y) = det x y
  first : Preserves L A
  second : Preserves L B

theorem Motion.comp (h : Motion A B L) (g : Motion A B M) : Motion A B (L.comp M) :=
  ⟨fun x y => (h.area _ _).trans (g.area x y),h.first.comp g.first,h.second.comp g.second⟩

theorem normed_inj (ha : Function.Injective A) : Function.Injective (normed A) :=
  fun _ _ h => ha (sub_left_inj.mp h)

theorem compose (ha : Function.Injective A) (hb : Function.Injective B)
    (h : Reflection A B x L) (g : Reflection A B y M) :
    Motion (normed A) (normed B) (L.comp M) := by
  have hc := h.invol.injective.comp g.invol.injective
  refine ⟨fun u v => by rw [LinearMap.comp_apply,LinearMap.comp_apply,h.det_neg,g.det_neg,neg_neg],
    preserves_of_maps (normed_inj ha) hc ?_,preserves_of_maps (normed_inj hb) hc ?_⟩
  · intro i
    obtain ⟨j,hj⟩ := g.to_other i
    rw [LinearMap.comp_apply,hj]; exact h.from_other j
  intro i
  obtain ⟨j,hj⟩ := g.from_other i
  rw [LinearMap.comp_apply,hj]; exact h.to_other j

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Invariant ===
section
/-! The sum of squares of oriented areas is a positive quadratic
form invariant under every symmetry of the two centered lists. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

def bil (A B : Fin m → V) (x y : V) : ℚ :=
  (∑ i, det x (A i) * det y (A i)) + ∑ i, det x (B i) * det y (B i)

theorem bil_symm (A B : Fin m → V) (x y : V) : bil A B x y = bil A B y x := by
  simp only [bil,mul_comm]

theorem bil_add (A B : Fin m → V) (x y z : V) :
    bil A B x (y+z) = bil A B x y + bil A B x z := by
  simp only [bil,add_det,mul_add,sum_add_distrib];ring

theorem bil_scale (A B : Fin m → V) (x y : V) (c : ℚ) :
    bil A B x (c • y) = c * bil A B x y := by
  simp only [bil,scale_det,mul_add,mul_sum]
  simp only [mul_left_comm c]

theorem bil_neg (A B : Fin m → V) (x y : V) :
    bil A B (-x) (-y) = bil A B x y := by simp [bil]

theorem bil_self (A B : Fin m → V) (x y : V) (c : ℚ) :
    bil A B (x+c • y) (x+c • y) = bil A B x x + 2*c*bil A B x y + c^2*bil A B y y := by
  rw [bil_add,bil_scale,bil_symm _ _ _ x,bil_add,bil_scale,
    bil_symm _ _ (x + c • y) y,bil_add,bil_scale,bil_symm _ _ y x]
  ring

theorem bil_nonneg (A B : Fin m → V) (x : V) : 0 ≤ bil A B x x := add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem bil_pos (h : Wide A B) (hx : x ≠ 0) : 0 < bil A B x x := by
  have hh (C : Fin m → V) : 0 ≤ ∑ i, det x (C i) * det x (C i) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hp (C : Fin m → V) (i : Fin m) (hn : det x (C i) ≠ 0) :
      0 < ∑ j, det x (C j) * det x (C j) :=
    sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hn⟩
  by_contra hn
  exact h x hx 0 (fun i => by_contra fun he => hn (add_pos_of_pos_of_nonneg (hp A i he) (hh B)))
    (fun i => by_contra fun he => hn (add_pos_of_nonneg_of_pos (hh A) (hp B i he)))

theorem wide_norm (g : Config A B D a) : Wide (normed A) (normed B) := by
  intro d hd c hl hr
  apply g.wide d hd (c+det d (center A))
  · intro i
    simpa [normed,sub_eq_iff_eq_add] using hl i
  intro i
  rw [g.centers]
  simpa [normed,sub_eq_iff_eq_add] using hr i

theorem Motion.bil_eq (g : Motion A B L) (x y : V) :
    bil A B (L x) (L y) = bil A B x y := by
  have hh (C : Fin m → V) (hc : Preserves L C) :
      ∑ i, det (L x) (C i) * det (L y) (C i) = ∑ i, det x (C i) * det y (C i) := by
    obtain ⟨p,hp⟩ := hc
    rw [← Equiv.sum_comp p]
    exact sum_congr rfl fun i _ => by rw [← hp,g.area,g.area]
  rw [bil,bil,hh A g.first,hh B g.second]

theorem Motion.pair (g : Motion A B L) (x : V) :
    2*bil A B x (L x) = tr L * bil A B x x := by
  have he := congrArg (bil A B (L x)) (trace_eq g.area x)
  rw [bil_add,bil_scale,g.bil_eq,g.bil_eq,bil_symm _ _ (L x),← two_mul] at he
  exact he


theorem Motion.test (g : Motion A B L) (x : V) (c : ℚ) :
    bil A B (x+c • L x) (x+c • L x) = (1+c*tr L+c^2)*bil A B x x := by
  rw [bil_self,g.bil_eq]
  linear_combination c * (g.pair x)

theorem Motion.range (g : Motion A B L) (h : Wide A B) (hx : x ≠ 0) :
    -2 ≤ tr L ∧ tr L ≤ 2 := by
  have he (c : ℚ) : 0 ≤ 1 + c*tr L + c^2 :=
    nonneg_of_mul_nonneg_left (by rw [← g.test];exact bil_nonneg ..) (bil_pos h hx)
  constructor <;> linarith [he 1, he (-1)]

theorem Motion.vanish (g : Motion A B L) (h : Wide A B) (hc : 1+c*tr L+c^2=0) (x : V) :
    x+c • L x=0 := by
  by_contra hn
  have hp := bil_pos h hn
  rw [g.test,hc,zero_mul] at hp
  exact lt_irrefl _ hp

theorem Motion.half (g : Motion A B L) (h : Wide A B) (ht : tr L = -2) :
    ∀ x, L x = -x := by
  intro x
  have he := g.vanish h (c := 1) (by rw [ht];norm_num) x
  rw [one_smul] at he
  exact eq_neg_of_add_eq_zero_right he

theorem Motion.fixed (g : Motion A B L) (h : Wide A B) (ht : tr L = 2) :
    ∀ x, L x = x := by
  intro x
  have he := g.vanish h (c := -1) (by rw [ht];norm_num) x
  rw [neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he.symm

def HasHalf (A B : Fin m → V) := ∃ L : V →ₗ[ℚ] V, Motion A B L ∧ ∀ x, L x = -x

theorem Motion.odd (g : Motion A B L) (h : Wide A B) (hx : A i ≠ 0)
    (hno : ¬ HasHalf A B) (hneq : L (A i) ≠ A i) : tr L = -1 := by
  obtain ⟨n,hn⟩ := orbit_integer g.first hx g.area
  obtain ⟨hl,hr⟩ := g.range h hx
  have hn' : -2 ≤ n ∧ n ≤ 2 := by rw [← hn] at hl hr; exact_mod_cast And.intro hl hr
  have hd := trace_eq g.area
  rcases (show n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact (hno ⟨L,g,g.half h (by simpa using hn.symm)⟩).elim
  · simpa using hn.symm
  · exfalso
    refine hno ⟨_,g.comp g,fun x => ?_⟩
    have he := hd x
    rw [← hn,Int.cast_zero,zero_smul] at he
    exact eq_neg_of_add_eq_zero_left he
  · exfalso
    refine hno ⟨_,g.comp (g.comp g),fun x => ?_⟩
    have he := hd x
    have he' := hd (L x)
    rw [← hn,Int.cast_one,one_smul] at he he'
    change L (L (L x)) = _
    apply add_right_cancel (b := L x)
    rw [he']
    conv_rhs => rw [← he]
    abel
  exact (hneq (g.fixed h (by simpa using hn.symm) _)).elim

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Antipode ===
section
/-! In a finite rational orbit an absent half-turn leaves only trace
minus one for a nonidentity rotation. At most two distinct images
of a fixed nonzero vector can have any one trace. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

theorem perpendicular (h : Wide A B) (hx : x ≠ 0)
    (hy : bil A B x y=0) (hz : bil A B x z=0) : det y z=0 := by
  have he : det y z • x = det x z • y + det y x • z := by
    ext <;> simp [det] <;> ring
  have hh := congrArg (bil A B x) he
  rw [bil_add,bil_scale,bil_scale,bil_scale,hy,hz,mul_zero,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (bil_pos h hx).ne'

theorem orbit_pair (h : Wide A B) (hx : x ≠ 0)
    (g : Motion A B L) (g' : Motion A B M)
    (ht : tr L = tr M) (hne : L x ≠ M x) :
    L x + M x = tr L • x := by
  let t := -(tr L)/2
  have he (N : V →ₗ[ℚ] V) (p : Motion A B N) (ht' : tr L = tr N) :
      bil A B x (N x + t • x) = 0 ∧
      bil A B (N x + t • x) (N x + t • x) = (1+t*tr L+t^2)*bil A B x x := by
    have h₀ := p.pair x
    rw [← ht'] at h₀
    constructor
    · rw [bil_add,bil_scale];unfold t;linear_combination h₀/2
    rw [bil_self,p.bil_eq,bil_symm _ _ (N x) x]
    linear_combination t*h₀
  let y := L x + t • x
  let z := M x + t • x
  obtain ⟨hy,hy'⟩ := he _ g rfl
  obtain ⟨hz,hz'⟩ := he _ g' ht
  have hq : bil A B y y = bil A B z z := hy'.trans hz'.symm
  have hyz : y ≠ z := fun hv => hne (add_right_cancel hv)
  have hn : y ≠ 0 := by
    intro hv
    have h₁ := bil_pos h (show z ≠ 0 by intro hh;exact hyz (hv.trans hh.symm))
    rw [← hq,hv] at h₁
    simp [bil] at h₁
  obtain ⟨c,hc⟩ := parallel (v:=z) hn (perpendicular h hx hy hz)
  have hp := bil_pos h hn
  rw [hc,bil_scale,bil_symm _ _ (c • y) y,bil_scale] at hq
  have he' : c^2=1 := by
    apply mul_right_cancel₀ hp.ne'
    rwa [one_mul,pow_two,mul_assoc,eq_comm]
  have hm := (sq_eq_one_iff.mp he').resolve_left (fun h => hyz (by rw [hc,h,one_smul]))
  rw [hm,neg_one_smul] at hc
  have hv : y + z = 0 := by rw [hc,add_neg_cancel]
  unfold y z at hv
  rw [add_add_add_comm,← add_smul] at hv
  rw [eq_neg_of_add_eq_zero_left hv,← neg_smul,show -(t+t)=tr L by unfold t;ring]

def Antipodal (A : Fin m → V) := ∀ i, ∃ j, normed A j = -normed A i

namespace Config
variable (g : Config A B D a)
include g

theorem right_injective : Function.Injective B := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := third g.size i j
  apply g.clean k i j hn
  rw [g.node k i (g.off k i hk),g.node k j (g.off k j hk'),he,det_self]

theorem nonzero : ∃ i, normed A i ≠ 0 := by
  let i : Fin m := ⟨0,by have := g.size;omega⟩
  obtain ⟨j,hj,_⟩ := third g.size i i
  by_contra! he
  exact hj (normed_inj g.left_injective ((he j).trans (he i).symm))

theorem half_turn : HasHalf (normed A) (normed B) := by
  obtain ⟨i,hi⟩ := g.nonzero
  choose T hT ht using fun j => g.mirror i j
  let S (j) := (T i).comp (T j)
  have hs (j) : Motion (normed A) (normed B) (S j) :=
    compose g.left_injective g.right_injective (hT i) (hT j)
  have hp (j) := ht j i j (det_self _)
  have hu : Function.Injective (fun j => S j (normed A i)) := by
    intro j k he
    exact normed_inj g.right_injective ((hp j).symm.trans
      (((hT i).invol.injective he).trans (hp k)))
  have he : S i (normed A i) = normed A i := (hT i).invol _
  by_contra hn
  have htr (j : Fin m) (hj : j ≠ i) : tr (S j) = -1 :=
    (hs j).odd (wide_norm g) hi hn (fun h => hj (hu (h.trans he.symm)))
  obtain ⟨j,hj,_⟩ := third g.size i i
  obtain ⟨k,hk,hkj⟩ := third g.size i j
  have hpos : 0 < (univ \ ({i,j,k} : Finset (Fin m))).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have he' : ({i,j,k} : Finset (Fin m)).card = 3 := by
      simp [hj.symm,hk.symm,hkj.symm]
    have := g.size;omega
  obtain ⟨l,hl⟩ := card_pos.mp hpos
  obtain ⟨hl,hj',hk'⟩ : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa using hl
  have hm (l) (hl : l ≠ i) (hl' : l ≠ j) := orbit_pair (wide_norm g) hi (hs j) (hs l)
    ((htr j hj).trans (htr l hl).symm) (hu.ne hl'.symm)
  exact hk' (hu (add_left_cancel ((hm l hl hj').trans (hm k hk hkj).symm)))

theorem opposite : Antipodal A ∧ Antipodal B := by
  obtain ⟨L,hL,hh⟩ := g.half_turn
  constructor
  · intro i
    obtain ⟨j,hj⟩ := hL.first.at_point i
    exact ⟨j,hj.symm.trans (hh _)⟩
  intro i
  obtain ⟨j,hj⟩ := hL.second.at_point i
  exact ⟨j,hj.symm.trans (hh _)⟩

end Config

namespace Config
variable (g : Config A B D a)
include g

theorem center_free (i : Fin m) : normed A i ≠ 0 := by
  intro h
  have hh (j) : normed B j=0 := by
    obtain ⟨L,_,hL⟩ := g.mirror i j
    rw [← hL i j (det_self _),h,map_zero]
  obtain ⟨j,hj,_⟩ := third g.size i i
  exact hj (normed_inj g.right_injective ((hh j).trans (hh i).symm))

theorem opposite_neq (h : normed A j = -normed A i) : i ≠ j := by
  rintro rfl
  have he : (2:ℚ) • normed A i = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero,← h]
  exact g.center_free i ((smul_eq_zero.mp he).resolve_left (by norm_num))

theorem opposite_parallel {p q : Fin m}
    (hi : normed A p = -normed A i) (hj : normed B q = -normed B j) :
    det (D i j) (D p q) = 0 := by
  obtain ⟨L,_,hL⟩ := g.mirror i j
  obtain ⟨k,hk⟩ := g.direction i j p
  have he : normed B k=normed B q := by
    rw [← hL _ _ hk,hi,map_neg,hL i j (det_self _),hj]
  rwa [g.right_injective.eq_iff.mp (sub_left_inj.mp he)] at hk

end Config

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Multiplicity ===
section
/-! A repeated node has only one slot to spare on any line through
that node. Two distinct incident lines exhaust the available directions
and a chord joining them supplies a third one. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

def fiber (A : Fin m → V) (x d : V) :=
  univ.filter (fun i => det d (A i) = det d x)

def Pole (A : Fin m → V) (D : Fin m → Fin m → V) :=
  ∀ d : V, d ≠ 0 → ∀ i j, A i ≠ A j → det d (A j-A i)=0 →
    (fiber A (A i) d).card ≤ count d (D i)+1

theorem fork (g : Deck A A D) (i : Fin m) :
    ∃ j k, A i ≠ A j ∧ A i ≠ A k ∧ det (D i j) (D i k) ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, A i ≠ A j := by
    by_contra! h
    exact g.wide (1,0) (by simp) (det (1,0) (A i)) (fun j => by rw [h j])
      (fun j => by rw [h j])
  by_contra! hh
  have ht (k) : det (D i j) (A k) = det (D i j) (A i) := by
    by_cases he : A i=A k
    · rw [he]
    have h := hh j k hj he
    rwa [g.node i k he,det_sub,sub_eq_zero] at h
  exact g.wide (D i j) (g.nz i j) _ ht ht

theorem miss (g : Deck A A D) (h : Pole A D) (hj : A i ≠ A j)
    {p q : Fin m} (hp : A p=A i) (hq : A q=A i) (hpq : p ≠ q) :
    det (D i j) (D i p)=0 ∨ det (D i j) (D i q)=0 := by
  by_contra! hn
  let d := D i j
  let t := univ.filter (fun z => det d (D i z)=0)
  have hc : (fiber A (A i) d).card ≤ t.card + 1 :=
    h d (g.nz i j) i j hj (by rw [← g.node i j hj,det_self])
  have hs : insert p (insert q t) ⊆ fiber A (A i) d := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · rw [hp]
    rcases mem_insert.mp hz with rfl|hz
    · rw [hq]
    exact (g.movement (g.nz i j) (mem_filter.mp hz).2).symm
  have hh := card_le_card hs
  have h₁ : p ∉ t := fun h => hn.1 (mem_filter.mp h).2
  have h₂ : q ∉ t := fun h => hn.2 (mem_filter.mp h).2
  rw [card_insert_of_notMem (by simp [hpq,h₁]),card_insert_of_notMem h₂] at hh
  omega

theorem join_ne (g : Deck A A D) (hj : A i ≠ A j) (hk : A i ≠ A k)
    (he : det (D i j) (D i k) ≠ 0) :
    det (D i j) (D j k) ≠ 0 ∧ det (D i k) (D j k) ≠ 0 := by
  have hn : A j ≠ A k := by
    intro h
    exact he (by rw [g.node _ _ hj,g.node _ _ hk,h,det_self])
  have hh : D j k = D i k - D i j := by
    rw [g.node _ _ hn,g.node _ _ hk,g.node _ _ hj,sub_sub_sub_cancel_right]
  rw [hh,det_sub,det_sub,det_self,det_self,sub_zero,zero_sub,neg_ne_zero]
  exact ⟨he,mt det_flip.mp he⟩

theorem matched_injective (g : Deck A A D) (h : Pole A D) : Function.Injective A := by
  intro p q hpq
  by_contra hn
  obtain ⟨j,k,hj,hk,he⟩ := fork g p
  obtain ⟨u,hu⟩ := g.direction j k p
  obtain ⟨hj',hk'⟩ := join_ne g hj hk he
  have ne (l : Fin m) (hl : det (D p l) (D j k) ≠ 0) : det (D p l) (D p u) ≠ 0 :=
    fun e => hl (trans (g.nz p u) (det_flip.mp e) (det_flip.mp hu))
  have line (u : Fin m) (hu : A p ≠ A u) :
      det (D p u) (D p p)=0 ∨ det (D p u) (D p q)=0 :=
    miss g h hu rfl hpq.symm hn
  have ht : A p = A u := by
    by_contra hv
    rcases line u hv with h₁|h₁ <;> rcases line j hj with h₂|h₂ <;> rcases line k hk with h₃|h₃
    all_goals first
      | exact ne _ hj' (trans (g.nz _ _) (det_flip.mp h₂) (det_flip.mp h₁))
      | exact ne _ hk' (trans (g.nz _ _) (det_flip.mp h₃) (det_flip.mp h₁))
      | exact he (trans (g.nz _ _) (det_flip.mp h₂) (det_flip.mp h₃))
  obtain ⟨z,hz,huz⟩ : ∃ z, A z=A p ∧ u ≠ z := by
    by_cases hu : u=p
    · exact ⟨q,hpq.symm,hu ▸ hn⟩
    exact ⟨p,rfl,hu⟩
  have h₁ := (miss g h hj ht.symm hz huz).resolve_left (ne _ hj')
  have h₂ := (miss g h hk ht.symm hz huz).resolve_left (ne _ hk')
  exact he (trans (g.nz _ _) (det_flip.mp h₁) (det_flip.mp h₂))

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Moments.Labels ===
section
/-! Interpolation at the distinct labels of §2. The degree bound is
proved by extracting the leading coefficient, with no dimension count. -/
namespace StanleyM3.Moments
open Finset Polynomial Lagrange
open scoped Classical
variable {K : Type*} [Field K] {m d : ℕ} {b : Fin m → K} {P : K[X]}

/-- Barycentric weights, the reciprocals of the derivatives of the node polynomial. -/
def alpha (b : Fin m → K) (i : Fin m) : K := nodalWeight univ b i

theorem alpha_derivative (b : Fin m → K) (i : Fin m) :
    alpha b i = ((derivative (rootsPoly b)).eval (b i))⁻¹ :=
  nodalWeight_eq_eval_derivative_nodal (mem_univ i)

theorem alpha_prod (b : Fin m → K) (i : Fin m) :
    alpha b i = (∏ j ∈ univ.erase i, (b i - b j))⁻¹ := by
  rw [alpha,nodalWeight,prod_inv_distrib]

theorem alpha_ne (hb : Function.Injective b) (i : Fin m) : alpha b i ≠ 0 :=
  nodalWeight_ne_zero hb.injOn (mem_univ i)

theorem alpha_cancel (hb : Function.Injective b) (i : Fin m) :
    alpha b i * (∏ j ∈ univ.erase i, (b i - b j)) = 1 := by
  rw [alpha_prod,inv_mul_cancel₀]
  exact prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hb.ne (mem_erase.mp hj).1.symm)

theorem alpha_map {F : Type*} [Field F] (φ : K →+* F) (b : Fin m → K) (i : Fin m) :
    φ (alpha b i) = alpha (φ ∘ b) i := by
  simp only [alpha_prod,map_inv₀,map_prod,map_sub,Function.comp_apply]

theorem weighted_coeff (hb : Function.Injective b) (hP : P.natDegree < m) :
    ∑ i, alpha b i * P.eval (b i) = P.coeff (m-1) := by
  have hd : P.degree < ↑(univ : Finset (Fin m)).card := by
    rw [card_univ,Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP)
  have he := Lagrange.coeff_eq_sum hb.injOn hd
  rw [card_univ,Fintype.card_fin] at he
  rw [he]
  exact sum_congr rfl fun i _ => by rw [alpha_prod,mul_comm,div_eq_mul_inv]

theorem weighted_low (hb : Function.Injective b) (hP : P.natDegree + 1 < m) :
    ∑ i, alpha b i * P.eval (b i) = 0 := by
  rw [weighted_coeff hb (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem weighted_power (hb : Function.Injective b) {n : ℕ} (hn : n < m) :
    ∑ i, alpha b i * b i ^ n = if m-1 = n then 1 else 0 := by
  have he := weighted_coeff hb (P := X^n) (by rw [natDegree_X_pow]; exact hn)
  simpa only [eval_pow,eval_X,coeff_X_pow] using he

theorem poly_of_low_moments (hb : Function.Injective b) {v : Fin m → K}
    (h : ∀ n, n+d+1 < m → ∑ i, alpha b i * v i * b i ^ n = 0) :
    ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, P.eval (b i) = v i := by
  let P := interpolate univ b v
  have he (i : Fin m) : P.eval (b i) = v i :=
    eval_interpolate_at_node v hb.injOn (mem_univ i)
  refine ⟨P,?_,he⟩
  by_contra! hh
  have hp : P ≠ 0 := ne_zero_of_natDegree_gt (Nat.zero_le _ |>.trans_lt hh)
  have hd : P.natDegree < m := by
    rw [natDegree_lt_iff_degree_lt hp]
    simpa only [P,card_univ,Fintype.card_fin] using degree_interpolate_lt (s := univ) v hb.injOn
  let n := m-1-P.natDegree
  have hn : P.natDegree + n = m-1 := by unfold n; omega
  have hz : ∑ i, alpha b i * (P * X^n).eval (b i) = 0 := by
    simpa only [eval_mul,eval_pow,eval_X,he,← mul_assoc] using h n (by omega)
  rw [weighted_coeff hb (by rw [natDegree_mul_X_pow n hp,hn]; omega),← hn,coeff_mul_X_pow] at hz
  exact leadingCoeff_ne_zero.mpr hp hz

theorem low_moments_iff (hb : Function.Injective b) (u : Fin m → K) :
    (∀ n, n+d+1 < m → ∑ i, u i * b i ^ n = 0) ↔
      ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, u i = alpha b i * P.eval (b i) := by
  constructor
  · intro h
    have he (i : Fin m) : alpha b i * (u i / alpha b i) = u i :=
      mul_div_cancel₀ _ (alpha_ne hb i)
    obtain ⟨P,hP,hv⟩ := poly_of_low_moments hb (v := fun i => u i / alpha b i) (d := d)
      (fun n hn => by simp only [he]; exact h n hn)
    exact ⟨P,hP,fun i => by rw [hv,he]⟩
  rintro ⟨P,hP,hv⟩ n hn
  have he := weighted_low hb (P := P*X^n) (by
    have hp := @natDegree_mul_le K _ P (X^n)
    rw [natDegree_X_pow] at hp
    omega)
  simpa only [hv,eval_mul,eval_pow,eval_X,← mul_assoc] using he

end StanleyM3.Moments
end

-- === StanleyM3.Moments.Divided ===
section
/-! Divided differences are adjoint to differentiation of interpolants
for the weighted pairing. Both linear assertions in Lemma ratios follow. -/
namespace StanleyM3.Moments
open Finset Polynomial Lagrange
open scoped Classical
variable {K : Type*} [Field K] {m : ℕ} {b v d : Fin m → K}

/-- The diagonal term is zero. -/
def divided (b v : Fin m → K) (i : Fin m) : K :=
  ∑ j, (v i - v j) / (b i - b j)

/-- The operator adjoint to divided differences. -/
def paired (b d : Fin m → K) (i : Fin m) : K :=
  ∑ j, (d i + d j) / (b i - b j)

theorem divided_erase (b v : Fin m → K) (i : Fin m) :
    divided b v i = ∑ j ∈ univ.erase i, (v j - v i) / (b j - b i) := by
  rw [divided,Finset.sum_erase _ (by simp)]
  exact sum_congr rfl fun j _ => by rw [← neg_sub (v j),← neg_sub (b j),neg_div_neg_eq]

theorem paired_erase (b d : Fin m → K) (i : Fin m) :
    paired b d i = ∑ j ∈ univ.erase i, (d i + d j) / (b i - b j) := by
  rw [paired,Finset.sum_erase _ (by simp)]

theorem divided_paired (b v d : Fin m → K) :
    ∑ i, d i * divided b v i = ∑ i, v i * paired b d i := by
  let a := fun i j => v i * d j / (b i - b j)
  let c := fun i j => v i * d i / (b i - b j)
  have he (i j) : d i * ((v i - v j) / (b i - b j)) = c i j + a j i := by
    unfold c a
    rw [← neg_sub (b i) (b j),div_neg]
    simp only [div_eq_mul_inv]
    ring
  have he' (i j) : v i * ((d i + d j) / (b i - b j)) = c i j + a i j := by
    unfold c a
    rw [← mul_div_assoc,mul_add,add_div]
  simp only [divided,paired,mul_sum,he,he',sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j i)]

theorem interpolation_formula (hb : Function.Injective b)
    {P : K[X]} (hP : P.degree < m) (hd : ∀ i, d i = alpha b i * P.eval (b i)) :
    P = ∑ j, C (d j) * nodal (univ.erase j) b := by
  have hp : P.degree < ↑(univ : Finset (Fin m)).card := by simpa using hP
  rw [eq_interpolate hb.injOn hp,interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
  refine sum_congr rfl fun j _ => ?_
  rw [hd j,alpha,map_mul,← nodal_erase_eq_nodal_div (mem_univ j),mul_right_comm]

theorem paired_derivative (hb : Function.Injective b) {P : K[X]}
    (hP : P.degree < m) (hd : ∀ i, d i = alpha b i * P.eval (b i)) (i : Fin m) :
    paired b d i = alpha b i * (derivative P).eval (b i) := by
  rw [interpolation_formula hb hP hd,map_sum,eval_finsetSum]
  simp only [derivative_C_mul,eval_mul,eval_C]
  rw [← add_sum_erase _ _ (mem_univ i),derivative_nodal,eval_finsetSum,
    mul_sum,← sum_add_distrib,mul_sum,paired_erase]
  refine sum_congr rfl fun j hj => ?_
  have hji := (mem_erase.mp hj).1
  rw [eval_nodal_derivative_eval_node_eq (mem_erase.mpr ⟨hji.symm,mem_univ i⟩),
    show (univ.erase j).erase i = (univ.erase i).erase j from Finset.erase_right_comm]
  have he : alpha b i * (nodal ((univ.erase i).erase j) b).eval (b i) = (b i - b j)⁻¹ := by
    have hn := sub_ne_zero.mpr (hb.ne hji.symm)
    rw [eval_nodal,← one_div,eq_div_iff hn,mul_assoc,
      Finset.prod_erase_mul _ _ hj,alpha_cancel hb]
  rw [div_eq_mul_inv,← he]
  ring

variable [CharZero K]

theorem paired_kernel (hb : Function.Injective b) (hd : ∀ i, paired b d i = 0) :
    ∃ γ : K, ∀ i, d i = γ * alpha b i := by
  let P := interpolate univ b (fun i => d i / alpha b i)
  have hP : P.degree < m := by
    simpa only [P,card_univ,Fintype.card_fin] using
      degree_interpolate_lt (s := univ) (fun i => d i / alpha b i) hb.injOn
  have he (i : Fin m) : d i = alpha b i * P.eval (b i) := by
    rw [show P = _ from rfl,eval_interpolate_at_node _ hb.injOn (mem_univ i),
      mul_div_cancel₀ _ (alpha_ne hb i)]
  have hz : derivative P = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ hb.injOn
    · rw [card_univ,Fintype.card_fin]
      exact degree_derivative_le.trans_lt hP
    intro i _
    exact (mul_eq_zero.mp ((paired_derivative hb hP he i).symm.trans (hd i))).resolve_left
      (alpha_ne hb i)
  refine ⟨P.coeff 0,fun i => ?_⟩
  rw [he i,eq_C_of_derivative_eq_zero hz,eval_C,coeff_C_zero,mul_comm]

theorem divided_moment (hb : Function.Injective b) {c : K}
    (hv : ∀ i, divided b v i = c) {n : ℕ} (hn : n+2 < m) :
    ∑ i, alpha b i * v i * b i ^ n = 0 := by
  let d i := alpha b i * b i ^ (n+1)
  have hd : ∑ i, d i = 0 := by
    rw [show (∑ i, d i) = _ from weighted_power hb (show n+1 < m by omega),
      ite_eq_right (by omega)]
  have he := divided_paired b v d
  simp_rw [hv,← sum_mul,hd,zero_mul] at he
  have hP : (X^(n+1) : K[X]).degree < m := by
    rw [degree_X_pow]
    exact_mod_cast (show n+1 < m by omega)
  have hp (i : Fin m) : v i * paired b d i =
      ((n+1 : ℕ) : K) * (alpha b i * v i * b i ^ n) := by
    rw [paired_derivative hb hP (fun i => by rw [eval_pow,eval_X]),
      derivative_X_pow,Nat.add_sub_cancel,eval_mul,eval_pow,eval_X,eval_C]
    ring
  simp_rw [hp,← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- First assertion of the divided-differences lemma, in characteristic zero. -/
theorem divided_affine (hb : Function.Injective b) {c : K} (hv : ∀ i, divided b v i = c) :
    ∃ A β : K, ∀ i, v i = A + β * b i := by
  obtain ⟨P,hP,he⟩ := poly_of_low_moments hb (v := v) (d := 1)
    (fun n hn => divided_moment hb hv hn)
  refine ⟨P.coeff 0,P.coeff 1,fun i => ?_⟩
  rw [← he i,eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ]

end StanleyM3.Moments
end

-- === StanleyM3.Moments.Array ===
section
/-! Identical off-diagonal row and column multisets determine the means
and differences of the two lists. -/
namespace StanleyM3.Moments
open Finset
variable {K : Type*} [Field K] {m : ℕ} {b v w : Fin m → K}

def offRow {α : Type*} (M : Fin m → Fin m → α) (i : Fin m) : Multiset α :=
  (univ.erase i).val.map (M i)

def balanced {α : Type*} (M : Fin m → Fin m → α) : Prop :=
  ∃ s : Multiset α, ∀ i, offRow M i = s ∧ offRow (fun i j => M j i) i = s

def entry (b v w : Fin m → K) (i j : Fin m) : K :=
  (w j - v i) / (b j - b i)

def slope (b : Fin m → K) (i j : Fin m) : K :=
  (alpha b i + alpha b j) / (b j - b i)

theorem row_sums (h : balanced (entry b v w)) :
    ∃ c : K, ∀ i, (∑ j ∈ univ.erase i, entry b v w i j) = c ∧
      (∑ j ∈ univ.erase i, entry b v w j i) = c := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s.sum,fun i => ⟨congrArg Multiset.sum (hs i).1,congrArg Multiset.sum (hs i).2⟩⟩

theorem mean_difference (h : balanced (entry b v w)) :
    (∃ c, ∀ i, divided b (v + w) i = c) ∧ ∀ i, paired b (v - w) i = 0 := by
  obtain ⟨c,hc⟩ := row_sums h
  constructor
  · refine ⟨c+c,fun i => ?_⟩
    conv_rhs => lhs; rw [← (hc i).1]
    conv_rhs => rhs; rw [← (hc i).2]
    rw [divided_erase,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply,Pi.add_apply,entry,entry,← neg_sub (b j) (b i),div_neg,
      ← sub_eq_add_neg,← sub_div]
    congr 1
    ring
  intro i
  have he := sub_eq_zero.mpr ((hc i).1.trans (hc i).2.symm)
  rw [← sum_sub_distrib] at he
  refine Eq.trans ?_ he
  rw [paired_erase]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,entry,entry,← neg_sub (b i) (b j),div_neg,
    ← neg_div,← sub_div]
  congr 1
  ring

variable [CharZero K]

theorem matching_forms (hb : Function.Injective b) (h : balanced (entry b v w)) :
    ∃ A β γ : K, ∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i := by
  obtain ⟨⟨c,hc⟩,hd⟩ := mean_difference h
  obtain ⟨A,β,hp⟩ := divided_affine hb hc
  obtain ⟨γ,hm⟩ := paired_kernel hb hd
  refine ⟨A/2,β/2,γ/2,fun i => ?_⟩
  have he := hp i
  have hf := hm i
  rw [Pi.add_apply] at he
  rw [Pi.sub_apply] at hf
  constructor
  · linear_combination he / 2 + hf / 2
  linear_combination he / 2 - hf / 2

omit [CharZero K] in
theorem slopes_identical (hb : Function.Injective b) (h : balanced (entry b v w))
    {A β γ : K} (he : ∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i) (hg : γ ≠ 0) :
    ∃ s : Multiset K, ∀ i, offRow (slope b) i = s := by
  obtain ⟨s,hs⟩ := h
  let f := fun t => (β-t)/γ
  refine ⟨s.map f,fun i => ?_⟩
  rw [← (hs i).1,offRow,offRow,Multiset.map_map]
  refine Multiset.map_congr rfl fun j hj => ?_
  have hn : b j - b i ≠ 0 := sub_ne_zero.mpr (hb.ne (mem_erase.mp (mem_val.mp hj)).1)
  simp only [Function.comp_apply,f,entry,slope,(he i).1,(he j).2]
  field_simp
  ring

end StanleyM3.Moments
end

-- === StanleyM3.Moments.Ratios ===
section
/-! The two perturbed root lists live in K[T]. Equality of all their
intermediate coefficients yields the cubic moments of the weights. -/
namespace StanleyM3.Moments
open Finset Polynomial
variable {K : Type*} [Field K] {m : ℕ} {b v w : Fin m → K}

def plusList (b : Fin m → K) (i : Fin m) : K[X] := C (alpha b i) * X + C (b i)
def minusList (b : Fin m → K) (i : Fin m) : K[X] := C (-alpha b i) * X + C (b i)

theorem plusList_injective (hb : Function.Injective b) : Function.Injective (plusList b) := by
  intro i j hij
  apply hb
  simpa [plusList] using congrArg (eval 0) hij

theorem perturbed_diff (hb : Function.Injective b) {i j : Fin m} (hne : j ≠ i) :
    plusList b i - minusList b j = C (b i - b j) * (1 - C (slope b i j) * X) := by
  have he : (b i - b j) * slope b i j = -(alpha b i + alpha b j) := by
    rw [slope,← neg_sub (b j) (b i),neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr (hb.ne hne))]
  rw [mul_sub,mul_one,← mul_assoc,← map_mul,he,map_neg,map_add,map_sub,
    plusList,minusList,map_neg]
  ring

theorem perturbed_product (hb : Function.Injective b) (i : Fin m) :
    (rootsPoly (minusList b)).eval (plusList b i) =
      2 * X * ((offRow (slope b) i).map (fun u => 1 - C u * X)).prod := by
  rw [eval_rootsPoly,← Finset.mul_prod_erase _ _ (mem_univ i)]
  have he : plusList b i - minusList b i = 2 * X * C (alpha b i) := by
    rw [plusList,minusList,map_neg]
    ring
  rw [he,prod_congr rfl (fun j hj => perturbed_diff hb (mem_erase.mp hj).1),
    prod_mul_distrib,← map_prod,← mul_assoc,mul_assoc (2 * X),← map_mul,alpha_cancel hb,
    map_one,mul_one,offRow,Multiset.map_map]
  rfl

theorem perturbed_constant (hm : 0 < m) (hb : Function.Injective b)
    {s : Multiset K} (hs : ∀ i, offRow (slope b) i = s) :
    ∃ a : K[X], rootsPoly (minusList b) - rootsPoly (plusList b) = C a := by
  refine ⟨2 * X * (s.map fun u => 1 - C u * X).prod,?_⟩
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (plusList_injective hb)
  · intro i
    rw [eval_sub,rootsPoly_at,sub_zero,eval_C,perturbed_product hb,hs]
  rw [Fintype.card_fin,natDegree_C,max_lt_iff]
  exact ⟨rootsPoly_sub_degree hm _ _,hm⟩

theorem coeff_affine_pow (a b : K) {k n : ℕ} (hk : k ≤ n) :
    ((C a * X + C b)^n).coeff k = a^k * b^(n-k) * (n.choose k : K) := by
  have he (j : ℕ) :
      (C a * X)^j * C b^(n-j) * (n.choose j : K[X]) =
        C (a^j * b^(n-j) * (n.choose j : K)) * X^j := by
    rw [map_mul,map_mul,map_pow,map_pow,C_eq_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (Ne.symm hj)

variable [CharZero K]

theorem cubic_moments (hb : Function.Injective b)
    {s : Multiset K} (hs : ∀ i, offRow (slope b) i = s)
    {n : ℕ} (hn : n+3 < m) : ∑ i, alpha b i * (alpha b i)^2 * b i^n = 0 := by
  obtain ⟨a,ha⟩ := perturbed_constant (by omega) hb hs
  have he := congrArg (fun P : K[X] => P.coeff 3) (powers_of_constant ha hn)
  have h₃ : 3 ≤ n+3 := by omega
  simp only [power,finsetSum_coeff,minusList,plusList,coeff_affine_pow _ _ h₃,
    Nat.add_sub_cancel,← sum_mul] at he
  have hc : ((n+3).choose 3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h₃).ne'
  have hh := mul_right_cancel₀ hc he
  have hd (i : Fin m) : (-alpha b i)^3 * b i^n = -(alpha b i ^ 3 * b i^n) := by ring
  simp_rw [hd,Finset.sum_neg_distrib] at hh
  have hz : ∑ i, alpha b i ^ 3 * b i ^ n = 0 := by
    linear_combination -hh / 2
  exact Eq.trans (sum_congr rfl fun i _ => by ring) hz

/-- Divided differences, second assertion and quadratic consequence.
The first assertion is `divided_affine`. -/
theorem ratios (hb : Function.Injective b) (h : balanced (entry b v w)) :
    ∃ A β γ : K, (∀ i, v i = A + β * b i + γ * alpha b i ∧
      w i = A + β * b i - γ * alpha b i) ∧
      (γ ≠ 0 → ∃ q : K[X], q.natDegree ≤ 2 ∧ ∀ i, q.eval (b i) = (alpha b i)^2) := by
  obtain ⟨A,β,γ,he⟩ := matching_forms hb h
  refine ⟨A,β,γ,he,fun hg => ?_⟩
  obtain ⟨s,hs⟩ := slopes_identical hb h he hg
  exact poly_of_low_moments hb (v := fun i => (alpha b i)^2)
    (fun n hn => cubic_moments hb hs hn)

end StanleyM3.Moments
end

-- === StanleyM3.Moments.PolygonPowers ===
section
/-! ## Quadratic weights and perturbed moments

This algebraic proof avoids a choice of real ordering. In degree n ≤ m
the difference of the n-th powers of s bᵢ ± αᵢ is zero below m. At m
it depends only on the quadratic coefficient of q. Taking s to be a
slope gives a common entry and so kills this last difference too. -/
namespace StanleyM3.Moments
open Finset Polynomial
variable {K : Type*} [Field K] {m k n : ℕ} {b : Fin m → K} {q : K[X]}

theorem odd_moment (hb : Function.Injective b)
    (hq : q.natDegree ≤ 2) (he : ∀ i, q.eval (b i) = (alpha b i)^2)
    (hn : 2*k+1+n ≤ m) :
    ∑ i, alpha b i ^ (2*k+1) * b i ^ n =
      if 2*k+1+n = m then q.coeff 2 ^ k else 0 := by
  have hP : (q^k * X^n).natDegree ≤ k*2+n := by
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le k hq) ?_)
    rw [natDegree_X_pow]
  have hh := weighted_coeff hb (P := q^k * X^n) (by omega)
  have hl (i : Fin m) : alpha b i ^ (2*k+1) * b i ^ n =
      alpha b i * (q^k * X^n).eval (b i) := by
    rw [eval_mul,eval_pow,he i,eval_pow,eval_X,pow_succ,pow_mul]
    ring
  rw [sum_congr rfl (fun i _ => hl i),hh]
  split
  · rw [show m-1 = k*2+n by omega,coeff_mul_X_pow,coeff_pow_of_natDegree_le hq]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

def oddWeight (A : K) (k : ℕ) : K := if Even k then 0 else 2 * A^(k/2)

theorem oddWeight_even (A : K) (h : Even k) : oddWeight A k = 0 :=
  ite_eq_left h

theorem oddWeight_odd (A : K) (k : ℕ) : oddWeight A (2*k+1) = 2 * A^k := by
  rw [oddWeight,ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k,rfl⟩),show (2*k+1)/2 = k by omega]

theorem signed_moment (hb : Function.Injective b)
    (hq : q.natDegree ≤ 2) (he : ∀ i, q.eval (b i) = (alpha b i)^2)
    (hn : k+n ≤ m) :
    ∑ i, (alpha b i ^ k - (-alpha b i)^k) * b i ^ n =
      if k+n = m then oddWeight (q.coeff 2) k else 0 := by
  rcases Nat.even_or_odd k with hk|hk
  · simp [hk.neg_pow,oddWeight_even _ hk]
  obtain ⟨r,hr⟩ := hk
  subst k
  have hneg : Odd (2*r+1) := ⟨r,rfl⟩
  simp only [hneg.neg_pow,sub_neg_eq_add,← two_mul,mul_assoc,← mul_sum,oddWeight_odd]
  rw [odd_moment hb hq he hn]
  split <;> simp

/-- The final difference polynomial in the slope parameter. -/
def delta (m : ℕ) (A s : K) : K :=
  ∑ k ∈ range (m+1), oddWeight A k * s^(m-k) * (m.choose k : K)

theorem perturbed_power (hb : Function.Injective b)
    (hq : q.natDegree ≤ 2) (he : ∀ i, q.eval (b i) = (alpha b i)^2)
    (s : K) (hn : n ≤ m) :
    power (fun i => alpha b i + s * b i) n - power (fun i => -alpha b i + s * b i) n =
      if n = m then delta n (q.coeff 2) s else 0 := by
  simp only [power,add_pow,← sum_sub_distrib,← sub_mul,mul_pow]
  rw [Finset.sum_comm]
  have ht (k : ℕ) (hk : k ∈ range (n+1)) :
      ∑ i, (alpha b i ^ k - (-alpha b i)^k) * (s^(n-k) * b i^(n-k)) * (n.choose k : K) =
        (if n = m then oddWeight (q.coeff 2) k else 0) * s^(n-k) * (n.choose k : K) := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [← sum_mul]
    simp_rw [mul_comm (s^(n-k)),← mul_assoc,← sum_mul]
    rw [signed_moment hb hq he (by omega),Nat.add_sub_of_le hkn]
  rw [sum_congr rfl ht]
  split <;> simp [delta]

theorem delta_zero (hm : 0 < m) (s : K) : delta m 0 s = 2 * s^(m-1) * (m : K) := by
  rw [delta,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [oddWeight]
  intro j _ hj
  rcases Nat.even_or_odd j with he|⟨k,hk⟩
  · rw [oddWeight_even _ he,zero_mul,zero_mul]
  rw [hk,oddWeight_odd,zero_pow (by omega),mul_zero,zero_mul,zero_mul]

theorem mul_delta (m : ℕ) (t s : K) :
    t * delta m (t^2) s = (s+t)^m - (s-t)^m := by
  have hw (k : ℕ) : t * oddWeight (t^2) k = t^k - (-t)^k := by
    rcases Nat.even_or_odd k with he|⟨r,hk⟩
    · rw [oddWeight_even _ he,mul_zero,he.neg_pow,sub_self]
    have ho : Odd (2*r+1) := ⟨r,rfl⟩
    rw [hk,oddWeight_odd,ho.neg_pow,pow_succ t (2*r),pow_mul]
    ring
  rw [delta,mul_sum,add_comm s t,sub_eq_add_neg s t,add_comm s (-t),add_pow,add_pow,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← sub_mul,← sub_mul,← mul_assoc,← mul_assoc,hw]

variable [CharZero K]

theorem delta_slope (hb : Function.Injective b) (hq : q.natDegree ≤ 2)
    (he : ∀ i, q.eval (b i) = (alpha b i)^2) {i j : Fin m} (hij : i ≠ j) :
    delta m (q.coeff 2) (slope b i j) = 0 := by
  let s := slope b i j
  have heq : alpha b i + s * b i = -alpha b j + s * b j := by
    have hs : s * (b j - b i) = alpha b i + alpha b j :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hb.ne hij.symm))
    linear_combination -hs
  have hi : ∀ n < m, power (fun i => alpha b i + s*b i) n =
      power (fun i => -alpha b i + s*b i) n := by
    intro n hn
    exact sub_eq_zero.mp ((perturbed_power hb hq he s hn.le).trans (ite_eq_right hn.ne))
  have hl := perturbed_power hb hq he s (le_refl m)
  rw [ite_eq_left rfl,last_power_of_common hi (i := i) (k := j) heq,sub_self] at hl
  exact hl.symm

theorem quadratic_nonzero (hm : 3 ≤ m) (hb : Function.Injective b) (hq : q.natDegree ≤ 2)
    (he : ∀ i, q.eval (b i) = (alpha b i)^2) : q.coeff 2 ≠ 0 := by
  intro h
  have hs (i j : Fin m) (hij : i ≠ j) : alpha b i + alpha b j = 0 := by
    have hd := delta_slope hb hq he hij
    rw [h,delta_zero (by omega)] at hd
    have hz : slope b i j = 0 := by
      by_contra hn
      exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
        (Nat.cast_ne_zero.mpr (by omega))) hd
    exact (div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr (hb.ne hij.symm))
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have hij := hs i j (fun h => by have he : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
  have hik := hs i k (fun h => by have he : (0 : ℕ) = 2 := congrArg Fin.val h; omega)
  have hjk := hs j k (fun h => by have he : (1 : ℕ) = 2 := congrArg Fin.val h; omega)
  apply alpha_ne hb i
  linear_combination (hij + hik - hjk) / 2

end StanleyM3.Moments
end

-- === StanleyM3.Moments.PolygonRoots ===
section
/-! For a square root t of the leading coefficient, the off-diagonal
slopes s in any one row give all the nontrivial m-th roots of unity by
the map (s+t)/(s−t). -/
namespace StanleyM3.Moments
open Polynomial Finset
open scoped Classical
variable {K F : Type*} [Field K] [Field F] {m : ℕ}
variable {b : Fin m → K} {q : K[X]} {i j : Fin m} {t : K}

structure Quadratic (b : Fin m → K) (q : K[X]) : Prop where
  size : 3 ≤ m
  inj : Function.Injective b
  degree : q.natDegree ≤ 2
  values : ∀ i, q.eval (b i) = alpha b i ^ 2

theorem Quadratic.map (h : Quadratic b q) (φ : K →+* F) :
    Quadratic (φ ∘ b) (q.map φ) := by
  refine ⟨h.size,φ.injective.comp h.inj,natDegree_map_le.trans h.degree,fun i => ?_⟩
  rw [Function.comp_apply,eval_map,eval₂_at_apply,h.values,map_pow,alpha_map]

theorem Quadratic.eval_node (h : Quadratic b q) (i : Fin m) :
    alpha b i ^ 2 = q.coeff 0 + q.coeff 1 * b i + q.coeff 2 * b i ^ 2 := by
  rw [← h.values i,eval_eq_sum_range' (n := 3) (by have := h.degree; omega)]
  simp [Finset.sum_range_succ]

theorem slope_mul (hb : Function.Injective b) (hij : i ≠ j) :
    slope b i j * (b j - b i) = alpha b i + alpha b j :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr (hb.ne hij.symm))

theorem Quadratic.secant (h : Quadratic b q) (hij : i ≠ j) :
    slope b i j * (alpha b j - alpha b i) = q.coeff 2 * (b j + b i) + q.coeff 1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.inj.ne hij.symm))
  linear_combination (alpha b j - alpha b i) * (slope_mul h.inj hij) +
    (h.eval_node j) - (h.eval_node i)

def turn (b : Fin m → K) (t : K) (i j : Fin m) : K :=
  if i = j then 1 else (slope b i j + t) / (slope b i j - t)

variable [CharZero K]

theorem Quadratic.top_ne (h : Quadratic b q) : q.coeff 2 ≠ 0 :=
  quadratic_nonzero h.size h.inj h.degree h.values

theorem Quadratic.exact_degree (h : Quadratic b q) : q.natDegree = 2 :=
  le_antisymm h.degree (le_natDegree_of_ne_zero h.top_ne)

theorem Quadratic.root_ne (h : Quadratic b q) (ht : t^2 = q.coeff 2) : t ≠ 0 := by
  intro he
  apply h.top_ne
  rw [← ht,he,zero_pow (by decide)]

theorem Quadratic.slope_powers (h : Quadratic b q) (ht : t^2 = q.coeff 2) (hij : i ≠ j) :
    (slope b i j + t)^m = (slope b i j - t)^m := by
  rw [← sub_eq_zero,← mul_delta,ht,delta_slope h.inj h.degree h.values hij,mul_zero]

theorem Quadratic.slope_sq_ne (h : Quadratic b q) (hij : i ≠ j) :
    slope b i j ^ 2 ≠ q.coeff 2 := by
  intro hs
  have he := h.slope_powers hs hij
  have hn : slope b i j ≠ 0 := h.root_ne hs
  rw [sub_self,zero_pow (by have := h.size; omega),← two_mul] at he
  exact pow_ne_zero m (mul_ne_zero (by norm_num) hn) he

theorem Quadratic.den_ne (h : Quadratic b q) (ht : t^2 = q.coeff 2) (hij : i ≠ j) :
    slope b i j - t ≠ 0 := by
  intro he
  exact h.slope_sq_ne hij (by rw [sub_eq_zero.mp he,ht])

theorem Quadratic.slope_inj (h : Quadratic b q) (i : Fin m) :
    Set.InjOn (slope b i) {j | i ≠ j} := by
  intro j hj k hk he
  by_contra hne
  apply h.slope_sq_ne hj
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.inj.ne hne))
  have h₁ := slope_mul h.inj hj
  have h₂ := slope_mul h.inj hk
  have h₃ := h.secant hj
  have h₄ := h.secant hk
  rw [← he] at h₂ h₄
  linear_combination slope b i j * (h₁ - h₂) + h₃ - h₄

theorem Quadratic.turn_power (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i j : Fin m) :
    turn b t i j ^ m = 1 := by
  by_cases hij : i = j
  · rw [turn,ite_eq_left hij,one_pow]
  rw [turn,ite_eq_right hij,div_pow,h.slope_powers ht hij,
    div_self (pow_ne_zero _ (h.den_ne ht hij))]

theorem Quadratic.turn_eq_one (h : Quadratic b q) (ht : t^2 = q.coeff 2) :
    turn b t i j = 1 ↔ i = j := by
  by_cases hij : i = j
  · simp [turn,hij]
  rw [turn,ite_eq_right hij,div_eq_one_iff_eq (h.den_ne ht hij)]
  refine iff_of_false (fun he => h.root_ne ht ?_) hij
  linear_combination he / 2

theorem Quadratic.turn_inj (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i : Fin m) :
    Function.Injective (turn b t i) := by
  intro j k he
  by_cases hj : i = j
  · exact hj.symm.trans ((h.turn_eq_one ht).mp (he.symm.trans ((h.turn_eq_one ht).mpr hj)))
  by_cases hk : i = k
  · exact ((h.turn_eq_one ht).mp (he.trans ((h.turn_eq_one ht).mpr hk))).symm.trans hk
  rw [turn,turn,ite_eq_right hj,ite_eq_right hk,
    div_eq_div_iff (h.den_ne ht hj) (h.den_ne ht hk)] at he
  apply h.slope_inj i hj hk
  apply mul_left_cancel₀ (h.root_ne ht)
  linear_combination -he / 2

theorem Quadratic.turn_onto (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i : Fin m)
    {ζ : K} (hζ : ζ^m = 1) : ∃ j, turn b t i j = ζ := by
  have hm : 0 < m := by have := h.size; omega
  have he : univ.image (turn b t i) = nthRootsFinset m 1 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact (mem_nthRootsFinset hm _).mpr (h.turn_power ht i j)
    rw [card_image_of_injective _ (h.turn_inj ht i),card_univ,Fintype.card_fin,nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hmζ := (mem_nthRootsFinset hm _).mpr hζ
  rw [← he] at hmζ
  obtain ⟨j,_,h⟩ := mem_image.mp hmζ
  exact ⟨j,h⟩

end StanleyM3.Moments
end

-- === StanleyM3.Moments.PolygonOrbit ===
section
/-! Recovering a cyclic indexing from the slopes. A choice of square
root specifies the orientation of the indexing. -/
namespace StanleyM3.Moments
open Polynomial Finset
variable {K F : Type*} [Field K] [Field F] {m : ℕ} {b : Fin m → K}
variable {q : K[X]} {t ζ : K}

def axis (q : K[X]) : K := -(q.coeff 1) / (2 * q.coeff 2)
def mean (b : Fin m → K) : K := (∑ i, b i) / (m : K)
def vertex (b : Fin m → K) (q : K[X]) (t : K) (i : Fin m) : K :=
  b i - axis q + alpha b i / t

theorem axis_map (φ : K →+* F) (q : K[X]) : φ (axis q) = axis (q.map φ) := by
  simp only [axis,map_div₀,map_mul,map_ofNat,map_neg,coeff_map]

theorem mean_map (φ : K →+* F) (b : Fin m → K) : φ (mean b) = mean (φ ∘ b) := by
  simp only [mean,map_div₀,map_sum,map_natCast,Function.comp_apply]

variable [CharZero K]

theorem Quadratic.axis_eq (h : Quadratic b q) : 2 * q.coeff 2 * axis q = -(q.coeff 1) :=
  mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.top_ne)

theorem Quadratic.vertex_eq (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i : Fin m) :
    t * vertex b q t i = t * (b i - axis q) + alpha b i := by
  rw [vertex,mul_add,mul_div_cancel₀ _ (h.root_ne ht)]

theorem Quadratic.rotate (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i j : Fin m) :
    vertex b q t j = turn b t i j * vertex b q t i := by
  by_cases hij : i = j
  · rw [(h.turn_eq_one ht).mpr hij,one_mul,hij]
  rw [turn,ite_eq_right hij,div_mul_eq_mul_div,eq_div_iff (h.den_ne ht hij)]
  apply mul_left_cancel₀ (h.root_ne ht)
  linear_combination
    (slope b i j - t) * h.vertex_eq ht j - (slope b i j + t) * h.vertex_eq ht i +
    t * slope_mul h.inj hij + h.secant hij -
    (b i + b j - 2 * axis q) * ht + h.axis_eq

theorem Quadratic.orbit (h : Quadratic b q) (ht : t^2 = q.coeff 2) (hζ : IsPrimitiveRoot ζ m)
    (i : Fin m) : ∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m,
      vertex b q t (σ k) = ζ ^ k.val * vertex b q t i := by
  have hz (k : Fin m) : (ζ ^ k.val)^m = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  choose f hf using fun k => h.turn_onto ht i (hz k)
  have hi : Function.Injective f := by
    intro j k he
    exact Fin.ext (hζ.pow_inj j.isLt k.isLt ((hf j).symm.trans (he ▸ hf k)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun k => ?_⟩
  exact (h.rotate ht i (f k)).trans (congrArg (· * vertex b q t i) (hf k))

theorem Quadratic.mean_eq_axis (h : Quadratic b q) (ht : t^2 = q.coeff 2)
    (hζ : IsPrimitiveRoot ζ m) : mean b = axis q := by
  have hm := h.size
  obtain ⟨σ,hσ⟩ := h.orbit ht hζ ⟨0,by omega⟩
  have hs : ∑ i, vertex b q t i = 0 := by
    rw [← Equiv.sum_comp σ]
    simp_rw [hσ,← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k),hζ.geom_sum_eq_zero (by omega),zero_mul]
  have ha : ∑ i, alpha b i = 0 := by
    simpa only [pow_zero,mul_one,ite_eq_right (show m-1 ≠ 0 by omega)] using
      weighted_power h.inj (show 0 < m by omega)
  simp only [vertex,sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,ha,zero_mul, add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [mean,div_eq_iff (Nat.cast_ne_zero.mpr (by omega)),mul_comm]
  exact sub_eq_zero.mp hs

end StanleyM3.Moments
end

-- === StanleyM3.Moments.Weights ===
section
/-! Interpolation in the exponents of the shifted-power rows. The row at
zero is the derivative with respect to the exponent, hence the log row. -/
namespace StanleyM3.Moments
open Finset Polynomial

/-- Coefficient of the (j+1)st power after dividing a shifted row by b. -/
def weight (b j : ℕ) : ℚ :=
  (descPochhammer ℚ j).eval ((b : ℚ) - 1) / (j+1).factorial

theorem mul_weight (b j : ℕ) : (b : ℚ) * weight b j = b.choose (j+1) := by
  have hd := descPochhammer_eval_eq_descFactorial ℚ b (j+1)
  rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at hd
  rw [weight,← mul_div_assoc,hd,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem weight_log (j : ℕ) : weight 0 j = (-1 : ℚ)^j / (j+1) := by
  have hd (k : ℕ) : (descPochhammer ℚ k).eval (-1) =
      (-1 : ℚ)^k * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_eval,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      ring
  rw [weight,Nat.cast_zero,zero_sub,hd,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_div_mul_right]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem weight_vanish {j b : ℕ} (h : b < j) : weight (b+1) j = 0 := by
  rw [weight,Nat.cast_succ,add_sub_cancel_right,descPochhammer_eval_natCast_of_lt h,zero_div]

theorem weight_diagonal (j : ℕ) : weight (j+1) j ≠ 0 := by
  intro he
  have h := mul_weight (j+1) j
  simp [he] at h

theorem weight_interpolation {r : ℕ} {b : Fin r → ℕ} (hb : Function.Injective b)
    {v : ℕ → ℚ} (h : ∀ i, ∑ j ∈ range r, weight (b i) j * v j = 0) :
    ∀ j < r, v j = 0 := by
  let P := ∑ j ∈ range r, descPochhammer ℚ j * C (v j / (j+1).factorial)
  have he (a : ℕ) : P.eval ((a : ℚ)-1) = ∑ j ∈ range r, weight a j * v j := by
    simp only [P,eval_finsetSum,eval_mul,eval_C]
    exact sum_congr rfl fun j _ => by rw [weight,div_mul_eq_mul_div,mul_div_assoc]
  have hi : Function.Injective (fun i => (b i : ℚ) - 1) :=
    fun _ _ he => hb (Nat.cast_injective (sub_left_inj.mp he))
  intro j hj
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi
      (fun i => (he (b i)).trans (h i))
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := r-1) ?_) (by omega)
    intro k hk
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.le_sub_one_of_lt (mem_range.mp hk)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh := he (j+1)
    rw [hP,eval_zero,sum_eq_single_of_mem j (mem_range.mpr hj)] at hh
    · exact (mul_eq_zero.mp hh.symm).resolve_left (weight_diagonal j)
    intro k _ hne
    rcases lt_or_gt_of_ne hne with hk|hk
    · rw [ih k hk (hk.trans hj),mul_zero]
    rw [weight_vanish hk,zero_mul]

/-- Scalar interpolation separates vector-valued moments as well. In
particular the coefficient algebra need not be reduced. -/
theorem weight_injective {r : ℕ} {b : Fin r → ℕ} (hb : Function.Injective b)
    {A : Type*} [AddCommGroup A] [Module ℚ A] {v : ℕ → A}
    (h : ∀ i, ∑ j ∈ range r, weight (b i) j • v j = 0) :
    ∀ j < r, v j = 0 := by
  intro j hj
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun φ => ?_
  refine weight_interpolation hb (v := fun k => φ (v k)) ?_ j hj
  intro i
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg φ (h i)

end StanleyM3.Moments
end

-- === StanleyM3.Moments.Rows ===
section
/-! The row at zero is the finite logarithm, all other rows are genuine
powers of 1+x. The common truncation length only needs to kill x^N. -/
namespace StanleyM3.Moments
open Finset
variable {ι A : Type*} [Fintype ι] [CommRing A] {x y : ι → A}
variable {I : Ideal A} {k N : ℕ}

theorem power_nil (hx : ∀ i, x i ∈ I) (hI : I^N = ⊥) (hk : N ≤ k) : power x k = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h : x i ^ N = 0 := by
    have he := Ideal.pow_mem_pow (hx i) N
    rwa [hI,Ideal.mem_bot] at he
  exact pow_eq_zero_of_le hk h

theorem one_shift (a : A) (b : ℕ) :
    (1+a)^b = 1 + ∑ j ∈ range b, b.choose (j+1) • a^(j+1) := by
  rw [add_comm,add_pow,sum_range_succ']
  simp [nsmul_eq_mul,mul_comm,add_comm]

theorem shifted_power (x : ι → A) (b : ℕ) :
    power (fun i => 1 + x i) b =
      Fintype.card ι + ∑ j ∈ range b, b.choose (j+1) • power x (j+1) := by
  simp only [power,one_shift,sum_add_distrib,sum_const,card_univ,nsmul_one,smul_sum]
  rw [Finset.sum_comm]

variable [Algebra ℚ A]

def logTrunc (N : ℕ) (a : A) : A :=
  ∑ j ∈ range N, ((-1 : ℚ)^j / (j+1)) • a^(j+1)

/-- Nonnegative exponents encode an optional log row by b=0. -/
def row (N b : ℕ) (x : ι → A) : A :=
  if b = 0 then ∑ i, logTrunc N (x i) else power (fun i => 1 + x i) b

def linearRow (N b : ℕ) (x : ι → A) : A :=
  ∑ j ∈ range N, weight b j • power x (j+1)

theorem linearRow_zero (x : ι → A) (N : ℕ) : linearRow N 0 x = row N 0 x := by
  simp only [linearRow,row,ite_true,weight_log,power,logTrunc,smul_sum]
  rw [Finset.sum_comm]

theorem linearRow_mul (hx : ∀ i, x i ∈ I) (hI : I^N = ⊥) (b : ℕ) :
    (b : A) * linearRow N b x = power (fun i => 1 + x i) b - Fintype.card ι := by
  rw [shifted_power,add_sub_cancel_left,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℚ]
  simp only [linearRow,smul_sum,smul_smul,mul_weight,Nat.cast_smul_eq_nsmul]
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega),zero_smul]
  intro j _ hj
  rw [power_nil hx hI (by simp only [mem_range] at hj; omega),smul_zero]

theorem linearRow_eq (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    {b : ℕ} (h : row N b x = row N b y) : linearRow N b x = linearRow N b y := by
  rcases b.eq_zero_or_pos with rfl|hb
  · rw [linearRow_zero,linearRow_zero,h]
  apply (nat_unit A hb).mul_right_inj.mp
  rw [linearRow_mul hx hI,linearRow_mul hy hI]
  rw [row,row,ite_eq_right hb.ne',ite_eq_right hb.ne'] at h
  rw [h]

/-- Separating the first r coordinates after the nonlinear tail has
cancelled. This form also allows N < r. -/
theorem initial_powers {r : ℕ} {b : Fin r → ℕ} (hb : Function.Injective b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    (h : ∀ i, row N (b i) x = row N (b i) y) (q : A)
    (htail : ∀ j, r < j → q * power x j = q * power y j) :
    ∀ j, q * power x j = q * power y j := by
  let v := fun j => q * power x (j+1) - q * power y (j+1)
  have he (i : Fin r) : ∑ j ∈ range N, weight (b i) j • v j = 0 := by
    simp only [v,smul_sub,← mul_smul_comm,sum_sub_distrib,← Finset.mul_sum]
    exact sub_eq_zero.mpr (congrArg (q * ·) (linearRow_eq hx hy hI (h i)))
  have hv (i : Fin r) : ∑ j ∈ range r, weight (b i) j • v j = 0 := by
    refine Eq.trans ?_ (he i)
    refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
    · intro j _ hj
      have hj' : N ≤ j+1 := by simp only [mem_range] at hj; omega
      simp [v,power_nil hx hI hj',power_nil hy hI hj']
    intro j _ hj
    have hj' : r < j+1 := by simp only [mem_range] at hj; omega
    simp [v,htail _ hj']
  rintro (_|j)
  · simp
  rcases lt_or_ge j r with hj|hj
  · exact sub_eq_zero.mp (weight_injective hb hv j hj)
  exact htail _ (by omega)

/-- Above the number of entries the Newton recurrence contains only
products of two positive-order factors. The induction hypothesis can
therefore be applied with one more factor in the ideal. -/
theorem scaled_tail {q : A} {d : ℕ} (hq : q ∈ I ^ d)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (ih : ∀ z ∈ I ^ (d+1), ∀ j, z * power x j = z * power y j)
    (hk : Fintype.card ι < k) : q * power x k = q * power y k := by
  have hp : 0 < k := by omega
  rw [newton_power x hp,newton_power y hp,elem_vanish x hk,elem_vanish y hk,
    mul_zero,zero_sub,zero_sub,mul_neg,mul_neg,Finset.mul_sum,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hp₁,hlt⟩ := Set.mem_Ioo.mp ha'
  have hp₂ : 0 < a.2 := by have := mem_antidiagonal.mp ha; omega
  have hu : q * elem x a.1 ∈ I ^ (d+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (elem_mem hx hp₁)
  have hv : q * power y a.2 ∈ I ^ (d+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hq (power_mem hy hp₂)
  have he : (q * power y a.2) * elem x a.1 = (q * power y a.2) * elem y a.1 :=
    scaled_elem (fun j _ => ih _ hv j)
  calc
    _ = (-1) ^ a.1 * ((q * elem x a.1) * power x a.2) := by ac_rfl
    _ = (-1) ^ a.1 * ((q * power y a.2) * elem x a.1) := by rw [ih _ hu]; ac_rfl
    _ = _ := by rw [he]; ac_rfl

variable {r : ℕ} {b : Fin r → ℕ}

/-- Equal rows determine all shifted moments. Either the number of rows
reaches the number of entries, or the higher powers vanish already. -/
theorem power_eq_of_rows (hb : Function.Injective b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    (hr : Fintype.card ι ≤ r ∨ I^(r+1) = ⊥)
    (h : ∀ i, row N (b i) x = row N (b i) y) : ∀ j, power x j = power y j := by
  suffices ∀ s d : ℕ, N ≤ d + s → ∀ q ∈ I^d, ∀ j, q * power x j = q * power y j by
    simpa using this N 0 (by omega) 1 (by simp)
  intro s
  induction s with
  | zero =>
    intro d hd q hq j
    have hq' : q ∈ I^N := Ideal.pow_le_pow_right (by omega) hq
    rw [hI,Ideal.mem_bot] at hq'
    rw [hq',zero_mul,zero_mul]
  | succ s ih =>
    intro d hd q hq
    refine initial_powers hb hx hy hI h q fun j hj => ?_
    rcases hr with hc|hn
    · exact scaled_tail hq hx hy (ih (d+1) (by omega)) (hc.trans_lt hj)
    rw [power_nil hx hn hj,power_nil hy hn hj]

/-- Shifted powers in any nilpotent quotient of a commutative ℚ-algebra.
The optional shortened case uses just the vanishing of the next ideal power. -/
theorem powers_nilpotent (hb : Function.Injective b)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hI : I^N = ⊥)
    (hr : Fintype.card ι ≤ r ∨ I^(r+1) = ⊥)
    (h : ∀ i, row N (b i) x = row N (b i) y)
    {f : MvPolynomial ι A} (hf : f.IsSymmetric) :
    MvPolynomial.eval (fun i => 1 + x i) f = MvPolynomial.eval (fun i => 1 + y i) f := by
  have he := power_eq_of_rows hb hx hy hI hr h
  refine symmetric_of_power ?_ hf
  intro j _
  rw [shifted_power,shifted_power]
  simp_rw [he]

end StanleyM3.Moments
end

-- === StanleyM3.Obstruction.Forms ===
section
/-! ## The two forms in the truncation obstruction

We work in K[v][y], after setting P = 1, v = βU and cancelling the
common lowest power of v. Write N = n + 2, so all exponents are natural.
The operator `slice` extracts a coefficient of v as a polynomial in y. -/
namespace StanleyM3.Obstruction
open Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {b i j k n : ℕ} {P : K[X]}

def slice (F : K[X][Y]) (j : ℕ) : K[X] := (Bivariate.swap F).coeff j

@[simp] theorem slice_coeff (F : K[X][Y]) (j i : ℕ) :
    (slice F j).coeff i = (F.coeff i).coeff j := by
  unfold slice
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hP,hQ]
  | monomial n a =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    split <;> simp_all

/-- A column of P(v)(y+v)^n. -/
def column (P : K[X]) (n j : ℕ) : K[X] := slice (C P * (Y + C X)^n) j

theorem column_coeff (P : K[X]) (n j i : ℕ) :
    (column P n j).coeff i = (P * X^(n-i)).coeff j * (n.choose i : K) := by
  rw [column,slice_coeff,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc,coeff_mul_natCast]

theorem column_at (P : K[X]) (n j i : ℕ) :
    (column P n (j+(n-i)) ).coeff i = P.coeff j * (n.choose i : K) := by
  rw [column_coeff,coeff_mul_X_pow]

theorem column_last (P : K[X]) (n j : ℕ) : (column P n j).coeff n = P.coeff j := by
  rw [column_coeff,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one]

theorem column_over (P : K[X]) (j : ℕ) (hi : n < i) :
    (column P n j).coeff i = 0 := by
  rw [column_coeff,Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero]

theorem column_bound (P : K[X]) (n j : ℕ) : (column P n j).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi => column_over P j hi

theorem column_above (h : P.natDegree ≤ b) (hij : b+n < j+i) :
    (column P n j).coeff i = 0 := by
  rcases lt_or_ge n i with hi|hi
  · exact column_over _ _ hi
  rw [column_coeff,coeff_mul_X_pow',ite_eq_left (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem column_diagonal (h : P.natDegree ≤ b) (hj : b+n ≤ j+k) :
    (column P n j).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi => column_above h (by omega)

theorem column_zero (h : P.natDegree ≤ b) (hj : b+n < j) : column P n j = 0 := by
  ext i
  rw [column_above h (by omega),coeff_zero]

/-- The leading form S = J(v)(y+v)^N. -/
def upper (J : K[X]) (n j : ℕ) : K[X] := column J (n+2) j

/-- The quadratic in the second form, with its prescribed highest coefficient. -/
def quad (n : ℕ) (δ lam : K) : K[X] :=
  C δ + C lam * X + C (((n+1 : ℕ) : K)/2) * X^2

/-- The lower-degree part R = D(v)(y+v)^(N-1) − J(v)g(v)(y+v)^(N-2). -/
def lower (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) : K[X] :=
  column D (n+1) j - column (J * quad n δ lam) n j

theorem lower_slice (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    lower J D n δ lam j = slice (C D * (Y+C X)^(n+1) -
      C J * C (quad n δ lam) * (Y+C X)^n) j := by
  simp only [lower,column,slice,map_mul,map_sub,coeff_sub]

theorem lower_bound (J D : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    (lower J D n δ lam j).natDegree ≤ n+1 :=
  (natDegree_sub_le _ _).trans (max_le (column_bound _ _ _) ((column_bound _ _ _).trans (by omega)))

theorem quad_bound (n : ℕ) (δ lam : K) : (quad n δ lam).natDegree ≤ 2 := by
  rw [quad,add_comm,add_comm (C δ),← add_assoc]
  exact natDegree_quadratic_le

theorem quad_product_bound (h : P.natDegree ≤ b) (n : ℕ) (δ lam : K) :
    (P * quad n δ lam).natDegree ≤ b+2 :=
  natDegree_mul_le.trans (Nat.add_le_add h (quad_bound n δ lam))

/-- A missing coefficient with negative index is read as zero. -/
def shift (P : K[X]) (k j : ℕ) : K := (P * X^k).coeff j

@[simp] theorem shift_zero (P : K[X]) (j : ℕ) : shift P 0 j = P.coeff j := by
  simp [shift]

@[simp] theorem shift_base (P : K[X]) (k : ℕ) : shift P (k+1) 0 = 0 := by
  simp [shift]

@[simp] theorem shift_succ (P : K[X]) (k j : ℕ) :
    shift P (k+1) (j+1) = shift P k j := by
  rw [shift,pow_succ,← mul_assoc,coeff_mul_X,shift]

theorem quad_product (P : K[X]) (n : ℕ) (δ lam : K) (j : ℕ) :
    (P * quad n δ lam).coeff j =
      P.coeff j * δ + shift P 1 j * lam + shift P 2 j * (((n+1 : ℕ) : K)/2) := by
  rw [quad,mul_add,mul_add,coeff_add,coeff_add,coeff_mul_C,shift,shift,pow_one,
    mul_comm (C lam),mul_comm (C _ : K[X]),← mul_assoc,← mul_assoc,coeff_mul_C,coeff_mul_C]

theorem shift_last (h : P.natDegree ≤ b) {j k : ℕ} (hj : b+k < j) :
    shift P k j = 0 := by
  rw [shift,coeff_mul_X_pow',ite_eq_left (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem quad_product_last (h : P.natDegree ≤ b) (n : ℕ) (δ lam : K) :
    (P * quad n δ lam).coeff (b+2) = P.coeff b * (((n+1 : ℕ) : K)/2) := by
  rw [quad_product,coeff_eq_zero_of_natDegree_lt (by omega),shift_last h (by omega),
    shift_succ,shift_succ,shift_zero,zero_mul,zero_mul,zero_add,zero_add]

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Separation ===
section
/-! At a given v-index j put e = ℓⱼ. In the variable y = 1+z the
upper part is divisible by (y−1)^e. The lower part has degree < e for
ε = 0 and is divisible by y^(N−e) for ε = 1. The latter is exactly the
polynomial form of truncating in τ = (y−1)/y. -/
namespace StanleyM3.Obstruction
open Polynomial
variable {K : Type*} [Field K] {j i d : ℕ} {P : K[X]}

structure Data (K : Type*) [Field K] where
  n : ℕ
  b : ℕ
  J : K[X]
  D : K[X]
  δ : K
  lam : K
  ε : Bool
  cut : ℕ → ℕ

def Data.S (p : Data K) (j : ℕ) := upper p.J p.n j
def Data.R (p : Data K) (j : ℕ) := lower p.J p.D p.n p.δ p.lam j

/-- The two displayed forms and their support separation, with N = n+2.
Neither a degree bound on D nor any ratio at its top is an assumption. -/
structure Separated (p : Data K) : Prop where
  degree : p.J.natDegree ≤ p.b
  first : p.J.coeff 0 ≠ 0
  last : p.J.coeff p.b ≠ 0
  mono : Monotone p.cut
  cap : ∀ j, p.cut j ≤ p.n+2
  high : ∀ j, (X - 1) ^ p.cut j ∣ p.S j - p.R j
  low₀ : p.ε = false → ∀ j, (p.R j).degree < p.cut j
  low₁ : p.ε = true → ∀ j, X ^ (p.n+2-p.cut j) ∣ p.R j

theorem zero_of_X_dvd (hd : X^d ∣ P) (hp : P.natDegree < d) : P = 0 := by
  by_contra hn
  exact hp.not_ge ((natDegree_X_pow d).symm.le.trans (natDegree_le_of_dvd hd hn))

theorem zero_of_translated_dvd (hd : (X-1)^d ∣ P) (hp : P.natDegree < d) : P = 0 := by
  by_contra hn
  have he := natDegree_le_of_dvd hd hn
  rw [natDegree_pow,← C_1,natDegree_X_sub_C,mul_one] at he
  exact hp.not_ge he

theorem low_vanish (hd : X^d ∣ P) (hi : i < d) : P.coeff i = 0 := by
  obtain ⟨Q,rfl⟩ := hd
  rw [coeff_X_pow_mul',ite_eq_right hi.not_ge]

theorem point_agree {S R : K[X]} (hd : (X-1)^d ∣ S-R) (he : 0 < d) :
    R.eval 1 = S.eval 1 := by
  obtain ⟨Q,hQ⟩ := hd
  have h := congrArg (eval 1) hQ
  rw [eval_sub,eval_mul,eval_pow,eval_sub,eval_X,eval_one,sub_self,zero_pow he.ne',
    zero_mul,sub_eq_zero] at h
  exact h.symm

theorem eval_at_one_zero_degree (h : P.natDegree ≤ 0) :
    P.eval 1 = P.coeff 0 := by
  rw [eval_eq_sum_range' (n := 1) (by omega)]
  simp

variable {p : Data K}

theorem Data.degree_R (p : Data K) (j : ℕ) : (p.R j).natDegree ≤ p.n+1 :=
  lower_bound ..

theorem Separated.cut_zero (h : Separated p) (he : p.cut j = 0) : p.R j = 0 := by
  cases hε : p.ε with
  | false =>
    have hd := h.low₀ hε j
    rw [he,degree_lt_iff_coeff_zero] at hd
    ext i
    rw [hd _ (Nat.zero_le _),coeff_zero]
  | true =>
    exact zero_of_X_dvd (h.low₁ hε j) (by have := p.degree_R j; omega)

theorem Separated.eval_one (h : Separated p) (he : 0 < p.cut j) :
    (p.R j).eval 1 = (p.S j).eval 1 := point_agree (h.high j) he

theorem Separated.cut_full (h : Separated p) (hj : (p.S j).natDegree ≤ i)
    (hr : (p.R j).natDegree ≤ i) (he : i < p.cut j) : p.R j = p.S j := by
  have hd : (p.S j - p.R j).natDegree < p.cut j :=
    (natDegree_sub_le _ _).trans_lt ((max_le hj hr).trans_lt he)
  exact (sub_eq_zero.mp (zero_of_translated_dvd (h.high j) hd)).symm

theorem Separated.low_coeff (h : Separated p) (hε : p.ε = true)
    (he : p.cut j + i < p.n+2) : (p.R j).coeff i = 0 :=
  low_vanish (h.low₁ hε j) (by omega)

theorem Separated.binary (h : Separated p) (hs : (p.S j).natDegree ≤ i)
    (hr : (p.R j).natDegree ≤ i) (hc : p.ε = false ∨ 2*i < p.n+2) :
    (p.R j).coeff i = 0 ∨ (p.R j).coeff i = (p.S j).coeff i := by
  rcases lt_or_ge i (p.cut j) with he|he
  · right; rw [h.cut_full hs hr he]
  left
  cases hε : p.ε with
  | false => exact (degree_lt_iff_coeff_zero _ _).mp (h.low₀ hε j) i he
  | true =>
    have := hc.resolve_left (by simp [hε])
    exact h.low_coeff hε (by omega)

/-- At the putative highest index of D(v)v^(N−1), a term above the total
degree of S would be a nonzero constant in y. Neither truncation permits it. -/
theorem Separated.degree_D (h : Separated p) : p.D.natDegree ≤ p.b+1 := by
  by_contra! hh
  let j := p.D.natDegree + (p.n+1)
  have hs : p.S j = 0 := column_zero h.degree (by unfold j; omega)
  have hz := column_zero (quad_product_bound h.degree p.n p.δ p.lam)
    (n := p.n) (j := j) (by unfold j; omega)
  have hr : p.R j = column p.D (p.n+1) j := by rw [Data.R,lower,hz,sub_zero]
  have hd : (p.R j).natDegree ≤ 0 := by
    rw [hr]
    exact column_diagonal le_rfl (by unfold j; omega)
  have hv : (p.R j).coeff 0 = p.D.leadingCoeff := by
    rw [hr,column_coeff,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    exact coeff_mul_X_pow _ _ _
  have hn : p.D ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.D.natDegree by omega)
  have hc : (p.R j).coeff 0 ≠ 0 := hv.trans_ne (leadingCoeff_ne_zero.mpr hn)
  apply hc
  rcases (p.cut j).eq_zero_or_pos with he|he
  · rw [h.cut_zero he,coeff_zero]
  rw [← eval_at_one_zero_degree hd,h.eval_one he,hs,eval_zero]

theorem Separated.degree_S_at (h : Separated p) (hj : p.b+p.n+2 ≤ j+i) :
    (p.S j).natDegree ≤ i :=
  column_diagonal h.degree (by omega)

theorem Separated.degree_R_at (h : Separated p) (hj : p.b+p.n+2 ≤ j+i) :
    (p.R j).natDegree ≤ i := by
  unfold Data.R lower
  exact (natDegree_sub_le _ _).trans
    (max_le (column_diagonal h.degree_D (by omega))
      (column_diagonal (quad_product_bound h.degree _ _ _) (by omega)))

end StanleyM3.Obstruction
end

-- === StanleyM3.Obstruction.Boundary ===
section
/-! The three boundary coefficients needed for the large-N exclusion.
We compare undivided coefficients so that the only nonvanishing condition
needed here is J_b ≠ 0. -/
namespace StanleyM3.Obstruction
open Polynomial
variable {K : Type*} [Field K] {p : Data K}

theorem Data.S_end (p : Data K) :
    (p.S (p.b+p.n+2)).coeff 0 = p.J.coeff p.b := by
  rw [Data.S,upper,column_coeff,Nat.sub_zero,add_assoc,coeff_mul_X_pow,
    Nat.choose_zero_right,Nat.cast_one,mul_one]

theorem Data.S_next (p : Data K) :
    (p.S (p.b+p.n+1)).coeff 1 = p.J.coeff p.b * ((p.n:K)+2) := by
  rw [Data.S,upper,column_coeff,show p.n + 2 - 1 = p.n + 1 by omega,add_assoc,
    coeff_mul_X_pow,Nat.choose_one_right,Nat.cast_add,Nat.cast_ofNat]

theorem Data.S_middle (p : Data K) :
    (p.S (p.b+1)).coeff (p.n+1) = p.J.coeff p.b * ((p.n:K)+2) := by
  rw [Data.S,upper,column_coeff,show p.n+2-(p.n+1) = 1 by omega,coeff_mul_X_pow,
    Nat.choose_succ_self_right]
  push_cast
  ring

theorem Data.R_middle (p : Data K) :
    (p.R (p.b+1)).coeff (p.n+1) = p.D.coeff (p.b+1) := by
  rw [Data.R,lower,coeff_sub,column_last,column_over _ _ (Nat.lt_succ_self p.n),sub_zero]

theorem Separated.R_end (h : Separated p) :
    (p.R (p.b+p.n+2)).coeff 0 = p.D.coeff (p.b+1) - p.J.coeff p.b * (((p.n:K)+1)/2) := by
  rw [Data.R,lower,coeff_sub,column_coeff,column_coeff,Nat.sub_zero,Nat.sub_zero,
    show p.b+p.n+2=p.b+1+(p.n+1) by omega,coeff_mul_X_pow,
    show p.b+1+(p.n+1)=p.b+2+p.n by omega,coeff_mul_X_pow,quad_product_last h.degree]
  simp

theorem Separated.R_next (h : Separated p) (hn : 0 < p.n) :
    (p.R (p.b+p.n+1)).coeff 1 =
      p.D.coeff (p.b+1) * ((p.n:K)+1) - p.J.coeff p.b * (((p.n:K)+1)/2) * p.n := by
  rw [Data.R,lower,coeff_sub,column_coeff,column_coeff,Nat.add_sub_cancel,
    show p.b+p.n+1=p.b+1+p.n by omega,coeff_mul_X_pow,
    show p.b+1+p.n=p.b+2+(p.n-1) by omega,coeff_mul_X_pow,quad_product_last h.degree]
  simp

variable [CharZero K]

theorem Separated.top_options (h : Separated p) :
    p.D.coeff (p.b+1) = p.J.coeff p.b * (((p.n:K)+1)/2) ∨
    p.D.coeff (p.b+1) = p.J.coeff p.b * (((p.n:K)+3)/2) := by
  have hj : p.b+p.n+2 ≤ p.b+p.n+2+0 := le_rfl
  have hb := h.binary (h.degree_S_at hj) (h.degree_R_at hj) (.inr (by omega))
  rw [p.S_end,h.R_end] at hb
  rcases hb with h₀|h₀
  · exact .inl (sub_eq_zero.mp h₀)
  right
  linear_combination h₀

theorem Separated.middle_ne_zero (h : Separated p) :
    (p.R (p.b+1)).coeff (p.n+1) ≠ 0 := by
  rw [p.R_middle]
  have hi (k : ℕ) (hk : 0 < k) : p.J.coeff p.b * (((p.n:K)+k)/2) ≠ 0 := by
    apply mul_ne_zero h.last
    apply div_ne_zero _ (by norm_num)
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  rcases h.top_options with he|he
  · rw [he]; simpa using hi 1 (by decide)
  rw [he]; simpa using hi 3 (by decide)

theorem Separated.middle_diff (h : Separated p) :
    (p.R (p.b+1)).coeff (p.n+1) ≠ (p.S (p.b+1)).coeff (p.n+1) := by
  rw [p.R_middle,p.S_middle]
  have hi (k : ℕ) (hk : 0 < k) : p.J.coeff p.b * ((p.n:K)+k) ≠ 0 := by
    rw [← Nat.cast_add]
    exact mul_ne_zero h.last (Nat.cast_ne_zero.mpr (by omega))
  intro he
  rcases h.top_options with hh|hh
  · apply hi 3 (by decide)
    rw [Nat.cast_ofNat]
    linear_combination 2 * (hh - he)
  apply hi 1 (by decide)
  rw [Nat.cast_one]
  linear_combination 2 * (hh - he)

theorem Separated.cut_middle (h : Separated p) :
    0 < p.cut (p.b+1) ∧ p.cut (p.b+1) ≤ p.n+1 := by
  constructor
  · by_contra! hh
    exact h.middle_ne_zero (by rw [h.cut_zero (Nat.eq_zero_of_le_zero hh),coeff_zero])
  by_contra! hh
  have he : p.b+p.n+2 ≤ p.b+1+(p.n+1) := by omega
  exact h.middle_diff (by rw [h.cut_full (h.degree_S_at he) (h.degree_R_at he) hh])

theorem Separated.epsilon (h : Separated p) : p.ε = true := by
  cases he : p.ε with
  | false =>
    exact (h.middle_ne_zero ((degree_lt_iff_coeff_zero _ _).mp (h.low₀ he _)
      _ h.cut_middle.2)).elim
  | true => rfl

theorem Separated.top_eq (h : Separated p) :
    p.D.coeff (p.b+1) = p.J.coeff p.b * (((p.n:K)+3)/2) := by
  have he : p.b+p.n+2 ≤ p.b+p.n+2+0 := le_rfl
  have hh := h.cut_middle.1.trans_le (h.mono (show p.b+1 ≤ p.b+p.n+2 by omega))
  have hc := congrArg (fun Q : K[X] => Q.coeff 0)
    (h.cut_full (h.degree_S_at he) (h.degree_R_at he) hh)
  change (p.R _).coeff 0 = (p.S _).coeff 0 at hc
  rw [h.R_end,p.S_end] at hc
  linear_combination hc

theorem Separated.small (h : Separated p) : p.n ≤ 1 := by
  by_contra! hn
  have he : p.b+p.n+2 ≤ p.b+p.n+1+1 := le_rfl
  have hc := h.binary (h.degree_S_at he) (h.degree_R_at he) (.inr (by omega))
  rw [p.S_next,h.R_next (by omega),h.top_eq] at hc
  rcases hc with hh|hh
  · have hz : p.J.coeff p.b * ((p.n:K)+1) = 0 := by linear_combination 2 * hh / 3
    apply (mul_ne_zero h.last _ hz)
    exact_mod_cast (show p.n+1 ≠ 0 by omega)
  have hz : p.J.coeff p.b * ((p.n:K)-1) = 0 := by linear_combination 2 * hh
  apply (mul_ne_zero h.last _ hz)
  exact sub_ne_zero.mpr (by exact_mod_cast (show p.n ≠ 1 by omega))

end StanleyM3.Obstruction
end

end
