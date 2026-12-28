import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalFiniteLevels
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! Loss of precision for a bounded degree on an integral disk.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B C t : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W]
  [IsScalarTower ℤ_[p] ℚ_[p] W] {V : Submodule ℤ_[p] W}

def fee (B t m : ℕ) := (B+t)*(m+1)*(m+1)
def cost (B t m : ℕ) := fee B t m + (fee B t m + fee B t m) + m

lemma cost_mono (B t : ℕ) (h : n ≤ m) : cost B t n ≤ cost B t m := by
  unfold cost fee
  gcongr

lemma disk (V : Submodule ℤ_[p] W) (f : Fin (m+1) → W) (ht : m ≤ p^t)
    (h : ∀ x : ℚ_[p], ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B → GLPrime.Fiber.read f x ∈ V)
    (i : Fin (m+1)) : ((p : ℚ_[p]))^fee B t m • f i ∈ V := by
  let z : Fin (m+1) → ℤ_[p] := fun j => (p:ℤ_[p])^B * (j.val:ℤ_[p])
  have he (j) : (z j : ℚ_[p]) = (p : ℚ_[p])^B * (j.val:ℚ_[p]) := by simp [z]
  apply extract (B := B+t) V z f _ _ i
  · intro j k hj
    have hjk : j.val < k.val := hj
    rw [he,he,← mul_sub,← Nat.cast_sub hjk.le,norm_mul,norm_pow,pow_add]
    exact mul_le_mul_of_nonneg_left (nat_lower (by omega)
      ((show k.val - j.val ≤ m by omega).trans ht)) (by positivity)
  intro j
  apply h
  rw [he,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (nat_unit p _)

variable {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W}

lemma more (ht : m ≤ p^t) (f : Fin (m+1) → Mat m ℚ_[p])
    (h : ∀ z : ℚ_[p], ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B →
      ((p : ℚ_[p]))^C • φ (GLPrime.Fiber.read f z) ∈ V)
    (i : Fin (m+1)) : ((p : ℚ_[p]))^(fee B t m + C) • φ (f i) ∈ V := by
  rw [pow_add,mul_smul]
  apply disk V (fun i => ((p : ℚ_[p]))^C • φ (f i)) ht _ i
  intro z hz
  simpa only [GLPrime.Fiber.read,map_sum,map_smul,Finset.smul_sum,smul_comm (((p : ℚ_[p]))^C)]
    using h z hz

lemma cells (ht : m ≤ p^t)
    (h : ∀ x : ℚ_[p], ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B → ∀ y : ℚ_[p],
      ‖y‖ ≤ ‖((p : ℚ_[p]))‖^B →
      ((p : ℚ_[p]))^fee B t m • φ (act m (D x) * corner m ℚ_[p] * act m (D y)) ∈ V)
    (i j : Fin (m+1)) : ((p : ℚ_[p]))^cost B t m • φ (Matrix.single i j 1) ∈ V := by
  have hx (y : ℚ_[p]) (hy : ‖y‖ ≤ ‖((p : ℚ_[p]))‖^B) :
      ((p : ℚ_[p]))^(fee B t m + fee B t m) • φ (fiberRow y i) ∈ V := by
    have hu := more (φ := φ) (C := fee B t m) (V := V) (B := B) ht
      (fun k => fiberRow y k.rev)
      (fun x hx => by rw [readL]; exact h x hx y hy) i.rev
    rwa [Fin.rev_rev] at hu
  have hu := more (φ := φ) (C := fee B t m + fee B t m) (V := V) (B := B) ht
    (fiberCell i) (fun y hy => by rw [readR];exact hx y hy) j
  rw [fiberCell,map_smul,smul_smul] at hu
  refine lower_scale hu ?_
  rw [norm_mul,norm_pow,norm_pow,cost,pow_add]
  exact mul_le_mul_of_nonneg_left (nat_lower (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left hp.out.two_le _))) (by positivity)

end
end HeckeResearch.Sampling
end

section
/-! Isolating the maximal symmetric degree in one three-parameter section. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B C t : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W]
  [IsScalarTower ℤ_[p] ℚ_[p] W] {V : Submodule ℤ_[p] W}

def extend (m : ℕ) (f : Fin (n+1) → W) (i : Fin (m+1)) : W :=
  if h : i.val < n+1 then f ⟨i.val,h⟩ else 0

omit [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] in
lemma read_extend (hm : n ≤ m) (f : Fin (n+1) → W) (z : ℚ_[p]) :
    GLPrime.Fiber.read (extend m f) z = GLPrime.Fiber.read f z := by
  unfold GLPrime.Fiber.read
  rw [← sum_filter_of_ne (p := fun i : Fin (m+1) => i.val < n+1)
    (fun i _ h => by by_contra e; simp [extend,e] at h)]
  apply sum_bij (fun i hi => ⟨i.val,(mem_filter.mp hi).2⟩)
  · exact fun _ _ => mem_univ _
  · intro i hi j hj h
    exact Fin.ext (congrArg (Fin.val (n := n+1)) h)
  · intro j _
    exact ⟨⟨j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩
  intro i hi
  simp [extend,(mem_filter.mp hi).2]

variable {ι : Type} {d : ι → ℕ} {S : Finset ι}
  {φ : ∀ j, Mat (d j) ℚ_[p] →ₗ[ℚ_[p]] W} {c : W}

def pack (m : ℕ) (S : Finset ι) (φ : ∀ j, Mat (d j) ℚ_[p] →ₗ[ℚ_[p]] W)
    (x y : ℚ_[p]) (i : Fin (m+1)) : W :=
  ∑ j ∈ S, extend m (fun k => φ j (cut (d j) x y k)) i

omit [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] in
lemma read_pack (hm : ∀ j ∈ S, d j ≤ m) (x y z : ℚ_[p]) :
    GLPrime.Fiber.read (pack m S φ x y) z =
      ∑ j ∈ S, φ j (act (d j) (D x * U z * D y)) := by
  simp only [pack,GLPrime.Fiber.read,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← readMiddle]
  exact (read_extend (hm j hj) (fun k => φ j (cut (d j) x y k)) z).trans
    (by simp only [GLPrime.Fiber.read,map_sum,map_smul])

omit [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] in
lemma last_pack {i : ι} (hi : i ∈ S) (hm : ∀ j ∈ S, d j ≤ d i)
    (hd : Function.Injective d) (x y : ℚ_[p]) :
    pack (d i) S φ x y (Fin.last (d i)) =
      φ i (act (d i) (D x) * corner (d i) ℚ_[p] * act (d i) (D y)) := by
  rw [pack,Finset.sum_eq_single_of_mem i hi]
  · unfold extend
    rw [dite_eq_left (Fin.last (d i)).isLt]
    simp only [Fin.eta,cut,topU,corner]
  intro j hj hji
  have he : d j < d i := (hm j hj).lt_of_ne (fun e => hji (hd e))
  exact dite_eq_right (by simp;omega)

lemma highest (h : ∀ x : ℚ_[p], ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B →
      ∀ y : ℚ_[p], ‖y‖ ≤ ‖((p : ℚ_[p]))‖^B →
      ∀ z : ℚ_[p], ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B →
      (∑ j ∈ S, φ j (act (d j) (D x * U z * D y))) + c ∈ V)
    (hd : Function.Injective d) {i : ι} (hi : i ∈ S)
    (hm : ∀ j ∈ S, d j ≤ d i) (h0 : 0 < d i) (ht : d i ≤ p^t)
    (a b : Fin (d i+1)) :
    (p : ℚ_[p]) ^ cost B t (d i) • φ i (Matrix.single a b 1) ∈ V := by
  refine cells ht ?_ a b
  intro x hx y hy
  let f := pack (d i) S φ x y
  have hz (z : ℚ_[p]) (hz : ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B) :
      GLPrime.Fiber.read (fun j => f j + if j = 0 then c else 0) z ∈ V := by
    rw [read_add f,read_pack hm]
    exact h x hx y hy z hz
  have hl : Fin.last (d i) ≠ 0 := fun he => h0.ne (by simpa using congrArg Fin.val he.symm)
  simpa only [f,ite_eq_right hl,add_zero,last_pack hi hm hd] using
    disk V _ ht hz (Fin.last (d i))

end
end HeckeResearch.Sampling
end

section
/-! Simultaneous separation of different symmetric degrees and a scalar summand.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B C t : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W]
  [IsScalarTower ℤ_[p] ℚ_[p] W] {V : Submodule ℤ_[p] W}
variable {ι : Type} {d : ι → ℕ} {S : Finset ι}
  {φ : ∀ j, Mat (d j) ℚ_[p] →ₗ[ℚ_[p]] W} {c : W}
variable {ρ : GQ →* M₂ ℚ_[p]}

lemma deepen {u : W} {i j : ℕ} (h : (p:ℚ_[p])^i • u ∈ V) (hij : i ≤ j) :
    (p:ℚ_[p])^j • u ∈ V :=
  lower_scale h (by rw [norm_pow,norm_pow]
                    exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le hij)

def Mixed (ρ : GQ →* M₂ ℚ_[p]) (S : Finset ι)
    (φ : ∀ j, Mat (d j) ℚ_[p] →ₗ[ℚ_[p]] W) (c : W) (V : Submodule ℤ_[p] W) :=
  ∀ g ∈ (commutator GQ).topologicalClosure,
    (∑ j ∈ S, φ j (act (d j) (ρ g))) + c ∈ V

lemma Mixed.maximal (h : Mixed ρ S φ c V) (hr : rich ρ B)
    (hd : Function.Injective d) {i : ι} (hi : i ∈ S)
    (hm : ∀ j ∈ S, d j ≤ d i) (h0 : 0 < d i) (ht : d i ≤ p^t)
    (a b : Fin (d i+1)) :
    (p : ℚ_[p]) ^ cost B t (d i) • φ i (Matrix.single a b 1) ∈ V := by
  refine highest (c := c) ?_ hd hi hm h0 ht a b
  intro x hx y hy z hz
  obtain ⟨a,ha,he⟩ := hr.2.1.lift hr.1 (onDiskD hx) (by simp [Matrix.det_fin_two,D])
  obtain ⟨b,hb,hf⟩ := hr.2.1.lift hr.1 (onDiskD hy) (by simp [Matrix.det_fin_two,D])
  obtain ⟨l,hl,hg⟩ := hr.2.1.lift hr.1 (onDiskU hz) (by simp [Matrix.det_fin_two,GLPrime.Fiber.U])
  rw [← he,← hf,← hg,← map_mul,← map_mul]
  exact h _ (mul_mem (mul_mem ha hl) hb)

lemma Mixed.peel (h : Mixed ρ S φ c V) (hr : rich ρ B) {i : ι} (hi : i ∈ S)
    (h0 : ∀ a b, (p : ℚ_[p]) ^ n • φ i (Matrix.single a b 1) ∈ V) :
    Mixed ρ (S.erase i) (fun j => (p : ℚ_[p])^n • φ j) ((p : ℚ_[p])^n • c) V := by
  intro g hg
  have hv := smul_closed (h g hg)
    (show ‖(p : ℚ_[p])^n‖ ≤ 1 by rw [norm_pow]; exact monorad _ _)
  rw [← add_sum_erase S _ hi,add_assoc,smul_add] at hv
  have he := (V.add_mem_iff_right (all_units h0 (act_integral (hr.2.2 g)))).mp hv
  simpa only [LinearMap.smul_apply,smul_add,Finset.smul_sum] using he

theorem Mixed.generate (h : Mixed ρ S φ c V) (hr : rich ρ B)
    (hd : Function.Injective d) (h₀ : ∀ i, 0 < d i)
    (hm : ∀ i, d i ≤ m) (ht : m ≤ p^t) :
    (p : ℚ_[p]) ^ (S.card * cost B t m) • c ∈ V ∧
      ∀ i ∈ S, ∀ a b, (p : ℚ_[p]) ^ (S.card * cost B t m) •
        φ i (Matrix.single a b 1) ∈ V := by
  induction S using Finset.strongInductionOn generalizing c φ with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs | hs
    · subst S
      simpa using h 1 (one_mem _)
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image d hs
    have hm' (a b) : (p : ℚ_[p]) ^ cost B t m • φ i (Matrix.single a b 1) ∈ V :=
      deepen (h.maximal hr hd hi hmax (h₀ i) ((hm i).trans ht) a b) (cost_mono B t (hm i))
    have hg := ih (S.erase i) (erase_ssubset hi) (h.peel hr hi hm')
    rw [← card_erase_add_one hi,add_mul,one_mul,pow_add]
    refine ⟨by rw [mul_smul]; exact hg.1,?_⟩
    intro j hj a b
    by_cases he : j = i
    · subst j
      rw [← pow_add]
      exact deepen (hm' a b) (Nat.le_add_left ..)
    rw [mul_smul]
    exact hg.2 j (mem_erase.mpr ⟨he,hj⟩) a b

end
end HeckeResearch.Sampling
end

section
/-! Even symmetric powers twisted to the common weight of the highest summand.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

def deg (j : Fin m) : ℕ := 2*(j.val+1)
def twist (j : Fin m) : ℕ := 11 * (m - (j.val+1))
def weight (m : ℕ) : ℕ := 11 * m

lemma twist_add (j : Fin m) : twist j + 11 * (j.val+1) = weight m := by
  unfold twist weight
  omega

lemma deg_pos (j : Fin m) : 0 < deg j := by unfold deg; omega
lemma deg_le (j : Fin m) : deg j ≤ 2*m := by unfold deg; omega
lemma deg_inj : Function.Injective (deg (m:=m)) := by
  intro i j h
  unfold deg at h
  exact Fin.ext (by omega)

abbrev Axis (m : ℕ) := (j : Fin m) × Ix (deg j)
abbrev Plus (m : ℕ) := Option (Axis m)

lemma sizeAxis (m : ℕ) : Fintype.card (Axis m) ≤ m*(2*m+1)^2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin m, (2*m+1)^2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [Fintype.card_prod,Fintype.card_fin,sq]
      gcongr <;> exact deg_le _
    _ = _ := by simp

def beta (ρ : GQ →* M₂ ℚ_[p]) (n k : ℕ) (h : GQ) : Ix n → ℚ_[p] :=
  (eps p h)^k • rows n ρ h

def coeff (ρ : GQ →* M₂ ℚ_[p]) (n k : ℕ) (g : GQ) :=
  (eps p g)^k * character ρ n g

lemma coeff_norm (hr : rich ρ B) (n k : ℕ) (g : GQ) : ‖coeff ρ n k g‖ ≤ 1 := by
  rw [coeff,norm_mul,norm_pow]
  exact pair_mul (pow_le_one₀ (norm_nonneg _) (eps_unit p g))
    (norm_nonneg _) (GLPrime.Swell.char_bound hr n g)

lemma coeff_one (ρ : GQ →* M₂ ℚ_[p]) (n k : ℕ) :
    coeff ρ n k 1 = ((n+1 : ℕ):ℚ_[p]) := by
  rw [coeff,character,← GLPrime.Harmonic.trace,map_one,map_one,act_one,
    Matrix.trace_one,Fintype.card_fin,one_pow,one_mul]

lemma coeff_cont (hr : rich ρ B) (n k : ℕ) : Continuous (coeff ρ n k) := by
  unfold coeff
  refine Continuous.mul ((eps_cont p).pow _) ?_
  change Continuous (fun g => character ρ n g)
  conv => arg 1; ext g; rw [character,← GLPrime.Harmonic.trace,Matrix.trace]; simp only [Matrix.diag_apply]
  exact continuous_finsetSum _ (fun i _ => act_cont hr i i)

lemma beta_cont (hr : rich ρ B) (n k : ℕ) (i : Ix n) :
    Continuous fun h => beta ρ n k h i :=
  ((eps_cont p).pow k).mul (act_cont hr i.2 i.1)

lemma beta_wide (hr : rich ρ B) (hn : 0 < n) (k : ℕ) :
    Thick (Set.range (beta ρ n k)) (precision B n) := by
  rintro ⟨i,j⟩
  rw [← reverse_cell]
  refine get_cell (c:=0) hr.1 hr.2.1 hn ?_ j i
  intro g hg
  rw [add_zero]
  apply Submodule.subset_span
  refine ⟨g,?_⟩
  rw [beta,vanish (eps_cont p) hg,one_pow,one_smul]
  rfl

lemma eps_paired (ha : Agree ρ n g h) (k : ℕ) :
    Paired (‖(p:ℚ_[p])‖^n) (eps p g ^ k) (eps p h ^ k) :=
  Paired.pow ⟨eps_unit p g,eps_unit p h,ha.power⟩ k

lemma beta_paired (hr : rich ρ B) (ha : Agree ρ n g h) (m k : ℕ) (i : Ix m) :
    ‖beta ρ m k g i - beta ρ m k h i‖ ≤ ‖(p:ℚ_[p])‖^n :=
  ((eps_paired ha k).mul (ha.act hr i.2 i.1)).diff

lemma coeff_paired (hr : rich ρ B) (ha : Agree ρ n g h) (m k : ℕ) :
    ‖coeff ρ m k g - coeff ρ m k h‖ ≤ ‖(p:ℚ_[p])‖^n :=
  ((eps_paired ha k).mul ⟨GLPrime.Swell.char_bound hr _ _,
    GLPrime.Swell.char_bound hr _ _,ha.trace hr _⟩).diff

end
end HeckeResearch.Sampling
end

section
/-! Using membership in the integral span to clear the inverse one column at a time. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n B t : ℕ}
  {ι Z : Type} [Fintype ι] [DecidableEq ι] {f : Z → ι → ℚ_[p]}

structure Sampler (f : Z → ι → ℚ_[p]) (n : ℕ) where
  atPoint : ι → Z
  frame : Frame (Set.range f) (n * Fintype.card ι) (Matrix.of fun i => f (atPoint i))
  wide : Thick (Set.range f) n

theorem sample [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (hf : ∀ i, Continuous fun z => f z i) (h : Thick (Set.range f) n) :
    Nonempty (Sampler f n) := by
  obtain ⟨u,hu⟩ := optimal hf h
  exact ⟨u,hu,h⟩

namespace Sampler
variable (A : Sampler f n)

def basis : Matrix ι ι ℚ_[p] := Matrix.of fun i => f (A.atPoint i)

def linear (i : ι) : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] where
  toFun v := coordinate A.basis v i
  map_add' _ _ := coord_add _ _ _ _
  map_smul' _ _ := coord_smul _ _ _ _

def weights (z : Z) (i : ι) : ℤ_[p] :=
  ⟨A.linear i (f z), A.frame.integral (Submodule.subset_span ⟨z,rfl⟩) i⟩

def takeCoord (i : ι) (v : ι → ℚ_[p]) (hv : v ∈ Submodule.span ℤ_[p] (Set.range f)) :
    ℤ_[p] := ⟨A.linear i v, A.frame.integral hv i⟩

def dual (i j : ι) : ℤ_[p] := A.takeCoord i _ (A.wide j)

lemma expand (z : Z) : f z = ∑ i, (A.weights z i : ℚ_[p]) • f (A.atPoint i) :=
  A.frame.expand (f z)

lemma chosen (i j : ι) : A.weights (A.atPoint i) j = if j = i then 1 else 0 := by
  apply PadicInt.ext
  exact (A.frame.column i j).trans (by split <;> simp)

lemma proximity {x : Z} {i : ι}
    (h : ∀ l, ‖f x l - f (A.atPoint i) l‖ ≤ ‖(p:ℚ_[p])‖^(1+n)) (j) :
    ‖(A.weights x j:ℚ_[p]) - (if j=i then 1 else 0)‖ ≤ ‖(p:ℚ_[p])‖ := by
  have e : ‖(A.weights x j:ℚ_[p]) - A.weights (A.atPoint i) j‖ ≤ ‖(p:ℚ_[p])‖^1 :=
    A.frame.digits A.wide (k := 1) (a := f x) (b := f (A.atPoint i)) h j
  rw [chosen,pow_one] at e
  by_cases h : j = i <;> simpa [h] using e

lemma apply_dual (z : Z) (i : ι) :
    (fun j => (A.dual i j:ℚ_[p])) ⬝ᵥ f z = (p:ℚ_[p])^n * A.weights z i := by
  have h (j) : (A.dual i j : ℚ_[p]) * f z j =
      A.linear i ((p:ℚ_[p])^n • Pi.single j (f z j)) := by
    simp only [dual,takeCoord]
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_comm,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [dotProduct]
  simp_rw [h]
  have he : ∑ j, (Pi.single j (f z j) : ι → ℚ_[p]) = f z := by
    funext l
    simp [Finset.sum_apply,Finset.sum_pi_single]
  rw [← map_sum,← Finset.smul_sum,he]
  exact map_smul (A.linear i) _ _

lemma at_dual (i j : ι) :
    (fun k => (A.dual i k:ℚ_[p])) ⬝ᵥ f (A.atPoint j) =
      if j=i then (p:ℚ_[p])^n else 0 := by
  rw [apply_dual,chosen A j i]
  by_cases h : i = j
  · simp [h]
  simp [h,Ne.symm h]

end Sampler

end
end HeckeResearch.Sampling
end

section
/-! Integral bases for the twisted matrix entries and their trace pairings.
Adapted from Ogp01AnglesFixed and OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

def raw (ρ : GQ →* M₂ ℚ_[p]) (n k : ℕ) (g : GQ) (i : Ix n) :=
  (eps p g)^k * act n (ρ g) i.1 i.2

lemma raw_dot (ρ : GQ →* M₂ ℚ_[p]) (n k : ℕ) (g h : GQ) :
    raw ρ n k g ⬝ᵥ beta ρ n k h = coeff ρ n k (g*h) := by
  change ((eps p g)^k • (fun i => cols n 0 ρ g (.inl i))) ⬝ᵥ
    ((eps p h)^k • rows n ρ h) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    coeff,map_mul,mul_pow]
  exact congrArg (_ * ·) (trace_pair ρ g h n 0)

lemma coef_expand {u : ℕ} (A : Sampler (beta ρ n k) u) (g h : GQ) :
    (fun i => (A.weights h i:ℚ_[p])) ⬝ᵥ (fun i => coeff ρ n k (g * A.atPoint i)) =
      coeff ρ n k (g*h) := by
  conv => rhs; rw [← raw_dot,A.expand h,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul,raw_dot]
  rfl

def sinkLoss (B m : ℕ) := precision B (2*m)

def jointLoss (B t m : ℕ) := m * cost B t (2*m) + sinkLoss B m

structure Sinks (ρ : GQ →* M₂ ℚ_[p]) (B m : ℕ) where
  snk : ∀ j : Fin m, Sampler (beta ρ (deg j) (twist j)) (sinkLoss B m)

lemma sinks_exist (hr : rich ρ B) (m : ℕ) : Nonempty (Sinks ρ B m) := by
  have h (j : Fin m) : Nonempty (Sampler (beta ρ (deg j) (twist j)) (sinkLoss B m)) := by
    apply sample (beta_cont hr _ _)
    intro i
    refine deepen (beta_wide hr (deg_pos j) _ i) ?_
    unfold sinkLoss precision GLPrime.Fiber.fee
    gcongr <;> exact deg_le _
  exact ⟨⟨fun j => (h j).some⟩⟩

namespace Sinks
variable (A : Sinks ρ B m)

def whereAt (a : Axis m) := (A.snk a.1).atPoint a.2

def atCol (g : GQ) (a : Axis m) :=
  coeff ρ (deg a.1) (twist a.1) (g * A.whereAt a)

def bigCol (g : GQ) : Plus m → ℚ_[p]
  | none => eps p g ^ weight m
  | some a => A.atCol g a

def source (g : Kernel 30) := A.bigCol g

lemma cont (hr : rich ρ B) (i : Plus m) : Continuous fun g => A.source g i := by
  cases i with
  | none => exact ((eps_cont p).comp continuous_subtype_val).pow _
  | some a => exact (coeff_cont hr _ _).comp (continuous_subtype_val.mul continuous_const)

lemma close (hr : rich ρ B) (e : label hr 30 n g = label hr 30 n h) (i : Plus m) :
    ‖A.bigCol g i - A.bigCol h i‖ ≤ ‖(p:ℚ_[p])‖^n := by
  cases i with
  | none => exact (eps_paired (label_agree e).1 _).diff
  | some a =>
    have he : label hr 30 n (g*A.whereAt a) = label hr 30 n (h*A.whereAt a) := by
      rw [map_mul,map_mul,e]
    exact coeff_paired hr (label_agree he).1 _ _

end Sinks

end
end HeckeResearch.Sampling
end

section
/-! Linear realization of each part of the augmented sample on the commutator subgroup. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

def slot {R : Type*} [Zero R] (j : Fin m) (v : Ix (deg j) → R) (a : Axis m) :=
  Pi.single (M:=fun k : Fin m => Ix (deg k) → R) j v a.1 a.2

@[simp] lemma slot_same {R : Type*} [Zero R] (j : Fin m) (v : Ix (deg j) → R) (i) :
    slot j v ⟨j,i⟩ = v i := by simp [slot]

lemma slot_other {R : Type*} [Zero R] {j l : Fin m} (hne : l ≠ j)
    (v : Ix (deg j) → R) (i : Ix (deg l)) :
    slot j v ⟨l,i⟩ = 0 := by simp [slot,Pi.single_eq_of_ne hne]

lemma slot_dot {R : Type*} [Semiring R] (j : Fin m) (v : Ix (deg j) → R)
    (f : Axis m → R) : slot j v ⬝ᵥ f = v ⬝ᵥ (fun i => f ⟨j,i⟩) := by
  rw [dotProduct,Fintype.sum_sigma,Finset.sum_eq_single j]
  · simp [dotProduct]
  · intro l _ hl
    simp [slot_other hl]
  simp

namespace Sinks
variable (A : Sinks ρ B m)

def part (j : Fin m) (M : Mat (deg j) ℚ_[p]) (i : Ix (deg j)) :=
  (fun a : Ix (deg j) => M a.1 a.2) ⬝ᵥ
    beta ρ (deg j) (twist j) ((A.snk j).atPoint i)

def place (j : Fin m) (M : Mat (deg j) ℚ_[p]) : Plus m → ℚ_[p]
  | none => 0
  | some a => slot j (A.part j M) a

@[simp] lemma same (j : Fin m) (M : Mat (deg j) ℚ_[p]) (i) :
    A.place j M (some ⟨j,i⟩) = A.part j M i := slot_same ..

lemma other {j l : Fin m} (hne : l ≠ j) (M : Mat (deg j) ℚ_[p]) (i : Ix (deg l)) :
    A.place j M (some ⟨l,i⟩) = 0 := slot_other hne _ _

def embed (j : Fin m) : Mat (deg j) ℚ_[p] →ₗ[ℚ_[p]] (Plus m → ℚ_[p]) where
  toFun := A.place j
  map_add' a b := by
    funext i
    rcases i with _ | ⟨l,i⟩
    · simp [place]
    by_cases e : l = j
    · subst l
      simp [part,dotProduct,add_mul,Finset.sum_add_distrib]
    simp [other A e]
  map_smul' c a := by
    funext i
    rcases i with _ | ⟨l,i⟩
    · simp [place]
    by_cases e : l = j
    · subst l
      simp [part,dotProduct,mul_assoc,Finset.mul_sum]
    simp [other A e]

lemma on_group (j : Fin m) (i : Ix (deg j))
    (hg : g ∈ (commutator GQ).topologicalClosure) :
    A.part j (act (deg j) (ρ g)) i = A.atCol g ⟨j,i⟩ := by
  have e := raw_dot ρ (deg j) (twist j) g ((A.snk j).atPoint i)
  unfold raw at e
  simp only [vanish (eps_cont p) hg,one_pow,one_mul] at e
  exact e

lemma mixed (A : Sinks ρ B m) :
    Mixed ρ Finset.univ A.embed (Pi.single none 1)
      (Submodule.span ℤ_[p] (Set.range A.source)) := by
  intro g hg
  apply Submodule.subset_span
  refine ⟨⟨g,quiet_derived 30 hg⟩,?_⟩
  funext i
  change A.bigCol g i = _
  rw [Pi.add_apply,Finset.sum_apply]
  rcases i with _ | ⟨j,i⟩
  · simp [bigCol,vanish (eps_cont p) hg,embed,place]
  rw [Finset.sum_eq_single j]
  · simp [bigCol,embed,A.on_group j i hg]
  · intro l _ hl
    exact A.other (Ne.symm hl) _ _
  simp

end Sinks

end
end HeckeResearch.Sampling
end

section
/-! Clearing the common denominator of the simultaneous trace basis. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

namespace Sinks
variable (A : Sinks ρ B m)

def testMatrix (j : Fin m) (i : Ix (deg j)) : Mat (deg j) ℚ_[p] :=
  Matrix.of fun a b => ((A.snk j).dual i (a,b) : ℚ_[p])

lemma part_test (j : Fin m) (i l : Ix (deg j)) :
    A.part j (A.testMatrix j i) l = if l=i then (p:ℚ_[p])^(sinkLoss B m) else 0 :=
  (A.snk j).at_dual i l

lemma test (j : Fin m) (i : Ix (deg j)) :
    A.embed j (A.testMatrix j i) =
    (p:ℚ_[p])^(sinkLoss B m) • Pi.single (some ⟨j,i⟩) (1:ℚ_[p]) := by
  funext a
  change A.place _ _ a = _
  rcases a with _ | ⟨l,k⟩
  · simp [place]
  by_cases e : l = j
  · subst l
    rw [same,part_test]
    by_cases he : k = i <;> simp [he]
  have h : (some ⟨l,k⟩:Plus m) ≠ some ⟨j,i⟩ := fun h =>
    e (congrArg Sigma.fst (Option.some.inj h))
  simp [A.other e,h]

theorem wide (hr : rich ρ B) (ht : 2*m ≤ p^t) :
    Thick (Set.range A.source) (jointLoss B t m) := by
  have he := A.mixed.generate hr deg_inj deg_pos deg_le ht
  rw [Finset.card_univ,Fintype.card_fin] at he
  rintro (_|⟨j,i⟩)
  · exact deepen he.1 (Nat.le_add_right ..)
  have hu : ∀ a b, ‖A.testMatrix j i a b‖ ≤ 1 :=
    fun a b => PadicInt.norm_le_one ((A.snk j).dual i (a,b))
  have hv := all_units (he.2 j (mem_univ _)) hu
  rw [test,← mul_smul,← pow_add] at hv
  exact hv

lemma select (hr : rich ρ B) (ht : 2*m ≤ p^t) :
    Nonempty (Sampler A.source (jointLoss B t m)) := by
  let _ := kernel_compact 30
  exact sample (A.cont hr) (A.wide hr ht)

end Sinks

structure SamplingFamily (ρ : GQ →* M₂ ℚ_[p]) (B t m : ℕ) extends Sinks ρ B m where
  src : Sampler toSinks.source (jointLoss B t m)

theorem system_exists (hr : rich ρ B) (ht : 2*m ≤ p^t) :
    Nonempty (SamplingFamily ρ B t m) := by
  obtain ⟨A⟩ := sinks_exist hr m
  obtain ⟨s⟩ := A.select hr ht
  exact ⟨A,s⟩

end
end HeckeResearch.Sampling
end

section
/-! Integral columns, individual character readouts, and a common left inverse. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

def epsZ (p : ℕ) [Fact p.Prime] (g : GQ) : ℤ_[p] := ⟨eps p g,eps_unit p g⟩

def coeffZ (hr : rich ρ B) (n k : ℕ) (g : GQ) : ℤ_[p] :=
  ⟨coeff ρ n k g,coeff_norm hr n k g⟩

lemma coeffZ_one (hr : rich ρ B) (n k : ℕ) :
    coeffZ hr n k 1 = ((n+1:ℕ) : ℤ_[p]) := by
  apply PadicInt.ext
  rw [PadicInt.coe_natCast]
  exact coeff_one ρ n k

lemma reduce_eq {x y : ℤ_[p]} (h : ‖(x:ℚ_[p])-y‖ ≤ ‖(p:ℚ_[p])‖^n) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow,PadicInt.norm_def,PadicInt.coe_sub]
  rwa [← norm_pow,Padic.norm_p_pow] at h

lemma divisible {x y : ℤ_[p]} (h : ‖(x:ℚ_[p])-y‖ ≤ ‖(p:ℚ_[p])‖) :
    (p:ℤ_[p]) ∣ x-y := by
  have e := reduce_eq (x:=x) (y:=y) (n:=1) (by simpa using h)
  rwa [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    pow_one,Ideal.mem_span_singleton] at e

namespace Sinks
variable (A : Sinks ρ B m) (hr : rich ρ B)

def col (g : GQ) (a : Axis m) : ℤ_[p] :=
  coeffZ hr (deg a.1) (twist a.1) (g*A.whereAt a)

def row (j : Fin m) (h : GQ) : Axis m → ℤ_[p] :=
  slot j ((A.snk j).weights h)

lemma pair (j : Fin m) (g h : GQ) :
    A.row j h ⬝ᵥ A.col hr g = coeffZ hr (deg j) (twist j) (g*h) := by
  rw [row,slot_dot]
  apply PadicInt.ext
  rw [dotProduct,PadicInt.coe_sum]
  simp only [PadicInt.coe_mul]
  exact coef_expand (A.snk j) g h

lemma identity (j : Fin m) (g : GQ) :
    A.row j g⁻¹ ⬝ᵥ A.col hr g = ((deg j+1:ℕ):ℤ_[p]) := by
  rw [pair,mul_inv_cancel,coeffZ_one]

def left (hm : 2 ≤ m) (g : GQ) : Axis m → ℤ_[p] :=
  (2:ℤ_[p]) • A.row ⟨0,by omega⟩ g⁻¹ - A.row ⟨1,by omega⟩ g⁻¹

lemma left_apply (hm : 2 ≤ m) (g : GQ) : A.left hm g ⬝ᵥ A.col hr g = 1 := by
  rw [left,sub_dotProduct,smul_dotProduct,identity,identity,smul_eq_mul]
  norm_num [deg]

def combine (a : Fin m → ℤ) (h : GQ) : Axis m → ℤ_[p] :=
  ∑ j, (a j : ℤ_[p]) • A.row j h

lemma combine_apply (a : Fin m → ℤ) (g h : GQ) :
    A.combine a h ⬝ᵥ A.col hr g =
    ∑ j, (a j:ℤ_[p]) * coeffZ hr (deg j) (twist j) (g*h) := by
  rw [combine,sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul,pair]

def wholeCol (g : GQ) : Plus m → ℤ_[p]
  | none => epsZ p g ^ weight m
  | some a => A.col hr g a

lemma wholeCol_val (g : GQ) (i : Plus m) :
    (A.wholeCol hr g i : ℚ_[p]) = A.bigCol g i := by
  cases i
  · exact PadicInt.coe_pow _ _
  rfl

end Sinks

end
end HeckeResearch.Sampling
end

section
/-! The precision required to distinguish rows and augmented source directions. -/

open Finset Filter
open DeltaShadowAngles
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory
open scoped Real Classical Topology ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace HeckeResearch.Sampling
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n m B t k : ℕ}
  {ρ : GQ →* M₂ ℚ_[p]} {g h : GQ}

def coarse (B t m : ℕ) := 1 + jointLoss B t m

lemma Sampler.parity {ι Z : Type} [Fintype ι] [DecidableEq ι] {f : Z → ι → ℚ_[p]}
    (A : Sampler f n) {x : Z} {i : ι}
    (h : ∀ l, ‖f x l - f (A.atPoint i) l‖ ≤ ‖(p:ℚ_[p])‖^(1+n)) (j) :
    (p:ℤ_[p]) ∣ A.weights x j - (if j=i then 1 else 0) := by
  apply divisible
  by_cases e : j = i <;> simpa [e] using A.proximity h j

lemma Sinks.row_parity (A : Sinks ρ B m) {hr : rich ρ B} (a : Axis m)
    (he : label hr 30 (coarse B t m) h = label hr 30 (coarse B t m) (A.whereAt a))
    (b : Axis m) :
    (p:ℤ_[p]) ∣ A.row a.1 h b - if b=a then 1 else 0 := by
  rcases a with ⟨j,i⟩
  rcases b with ⟨l,k⟩
  by_cases e : l = j
  · subst l
    have hu : 1 + sinkLoss B m ≤ coarse B t m := by unfold coarse jointLoss;omega
    have hd := (label_agree he).1.lower hu
    have hw := (A.snk j).parity (x:=h) (i:=i) (beta_paired hr hd _ _) k
    simpa [row] using hw
  simp [row,slot_other e,e]

namespace SamplingFamily
variable (T : SamplingFamily ρ B t m) (hr : rich ρ B)

lemma decode (x : Kernel 30) (i : Plus m) :
    T.src.dual i ⬝ᵥ T.wholeCol hr x = (p:ℤ_[p])^(jointLoss B t m) * T.src.weights x i := by
  apply PadicInt.ext
  rw [dotProduct,PadicInt.coe_sum]
  simp only [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,Sinks.wholeCol_val]
  exact T.src.apply_dual x i

lemma src_parity {x : Kernel 30} {i : Plus m}
    (e : label hr 30 (coarse B t m) x =
      label hr 30 (coarse B t m) (T.src.atPoint i)) (j) :
    (p:ℤ_[p]) ∣ T.src.weights x j - (if j=i then 1 else 0) :=
  T.src.parity (T.close hr e) j

end SamplingFamily

def size (m : ℕ) := Fintype.card (Axis m)
def index (m : ℕ) : Fin (size m) ≃ Axis m := (Fintype.equivFin _).symm
def augIndex (m : ℕ) : Fin (size m+1) ≃ Plus m :=
  (finSuccEquiv _).trans (Equiv.optionCongr (index m))

variable {M r : ℕ}
def shrink {ι : Type} (M : ℕ) (e : Fin r ≃ ι) (v : ι → ℤ_[p]) : Fin r → ZMod (p^M) :=
  PadicInt.toZModPow M ∘ v ∘ e

lemma shrink_dot {ι : Type} [Fintype ι] (M : ℕ) (e : Fin r ≃ ι)
    (v w : ι → ℤ_[p]) :
    shrink M e v ⬝ᵥ shrink M e w = PadicInt.toZModPow M (v ⬝ᵥ w) := by
  rw [RingHom.map_dotProduct,dotProduct,dotProduct]
  exact e.sum_comp (fun i => PadicInt.toZModPow M (v i) * PadicInt.toZModPow M (w i))

lemma shrink_parity {ι : Type} [DecidableEq ι] (M : ℕ) (e : Fin r ≃ ι)
    (v : ι → ℤ_[p]) {i : Fin r} (h : ∀ a, (p:ℤ_[p]) ∣ v a - if a=e i then 1 else 0)
    (j : Fin r) : (p:ZMod (p^M)) ∣ shrink M e v j - if j=i then 1 else 0 := by
  have he := map_dvd (PadicInt.toZModPow M) (h (e j))
  simpa [shrink,apply_ite] using he

end
end HeckeResearch.Sampling
end
