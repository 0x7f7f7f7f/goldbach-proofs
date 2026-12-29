import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LimitingSections
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DedekindGaps
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PlaceFibres
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DivisionTheorem
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalCounts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.MovingDivisors in the Goldbach archive (Apache-2.0).

section MoveGenerators

/-! Actual rational limits generate both the subspace and its ideal. -/

open Module TensorProduct
open scoped TensorProduct Classical
noncomputable section
namespace CuspMove

variable {A : Type} [CommRing A] [Algebra ℚ A] {p c : ℕ} [Fact p.Prime]
    {l : Ultrafilter ℕ} {U : Submodule ℚ A}

def generators (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ) (P : ℕ → Submodule ℚ U) :
    Set (ℂ_[p] ⊗[ℚ] A) :=
  U.subtype.baseChange ℂ_[p] ''
    {z | ∃ x : ℕ → U, (∀ n, x n ∈ P n) ∧ Approaches l x z}

theorem specialize_span (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ) (P : ℕ → Submodule ℚ U) :
    specialize p l P = Submodule.span ℂ_[p] (generators p l P) := by
  rw [specialize,limitSubspace,Submodule.map_span]
  rfl

theorem ideal_span (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ) (P : ℕ → Submodule ℚ U) :
    Ideal.span (specialize p l P : Set (ℂ_[p] ⊗[ℚ] A)) =
    Ideal.span (generators p l P) := by
  rw [specialize_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    exact (show Submodule.span ℂ_[p] (generators p l P) ≤
      (Ideal.span (generators p l P)).restrictScalars ℂ_[p] from
        Submodule.span_le.mpr fun _ h => Ideal.subset_span h)
  · exact Ideal.span_mono Submodule.subset_span

theorem generator_high {P : ℕ → Submodule ℚ U}
    (D : Filtration ℂ_[p] (ℂ_[p] ⊗[ℚ] A) c) {x : ℂ_[p] ⊗[ℚ] A}
    (hx : x ∈ specialize p l P) (hx₀ : x ≠ 0) :
    ∃ u ∈ generators p l P, u ≠ 0 ∧ D.d x ≤ D.d u := by
  by_contra! hn
  rw [specialize_span] at hx
  by_cases hd : D.d x = 0
  · have htop : Submodule.span ℂ_[p] (generators p l P) ≤ ⊥ :=
      Submodule.span_le.mpr fun u hu => by
        change u = 0
        by_contra he
        have := hn u hu he
        omega
    exact hx₀ (htop hx)
  have htop : Submodule.span ℂ_[p] (generators p l P) ≤ D.V (D.d x - 1) := by
    apply Submodule.span_le.mpr
    intro u hu
    by_cases he : u = 0
    · rw [he]
      exact zero_mem _
    have := hn u hu he
    exact D.mem.mpr (by omega)
  have := D.mem.mp (htop hx)
  omega

end CuspMove

end
end MoveGenerators

section MoveDescent

/-!
A rational limit in the Cp-span of rational limits is itself attainable.
The projection used on coefficients need only be Qp-linear. It is
applied to exact equalities after passing to the limit.
-/

open Module Filter TensorProduct
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {p : ℕ} [Fact p.Prime] {l : Ultrafilter ℕ} {E : Type}
    [AddCommGroup E] [Module ℚ E]

theorem Approaches.rational {x : ℕ → E} {z : ℂ_[p] ⊗[ℚ] E}
    (h : Approaches l x z) (g : E →ₗ[ℚ] ℚ) :
    ∃ y : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] y = extendLinear p g z := by
  have hc : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) :=
    (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range
  exact hc.mem_of_tendsto (h g) (Eventually.of_forall fun n =>
    ⟨↑(g (x n)), map_ratCast _ _⟩)

theorem approximate_rat (hl : (l : Filter ℕ) ≤ atTop) (x : ℚ_[p]) :
    ∃ t : ℕ → ℚ,
      Tendsto (fun n => (t n : ℂ_[p])) (l : Filter ℕ) (𝓝 (algebraMap ℚ_[p] ℂ_[p] x)) := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (Padic.denseRange_ratCast p x)
  choose t he using hs
  have hc := (continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto x
  refine ⟨t,?_⟩
  simpa only [Function.comp_def,←he,map_ratCast] using hc.comp (ht.mono_left hl)

theorem descend (hl : (l : Filter ℕ) ≤ atTop) (U : ℕ → Submodule ℚ E)
    {x : ℕ → E} {z : ℂ_[p] ⊗[ℚ] E} (h : Approaches l x z)
    (hz : z ∈ limitSubspace p l U) :
    ∃ w : ℕ → E, (∀ n, w n ∈ U n) ∧ Approaches l w z := by
  let ι := algebraMap ℚ_[p] ℂ_[p]
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
  have hmul (a b : ℂ_[p]) (hb : ∃ t, ι t = b) : ι (π (a*b)) = ι (π a) * b := by
    obtain ⟨t,rfl⟩ := hb
    have he : a * ι t = t • a := (mul_comm _ _).trans (Algebra.smul_def t a).symm
    rw [he,map_smul,smul_eq_mul,map_mul,mul_comm]
  have aux : ∀ a : ℂ_[p], ∃ w : ℕ → E, (∀ n, w n ∈ U n) ∧ ∀ g : E →ₗ[ℚ] ℚ,
      Tendsto (fun i => (g (w i) : ℂ_[p])) (l : Filter ℕ)
        (𝓝 (ι (π (a * extendLinear p g z)))) := by
    clear h
    unfold limitSubspace at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y,hy,hz⟩ := hz
      intro a
      obtain ⟨t,ht⟩ := approximate_rat hl (π a)
      refine ⟨_,fun n => (U n).smul_mem (t n) (hy n),fun g => ?_⟩
      rw [hmul _ _ (hz.rational g)]
      simp only [map_smul,smul_eq_mul,Rat.cast_mul]
      exact ht.mul (hz g)
    | zero =>
      intro a
      exact ⟨fun _ => 0,fun _ => zero_mem _,fun g => by simp⟩
    | add u v _ _ hu hv =>
      intro a
      obtain ⟨r,hr,hr'⟩ := hu a
      obtain ⟨s,hs,hs'⟩ := hv a
      refine ⟨fun n => r n+s n,fun n => add_mem (hr n) (hs n),fun g => ?_⟩
      simp only [map_add,mul_add,Rat.cast_add]
      exact (hr' g).add (hs' g)
    | smul b u _ hu =>
      intro a
      simpa only [map_smul,smul_eq_mul,mul_assoc] using hu (a*b)
  obtain ⟨w,hw,hw'⟩ := aux 1
  refine ⟨w,hw,fun g => ?_⟩
  have ht := hw' g
  rw [hmul _ _ (h.rational g),hπ,map_one,one_mul] at ht
  exact ht

end CuspMove

end
end MoveDescent

section MoveIndices

/-! Two reindexings with the same limiting ultrafilter and strictly ordered indices. -/

open Filter TensorProduct
open scoped TensorProduct
noncomputable section
namespace CuspMove

theorem indices (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ (m : Ultrafilter ℕ) (i j : ℕ → ℕ), (m : Filter ℕ) ≤ atTop ∧
      Tendsto i (m : Filter ℕ) l ∧ Tendsto j (m : Filter ℕ) l ∧
      ∀ᶠ n in (m : Filter ℕ), j n < i n := by
  let m := l.bind (fun b => l.map (fun a => Nat.pair a b))
  let i := fun a => (Nat.unpair a).1
  let j := fun a => (Nat.unpair a).2
  have hf (P : ℕ → Prop)
      (h : ∀ᶠ b in (l : Filter ℕ), ∀ᶠ a in (l : Filter ℕ), P (Nat.pair a b)) :
      ∀ᶠ n in (m : Filter ℕ), P n := h
  have hi : Tendsto i (m : Filter ℕ) l := by
    intro S hS
    apply hf (fun n => i n ∈ S)
    exact Eventually.of_forall fun b => by simpa [i] using
      (show ∀ᶠ a in (l : Filter ℕ), a ∈ S from hS)
  refine ⟨m,i,j,?_,hi,?_,?_⟩
  · have h : Tendsto id (m : Filter ℕ) atTop :=
      tendsto_atTop_mono (fun n => Nat.unpair_left_le n) (hi.mono_right hl)
    simpa only [Tendsto,map_id] using h
  · intro S hS
    apply hf (fun n => j n ∈ S)
    exact (show ∀ᶠ b in (l : Filter ℕ), b ∈ S from hS).mono fun b hb =>
      Eventually.of_forall fun a => by simpa [j] using hb
  · apply hf
    refine Eventually.of_forall fun b => ?_
    simpa only [i,j,Nat.unpair_pair] using ((eventually_gt_atTop b).filter_mono hl)

theorem Approaches.reindex {p : ℕ} [Fact p.Prime] {E : Type}
    [AddCommGroup E] [Module ℚ E] {l m : Ultrafilter ℕ}
    {x : ℕ → E} {z : ℂ_[p] ⊗[ℚ] E} (h : Approaches l x z)
    {i : ℕ → ℕ} (hi : Tendsto i (m : Filter ℕ) l) :
    Approaches m (fun n => x (i n)) z :=
  fun g => (h g).comp hi

end CuspMove

end
end MoveIndices

section MoveMixed

/-!
A relation in a product of limiting ideals has rational approximants
with mixed vanishing conditions, in some fixed finite filtration degree.
-/

open Module Filter TensorProduct
open scoped TensorProduct Pointwise Classical
noncomputable section
namespace CuspMove

variable {A : Type} [CommRing A] [Algebra ℚ A] {p : ℕ} [Fact p.Prime]
    {m l : Ultrafilter ℕ} {U : Submodule ℚ A}

theorem add_levels {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {W : ℕ → Submodule k E} (hW : Monotone W) {x y : E}
    (hx : ∃ d, x ∈ W d) (hy : ∃ d, y ∈ W d) :
    ∃ d, x+y ∈ W d := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  exact ⟨max r s,add_mem (hW (le_max_left _ _) hr) (hW (le_max_right _ _) hs)⟩

theorem limits_mono (p : ℕ) [Fact p.Prime] (m : Ultrafilter ℕ)
    (W : ℕ → ℕ → Submodule ℚ A) (hW : Monotone W) :
    Monotone (fun d => limitSubspace p m (W d)) := by
  intro r s hrs
  apply Submodule.span_mono
  rintro _ ⟨x,hx,h⟩
  exact ⟨x,fun n => hW hrs n (hx n),h⟩

theorem mixed_span [FiniteDimensional ℚ U] (P Q : ℕ → Submodule ℚ U)
    {i j : ℕ → ℕ} (hi : Tendsto i (m : Filter ℕ) l) (hj : Tendsto j (m : Filter ℕ) l)
    (W : ℕ → ℕ → Submodule ℚ A) (hW : Monotone W)
    (hm : ∀ a : A, ∃ d, ∀ n, ∀ x ∈ P (i n), ∀ y ∈ Q (j n), a*((x:A)*(y:A)) ∈ W d n)
    {b : ℂ_[p] ⊗[ℚ] A}
    (hb : b ∈ Ideal.span (specialize p l P : Set (ℂ_[p] ⊗[ℚ] A)) *
        Ideal.span (specialize p l Q : Set (ℂ_[p] ⊗[ℚ] A))) :
    ∃ d, b ∈ limitSubspace p m (W d) := by
  have hw := limits_mono p m W hW
  rw [ideal_span,ideal_span,Ideal.span_mul_span] at hb
  suffices h : ∀ a : ℂ_[p] ⊗[ℚ] A, ∃ d, a*b ∈ limitSubspace p m (W d) by
    simpa only [one_mul] using h 1
  induction hb using Submodule.span_induction with
  | zero => exact fun a => ⟨0,by rw [mul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    intro a
    rw [mul_add]
    exact add_levels hw (hx a) (hy a)
  | smul r x _ hx =>
    intro a
    rw [smul_eq_mul,←mul_assoc]
    exact hx (a*r)
  | mem b hb =>
    obtain ⟨_,⟨u,⟨x,hx,hu⟩,rfl⟩,_,⟨v,⟨y,hy,hv⟩,rfl⟩,rfl⟩ := hb
    intro a
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨0,by rw [zero_mul]; exact zero_mem _⟩
    | add a b ha hb => rw [add_mul]; exact add_levels hw ha hb
    | tmul r a =>
      obtain ⟨d,hd⟩ := hm a
      have hxy := (hu.reindex hi).mul U.subtype ((hv.reindex hj).map U.subtype)
      have h := hxy.map (Algebra.lmul ℚ A a)
      rw [lmul_variable] at h
      have he : r ⊗ₜ[ℚ] a = r • ((1 : ℂ_[p]) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [he,smul_mul_assoc]
      refine ⟨d,Submodule.smul_mem _ _ (Submodule.subset_span ?_)⟩
      exact ⟨_,fun n => hd n _ (hx (i n)) _ (hy (j n)),h⟩

end CuspMove

end
end MoveMixed

section MoveAsymptotic

/-!
Rational mixed sections with no loss at infinity. The two leading degrees
are witnessed by actual sequences and all three limits are nonzero.
-/

open Module TensorProduct Filter
open scoped TensorProduct Classical
noncomputable section
namespace CuspMove.Chart

variable {A : Type} [CommRing A] [Algebra ℚ A] {c : ℕ} (C : Chart A c)
  [IsDedekindDomain A] [Algebra.FiniteType ℚ A]

theorem mixed_sections (p : ℕ) [Fact p.Prime]
    (P Q : ℕ → Submodule ℚ (C.U (4*c)))
    (hP : ∀ n, finrank ℚ (C.U (4*c)) ≤ finrank ℚ (P n) + c)
    (hQ : ∀ n, finrank ℚ (C.U (4*c)) ≤ finrank ℚ (Q n) + c)
    (h : ℕ → C.U (2*c)) (hh : ∀ n, h n ≠ 0)
    (hpq : ∀ n, ∀ x ∈ P n, ∀ y ∈ Q n,
      ∃ z : C.U (6*c), (x:A)*(y:A) = (h n:A)*(z:A))
    (W : ℕ → ℕ → ℕ → Submodule ℚ A) (hW : Monotone W)
    (hw : ∀ a : A, ∃ d, ∀ i j, ∀ x ∈ P i, ∀ y ∈ Q j, a*((x:A)*(y:A)) ∈ W d i j) :
    ∃ (m : Ultrafilter ℕ) (i j : ℕ → ℕ) (d : ℕ)
      (u v : ℕ → C.U (4*c)) (w : ℕ → A)
      (u₀ v₀ w₀ : ℂ_[p] ⊗[ℚ] A), (∀ᶠ n in (m : Filter ℕ), j n < i n) ∧
        (∀ n, u n ∈ P (i n)) ∧ (∀ n, v n ∈ Q (j n)) ∧ (∀ n, w n ∈ W d (i n) (j n)) ∧
        u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ w₀ ≠ 0 ∧
        Approaches m (fun n => (u n : A)) u₀ ∧ Approaches m (fun n => (v n : A)) v₀ ∧
        Approaches m w w₀ ∧ C.degree w₀ + 6*c ≤ C.degree u₀ + C.degree v₀ := by
  haveI := C.finite (4*c)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨m,i,j,hm,hi,hj,hij⟩ := indices l (Ultrafilter.of_le _)
  obtain ⟨a,b,hb,ha,hb',x,hx,y,hy,hx₀,hy₀,hd⟩ := C.exact_limit p l P Q hP hQ h hh hpq
  let W' := fun d n => W d (i n) (j n)
  have hW' : Monotone W' := fun _ _ he n => hW he _ _
  have hw' (r : A) : ∃ d, ∀ n, ∀ x ∈ P (i n), ∀ y ∈ Q (j n),
      r*((x:A)*(y:A)) ∈ W' d n := by
    obtain ⟨d,hd'⟩ := hw r
    exact ⟨d,fun n => hd' _ _⟩
  obtain ⟨d,hd'⟩ := mixed_span P Q hi hj W' hW' hw' hb'
  obtain ⟨w,hwm,hw₀⟩ := descend hm (W' d) (ha.reindex hi) hd'
  obtain ⟨_,⟨u₀,⟨u,hu,hu'⟩,rfl⟩,hu₀,hdu⟩ :=
    generator_high (C.filtration ℂ_[p]) hx hx₀
  obtain ⟨_,⟨v₀,⟨v,hv,hv'⟩,rfl⟩,hv₀,hdv⟩ :=
    generator_high (C.filtration ℂ_[p]) hy hy₀
  exact ⟨m,i,j,d,fun n => u (i n),fun n => v (j n),w,_,_,b,hij,
    fun n => hu _,fun n => hv _,hwm,hu₀,hv₀,hb,
    (hu'.reindex hi).map (C.U (4*c)).subtype,
    (hv'.reindex hj).map (C.U (4*c)).subtype,hw₀,
    hd ▸ Nat.add_le_add hdu hdv⟩

end CuspMove.Chart

end
end MoveAsymptotic

section MoveLinearSystem

/-!
Realize sections with vanishing conditions as actual rational subspaces
of the one-point filtration. The same construction is used at 4c and
at an arbitrary higher degree, for the mixed products.
-/

open Curve Module CuspField
open scoped Classical
noncomputable section
namespace CuspMove

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p] (D : Model p K)

def withZeros (n : ℕ) (Z : Divisor ℚ K) : Submodule ℚ (D.affineSections n) :=
  (point D.o n - Z).sections.comap
    (D.o.affineRing.val.toLinearMap.comp (D.affineSections n).subtype)

theorem withZeros_mem {n : ℕ} {Z : Divisor ℚ K} {a : D.affineSections n} :
    a ∈ withZeros D n Z ↔ a.val.val ∈ (point D.o n - Z).sections := Iff.rfl

def withZerosEquiv (n : ℕ) {Z : Divisor ℚ K} (hZ : 0 ≤ Z) :
    withZeros D n Z ≃ₗ[ℚ] (point D.o n - Z).sections where
  toFun f := ⟨f.val.val.val,f.property⟩
  invFun f := by
    have hv : f.val ∈ D.V n :=
      Divisor.sections_mono (sub_le_self (point D.o n) hZ) f.property
    exact ⟨⟨⟨f.val,(D.mem_V.mp hv).1⟩,hv⟩,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem withZeros_rank [IsFunctionField ℚ K] (n : ℕ) {Z : Divisor ℚ K} (hZ : 0 ≤ Z)
    {c : ℕ} (hz : Z.deg = c) :
    finrank ℚ (D.affineSections n) ≤ finrank ℚ (withZeros D n Z) + c := by
  rw [(D.toSections n).finrank_eq,(withZerosEquiv D n hZ).finrank_eq]
  exact codimension D hZ hz

def affineZeros (n : ℕ) (Z : Divisor ℚ K) : Submodule ℚ D.o.affineRing :=
  (point D.o n - Z).sections.comap D.o.affineRing.val.toLinearMap

theorem affineZeros_mono {n m : ℕ} (hnm : n ≤ m) (Z : Divisor ℚ K) :
    affineZeros D n Z ≤ affineZeros D m Z := by
  intro a ha
  exact Divisor.sections_mono (sub_le_sub (point_mono D.o hnm) (le_refl Z)) (show a.val ∈ (point D.o n - Z).sections from ha)

variable [IsFunctionField ℚ K] {c n : ℕ} {x : Place ℚ K}

def Pair.productSection (G : Pair D.o x c n) : D.affineSections (2*c) := by
  have hh : G.h ∈ D.V (2*c) :=
    (Divisor.mem_sections_iff_div_add_nonneg G.h_ne).mpr
      (G.pair ▸ add_nonneg G.pos G.pos')
  exact ⟨⟨G.h,(D.mem_V.mp hh).1⟩,hh⟩

theorem Pair.productSection_ne (G : Pair D.o x c n) : G.productSection D ≠ 0 :=
  fun e => G.h_ne (congrArg (fun f : D.affineSections (2*c) => f.val.val) e)

theorem Pair.product (G : Pair D.o x c n) (u : D.affineSections (4*c))
    (hu : u ∈ withZeros D (4*c) G.Z) (v : D.affineSections (4*c))
    (hv : v ∈ withZeros D (4*c) G.Y) :
    ∃ w : D.affineSections (6*c), u.val*v.val = (G.productSection D).val*w.val := by
  have he : (point D.o (4*c) - G.Z) + (point D.o (4*c) - G.Y) =
      -div ℚ G.h + point D.o (6*c) := by
    have h : point D.o (4*c) + point D.o (4*c) =
        point D.o (2*c) + point D.o (6*c) := by
      rw [←point_add,←point_add,show 4*c+4*c = 2*c+6*c by omega]
    rw [sub_add_sub_comm, h, G.pair]
    abel
  have huv := Divisor.mul_mem_sections ((withZeros_mem D).mp hu) ((withZeros_mem D).mp hv)
  rw [he] at huv
  let z := (G.h)⁻¹ * (u.val.val * v.val.val)
  have hz : z ∈ D.V (6*c) := by
    apply (Divisor.mul_mem_sections_iff (k := ℚ) (inv_ne_zero G.h_ne)).mpr
    rw [div_inv]
    exact huv
  refine ⟨⟨⟨z,(D.mem_V.mp hz).1⟩,hz⟩,?_⟩
  apply Subtype.ext
  change u.val.val * v.val.val = G.h * z
  unfold z
  rw [mul_inv_cancel_left₀ G.h_ne]

end CuspMove

end
end MoveLinearSystem

section MoveRepresentative

/-! Computing the remaining divisor of a mixed section. -/

open Curve Module CuspField
open scoped Classical
noncomputable section
namespace CuspMove

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p] (D : Model p K)
    {c i j d : ℕ} {x : Place ℚ K}

def mixedSpace (G : ∀ n, Pair D.o x c n) (d i j : ℕ) : Submodule ℚ D.o.affineRing :=
  affineZeros D (8*c+d) ((G i).Z+(G j).Y)

theorem mixedSpace_mono (G : ∀ n, Pair D.o x c n) : Monotone (mixedSpace D G) :=
  fun _ _ h _ _ => affineZeros_mono D (Nat.add_le_add_left h _) _

theorem mixedSpace_prod (G : ∀ n, Pair D.o x c n) (a : D.o.affineRing) :
    ∃ d, ∀ i j, ∀ u ∈ withZeros D (4*c) (G i).Z, ∀ v ∈ withZeros D (4*c) (G j).Y,
      a*(u.val*v.val) ∈ mixedSpace D G d i j := by
  obtain ⟨d,hd⟩ := D.affine_iff.mp a.property
  refine ⟨d,fun i j u hu v hv => ?_⟩
  have h := Divisor.mul_mem_sections hd (Divisor.mul_mem_sections
    ((withZeros_mem D).mp hu) ((withZeros_mem D).mp hv))
  change a.val*(u.val.val*v.val.val) ∈ (point D.o (8*c+d) - ((G i).Z+(G j).Y)).sections
  have he : point D.o (8*c+d) - ((G i).Z+(G j).Y) =
      point D.o d + ((point D.o (4*c) - (G i).Z) + (point D.o (4*c) - (G j).Y)) := by
    rw [show 8*c = 4*c+4*c by omega,point_add,point_add]
    abel
  rw [he]
  exact h

theorem mixedSpace_le (G : ∀ n, Pair D.o x c n) (d i j : ℕ) :
    mixedSpace D G d i j ≤ D.affineSections (8*c+d) := by
  intro a ha
  exact Divisor.sections_mono (sub_le_self (point D.o (8*c+d))
    (add_nonneg (G i).pos (G j).pos')) (show a.val ∈ (point D.o (8*c+d) -
      ((G i).Z+(G j).Y)).sections from ha)

variable [IsFunctionField ℚ K]

theorem representative (G : ∀ n, Pair D.o x c n) (hij : j < i) {w : D.o.affineRing}
    (hw : w ∈ mixedSpace D G d i j) (hw₀ : w ≠ 0) :
    ∃ R : Divisor ℚ K, 0 ≤ R ∧ R.deg = ↑(6*c+d) ∧
      div ℚ w.val + point D.o (8*c+d) = R + ((G i).Z+(G j).Y) ∧
      ∃ f : K, f ≠ 0 ∧ div ℚ f =
        point x (i-j) - point D.o (i-j) - (R - point D.o (6*c+d)) := by
  let R := div ℚ w.val + (point D.o (8*c+d) - ((G i).Z+(G j).Y))
  have hn : w.val ≠ 0 := fun e => hw₀ (Subtype.ext e)
  have hR : 0 ≤ R := (Divisor.mem_sections_iff_div_add_nonneg hn).mp hw
  refine ⟨R,hR,?_,?_,(G i).g * (G j).h * (G j).g⁻¹ * w.val⁻¹,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (G i).g_ne (G j).h_ne)
      (inv_ne_zero (G j).g_ne)) (inv_ne_zero hn),?_⟩
  · unfold R
    rw [map_add,deg_div,map_sub,map_add,(G i).deg,(G j).deg',point_degree D.deg_o]
    omega
  · unfold R
    abel
  · rw [Curve.div_mul (mul_ne_zero (mul_ne_zero (G i).g_ne (G j).h_ne) (inv_ne_zero (G j).g_ne))
        (inv_ne_zero hn),
      Curve.div_mul (mul_ne_zero (G i).g_ne (G j).h_ne) (inv_ne_zero (G j).g_ne),
      Curve.div_mul (G i).g_ne (G j).h_ne,Curve.div_inv,Curve.div_inv]
    have hz : (G j).Y = div ℚ (G j).h + point D.o (2*c) - (G j).Z := by
      rw [←(G j).pair]
      abel
    have h₁ : point D.o (c+i) = point D.o (c+j) + point D.o (i-j) := by
      rw [←point_add,show c+j+(i-j) = c+i by omega]
    have h₂ : point x i = point x j + point x (i-j) := by
      rw [←point_add,Nat.add_sub_of_le hij.le]
    have h₃ : point D.o (8*c+d) = point D.o (2*c) + point D.o (6*c+d) := by
      rw [←point_add,show 2*c+(6*c+d) = 8*c+d by omega]
    unfold R
    rw [hz,(G i).left,(G j).left,h₁,h₂,h₃]
    abel

end CuspMove

end
end MoveRepresentative

section MoveCount

/-!
A local zero count criterion for moving multiples of rational divisors.
The number of residual points is fixed before the radius is specified.
-/

open Curve Module CuspField Filter TensorProduct
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

structure Counter (K : Type) [Field K] [Algebra ℚ K] where
  count : ℝ → Divisor ℚ K →+ ℤ
  pos : ∀ ρ : ℝ, 0 < ρ → ∀ E : Divisor ℚ K, 0 ≤ E → 0 ≤ count ρ E
  le_deg : ∀ ρ : ℝ, 0 < ρ → ∀ E : Divisor ℚ K, 0 ≤ E → count ρ E ≤ E.deg

def Accurate (C : Counter K) : Prop :=
  ∀ (m : Ultrafilter ℕ) (n : ℕ) (u : ℕ → D.o.affineRing)
    (b : ℂ_[p] ⊗[ℚ] D.o.affineRing),
    b ≠ 0 → (∀ t, u t ∈ D.affineSections n) → Approaches m u b →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ t in (m : Filter ℕ), u t ≠ 0 ∧
      C.count ρ (div ℚ (u t).val + point D.o n) = (n : ℤ) - (D.chart r).degree b

def Movable (C : Counter K) (x : Place ℚ K) : Prop :=
  ∃ s : ℕ, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ (m : ℕ) (R : Divisor ℚ K),
    0 < m ∧ 0 ≤ R ∧ R.deg = s ∧ C.count ρ R = R.deg ∧
    ∃ f : K, f ≠ 0 ∧ div ℚ f =
      point x m - point D.o m - (R - point D.o s)

theorem Counter.lower_bound [IsFunctionField ℚ K] (C : Counter K)
    {Z : Divisor ℚ K} {n : ℕ} {a : D.affineSections n}
    (ha : a ∈ withZeros D n Z) (hne : a.val ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    C.count ρ Z ≤ C.count ρ (div ℚ a.val.val + point D.o n) := by
  have h := (Divisor.mem_sections_iff_div_add_nonneg
    (show a.val.val ≠ 0 from fun h => hne (Subtype.ext h))).mp ((withZeros_mem D).mp ha)
  rw [←add_sub_assoc] at h
  have hx := C.pos ρ hρ _ h
  rwa [map_sub,sub_nonneg] at hx

theorem movable_of_accurate (C : Counter K) (hc : Accurate D r C)
    (x : Place ℚ K) (hx : x.deg = 1) : Movable D C x := by
  haveI := D.functionField r
  obtain ⟨_,hDed,hFt⟩ := D.affine_structure r
  let c := p^2
  let G : ∀ n, Pair D.o x c n := fun n => Classical.choice (pair_exists D r x hx n)
  let P := fun n => withZeros D (4*c) (G n).Z
  let Q := fun n => withZeros D (4*c) (G n).Y
  obtain ⟨l,i,j,d,u,v,w,a,b,h,hij,hu,hv,hw,ha,hb,hh,hum,hvm,hwm,hd⟩ :=
    (D.chart r).mixed_sections p P Q
      (fun n => withZeros_rank D _ (G n).pos (G n).deg)
      (fun n => withZeros_rank D _ (G n).pos' (G n).deg')
      (fun n => (G n).productSection D) (fun n => (G n).productSection_ne D)
      (fun n => (G n).product D) (mixedSpace D G) (mixedSpace_mono D G)
      (mixedSpace_prod D G)
  have h₁ := hc l (4*c) (fun n => (u n).val) a ha (fun n => (u n).property) hum
  have h₂ := hc l (4*c) (fun n => (v n).val) b hb (fun n => (v n).property) hvm
  have h₃ := hc l (8*c+d) w h hh (fun n => mixedSpace_le D G _ _ _ (hw n)) hwm
  refine ⟨6*c+d,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with ρ hρ h₁' h₂' h₃'
  obtain ⟨n,hn,⟨hu₀,heu⟩,⟨hv₀,hev⟩,hw₀,hew⟩ :=
    (hij.and (h₁'.and (h₂'.and h₃'))).exists
  obtain ⟨R,hR,hdeg,he,hf⟩ := representative D G hn (hw n) hw₀
  have hU := C.lower_bound D (hu n) hu₀ hρ
  have hV := C.lower_bound D (hv n) hv₀ hρ
  rw [heu] at hU
  rw [hev] at hV
  rw [he,map_add,map_add] at hew
  refine ⟨i n - j n,R,Nat.sub_pos_of_lt hn,hR,hdeg,
    (C.le_deg ρ hρ _ hR).antisymm ?_,hf⟩
  change (D.chart r).degree h + 6*c ≤ (D.chart r).degree a + (D.chart r).degree b at hd
  omega

end CuspMove

end
end MoveCount

section MoveGauss

/-! Realize the degree of a limiting section as an actual zero count. -/

open Curve Module CuspField Filter TensorProduct LaurentSeries DiskDivision
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

theorem accurate_of_count (C : Counter K)
    (hb : ∀ x : D.o.affineRing, ∃ B : ℝ, ∀ n : ℤ, ‖((D.e x).coeff n : ℂ_[p])‖ ≤ B)
    (hcount : ∀ n : ℕ, ∀ x ∈ D.affineSections n, x ≠ 0 → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∀ Z : Multiset ℂ_[p], ZerosOn ρ (expansion (D.chart r) p n x) Z →
        C.count ρ (div ℚ x.val + point D.o n) = Z.card) :
    Accurate D r C := by
  intro m n u b h₀ hu h
  let E := D.chart r
  haveI : FiniteDimensional ℚ (D.affineSections n) := E.finite n
  obtain ⟨B,hB⟩ := h.uniform E.e hu hb
  obtain ⟨L,F,hd,hF,hl,hn⟩ := leading E h₀ hu h
  have hn' : 0 < ‖PowerSeries.coeff L F‖ := norm_pos_iff.mpr hn
  have ht : Tendsto (fun ρ : ℝ => B * ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h₀ : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h₀.const_mul B
  have hu₀ : ∀ᶠ i in (m : Filter ℕ), u i ≠ 0 := by
    filter_upwards [(hF L).eventually (eventually_ne_nhds hn)]
      with i hi
    intro hzero
    apply hi
    rw [expansion_coeff,hzero,map_zero,HahnSeries.coeff_zero,Rat.cast_zero]
  have hG : ∀ᶠ t in (m : Filter ℕ), ∀ j, ‖PowerSeries.coeff j (expansion E p n (u t))‖ ≤ B := by
    filter_upwards [hB] with t ht' j
    rw [expansion_coeff]
    exact ht' _
  have hs : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 1 :=
    (gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds
  filter_upwards [self_mem_nhdsWithin,hs,ht.eventually (gt_mem_nhds hn')] with ρ hρ hρ' hlt
  have hz := eventually_zero_count_of_leading (show 0 < ρ from hρ) hρ' hF hG hl hlt
    (show 0 < ρ from hρ)
  filter_upwards [hu₀,hz] with t hne ht'
  obtain ⟨Z,hZ,hc,_⟩ := ht'
  exact ⟨hne,(hcount n (u t) (hu t) hne ρ hρ hρ' Z hZ).trans
    ((congrArg (Nat.cast : ℕ → ℤ) hc).trans hd)⟩

end CuspMove

end
end MoveGauss

section DiskMove

/-! Moving a rational class into a prescribed arbitrarily small disk at the cusp. -/

open Curve Filter CuspField CuspMove
open scoped Classical Topology
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y)

def Fibres.counter {o : Place ℚ K} (S : Fibres o ℓ) : Counter K where
  count := S.count
  pos ρ _ _ h := S.count_nonneg ρ h
  le_deg ρ _ _ h := S.count_le ρ h

theorem accurate : Accurate D r (fibres D r p).counter := by
  apply accurate_of_count D r
  · intro f
    obtain ⟨B,hB⟩ := CuspEval.bounded_extend p (D.both_bounded_affine r f.property).1
    refine ⟨B,fun n => ?_⟩
    simpa [CuspEval.coeff_extend] using hB n
  · intro n x hx hn ρ hρ hρ' Z hZ
    exact count_equals_card D r hρ hρ' hn (D.mem_affineSections.mp hx) hZ

theorem move (x : Place ℚ K) (hx : x.deg = 1) :
    ∃ s : ℕ, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ (m : ℕ) (R : Curve.Divisor ℚ K),
      0 < m ∧ 0 ≤ R ∧ R.deg = s ∧ (fibres D r p).count ρ R = R.deg ∧
      ∃ f : K, f ≠ 0 ∧ div ℚ f =
        point x m - point D.o m - (R - point D.o s) :=
  movable_of_accurate D r _ (accurate D r) x hx

end CuspZeros

end
end DiskMove
