import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Tests
import Mathlib.Topology.Separation.CompletelyRegular

/-
SPDX-License-Identifier: Apache-2.0

A hypothetical embedding gives a real observable detecting a unit value
at one argument. Only finitely many factors are needed, so there is a
countable cover on which the tests of the preceding file apply.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace

structure Detector where
  p : K
  h : Y → ℝ
  cont : Continuous h
  low : h (zero.atPos 0) = 0
  high : ∀ y, read y p = 1 → h y = 1
  F : ℕ → Set Y
  cover : ∀ y, ∃ n, y ∈ F n
  test : ∀ n, Tested p (F n) h

theorem Tested.comp {p : K} {A : Set Y} {T W : Type} [TopologicalSpace T]
    [TopologicalSpace W] {f : Y → T} (t : Tested p A f)
    {h : T → W} (c : Continuous h) : Tested p A (h ∘ f) :=
  ⟨t.miss, fun x _ vo xv => t.localize x _ (vo.preimage c) xv⟩

theorem finite_window {W : ℕ → Type} [∀ n, TopologicalSpace (W n)]
    (f : Y → ∀ n, W n) (e : IsEmbedding f) (p : K) :
    ∃ (s : Finset ℕ) (U : Set (∀ i : s, W i.val)), IsOpen U ∧
      (fun i : s => f (zero.atPos 0) i.val) ∈ U ∧
      ∀ y, read y p = 1 → (fun i : s => f y i.val) ∉ U := by
  let A := {y : Y | read y p < 1}
  have op : IsOpen A := isOpen_lt (read_cont p) continuous_const
  obtain ⟨O,oo,eq⟩ := e.isInducing.isOpen_iff.mp op
  obtain ⟨s,v,vo,incl⟩ := isOpen_pi_iff.mp oo (f (zero.atPos 0))
    (show zero.atPos 0 ∈ f ⁻¹' O by rw [eq]; exact (zero_lt_one : (0 : ℝ) < 1))
  let U : Set (∀ i : s, W i.val) := ⋂ i : s, {x | x i ∈ v i.val}
  refine ⟨s,U,isOpen_iInter_of_finite fun i =>
    (vo i.val i.property).1.preimage (continuous_apply i),
    mem_iInter.mpr fun i => (vo i.val i.property).2, fun y h hy => ?_⟩
  have h' : y ∈ f ⁻¹' O := incl (a := f y) fun j hj =>
    mem_iInter.mp hy ⟨j,hj⟩
  rw [eq] at h'
  exact lt_irrefl _ ((show read y p < 1 from h').trans_le h.ge)

theorem get_detector (hy : Mu Y) : Nonempty Detector := by
  classical
  obtain ⟨W,t,lay,f,e⟩ := hy
  let : ∀ n, T2Space (W n) := fun n => (lay n).1
  let : ∀ n, ParacompactSpace (W n) := fun n => (lay n).2.1
  choose M mc met using fun n => (lay n).2.2
  obtain ⟨p,tp⟩ := all_tests W f e.continuous M
    (fun n k => (met n k).1) (fun n k => (met n k).2)
  obtain ⟨s,U,ou,inU,miss⟩ := finite_window f e p
  let g (y : Y) (i : s) : W i.val := f y i.val
  have cg : Continuous g :=
    continuous_pi fun i => (continuous_apply i.val).comp e.continuous
  obtain ⟨ψ,cψ,lo,hi⟩ := CompletelyRegularSpace.completely_regular_isOpen _ U ou inU
  let D := fun z => (ψ z).val
  have cd : Continuous D := continuous_subtype_val.comp cψ
  let A (i : s) (k : ℕ) := (fun y => g y i) ⁻¹' M i.val k
  have cov (i : s) (y : Y) : ∃ k, y ∈ A i k := by
    change ∃ k, g y i ∈ M i.val k
    exact mem_iUnion.mp (show g y i ∈ ⋃ k, M i.val k by rw [mc]; exact mem_univ _)
  obtain ⟨F,covF,tF⟩ := product_tests g A cov fun i => tp i.val
  refine ⟨⟨p,D ∘ g,cd.comp cg,?_,?_,F,covF,fun n => (tF n).comp cd⟩⟩
  · exact congrArg Subtype.val lo
  · intro y h
    exact congrArg Subtype.val (hi (show g y ∈ Uᶜ from miss y h))

end SplitGraph
