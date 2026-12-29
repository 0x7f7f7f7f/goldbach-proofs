import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWGrade
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormFixed
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWSpan

noncomputable section
namespace PW
open Module Module.End

variable {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H]
  {L T : Submodule k (End k V)} {X : End k V}

private theorem central_orth_stable (hl : LieClosed L)
    (hcen : ∀ z ∈ T, ∀ y : End k V, Commute X y → Commute z y)
    (x : End k V) (hx : x ∈ L) (hc : Commute X x) (y : End k V) (hy : y ∈ orth L T) :
    x*y-y*x ∈ orth L T := by
  refine ⟨hl hx hy.1, ?_⟩
  intro z hz
  rw [trace_bracket, LinearMap.trace_mul_comm, trace_bracket,
    sub_eq_zero.mpr (hcen z hz x hc).eq, mul_zero, map_zero]

private theorem span_scalar (S : Set (End k V)) (a : k)
    (h : ∀ z ∈ S, ∃ b : k, ∀ y : End k V, X*y-y*X = a • y → z*y-y*z = b • y)
    (D : End k V) (hd : D ∈ Submodule.span k S) :
    ∃ b : k, ∀ y : End k V, X*y-y*X = a • y → D*y-y*D = b • y := by
  induction hd using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨b,hb⟩ := hu
    obtain ⟨c,hc⟩ := hv
    refine ⟨b+c, ?_⟩
    intro y hy
    rw [add_mul, mul_add, add_sub_add_comm, hb y hy, hc y hy, add_smul]
  | smul s u _ hu =>
    obtain ⟨b,hb⟩ := hu
    refine ⟨s*b, ?_⟩
    intro y hy
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hb y hy, smul_smul]

variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k V]

-- In the zero grade the orthogonal to the replicas consists of nilpotents.
-- If nonzero, it contains a central one by Engel. The trace pairing then
-- kills that element on every grade, which contradicts nondegeneracy.
private theorem span_of_central (hl : LieClosed L) (hnd : orth L L ≤ ⊥)
    (hX : X ∈ L) (hs : (adOp X).IsSemisimple) (hle : T ≤ L)
    (hcen : ∀ z ∈ T, ∀ y : End k V, Commute X y → Commute z y)
    (honly : ∀ x ∈ L, Commute X x → ∀ y : End k V, Commute X y → y ≠ 0 →
      ∀ b : k, x*y-y*x = b • y → b = 0)
    (hnil : ∀ y ∈ orth L T, Commute X y → IsNilpotent y)
    (D : End k V) (hD : D ∈ L) (hc : Commute X D) : D ∈ T := by
  let P := L ⊓ (adOp X).eigenspace 0
  let W := P ⊓ orth L T
  have hp : LieClosed P := grade_zero_lie hl X
  have hw : W = ⊥ := by
    by_contra hn
    have hst (x : End k V) (hx : x ∈ P) (y : End k V) (hy : y ∈ W) : x*y-y*x ∈ W :=
      ⟨hp hx hy.1, central_orth_stable hl hcen x hx.1 (adOp_zero.mp hx.2) y hy.2⟩
    obtain ⟨z,hz,hz',hcomm⟩ := engel_fixed P W hp hst
      (fun x hx y hy => honly x hx.1 (adOp_zero.mp hx.2) y (adOp_zero.mp hy.1.2)) hn
    have he := adOp_zero.mp hz.1.2
    have hu := hnil z hz.2 he
    apply hz'
    change z ∈ (⊥ : Submodule k (End k V))
    apply hnd
    refine ⟨hz.1.1, trace_zero_grade hs (fun y hy => hl hX hy) he ?_⟩
    intro y hy hc'
    have hzy := (hcomm y ⟨hy,adOp_zero.mpr hc'⟩).symm.isNilpotent_mul_right hu
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hzy).eq_zero
  apply orth_orth_le hle hnd
  refine ⟨hD, trace_zero_grade hs (central_orth_stable hl hcen X hX (Commute.refl X)) hc ?_⟩
  intro y hy hc'
  have hz : y ∈ W := ⟨⟨hy.1, adOp_zero.mpr hc'⟩, hy⟩
  rw [(Submodule.eq_bot_iff _).mp hw y hz, mul_zero, map_zero]

theorem diagonal_centralizer (π : Representation k H V) (U : Submodule k (End k V))
    (hl : LieClosed (UPEC.tangSpace π))
    (hnd : orth (UPEC.tangSpace π) (UPEC.tangSpace π) ≤ ⊥)
    (X : End k V) (hX : X ∈ nrm (UPEC.tangSpace π) U)
    (hs : (adOp X).IsSemisimple) (hr : Uniform π U X)
    (h0 : ∀ z ∈ UPEC.tangSpace π, Commute X z → z ∈ nrm (UPEC.tangSpace π) U)
    (D : End k V) (hD : D ∈ UPEC.tangSpace π) (hc : Commute X D) :
    (⨆ μ : k, D.eigenspace μ) = ⊤ ∧
      ∀ a : k, ∃ b : k, ∀ y : End k V, X*y-y*X = a • y → D*y-y*D = b • y := by
  let S : Set (End k V) := {z | ∃ (Z : UPEC.Tangent k H) (f : k →ₗ[ℚ] ℚ),
    Z.act π ∈ nrm (UPEC.tangSpace π) U ∧ Commute X (Z.act π) ∧ z = (Z.replica f).act π}
  have hle : Submodule.span k S ≤ UPEC.tangSpace π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Z,f,_,_,rfl⟩
    exact ⟨Z.replica f, rfl⟩
  have cen (z : End k V) (hz : z ∈ S) (y : End k V) (hy : Commute X y) : Commute z y := by
    obtain ⟨Z,f,hZ,hc',rfl⟩ := hz
    exact hr.central hZ hc' f hy
  have hcen (z : End k V) (hz : z ∈ Submodule.span k S)
      (y : End k V) (hy : Commute X y) : Commute z y := by
    induction hz using Submodule.span_induction with
    | mem x hx => exact cen x hx y hy
    | zero => exact Commute.zero_left _
    | add _ _ _ _ i j => exact i.add_left j
    | smul r _ _ i => exact i.smul_left r
  have hnil (y : End k V) (hy : y ∈ orth (UPEC.tangSpace π) (Submodule.span k S))
      (hy' : Commute X y) : IsNilpotent y := by
    obtain ⟨Z,rfl⟩ := UPEC.mem_tangSpace.mp hy.1
    apply Z.nilpotent_of_trace_replica π
    intro f
    exact hy.2 _ (Submodule.subset_span ⟨Z,f,h0 _ hy.1 hy',hy',rfl⟩)
  have hspan := span_of_central hl hnd hX.1 hs hle hcen
    (fun x hx hxc y hy hn _ he => hr.only_zero (h0 _ hx hxc) hxc hy hn he) hnil D hD hc
  constructor
  · refine span_diagonal S ?_ ?_ D hspan
    · rintro _ ⟨Z,f,_,_,rfl⟩
      have he := Joint.split_add Joint.split_zero
        (Joint.replica_refines 0 π Z (Commute.zero_left _) f) 1
      rw [Nat.cast_one, one_smul, zero_add] at he
      exact Joint.semisimple he
    · intro x hx y hy
      exact cen x hx y (cen y hy X (Commute.refl X)).symm
  · intro a
    apply span_scalar S a _ D hspan
    rintro _ ⟨Z,f,hz,hc',rfl⟩
    exact hr Z hz hc' f a

end PW
