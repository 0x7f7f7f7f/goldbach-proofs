import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormEngel
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWLinear

noncomputable section
namespace PW

open Module

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {L U : Submodule k (End k V)}

private theorem central_nonzero (hle : U ≤ L) (hu : LieClosed U) (hnil : NilSpace U)
    (hne : U ≠ ⊥) : ∃ x ∈ U, x ≠ 0 ∧ ∀ z ∈ U, Commute x z := by
  obtain ⟨F, m, h0, hm, step⟩ := nil_ad_flag hu hnil
  obtain ⟨x, hx, hx'⟩ := U.ne_bot_iff.mp hne
  have hf : x ∈ F m := by rw [hm]; exact Submodule.mem_top
  clear hm
  induction m generalizing x with
  | zero => exact (hx' (by simpa only [h0, Submodule.mem_bot] using hf)).elim
  | succ m ih =>
    by_cases hc : ∀ z ∈ U, Commute x z
    · exact ⟨x, hx, hx', hc⟩
    push Not at hc
    obtain ⟨z, hz, hzx⟩ := hc
    have hn : z*x-x*z ≠ 0 := fun e => hzx (sub_eq_zero.mp e).symm
    exact ih (z*x-x*z) ((le_nrm hle hu hz).2 x hx) hn ((step _ _).mp hf z hz)

theorem central_eigen [CharZero k] [IsAlgClosed k]
    (hle : U ≤ L) (hu : LieClosed U) (hnil : NilSpace U) (hne : U ≠ ⊥)
    (X : End k V) (hX : X ∈ nrm L U) (hs : (adOp X).IsSemisimple) :
    ∃ x ∈ U, x ≠ 0 ∧ (∀ z ∈ U, Commute x z) ∧ ∃ a : k, X*x-x*X = a • x := by
  let Z : Submodule k (End k V) := UPEC.closedSubspace k
    {x | x ∈ U ∧ ∀ z ∈ U, Commute x z}
    ⟨U.zero_mem, fun z _ => Commute.zero_left z⟩
    (fun hx hy => ⟨U.add_mem hx.1 hy.1, fun z hz => (hx.2 z hz).add_left (hy.2 z hz)⟩)
    (fun a _ hx => ⟨U.smul_mem a hx.1, fun z hz => (hx.2 z hz).smul_left a⟩)
  have hZ (x : End k V) (hx : x ∈ Z) : adOp X x ∈ Z := by
    refine ⟨hX.2 x hx.1, ?_⟩
    intro z hz
    change (X*x-x*X)*z = z*(X*x-x*X)
    have he : (X*x-x*X)*z - z*(X*x-x*X) =
        X*(x*z-z*x) - (x*z-z*x)*X - (x*(X*z-z*X)-(X*z-z*X)*x) := by noncomm_ring
    rw [← sub_eq_zero, he, (hx.2 z hz).eq, (hx.2 _ (hX.2 z hz)).eq]
    simp
  obtain ⟨x,hx,hx',hc⟩ := central_nonzero hle hu hnil hne
  by_contra h
  apply hx'
  refine eigen_induction hs Z hZ (fun y => y = 0) ?_ rfl ?_ x ⟨hx,hc⟩
  · intro a y hy he
    by_contra hne'
    exact h ⟨y, hy.1, hne', hy.2, a, he⟩
  · intro y z hy hz
    rw [hy, hz, zero_add]

end PW
