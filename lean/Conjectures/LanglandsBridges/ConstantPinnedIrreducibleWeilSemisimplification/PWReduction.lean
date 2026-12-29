import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWDefs
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDefs
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.TransferTrace

/-! Comparison of reductivity on the given group and on its closed matrix image. -/

noncomputable section
open scoped Classical Matrix
namespace PW
open UPEC (Mat Vec matRep)

variable {k G : Type} [Field k] [Group G] {n : ℕ}

theorem red_matrix (A : G →* Mat k n) (K : Subgroup G)
    (hK : ∀ x : Mat k n, (∀ f, van A (K : Set G) f → ev f x = 0) → ∃ g ∈ K, A g = x)
    (hr : red A (K : Set G)) : UPEC.Red (A.comp K.subtype) := by
  classical
  intro N hN hstab
  have hlift (x : Mat k n) (hx : x ∈ N) : ∃ g ∈ K, A g = x := by
    apply hK
    intro f hf
    exact (hN x hx).2.2 f (fun h => hf h h.property)
  have inv (g : G) : (A g)⁻¹ = A g⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, mul_inv_cancel, map_one]
  let H : Subgroup G :=
    { carrier := {g | g ∈ K ∧ A g ∈ N}
      one_mem' := ⟨K.one_mem, by rw [map_one]; exact N.one_mem⟩
      mul_mem' := by
        intro x y hx hy
        refine ⟨K.mul_mem hx.1 hy.1, ?_⟩
        rw [map_mul]
        exact N.mul_mem hx.2 hy.2
      inv_mem' := by
        intro x hx
        refine ⟨K.inv_mem hx.1, ?_⟩
        rw [← inv]
        exact (hN _ hx.2).1 }
  have hs (x : G) (hx : x ∈ H) :
      x ∈ zar A K ∧ (A x - 1)^n = 0 ∧ ∀ g ∈ K, g * x * g⁻¹ ∈ H := by
    refine ⟨fun _ hf => hf x hx.1, (hN _ hx.2).2.1, ?_⟩
    intro g hg
    refine ⟨K.mul_mem (K.mul_mem hg hx.1) (K.inv_mem hg), ?_⟩
    rw [map_mul, map_mul]
    exact hstab _ hx.2 ⟨g, hg⟩
  intro x hx
  obtain ⟨g,hg,rfl⟩ := hlift x hx
  exact (congrArg A (hr H hs g ⟨hg,hx⟩)).trans (map_one A)

variable [CharZero k]

theorem unipotent_torsion (x : Mat k n) (d : ℕ) (hd : 0 < d) (he : x^d = 1)
    (m : ℕ) (hn : (x-1)^m = 0) : x = 1 := by
  induction m with
  | zero =>
    rw [pow_zero] at hn
    exact (mul_one x).symm.trans (by rw [hn, mul_zero])
  | succ m ih =>
    cases m with
    | zero => exact sub_eq_zero.mp (by simpa using hn)
    | succ m =>
      apply ih
      let t := (x-1)^m
      let y := (x-1)^(m+1)
      have hx : x*y = y := by
        have : (x-1)*y = 0 := by rw [show y = (x-1)^(m+1) from rfl, ← pow_succ', hn]
        rwa [sub_mul, one_mul, sub_eq_zero] at this
      have ht : x*t = t+y := by
        have : (x-1)*t = y := (pow_succ' _ _).symm
        rw [sub_mul, one_mul] at this
        rw [add_comm, ← this, sub_add_cancel]
      have h (i : ℕ) : x^i*t = t+i • y := by
        induction i with
        | zero => simp
        | succ i hi => rw [pow_succ', mul_assoc, hi, mul_add, ht, mul_smul_comm,
            hx, add_assoc, succ_nsmul, add_comm y]
      have hy : d • y = 0 := by
        have hz := h d
        rw [he, one_mul] at hz
        exact add_left_cancel (show t + d • y = t + 0 by rw [← hz, add_zero])
      rw [← Nat.cast_smul_eq_nsmul k] at hy
      exact (smul_eq_zero.mp hy).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

theorem meet_nontrivial {C : Type} [Group C] [Finite C]
    (A : G →* Mat k n) (π : G →* C) (hi : Function.Injective A)
    {H : Subgroup G} (hne : H ≠ ⊥) (hu : ∀ g ∈ H, (A g-1)^n=0) :
    H ⊓ π.ker ≠ ⊥ := by
  intro h
  apply hne
  refine bot_unique (fun x hx => ?_)
  have hm : x ^ orderOf (π x) ∈ H ⊓ π.ker :=
    ⟨H.pow_mem hx _, by change π (x ^ orderOf (π x)) = 1; rw [map_pow, pow_orderOf_eq_one]⟩
  rw [h, Subgroup.mem_bot] at hm
  rw [Subgroup.mem_bot]
  apply hi
  rw [map_one]
  exact unipotent_torsion _ _ (orderOf_pos (π x)) (by rw [← map_pow, hm, map_one]) n (hu x hx)

end PW
