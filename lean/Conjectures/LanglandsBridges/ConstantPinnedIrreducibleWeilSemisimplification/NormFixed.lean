import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWSandwich

noncomputable section
namespace PW

open Module

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem engel_fixed [CharZero k] [IsAlgClosed k] (P W : Submodule k (End k V))
    (hp : LieClosed P) (hst : ∀ x ∈ P, ∀ y ∈ W, x*y-y*x ∈ W)
    (hn : ∀ x ∈ P, ∀ y ∈ W, y ≠ 0 → ∀ b : k, x*y-y*x = b • y → b = 0)
    (hne : W ≠ ⊥) : ∃ y ∈ W, y ≠ 0 ∧ ∀ x ∈ P, Commute x y := by
  let R : Submodule k (End k W) := UPEC.closedSubspace k
    {d : End k W | ∃ x ∈ P, ∀ y : W, (d y).val = x*y.val-y.val*x}
    ⟨0, P.zero_mem, fun y => by simp⟩
    (by
      rintro d e ⟨x, hx, hd⟩ ⟨z, hz, he⟩
      refine ⟨x+z, P.add_mem hx hz, ?_⟩
      intro y
      rw [LinearMap.add_apply, Submodule.coe_add, hd y, he y, add_mul, mul_add]
      abel)
    (by
      rintro a d ⟨x, hx, hd⟩
      refine ⟨a • x, P.smul_mem _ hx, ?_⟩
      intro y
      rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, hd y, smul_mul_assoc,
        mul_smul_comm, smul_sub])
  have hr : LieClosed R := by
    rintro d e ⟨x, hx, hd⟩ ⟨z, hz, he⟩
    refine ⟨_, hp hx hz, ?_⟩
    intro y
    rw [LinearMap.sub_apply, Submodule.coe_sub, mul_apply_eq_comp, mul_apply_eq_comp,
      hd (e y), he (d y), hd y, he y]
    noncomm_ring
  have hn' : NilSpace R := by
    rintro d ⟨x, hx, hd⟩
    apply nil_of_eigen
    intro b y hy he
    apply hn x hx y.val y.property (fun h => hy (Subtype.ext h)) b
    rw [← hd y, he]
    rfl
  obtain ⟨F, m, h0, hm, step⟩ := nil_flag hr hn'
  obtain ⟨y, hy, hy'⟩ := W.ne_bot_iff.mp hne
  have hf : (⟨y,hy⟩ : W) ∈ F m := by rw [hm]; exact Submodule.mem_top
  clear hm
  induction m generalizing y with
  | zero => exact (hy' (congrArg Subtype.val ((Submodule.eq_bot_iff _).mp h0 _ hf))).elim
  | succ m ih =>
    by_cases hc : ∀ x ∈ P, Commute x y
    · exact ⟨y, hy, hy', hc⟩
    push Not at hc
    obtain ⟨x, hx, hxy⟩ := hc
    have hz : x*y-y*x ≠ 0 := fun he => hxy (sub_eq_zero.mp he)
    let d : End k W := (adOp x).restrict (fun v hv => hst x hx v hv)
    have hd : d ∈ R := ⟨x, hx, fun _ => rfl⟩
    exact ih _ (hst x hx y hy) hz ((step m _).mp hf d hd)

end PW
