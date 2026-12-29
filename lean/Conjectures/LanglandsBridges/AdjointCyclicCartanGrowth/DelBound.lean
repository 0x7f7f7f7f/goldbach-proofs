import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Primitive
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.DefMembership

noncomputable section
open scoped Classical
namespace ACG

variable {A X K : Type} [Field K] {n : ℕ} {f : List A → K}

theorem deg.del (hf : deg n f) : deg n (ACG.del K n f) := by
  intro w hw
  by_contra h
  have hz : f w = 0 := Classical.byContradiction fun hn => h (hf w hn)
  have hr : f (w.rotate 1) = 0 := by
    by_contra hn
    exact h ((List.length_rotate w 1).symm.trans (hf _ hn))
  exact hw (by simp [ACG.del, hz, hr])

variable [Fintype A] {q : A → X → K}

theorem del_mem_defCocycle (hf : f ∈ DefFns q n) : del K n f ∈ DefCocycle q n := by
  obtain ⟨hd, hg⟩ := mem_defFns.mp hf
  exact mem_defCocycle.mpr ⟨hd.del, hg.del_cons n, del_cycsum n f⟩

def defDel (q : A → X → K) (n : ℕ) : DefFns q n →ₗ[K] DefCocycle q n where
  toFun f := ⟨del K n f.val, del_mem_defCocycle f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext w
    simp only [del, Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext w
    simp only [del, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem mem_ker_defDel {u : DefFns q n} :
    u ∈ LinearMap.ker (defDel q n) ↔ u.val ∈ DefTrace q n := by
  obtain ⟨hd, hg⟩ := mem_defFns.mp u.property
  rw [LinearMap.mem_ker, mem_defTrace]
  constructor
  · intro h
    refine ⟨hd, hg, fun w => sub_eq_zero.mp ?_⟩
    exact congrArg (fun t : DefCocycle q n => t.val w) h
  · rintro ⟨_, _, hs⟩
    exact Subtype.ext (funext fun w => sub_eq_zero.mpr (hs w))

theorem ker_defDel_map (q : A → X → K) (n : ℕ) :
    (LinearMap.ker (defDel q n)).map (DefFns q n).subtype = DefTrace q n := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_ker_defDel.mp hu
  · intro hf
    obtain ⟨hd, hg, _⟩ := mem_defTrace.mp hf
    exact ⟨⟨f, mem_defFns.mpr ⟨hd, hg⟩⟩, mem_ker_defDel.mpr hf, rfl⟩

theorem del_bound {A X K : Type} [Fintype A] [DecidableEq A] [Field K]
    {q : A → X → K} (n : ℕ) :
    Module.finrank K (DefFns q n) ≤ Module.finrank K (DefTrace q n) +
      Module.finrank K (DefCocycle q n) := by
  have he := (Submodule.equivMapOfInjective (DefFns q n).subtype
    (DefFns q n).injective_subtype (LinearMap.ker (defDel q n))).finrank_eq
  rw [ker_defDel_map] at he
  rw [← (defDel q n).finrank_range_add_finrank_ker, he, Nat.add_comm]
  exact Nat.add_le_add le_rfl (LinearMap.range (defDel q n)).finrank_le

end ACG
