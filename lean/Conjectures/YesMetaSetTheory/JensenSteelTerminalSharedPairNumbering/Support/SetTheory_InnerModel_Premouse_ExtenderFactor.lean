import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderCutpoint
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # Jensen 扩张子因子映射与切点

因子映射在截取界以下逐点固定。短超幂中以这些坐标为输入的函数值
仍低于截取界，故同一坐标在完整超幂中有相同函数值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem je_factor_function_l (k : M.Models KP)
    {c X A R d Y B T j a b f a' b' f' : M.Domain}
    (src : Spred_d (kp_pair_l k) c X A R)
    (dst : Spred_d (kp_pair_l k) d Y B T)
    (map : Spred_s0map_d (kp_pair_l k) c R d T j src.1 dst.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (aa : Rd_entry_d a a' j) (bb : Rd_entry_d b b' j) (ff : Rd_entry_d f f' j) :
    Fn0_d a b f ↔ Fn0_d a' b' f' := by
  let ρ (a b f : M.Domain) : Env M 3 := ⟨fun i => [a,b,f].get i, fun _ => f⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read a b f : Formula.satisfies (ρ a b f) φ ↔ Fn0_d a b f := fn0_sat_l k.1 ..
  have same : ∀ i, Rd_entry_d ((ρ a b f).bound i) ((ρ a' b' f').bound i) j :=
    Fin.cases aa (Fin.cases bb (Fin.cases ff (fun i => i.elim0)))
  have law := map.base_l (kp_pair_l k) k src dst tx ty (p := φ)
    (fn0_delta_l ..) (fn0_m_freeClosed _ _ _ rfl rfl rfl) (ρ a b f) (ρ a' b' f') same
  exact (read a b f).symm.trans (law.trans (read a' b' f'))

private theorem je_factor_evaluation_l (k : M.Models KP)
    {c V A R d U B T j α lam g h i : M.Domain}
    (src : Spred_d (kp_pair_l k) c V A R)
    (dst : Spred_d (kp_pair_l k) d U B T)
    (map : Spred_s0map_d (kp_pair_l k) c R d T j src.1 dst.1)
    (tv : M.TransitiveSet V) (tu : M.TransitiveSet U)
    (aLam : Rd_entry_d α lam j) (gh : Rd_entry_d g h j)
    (fixed : ∀ x, M.mem x α → Rd_entry_d x x j)
    (fn : Fn0_d α α g) (iα : M.mem i α) :
    ∀ v, Rd_entry_d i v g ↔ Rd_entry_d i v h := by
  have imageFn := (je_factor_function_l k src dst map tv tu aLam aLam gh).mp fn
  have forward v (iv : Rd_entry_d i v g) : Rd_entry_d i v h :=
    (map.entry_l k src dst tv tu (fixed i iα) (fixed v (fn.bound_l iv).2) gh).mp iv
  intro v
  refine ⟨forward v, fun iv => ?_⟩
  obtain ⟨w, _, iw⟩ := fn.2.1 i iα
  have eq : w = v := (fn0_function_l k imageFn).1.2 i w v (forward w iw) iv
  exact eq ▸ iw

/-- 短超幂的切点在完整超幂中满足同一个闭性判据。 -/
theorem je_cutpoint_factor_iff_l (k : M.Models KP)
    {c S A R d V B T e U C W q j p κ α lam ξ : M.Domain}
    (src : Spred_d (kp_pair_l k) c S A R)
    (short : Spred_d (kp_pair_l k) d V B T)
    (full : Spred_d (kp_pair_l k) e U C W)
    (shortMap : Spred_s0map_d (kp_pair_l k) c R d T q src.1 short.1)
    (factor : Spred_s0map_d (kp_pair_l k) d T e W j short.1 full.1)
    (ts : M.TransitiveSet S) (tv : M.TransitiveSet V) (tu : M.TransitiveSet U)
    (ord : M.IsOrdinal α) (ξα : M.mem ξ α)
    (kα : Rd_entry_d κ α q) (aLam : Rd_entry_d α lam j)
    (fixed : ∀ x, M.mem x α → Rd_entry_d x x j)
    (original : Fn0_d S U p)
    (commute : ∀ {f g h}, Rd_entry_d f g q → Rd_entry_d f h p → Rd_entry_d g h j) :
    Je_cutpoint_d S κ α q ξ ↔ Je_cutpoint_d S κ lam p ξ := by
  have ξLam := (factor.mem_l k short full (fixed ξ ξα) aLam).mp ξα
  have evaluation {f g h i v} (fn : Fn0_d κ κ f)
      (fg : Rd_entry_d f g q) (fh : Rd_entry_d f h p) (iξ : M.mem i ξ) :
      Rd_entry_d i v g ↔ Rd_entry_d i v h := by
    have fnG := (je_factor_function_l k src short shortMap ts tv kα kα fg).mp fn
    exact je_factor_evaluation_l k short full factor tv tu aLam (commute fg fh) fixed
      fnG (ord.transitive ξ ξα i iξ) v
  constructor
  · intro cut
    refine ⟨ξLam, ?_⟩
    intro f fS fn h fh i iξ v iv
    obtain ⟨g, _, fg⟩ := shortMap.inject.1.2.2 f fS
    exact cut.2 f fS fn g fg i iξ v ((evaluation fn fg fh iξ).mpr iv)
  · intro cut
    refine ⟨ξα, ?_⟩
    intro f fS fn g fg i iξ v iv
    obtain ⟨h, _, fh⟩ := original.2.1 f fS
    exact cut.2 f fS fn h fh i iξ v ((evaluation fn fg fh iξ).mp iv)

end YesMetaZFC.SetTheory.InnerModel
