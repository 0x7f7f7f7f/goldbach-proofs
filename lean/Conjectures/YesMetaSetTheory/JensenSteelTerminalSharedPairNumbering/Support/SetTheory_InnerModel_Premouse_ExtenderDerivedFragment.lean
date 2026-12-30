import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_Premouse_ExtenderFactor

/-! # 截短超幂映射在被测子集上的图

原映射在被测集合上的值由扩张子图读取。短映射给出 α 内的子集，
因子映射固定 α 以下的各点，故这个子集恰是原值和 α 的交集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 在被测子集上，实际短映射的限制就是按长度截取的扩张子。 -/
theorem je_fragment_short_map_l (k : M.Models KP)
    {c S A R d V B T e U C W q j p κ α D E F H : M.Domain}
    (src : Spred_d (kp_pair_l k) c S A R)
    (short : Spred_d (kp_pair_l k) d V B T)
    (full : Spred_d (kp_pair_l k) e U C W)
    (shortMap : Spred_s0map_d (kp_pair_l k) c R d T q src.1 short.1)
    (factor : Spred_s0map_d (kp_pair_l k) d T e W j short.1 full.1)
    (ts : M.TransitiveSet S) (tv : M.TransitiveSet V)
    (kα : Rd_entry_d κ α q) (fixed : ∀ x, M.mem x α → Rd_entry_d x x j)
    (fn : Fn0_d D E F)
    (measured : ∀ x, M.mem x D → M.mem x S ∧ M.MemberSubset x κ)
    (derived : ∀ {x y}, Rd_entry_d x y F → Rd_entry_d x y p)
    (commute : ∀ {x g y}, Rd_entry_d x g q → Rd_entry_d x y p → Rd_entry_d g y j)
    (fragment : Je_fragment_d α F H) :
    ∀ x z, Rd_entry_d x z H ↔ M.mem x D ∧ Rd_entry_d x z q := by
  have cutValue {x g y} (xD : M.mem x D) (xg : Rd_entry_d x g q)
      (xy : Rd_entry_d x y F) : Ra_cut_d α y g := by
    have gα := (shortMap.subset_l (kp_pair_l k) k src short ts tv xg kα).mp (measured x xD).2
    have gy := commute xg (derived xy)
    refine ra_cut_iff_l.mpr fun t => ⟨?_, ?_⟩
    · intro tg
      have tα := gα t tg
      exact ⟨(factor.mem_l k short full (fixed t tα) gy).mp tg, tα⟩
    · rintro ⟨ty, tα⟩
      exact (factor.mem_l k short full (fixed t tα) gy).mpr ty
  intro x z
  constructor
  · intro xz
    obtain ⟨y, xy, cut⟩ := (fragment.entry_l k).mp xz
    have xD := (fn.bound_l xy).1
    obtain ⟨g, _, xg⟩ := shortMap.inject.1.2.2 x (measured x xD).1
    have eq := ra_cut_unique_l k.1 (cutValue xD xg xy) cut
    exact ⟨xD, eq ▸ xg⟩
  · rintro ⟨xD, xz⟩
    obtain ⟨y, _, xy⟩ := fn.2.1 x xD
    exact (fragment.entry_l k).mpr ⟨y, xy, cutValue xD xz xy⟩

end YesMetaZFC.SetTheory.InnerModel
