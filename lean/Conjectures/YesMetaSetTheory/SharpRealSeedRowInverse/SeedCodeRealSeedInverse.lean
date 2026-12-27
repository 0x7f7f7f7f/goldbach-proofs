import Conjectures.YesMetaSetTheory.SharpRealSeedRowInverse.SeedCodeRealSeedRead

/-! # 原参数实数图在单实数参数上的内集逆图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sharp_seed_real_origin_d / sharp_seed_real_origin_m (zero one B G y a) in M using I :=
  ⟪∃ p, Formula.satisfies_isFunctionFromTo_iff(p, one, B) ∧ Rd_entry_d(zero, a, p) ∧ Rd_entry_d(p, y, G)⟫

variable (Z : M.Models ZF)

/-- 在原参数图的实际输出中取出单实数行，并构造回到原种子的内集双射。
    同一行的唯一性由固定码位读取定理给出。精确的边式可以直接消费原测度构造
    给出的单参数列和原图行。 -/
theoremₛ sharp_seed_real_row_inverse_l
    {ω κ c X R B u H C Q S P T J A F W G : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (BX : M.MemberSubset B X) (point : M.mem u X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B u C Q S P T J A F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Q W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H J G) :
    ∃ reals rows inverse, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) inverse rows reals ∧
      (∀ a, M.mem a reals ↔ M.mem a B ∧ M.MemberSubset a ω) ∧
      ∀ y a, Rd_entry_d y a inverse ↔ M.mem a reals ∧
        ∃ p, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) p ∧ Rd_entry_d p y G := by
  obtain ⟨zero, hzero⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain ⟨one, hone⟩ := num_exists_l (ZF.modelsKP Z) 1
  have origin_iff (y a : M.Domain) (ha : M.mem a B) :
      Sharp_seed_real_origin_d (kp_pair_l (ZF.modelsKP Z)) zero one B G y a ↔
        ∃ p, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) p ∧ Rd_entry_d p y G := by
    constructor
    · rintro ⟨p, func, head, row⟩
      obtain ⟨values, seq, _⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hone func
      have first : Rd_entry_d zero (values 0) p := (seq.entries zero (values 0)).mpr ⟨0, hzero, rfl⟩
      have atZero := func.1.2 zero (values 0) a first head
      have eq : values = fun _ => a := by
        funext i
        have slot : i = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        exact (congrArg values slot).trans atZero
      exact ⟨p, eq ▸ seq, row⟩
    · rintro ⟨p, seq, row⟩
      exact ⟨p, seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hone (fun _ => ha), (seq.entries zero a).mpr ⟨0, hzero, rfl⟩, row⟩
  obtainₛ reals, realSeeds := ⟪a ∈ B | a ⊆ ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ rows, originalRows := ⟪y ∈ W | ∃ a ∈ reals, Sharp_seed_real_origin_d(zero, one, B, G, y, a)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ inverse, fn, edge := ⟪y ∈ rows ↦ a ∈ reals |
    a ∈ reals ∧ Sharp_seed_real_origin_d(zero, one, B, G, y, a)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro y _ a b ha hb
    have aReal := (realSeeds a).mp ha.1
    have bReal := (realSeeds b).mp hb.1
    obtain ⟨p, ps, py⟩ := (origin_iff y a aReal.1).mp ha.2
    obtain ⟨q, qs, qy⟩ := (origin_iff y b bReal.1).mp hb.2
    exact sharp_seed_real_of_same_row_l Z hw std source tr BX point family read
      aReal.1 bReal.1 aReal.2 bReal.2 ps qs py qy
  have law (y a : M.Domain) : Rd_entry_d y a inverse ↔ M.mem a reals ∧
      ∃ p, Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) p ∧ Rd_entry_d p y G := by
    constructor
    · intro ya
      obtain ⟨_, ha, origin⟩ := (edge y a).mp ya
      exact ⟨ha, (origin_iff y a ((realSeeds a).mp ha).1).mp origin⟩
    · rintro ⟨ha, p, ps, py⟩
      have origin := (origin_iff y a ((realSeeds a).mp ha).1).mpr ⟨p, ps, py⟩
      have hy := (originalRows y).mpr ⟨graph.output_mem_of_pairMember py, a, ha, origin⟩
      exact (edge y a).mpr ⟨hy, ha, origin⟩
  refine ⟨reals, rows, inverse, ⟨⟨fn, ?_⟩, ?_⟩, realSeeds, law⟩
  · intro y z a ya za
    obtain ⟨_, p, ps, py⟩ := (law y a).mp ya
    obtain ⟨_, q, qs, qz⟩ := (law z a).mp za
    have same := ps.unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 qs
    subst q
    exact graph.1.2 p y z py qz
  · intro a ha
    have haB := ((realSeeds a).mp ha).1
    obtain ⟨p, ps⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) (fun _ : Fin 1 => a)
    have hp : M.mem p Q := (family.params p).mpr
      ⟨one, num_mem_l Z.1 hw hone, ps.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hone (fun _ => haB)⟩
    obtain ⟨y, _, py⟩ := graph.2.2 p hp
    have ya := (law y a).mpr ⟨ha, p, ps, py⟩
    exact ⟨y, fn.input_mem_of_pairMember ya, ya⟩

end YesMetaZFC.SetTheory.InnerModel
