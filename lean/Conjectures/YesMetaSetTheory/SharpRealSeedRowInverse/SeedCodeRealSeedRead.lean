import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeBlueprintInverse
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 原相对锐锋码行读取种子实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 这是「第 k 个自然数属于种子谓词」的命名形式。没有轨道参数，
    第 0 槽是实数名字，第 1 槽是填充赋值所需的默认点。 -/
noncomputable def sharp_seed_numeral_query_m (k : Nat) : Formula 1 2 :=
  Formula.existsMem (.bound 0) (num0_m k .newest)

/-- 对每个标准自然数，先固定同一条闭查询的编译、元数与码位，再读取原图的
    任意单参数行。传递载体上的有界查询恰好判定该数是否属于原种子。 -/
theoremₛ sharp_seed_real_row_query_l
    {ω κ c X R B u H C Q S P T J A F G : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (BX : M.MemberSubset B X) (point : M.mem u X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B u C Q S P T J A F)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H J G) (k : Nat) :
    ∃ len f l F' r num bit, ∃ vars : Fin 2 → M.Domain,
      Num_d 0 len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω f l F' r ∧ (∀ i, Num_d i.val (vars i)) ∧
      Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F' r vars (sharp_seed_numeral_query_m k) ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω f num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      ∀ {a p original x : M.Domain}, M.mem a B → Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) p →
        Rd_entry_d p original G → Num_d k x → (M.mem bit original ↔ M.mem x a) := by
  let formula := sharp_seed_numeral_query_m k
  have closed : formula.FreeClosed :=
    (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, num0_closed_l k .newest rfl⟩
  have bounded : formula.IsDelta0 := .existsMem _ (num0_delta_l k .newest)
  obtain_dep ⟨f, l, F', r, vars, form, numbers, compiled⟩ := source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw formula closed
  obtain ⟨len, hlen⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain ⟨one, hone⟩ := num_exists_l (ZF.modelsKP Z) 1
  have lenNat := num_mem_l Z.1 hw hlen
  obtain ⟨num, number⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
  have numNat := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw number
  let oω := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (oω.mem numNat) (oω.mem lenNat)
  let ords : Fin 0 → M.Domain := Fin.elim0
  obtain ⟨s, emptySeq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) ords
  have intoH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s len H :=
    emptySeq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hlen (fun i => Fin.elim0 i)
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s len :=
    ⟨⟨⟨oω.mem lenNat, intoH.1, intoH.2.1⟩, fun i hi => (hlen i hi).elim⟩,
      fun i hi => (hlen i hi).elim⟩
  refine ⟨len, f, l, F', r, num, bit, vars, hlen, form, numbers, compiled, number, pair,
    oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw numNat lenNat pair, ?_⟩
  intro a p original x ha params entry hx
  have hp : M.mem p Q := (family.params p).mpr
    ⟨one, num_mem_l Z.1 hw hone, params.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hone (fun _ => ha)⟩
  obtain_dep ⟨j, hj, task, _⟩ := family.index_l Z ((family.codes f).mpr ⟨l, F', r, form⟩) lenNat hp
  have lookup := read j f len p num bit original s hj task number pair entry
    (fn0_of_function_l (ZF.modelsKP Z) intoH) increasing
  let names : Fin 1 → M.Domain := fun _ => a
  let η := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 ords names u
    (fun i => Fin.elim0 i) (fun _ => BX a ha) point
  have decode : Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u len f p s ↔ Formula.satisfies η formula :=
    pr_compile_read_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 (n := 0) (m := 1) formula vars form numbers compiled
      ords names hlen emptySeq params (fun i => Fin.elim0 i) (fun _ => ha) BX point
  let ρ := image_env_l Subtype.val η
  have name : (.bound (0 : Fin 2) : Term 2).eval ρ = a := by
    change Pr_values_l ords names u (0 : Fin 2) = a
    have slot : (0 : Fin 2) = (Fin.natAdd 0 (0 : Fin 1)).castSucc := Fin.ext rfl
    rw [slot, Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_right]
  have query : Formula.satisfies ρ formula ↔ M.mem x a := by
    change Formula.satisfies ρ (Formula.existsMem (.bound 0) (num0_m k .newest)) ↔ M.mem x a
    rw [Formula.satisfies_existsMem_iff, name]
    constructor
    · rintro ⟨y, hy, sat⟩
      have numberY : Num_d k y := (num0_sat_l Z.1 k (ρ.push y) .newest).mp sat
      exact num_unique_l Z.1 numberY hx ▸ hy
    · intro hxA
      exact ⟨x, hxA, (num0_sat_l Z.1 k (ρ.push x) .newest).mpr hx⟩
  exact lookup.trans (decode.trans ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) source tr bounded η).trans query))

/-- 两个内部实数的单参数行若是同一个原图值，两个种子便逐自然数一致。
    标准性只用于把逐标准数码的读法扩展为对整个内部 ω 的识别。 -/
theoremₛ sharp_seed_real_of_same_row_l
    {ω κ c X R B u H C Q S P T J A F G a b p q original : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (BX : M.MemberSubset B X) (point : M.mem u X)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B u C Q S P T J A F)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H J G)
    (ha : M.mem a B) (hb : M.mem b B) (realA : M.MemberSubset a ω) (realB : M.MemberSubset b ω)
    (paramA : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) p) (paramB : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => b) q)
    (entryA : Rd_entry_d p original G) (entryB : Rd_entry_d q original G) : a = b := by
  have agrees (x : M.Domain) (hx : M.mem x ω) : M.mem x a ↔ M.mem x b := by
    obtain ⟨k, numeral⟩ := std x hx
    obtain ⟨_, _, _, _, _, _, bit, _, _, _, _, _, _, _, _, query⟩ :=
      sharp_seed_real_row_query_l Z hw source tr BX point family read k
    exact (query ha paramA entryA numeral).symm.trans (query hb paramB entryB numeral)
  exact Z.1.eq_of_same_members a b (fun x =>
    ⟨fun hx => (agrees x (realA x hx)).mp hx, fun hx => (agrees x (realB x hx)).mpr hx⟩)

end YesMetaZFC.SetTheory.InnerModel
