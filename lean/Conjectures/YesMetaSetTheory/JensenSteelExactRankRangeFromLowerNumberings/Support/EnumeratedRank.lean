import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence

namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 固定编号的实际初等图固定该编号所枚举的内部秩层。 -/
theoremₛ Smap_d.enumerated_rank_fixed_l {ω c d X R Y S j ℓ V μ e}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (fixLevel : Rd_entry_d ℓ ℓ j) (fixμ : Rd_entry_d μ μ j)
    (fixIndex : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (hV : M.mem V X) (rank : Vr_d X ℓ V) (he : M.mem e X)
    (fn : Fn0_d μ V e) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e μ V) :
    M.mem V Y ∧ Vr_d Y ℓ V ∧ Rd_entry_d V V j ∧
      ∀ x, M.mem x V → Rd_entry_d x x j := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨W, hW, VW⟩ := map.1.1.2.2 V hV
  obtain_dep ⟨f, _, ef⟩ := map.1.1.2.2 e he
  have rankW := (map.hierarchy_l Z hω tx ty mx my fixLevel VW).mp rank
  have fnf := (map.function_l Z hω tx ty mx my fixμ VW ef).mp fn
  let φ : Formula 1 3 := .forallMem (.bound 1)
    (.existsMem (.bound 3) (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ρ (A g : M.Domain) : Env M 3 :=
    ⟨Fin.cases g (Fin.cases A (fun _ => μ)), fun _ => μ⟩
  have sat A g : Formula.satisfies (ρ A g) φ ↔
      ∀ y, M.mem y A → ∃ i, M.mem i μ ∧ Rd_entry_d i y g := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] <;> rfl
  have tr := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ρ V e) (ρ W f)
    (Fin.cases ef (Fin.cases VW (fun _ => fixμ)))
  have ontoW := (sat W f).mp (tr.mp ((sat V e).mpr onto))
  have preimage y (hy : M.mem y W) : ∃ x, M.mem x V ∧ Rd_entry_d x y j := by
    obtain_dep ⟨i, hi, iy⟩ := ontoW y hy
    obtain_dep ⟨x, hx, ix⟩ := fn.2.1 i hi
    obtain_dep ⟨z, _, xz⟩ := map.1.1.2.2 x (tx V hV x hx)
    have iz := (map.entry_l Z hω tx ty mx my (fixIndex i hi) xz ef).mp ix
    have eq := (fn0_function_l K fnf).1.2 i z y iz iy
    exact ⟨x, hx, eq ▸ xz⟩
  obtain_dep ⟨g, cut⟩ := res0_exists_l K j V Y
  have rest := res0_restriction_l K (fn0_of_function_l K map.1.1) cut
  have read x y : Rd_entry_d x y g ↔ M.mem x V ∧ Rd_entry_d x y j :=
    rest.2 x y
  have member {x y} (xy : Rd_entry_d x y g) : M.mem y W := by
    obtain_dep ⟨hx, hxy⟩ := (read x y).mp xy
    exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my hxy VW).mp hx
  have fng : Fn0_d V W g := (fn0_of_function_l K
    (rest.isSetFunctionFromTo map.1.1 (tx V hV))).retarget_l
      (fun _ _ xy => member xy)
  have collapse : Mc_map_d V W g := by
    refine ⟨fng, ?_, ?_⟩
    · intro y hy
      obtain_dep ⟨x, hx, xy⟩ := preimage y hy
      exact ⟨x, (read x y).mpr ⟨hx, xy⟩⟩
    · intro a b x y ax by'
      exact map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my ((read a x).mp ax).2 ((read b y).mp by').2
  obtain_dep ⟨q, fnq, id⟩ := fn0_identity_l K V
  have identity : Mc_map_d V V q := by
    refine ⟨fnq, fun y hy => ⟨y, (id y y).mpr ⟨hy, rfl⟩⟩, ?_⟩
    intro a b x y ax by'
    rcases (id a x).mp ax with ⟨_, rfl⟩
    rcases (id b y).mp by' with ⟨_, rfl⟩
    exact Iff.rfl
  obtain_dep ⟨eqW, eqg⟩ := mc_map_unique_l (ZF.models_kpi_l Z) collapse identity
    (rankW.transitive_l ty hW) (rank.transitive_l tx hV)
  subst W g
  exact ⟨hW, rankW, VW, fun x hx => ((read x x).mp ((id x x).mpr ⟨hx, rfl⟩)).2⟩

end YesMetaZFC.SetTheory.Internal
