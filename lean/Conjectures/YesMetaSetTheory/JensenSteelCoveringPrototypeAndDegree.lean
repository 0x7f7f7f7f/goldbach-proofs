import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringPrototypePredecessor
import Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree.CoveringPrototypeProjectum
import Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree.CoveringPrototypeDegree

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let coded := YesMetaZFC.SetTheory.Internal.Smem_d I
  let pred := YesMetaZFC.SetTheory.Internal.Spred_d I
  let cut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let p1 := YesMetaZFC.SetTheory.InnerModel.Ra_p1_d K
  let r1 := YesMetaZFC.SetTheory.InnerModel.Ra_r1_d K
  let reductRow := fun (D n b d : M.Domain) => ∃ q, entry n q D ∧ pair q b d
  let finite := fun (ω A b X F : M.Domain) =>
    M.IsSequenceOfLength I F ω ∧ (∀ n ρ, entry n ρ F → M.IsOrdinal ρ) ∧
    (∀ z ρ, (∀ x, ¬ M.mem x z) → entry z ρ F → height ρ X) ∧
    ∃ D, M.IsSequenceOfLength I D ω ∧
      (∀ z, M.mem z ω → (∀ x, ¬ M.mem x z) → ∃ d P R,
        reductRow D z b d ∧ pred d X P R ∧ cut A X P) ∧
      ∀ n j ρ, M.SuccessorOf j n → entry j ρ F →
        ∃ a d Y P R a' e Y' Q S p, reductRow D n a d ∧ reductRow D j a' e ∧
          pred d Y P R ∧ p1 ω d Y ρ p ∧ r1 ω A a d Y ρ p a' Y' Q e S
  let initial := fun (L c j p F : M.Domain) =>
    ∃ key value, pair key c j ∧ entry key value L ∧ pair value p F
  let low := fun (ω L c lam j : M.Domain) =>
    ∃ p F, initial L c j p F ∧ ∃ n, M.mem n ω ∧ ∃ ρ, M.mem ρ lam ∧ entry n ρ F
  let first := fun (ω L c lam h j : M.Domain) =>
    ((M.mem j h ∧ low ω L c lam j) ∨ j = h) ∧ ∀ v, M.mem v j → ¬ low ω L c lam v
  let min := fun (ω F μ : M.Domain) =>
    (∃ n, M.mem n ω ∧ entry n μ F) ∧ ∀ n ρ, entry n ρ F → M.MemberSubset μ ρ
  let maxDegree := fun (ω F μ lam degree : M.Domain) =>
    (degree = ω ∧ M.mem lam μ) ∨
      (¬ M.mem lam μ ∧ ∃ j p q, M.mem degree ω ∧ M.mem j ω ∧
        M.SuccessorOf j degree ∧ entry degree p F ∧ entry j q F ∧
        M.mem lam p ∧ ¬ M.mem lam q ∧
        ∀ i ρ, M.mem degree i → entry i ρ F → ¬ M.mem lam ρ)
  ∀ {ω α s t C E N Q H A B Heights L : M.Domain}
    (cuts : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (heights : M.IsSetFunction I Heights) (levels : M.IsSetFunction I L)
    (sources : ∀ β c, entry β c B → ∃ U h X R,
      M.IsOrdinal h ∧ entry c h Heights ∧ coded c X R ∧ level U h X)
    (initials : ∀ c U h X R, entry c h Heights → coded c X R → level U h X →
      ∀ j, M.mem j h → ∃ p Y S F,
        initial L c j p F ∧ coded p Y S ∧ level U j Y ∧ finite ω U j Y F),
    ∃ J P, M.IsSetFunction I J ∧ M.IsDomainOf I α J ∧
      (∀ β j, entry β j J ↔ M.mem β α ∧ ∃ c lam h,
        entry β c B ∧ entry β lam A ∧ entry c h Heights ∧ first ω L c lam h j) ∧
      M.IsSetFunction I P ∧ M.IsDomainOf I α P ∧
      (∀ β p, entry β p P ↔ M.mem β α ∧ ∃ j c h,
        entry β j J ∧ entry β c B ∧ entry c h Heights ∧
        ((M.mem j h ∧ ∃ F, initial L c j p F) ∨ j = h ∧ p = c)) ∧
      (∀ β p, entry β p P → ∃ i c lam U h X R j,
        entry β i H ∧ entry i c Q ∧ entry β lam A ∧ entry β j J ∧
        entry c h Heights ∧ coded c X R ∧ level U h X ∧ first ω L c lam h j ∧
        ((M.mem j h ∧ ∃ Y S F n ρ, initial L c j p F ∧ coded p Y S ∧ level U j Y ∧
          M.MemberSubset Y X ∧ finite ω U j Y F ∧ M.mem n ω ∧ entry n ρ F ∧ M.mem ρ lam) ∨
          j = h ∧ p = c)) ∧
      (∀ β p, M.IsOmega ω → entry β p P → (∀ lam, entry β lam A → M.IsOrdinal lam) →
        ∃ i c lam U j, entry β i H ∧ entry i c Q ∧ entry β lam A ∧ entry β j J ∧
          (∀ v q G Y ν, M.mem v j → initial L c v q G → finite ω U v Y G →
            min ω G ν → ¬ M.mem ν lam) ∧
          ((∃ Y S F μ, initial L c j p F ∧ coded p Y S ∧ level U j Y ∧ finite ω U j Y F ∧
            min ω F μ ∧ M.mem μ lam ∧
            ((∀ z ρ, (∀ x, ¬ M.mem x z) → entry z ρ F → M.mem lam ρ) →
              ∃ degree, maxDegree ω F μ lam degree)) ∨
          ∃ h, j = h ∧ entry c h Heights ∧ p = c ∧ ∀ v, M.mem v h → ¬ low ω L c lam v)) := by
  intro M Z
  dsimp only
  intro ω α s t C E N Q H A B Heights L cuts heights levels sources initials
  have data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_prototype_data_d Z ω B Heights L := by
    refine ⟨heights, levels, sources, ?_⟩
    intro c U h X R ch model layer j jh
    obtain ⟨p, Y, S, F, row, code, actual, graph, ordinals, zero, reducts⟩ :=
      initials c U h X R ch model layer j jh
    exact ⟨p, Y, S, F, row, code, actual, ⟨graph, ordinals, zero, reducts⟩⟩
  obtain ⟨J, P, tables⟩ := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_cut_tables_d.prototype_tables_l Z cuts data
  refine ⟨J, P, tables.index_graph, tables.index_domain, tables.index,
    tables.model_graph, tables.model_domain, tables.model, ?_, ?_⟩
  · intro β p row
    obtain ⟨i, c, lam, U, h, X, R, j, bi, ic, next, bj, ch, code, layer, first, result⟩ :=
      tables.origin_l Z cuts data row
    refine ⟨i, c, lam, U, h, X, R, j, bi, ic, next, bj, ch, code, layer, first, ?_⟩
    rcases result with ⟨jh, Y, S, F, n, ρ, segment, selected, initial, sub, fin, nw, nρ, low⟩ | full
    · exact Or.inl ⟨jh, Y, S, F, n, ρ, segment, selected, initial, sub,
        ⟨fin.graph, fin.ordinal, fin.zero, fin.reducts⟩, nw, nρ, low⟩
    · exact Or.inr full
  · intro β p hw row cardinals
    obtain ⟨i, c, lam, U, j, bi, ic, next, bj, earlier, result⟩ :=
      tables.proper_projectum_l Z cuts data hw row cardinals
    refine ⟨i, c, lam, U, j, bi, ic, next, bj, ?_, ?_⟩
    · intro v q G Y ν vj row' fin lower
      exact earlier v q G Y ν vj row' ⟨fin.1, fin.2.1, fin.2.2.1, fin.2.2.2⟩ lower
    · rcases result with ⟨Y, S, F, μ, segment, code, initial, fin, lower, short, degree⟩ | full
      · exact Or.inl ⟨Y, S, F, μ, segment, code, initial,
          ⟨fin.graph, fin.ordinal, fin.zero, fin.reducts⟩, lower, short, degree⟩
      · exact Or.inr full
