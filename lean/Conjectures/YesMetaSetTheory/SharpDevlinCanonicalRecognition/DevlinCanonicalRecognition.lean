import Conjectures.YesMetaSetTheory.SharpDevlinCanonicalTermModel.DevlinCanonicalCodedModel
import Conjectures.YesMetaSetTheory.SharpDevlinCanonicalRecognition.PureFormulaStretchJensen

/-! # 同一规范项商的字面名字与原零锐锋真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Devlin V.3.1 的字面序数名字及其原实数真值。自由赋值可以任取，
    因为查询公式没有自由记号。 -/
structure Sharp_standard_named_real_d (ω real θ : M.Domain) {c X R : M.Domain}
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) : Prop where
  inside : M.MemberSubset θ X
  ordinal : ∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1).IsOrdinal
    ⟨i.val, inside i.val i.property⟩
  order : ∀ i j : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem i.val j.val ↔ Rd_entry_d i.val j.val R
  truth : ∀ {n : Nat} (φ : Formula 0 n), φ.FreeClosed → ∀ a : Fin n → (fun X : M.Domain => {x // M.mem x X}) θ,
    (∀ i j, i < j → M.mem (a i).val (a j).val) →
    ∀ z : (fun X : M.Domain => {x // M.mem x X}) X, Sharp_formula_truth_d Z ω real φ ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨fun i => ⟨(a i).val, inside _ (a i).property⟩, fun _ => z⟩ :
        Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) n) φ

/-- 任意两个递增元组的真值由同一原码决定，包括带外延等号的原语言公式。 -/
theoremₛ Sharp_standard_named_real_d.indiscernible_l
    {ω real θ c X R : M.Domain} {model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R}
    (names : Sharp_standard_named_real_d Z ω real θ model)
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed) (a b : Fin n → (fun X : M.Domain => {x // M.mem x X}) θ)
    (aInc : ∀ i j, i < j → M.mem (a i).val (a j).val)
    (bInc : ∀ i j, i < j → M.mem (b i).val (b j).val) (z w : (fun X : M.Domain => {x // M.mem x X}) X) :
    Formula.satisfies
      (⟨fun i => ⟨(a i).val, names.inside _ (a i).property⟩, fun _ => z⟩ :
        Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) n) φ ↔
    Formula.satisfies
      (⟨fun i => ⟨(b i).val, names.inside _ (b i).property⟩, fun _ => w⟩ :
        Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) n) φ := by
  have hc := source_core_closed_l φ closed
  exact (source_core_sat_l φ _).symm.trans
    (((names.truth (source_core_l φ) hc a aInc z).symm.trans
      (names.truth (source_core_l φ) hc b bInc w)).trans (source_core_sat_l φ _))

/-- 原 Jensen 源的公式实数在同一规范项商上给出真值。沿实际呈示的成员同构
    送到字面序数名，并保留原词行、原值图及内部良基性和秩读回。 -/
theoremₛ sharp_em_canonical_jensen_recognition_l
    {a ω θ₀ κ θ B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff real : M.Domain}
    (ha : M.IsOrdinal a) (layer : Jh_value_d a X)
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (empty : ∀ x, ¬ M.mem x B)
    (cover : M.MemberSubset ω θ₀) (ord : M.IsOrdinal κ) (oθ : M.IsOrdinal θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ₀ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ₀)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (HX : M.MemberSubset H X) (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ),
      Extensional qM.model ∧
      ∃ o p B₀ V W F Eq MemRows, ∃ row,
        Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ V W F Eq MemRows row ∧
        ∃ X' R' c' g, ∃ repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X', ∃ model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X' R',
          (Function.Injective repr ∧ Function.Surjective repr) ∧
          (∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R') ∧
          (∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
          Sharp_standard_named_real_d Z ω real θ model ∧
          (∀ (hn : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)) (s : Sentence),
            (rt_model_l X hn).SatisfiesSentence s ↔
              (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') model.2.1).SatisfiesSentence s) ∧
          Fn0_d F X' g ∧ (∀ a s, row a s → Rd_entry_d a.val (repr (qM.term s)).val g) ∧
          (∀ x, M.mem x X' → ∃ a, Rd_entry_d a x g) ∧
          (∀ a b x y, Rd_entry_d a x g → Rd_entry_d b y g →
            (Rd_entry_d x y R' ↔ Rd_entry_d a b MemRows)) ∧
          (Wf_rel_d X' R' ↔ Wf_rel_d F MemRows) ∧
          (∀ {n} (ρ : Env M n) (x r : Term n), x.eval ρ = X' → r.eval ρ = R' →
            (Formula.satisfies ρ (wf_rel_pi_m x r) ↔ Wf_rel_d F MemRows) ∧
            (Formula.satisfies ρ (wf_rank_sigma_m x r) ↔ Wf_rel_d F MemRows) ∧
            ((∃ a f, Wf_rank0_d X' R' a f) ↔ Wf_rel_d F MemRows)) := by
  let tr := jh_value_transitive_l (ZF.models_kpi_l Z) layer
  let BX : M.MemberSubset B X := fun b hb => (empty b hb).elim
  let ext := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1
  have named (x y : M.Domain) (hx : M.mem x H) (hy : M.mem y H) :
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y R ↔ M.mem x y :=
    (src.2 x y).trans ⟨fun h => h.2.2, fun h => ⟨HX x hx, HX y hy, h⟩⟩
  obtain_dep ⟨qM, nameOrder⟩ := sharp_em_coded_quotient_l Z hw std empty cover ord oθ en inc
    src.1 ext weak HX cap family bp ind named
  obtain_dep ⟨o, p, B₀, V, W, F, Eq, MemRows, row, rows,
    X', R', c', g, repr, model, bij, member, names, gf, read, edges, wf, rank⟩ :=
    sharp_em_standardized_coded_source_l Z hw std empty cover ord oθ en inc
      src.1 ext weak HX cap family bp ind qM nameOrder
  obtain_dep ⟨label, _, _⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak
    (.falsum : Formula 0 1) True.intro
  let base : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T := .app label 0 Fin.elim0
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) :=
    jh_smem_bl_witness_l Z (kp_pair_l (ZF.modelsKP Z)) ha layer src
  let sourceEval := bl_finite_source_l Z src tr weak BX HX hw oθ ord κX cap
    ind family bp cover en inc witness base
  have quotientExt := qM.extensional_l sourceEval ext
  have diagram : Sharp_em_diagram_d Z (real := real) qM :=
    code.stretch_diagram_l Z src tr weak BX HX hw oθ ord κX cap
      ind family bp cover en inc witness base qM
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') model.2.1
  have inside (i : M.Domain) (hi : M.mem i θ) : M.mem i X' :=
    cast (congrArg (fun x : M.Domain => M.mem x X') (names ⟨i, hi⟩))
      (repr (qM.term (.gen (.inr ⟨i, hi⟩)))).property
  let name (i : (fun X : M.Domain => {x // M.mem x X}) θ) : N.Domain := ⟨i.val, inside i.val i.property⟩
  have onName (i : (fun X : M.Domain => {x // M.mem x X}) θ) : repr (qM.term (.gen (.inr i))) = name i :=
    Subtype.ext (names i)
  have order (i j : (fun X : M.Domain => {x // M.mem x X}) θ) : M.mem i.val j.val ↔ Rd_entry_d i.val j.val R' := by
    have moved := (nameOrder i j).trans (member (qM.term (.gen (.inr i))) (qM.term (.gen (.inr j))))
    simpa only [names] using moved
  have truth {n : Nat} (φ : Formula 0 n) (closed : φ.FreeClosed) (b : Fin n → (fun X : M.Domain => {x // M.mem x X}) θ)
      (grows : ∀ i j, i < j → M.mem (b i).val (b j).val) (z : N.Domain) :
      Sharp_formula_truth_d Z ω real φ ↔
        (Definitional.Semantics.satisfies Semantics.interpretation) (⟨name ∘ b, fun _ => z⟩ : Env N n) φ := by
    let queries : Fin 1 → Sharp_formula_instance_m (M := M) θ :=
      fun _ => ⟨n, φ, closed, b, grows⟩
    let ρ : Env qM.model n := ⟨fun i => qM.term (.gen (.inr (b i))), fun _ => qM.term base⟩
    let τ : Env N n := image_env_l repr ρ
    let η : Env N n := ⟨name ∘ b, fun _ => z⟩
    have readCode : Sharp_formula_truth_d Z ω real φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ :=
      diagram queries 0 (qM.term base)
    have moved : (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) τ φ :=
      (pure_raise_sat_l φ ρ).symm.trans
        ((formula_image_l (N := N) repr bij.2 member (pure_raise_m φ) ρ).trans
          (pure_raise_sat_l φ τ))
    have literal : τ.bound = η.bound := funext fun i => onName (b i)
    exact readCode.trans (moved.trans (pure_closed_env_l φ closed literal))
  have singleIncreasing (v : Fin 1 → M.Domain) (i j : Fin 1) (ij : i < j) :
      M.mem (v i) (v j) := by
    have iZero : i.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ i.isLt)
    have jZero : j.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ j.isLt)
    have same : i = j := Fin.ext (iZero.trans jZero.symm)
    subst j
    exact (Nat.lt_irrefl i.val ij).elim
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨first, firstH, _⟩ := en.2.2 zero (cover zero (num_mem_l Z.1 hw nz))
  let hn : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X) := ⟨⟨B, weak.point⟩⟩
  let point : (rt_model_l X hn).Domain := ⟨first, HX first firstH⟩
  let φ : Formula 1 1 := Formula.isOrdinal .newest
  have closedφ : φ.FreeClosed := Formula.isOrdinal_freeClosed _ rfl
  let ρ : Env (rt_model_l X hn) 1 := ⟨fun _ => point, fun _ => point⟩
  have sourceOrdinal : Formula.satisfies ρ φ :=
    (Formula.satisfies_isOrdinal_iff ρ .newest).mpr (rt_ordinal_l tr hn point (ord.mem (cap _ firstH)))
  have bit : Sharp_formula_truth_d Z ω real (source_core_l φ) :=
    (code.formula_truth_on_tuple_l (hn := hn) Z hw src HX weak.point ind ord cap κX BX cover en inc
      (source_core_l φ) (source_core_closed_l φ closedφ) (fun _ => point) (fun _ => firstH)
      (singleIncreasing (fun _ => first)) point).mpr ((source_core_sat_l φ ρ).mpr sourceOrdinal)
  have ordinal (i : (fun X : M.Domain => {x // M.mem x X}) θ) : N.IsOrdinal (name i) := by
    let η : Env N 1 := ⟨fun _ => name i, fun _ => name i⟩
    have holds : (Definitional.Semantics.satisfies Semantics.interpretation) η (source_core_l φ) :=
      (truth (source_core_l φ) (source_core_closed_l φ closedφ) (fun _ => i)
        (singleIncreasing (fun _ => i.val)) (name i)).mp bit
    exact (Formula.satisfies_isOrdinal_iff η .newest).mp ((source_core_sat_l φ η).mp holds)
  have sentences (hn' : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)) (s : Sentence) :
      (rt_model_l X hn').SatisfiesSentence s ↔ N.SatisfiesSentence s := by
    let ξ : Env (rt_model_l X hn') 0 := ⟨Fin.elim0, fun _ => ⟨B, weak.point⟩⟩
    let ψ := source_core_l s.formula
    have hψ := source_core_closed_l s.formula s.freeClosed
    have sourceRead : Sharp_formula_truth_d Z ω real ψ ↔ Formula.satisfies ξ s.formula :=
      (code.formula_truth_l Z hw src HX weak.point ind cover en inc ψ hψ ξ (fun i => i.elim0)).trans
        (source_core_sat_l s.formula ξ)
    have targetRead (z : N.Domain) : Sharp_formula_truth_d Z ω real ψ ↔
        Formula.satisfies (⟨Fin.elim0, fun _ => z⟩ : Env N 0) s.formula :=
      (truth ψ hψ Fin.elim0 (fun i => i.elim0) z).trans
        ((pure_closed_env_l ψ hψ
          (ρ := (⟨name ∘ (Fin.elim0 : Fin 0 → (fun X : M.Domain => {x // M.mem x X}) θ), fun _ => z⟩ : Env N 0))
          (η := ⟨Fin.elim0, fun _ => z⟩) (funext fun i => i.elim0)).trans
          (source_core_sat_l s.formula _))
    constructor
    · intro hs
      apply (Structure.satisfiesSentence_iff N s).mpr
      intro free
      obtain ⟨z⟩ := N.nonempty
      exact (Formula.closed_env_l s.formula s.freeClosed
        (ρ := (⟨Fin.elim0, fun _ => z⟩ : Env N 0)) (η := ⟨Fin.elim0, free⟩) rfl).mp
        ((targetRead z).mp (sourceRead.mpr
          ((Structure.satisfiesSentence_iff (rt_model_l X hn') s).mp hs ξ.free)))
    · intro hs
      apply (Structure.satisfiesSentence_iff (rt_model_l X hn') s).mpr
      intro free
      obtain ⟨z⟩ := N.nonempty
      exact (Formula.closed_env_l s.formula s.freeClosed
        (ρ := ξ) (η := ⟨Fin.elim0, free⟩) rfl).mp
        (sourceRead.mp ((targetRead z).mpr ((Structure.satisfiesSentence_iff N s).mp hs (fun _ => z))))
  have gOnto (x : M.Domain) (hx : M.mem x X') : ∃ a, Rd_entry_d a x g := by
    obtain ⟨y, hy⟩ := bij.2 ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := qM.onto y
    obtain_dep ⟨a, ra⟩ := rows.encode s
    have value : (repr (qM.term s)).val = x := congrArg Subtype.val hy
    exact ⟨a.val, cast (congrArg (fun v : M.Domain => Rd_entry_d a.val v g) value)
      (read a s ra)⟩
  refine ⟨qM, quotientExt, o, p, B₀, V, W, F, Eq, MemRows, row, rows, ?_⟩
  exact ⟨X', R', c', g, repr, model, bij, member, names, ⟨inside, ordinal, order, truth⟩,
    sentences, gf, read, gOnto, edges, wf, rank⟩

end YesMetaZFC.SetTheory.InnerModel
