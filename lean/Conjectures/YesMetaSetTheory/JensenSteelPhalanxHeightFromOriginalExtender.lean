import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxPrefixStabilityMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSuccessorObstruction
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxStabilityGeometry
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxFirstOverflowMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOverflowStability

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
 (∀ (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω K X R κ L F : M.Domain},
   YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K X R →
   YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω X R κ L F →
   ∀ n D, M.mem n ω → M.mem D X →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
    ∃ P, M.mem P X ∧ YesMetaZFC.SetTheory.FilterZF.Source_d X D P) ∧
 (∀ (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Dom := M.Domain
  let m := M.mem
  let ord := M.IsOrdinal
  let lim := M.IsLimitOrdinal
  let bij := M.IsSetBijectionFromTo I
  let succ := M.SuccessorOf
  let pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  let cardCut := YesMetaZFC.SetTheory.InnerModel.Ra_cardinal_cut_d Kp
  let le := fun (x y : Dom) => x = y ∨ m x y
  let ent := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let member := YesMetaZFC.SetTheory.Internal.Smem_d I
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let pay := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let lev := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let ht := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let acc := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp
  let src := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let meas := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  let top := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z
  let cf := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d (M := M)
  let nxt := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z
  let approach := fun (A P J Ω stage u : Dom) =>
   ∃ β X θ μ, lim β ∧ m β stage ∧
   lev A β X ∧ ht μ X ∧ cardCut P θ μ ∧
   m μ Ω ∧ m J X ∧ m u X
  let cmp := fun (ω κ θ ρ X R Y S : Dom) =>
   ∃ K J A α P μ τ C,
    src ω κ K X R ∧ src ω κ J Y S ∧
    ord α ∧ lev A α X ∧ acc A α ∧
    ord μ ∧ lev P μ Y ∧ acc P μ ∧
    M.MemberSubset τ α ∧ m τ μ ∧ lev A τ C ∧ lev P τ C ∧
    (∀ x, m x C → (m x P ↔ m x A)) ∧
    ord ρ ∧ ht ρ C ∧ m ρ Y ∧ lim θ ∧ le θ ρ ∧
    (θ = ρ → ht ρ X ∨
     ∃ ζ f, m ζ ρ ∧ m f X ∧ bij f ζ ρ) ∧
    ∀ ζ f, m ζ ρ → m f Y → ¬ bij f ζ ρ
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let total := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let ownMeas := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_owner_measure_d Z
  let seqMove := fun (Q E Seq : Dom) =>
   ∀ {i c X R p κ ℓ F : Dom}, ent i c Q → pair c X R →
    ent i p E → pay p κ ℓ F →
    ∃ A ν row, ent i A Seq ∧ m row A ∧ triple row ν κ F
  let seqStable := fun (ω Ω Q Seq i : Dom) =>
   ∀ {c X R A γ κ : Dom}, ent i c Q → pair c X R → ent i A Seq →
    ht Ω X → top X γ → cf X κ γ →
    ¬ (∃ ν row ℓ F, m row A ∧ triple row ν κ F ∧ total ω κ ℓ X F)
  let absorb := fun (ω Ω s Q L Seq : Dom) =>
   ∀ {k c X R γ κ δ cut U : Dom}, m k s → ent k c Q → pair c X R →
    ht Ω X → top X γ → cf X κ γ → nxt X κ δ → ent k cut L →
    le δ cut → meas X κ U →
    ∃ A ν row ℓ F H, ent k A Seq ∧ m row A ∧ triple row ν κ F ∧
     total ω κ ℓ X F ∧ ownMeas ω X κ ℓ F H U
  ∀ {ω Ω a α T Q G E Ap Deg N L D H Seq : Dom}
   (tree : tables a α T Q G E Ap Deg N L D)
   (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
   (ωΩ : m ω Ω) (regular : M.IsRegularCardinal I Ω) (shortTree : m α Ω)
   (sources : ∀ h v, ent h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
   (literal : ∀ i c, ent i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
   (rootsHeight : ∀ i c X R, (m i a ∨ i = a) → ent i c Q →
    pair c X R → ¬ m Ω X)
   (rootsMeasure : ∀ {i j b d X R Y S γ κ δ cut U}, m i j →
    le j a → ent i b Q → ent j d Q → pair b X R → pair d Y S →
    ht Ω X → top X γ → cf X κ γ → nxt X κ δ →
    ent i cut L → le δ cut → ¬ meas Y κ U)
   (cutOrdinal : ∀ i cut, ent i cut L → ord cut)
   (localSection : ∀ {i j b d X R Y S κ δ cut p}, m i j →
    ent i b Q → ent j d Q → pair b X R → pair d Y S →
    nxt X κ δ → le δ cut →
    (i = a ∨ m a i) → ent i p E → ent i cut L →
    ∃ κ₀ ℓ F ρ, pay p κ₀ ℓ F ∧ ent i ρ H ∧ cmp ω κ δ ρ X R Y S)
   (firstSection : ∀ {i j b d X R Y S κ δ cut c W V p}, m i j →
    ent i b Q → ent j d Q → pair b X R → pair d Y S →
    nxt X κ δ → le δ cut →
    m i a → ent a c Q → pair c W V → ent a p E → ent i cut L →
    m cut W ∧
    (∀ ζ f, m ζ cut → m f W → ¬ bij f ζ cut) ∧
    ∃ κ₀ ℓ F ρ, pay p κ₀ ℓ F ∧ ent a ρ H ∧ cmp ω κ cut ρ W V Y S)
   (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N)
   (successorData : ∀ {i s k c b d p Y S}, m s α → m a s → succ s i →
    pred T k s →
    ent i c Q → ent k b Q → ent s d Q → ent i p E → member d Y S →
    ∃ b₀ κ ℓ F degree P V X U O R B ix tr rel q C W e A stage,
     YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d
      T Q E Ap Deg D i s k c b b₀ d p κ ℓ F degree ∧
     member c O R ∧ M.TransitiveSet O ∧ member b P V ∧ member b₀ X U ∧
     YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω O R κ ℓ F ∧
     (b₀ ≠ b → ∃ A a β, ord a ∧ m β a ∧ lev A a P ∧ lev A β X) ∧
     ord stage ∧ lev A stage P ∧ acc A stage ∧
     YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_degree_representatives_d
      Kp ω κ ℓ F X degree B ∧
     YesMetaZFC.SetTheory.Internal.Di_limit_d B ix tr rel q C W ∧
     YesMetaZFC.SetTheory.Wc_graph_d C W e ∧ bij e C Y ∧
     (b₀ = b → ¬ m s D →
      ∃ j, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧
       YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω c b₀ d j p) ∧
     (∀ J, src ω κ J P V →
      (∀ u, m u P → ord u → approach A P J Ω stage u) ∨
      (∃ γ η, top P γ ∧ m γ Ω ∧ cf P η γ ∧
       ∀ u, m u γ → approach A P J Ω stage u)) ∧
     (∀ h v l, m h i → ent h v N → ent h l L →
      ord l ∧ M.MemberSubset v l ∧ m l O ∧
       ∀ a f, m a l → m f O → ¬ bij f a l))
   (dropSteps : ∀ r, m r D → ∃ i, succ r i)
   (finiteDrops : ∀ s, m s α → m a s → lim s →
    ∃ Δ, YesMetaZFC.SetTheory.Finite_d I ω Δ ∧
     ∀ h, m h Δ ↔ m h s ∧ ent h s T ∧ m h D)
   (coverage : ∀ s, m s α → m a s → lim s →
    YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s),
    ((∃ i c X R, ent i c Q ∧ pair c X R ∧ m Ω X) →
    ∃ s i d Y S, m s α ∧ m a s ∧ succ s i ∧
     ent s d Q ∧ pair d Y S ∧ m Ω Y ∧
     (∀ h c X R, m h s → ent h c Q → pair c X R → ¬ m Ω X) ∧
     ∃ k b P V c O R γ p κ ℓ F J U,
      pred T k s ∧ ent k b Q ∧ pair b P V ∧
      ent i c Q ∧ pair c O R ∧ ent i p E ∧ pay p κ ℓ F ∧
      ht Ω P ∧ top P γ ∧ cf P κ γ ∧
      ownMeas ω O κ ℓ F J U ∧
      meas P κ U ∧
      (k = i ∨ (m k i ∧ ∃ cut δ, ent k cut L ∧
       nxt P κ δ ∧ le δ cut))) ∧
    (∀ (sequenceMoves : seqMove Q E Seq)
    (stabilityOnBoundedPrefix : ∀ {s}, m s α → m a s →
     (∀ h c X R, m h s → ent h c Q → pair c X R → ¬ m Ω X) →
     ∀ h, m h s → seqStable ω Ω Q Seq h)
    (absorption : ∀ {s}, m s α → m a s →
     absorb ω Ω s Q L Seq),
    ∀ i c X R, ent i c Q → pair c X R → ¬ m Ω X)
) := by
  intro M
  constructor
  · intro Z
    exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_owner_finite_powers_l M Z
  · intro ZC
    dsimp only
    intro ω Ω a α T Q G E Applied Degrees N L D H Seq
    intro tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure
    intro cutOrdinal localSection firstSection first successorData dropSteps finiteDrops coverage
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    have comparison :
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_comparison_geometry_d Z ω a Q E L H :=
      ⟨cutOrdinal, @localSection, @firstSection⟩
    have successorGeometry :
        ∀ {i s k c b d p Y S : M.Domain}, M.mem s α → M.mem a s → M.SuccessorOf s i →
          YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k b Q →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s d Q →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E →
          YesMetaZFC.SetTheory.Internal.Smem_d I d Y S →
          ∃ b₀ κ ℓ F degree P V X U O R B ix transitions rel q C W e A stage,
            YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_successor_geometry_d Z
              ω Ω T Q G E Applied Degrees N L D i s k c b b₀ d p κ ℓ F degree
              P V X U O R Y B ix transitions rel q C W e A stage := by
      intro i s k c b d p Y S hs afterRoot successor pred ownerRow predecessorRow targetRow move target
      obtain ⟨b₀, κ, ℓ, F, degree, P, V, X, U, O, R, B, ix, transitions, rel, q, C, W, e, A, stage,
        step, owner, ownerTransitive, predecessor, applied, locality, proper, stageOrdinal, predecessorLayer,
        acceptable, representatives, quotient, collapse, targetBijection, arrow, classification,
        exchangeCardinality⟩ :=
        successorData hs afterRoot successor pred ownerRow predecessorRow targetRow move target
      exact ⟨b₀, κ, ℓ, F, degree, P, V, X, U, O, R, B, ix, transitions, rel, q, C, W, e, A, stage,
        ⟨step, owner, ownerTransitive, predecessor, applied, locality, proper, stageOrdinal, predecessorLayer,
          acceptable, representatives, quotient, collapse, targetBijection, arrow, classification,
          exchangeCardinality⟩⟩
    constructor
    · intro high
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_first_overflow_has_prior_measure_l
        ZC tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure
        comparison first successorGeometry dropSteps finiteDrops coverage high
    · intro sequenceMoves stabilityOnBoundedPrefix absorption
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_height_bound_from_sequence_stability_l
        ZC tree maps ωΩ regular shortTree sources literal rootsHeight rootsMeasure
        comparison first successorGeometry dropSteps finiteDrops coverage
        sequenceMoves stabilityOnBoundedPrefix absorption
