import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFragmentIndexDomainAtSuccessor.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelTerminalPremouseSharedLayer.CoveringTerminalCommonPower
import Conjectures.YesMetaSetTheory.JensenSteelTerminalPremouseSharedLayer.CoveringTerminalCommonLayer

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalPremouseSharedLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let successor := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let layerHeight := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  (∀ {ω κ K W R S Y E F G μ ν η τ B lam : M.Domain}
    (root : source ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : successor W κ lam)
    (oμ : M.IsOrdinal μ) (levelW : level E μ W) (accW : acceptable E μ)
    (levelS : level F ν S)
    (oη : M.IsOrdinal η) (levelY : level G η Y) (accY : acceptable G η)
    (τW : M.mem τ μ) (τS : M.MemberSubset τ ν) (τY : M.MemberSubset τ η)
    (sharedW : level E τ B) (sharedS : level F τ B) (sharedY : level G τ B)
    (height : layerHeight lam B)
    (targetLarge : M.mem τ η → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo I f lam κ),
    M.mem κ Y ∧
    (∀ C, M.mem C Y → M.MemberSubset C κ → M.mem C W) ∧
    (∀ C, M.mem C W → M.MemberSubset C κ → M.mem C S) ∧
    ∃ T q, M.mem q W ∧ M.mem q Y ∧ M.IsCartesianProduct I T κ κ ∧ M.IsSetInjectionFromTo I q T κ) ∧
  (∀ {ω κ K W R S H Y P d A f j E F G μ ν η τ B lam cut N V U D π ran image lamBar : M.Domain}
    (root : source ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : successor W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (reflect : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N U V D π)
    (atLam : entry lamBar lam π) (range : M.IsRangeOf I ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (imageRows : ∀ y, M.mem y image ↔ ∃ x, M.mem x lamBar ∧ entry x y π)
    (union : M.IsUnionOf cut image)
    (oμ : M.IsOrdinal μ) (levelW : level E μ W) (accW : acceptable E μ)
    (levelS : level F ν S)
    (oη : M.IsOrdinal η) (levelY : level G η Y) (accY : acceptable G η)
    (τW : M.mem τ μ) (τS : M.MemberSubset τ ν) (τY : M.MemberSubset τ η)
    (sharedW : level E τ B) (sharedS : level F τ B) (sharedY : level G τ B)
    (height : layerHeight cut B)
    (targetLarge : M.mem τ η → ∀ g, M.mem g Y → ¬ M.IsSetInjectionFromTo I g cut κ)
    (owner : YesMetaZFC.SetTheory.Internal.Smem_d I d Y P)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y P) (inside : M.MemberSubset H Y)
    (hA : M.mem A Y) (names : M.MemberSubset A κ) (present : YesMetaZFC.SetTheory.InnerModel.Fn0_d A S f)
    (onto : ∀ x, M.mem x S → ∃ a, M.mem a A ∧ entry a x f)
    (comparison : YesMetaZFC.SetTheory.InnerModel.Fn0_d S H j) (fixed : ∀ a, M.mem a κ → entry a a j)
    (preserves : ∀ x y u v, entry x u j → entry y v j → (M.mem x y ↔ M.mem u v))
    {ne : Nonempty {z // M.mem z Y}} {p : Nat}
    (evaluation : YesMetaZFC.SetTheory.Definitional.Project.BinarySchema p)
    (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne) p)
    (transport : ∀ (a u : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne).Domain) x,
      entry a.val a.val j → entry a.val x f → entry x u.val j → evaluation.denote ρ a u)
    (single : ∀ (a u v : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne).Domain),
      evaluation.denote ρ a u → evaluation.denote ρ a v → u = v),
    False) := by
  intro M Z
  dsimp only
  constructor
  · intro ω κ K W R S Y E F G μ ν η τ B lam
    intro root limκ next oμ levelW accW levelS oη levelY accY τW τS τY
    intro sharedW sharedS sharedY height targetLarge
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_common_power_l Z
      root limκ next oμ levelW accW levelS oη levelY accY τW τS τY
      sharedW sharedS sharedY height targetLarge
  · intro ω κ K W R S H Y P d A f j E F G μ ν η τ B lam cut N V U D π ran image lamBar
    intro root limκ next tn tv reflect atLam range cofinal imageRows union
    intro oμ levelW accW levelS oη levelY accY τW τS τY sharedW sharedS sharedY height targetLarge
    intro owner theory inside hA names present onto comparison fixed preserves ne p evaluation ρ transport single
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_finite_common_layer_l Z
      root limκ next tn tv reflect atLam range cofinal imageRows union
      oμ levelW accW levelS oη levelY accY τW τS τY sharedW sharedS sharedY height targetLarge
      owner theory inside hA names present onto comparison fixed preserves
      (ne := ne) (p := p) evaluation ρ transport single
