import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelTerminalFirstReductNames.CoveringTerminalFirstPresentation

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalFirstReductNames :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ S H B C c V d R j A α ρ p p' β U Q e L G γ O Y z F T J : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c S B V)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d H C R)
    (map : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c V d R j sx.1 sy.1)
    (th : M.TransitiveSet H) (clH : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d H)
    (fixed : ∀ a, M.mem a κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a j)
    (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α S)
    (same : ∀ y, M.mem y S → (M.mem y A ↔ M.mem y B))
    (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω c S ρ)
    (reduct : YesMetaZFC.SetTheory.InnerModel.Ra_r1_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A α c S ρ p β U Q e L)
    (og : M.IsOrdinal γ) (ord : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ S O)
    (seed : ∀ y, M.mem y G ↔ M.mem y ρ ∨ y = p)
    (hull : YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω A S O G S)
    (low : M.MemberSubset ρ κ)
    (parameter : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p p' j)
    (tY : M.TransitiveSet Y) (owner : YesMetaZFC.SetTheory.Internal.Smem_d I z Y F)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y F)
    (hY : M.mem H Y) (cY : M.mem C Y) (κY : M.mem κ Y) (tIn : M.mem T Y) (jIn : M.mem J Y)
    (prod : M.IsCartesianProduct I T κ κ) (inj : M.IsSetInjectionFromTo I J T κ),
    ∃ D f g, M.mem g Y ∧ M.mem D Y ∧ M.MemberSubset D κ ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d D S f ∧
      (∀ x, M.mem x S → ∃ a, M.mem a D ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x f) ∧
      (∀ a x u, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x f →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u j → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a u g) ∧
      ∀ a u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a u g → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a v g → u = v := by
  intro M Z
  dsimp only
  intro ω κ S H B C c V d R j A α ρ p p' β U Q e L G γ O Y z F T J
  intro hw lim sx sy map th clH fixed oa level same projectum reduct og ord seed hull low parameter
  intro tY owner theory hY cY κY tIn jIn prod inj
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_first_presentation_l Z
    hw lim sx sy map th clH fixed oa level same projectum reduct og ord seed hull low parameter
    tY owner theory hY cY κY tIn jIn prod inj
