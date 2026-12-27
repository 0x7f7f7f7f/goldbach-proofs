import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import Conjectures.YesMetaSetTheory.JensenSteelCoveringTerminalFinite.CoveringTerminalEvaluation
import Conjectures.YesMetaSetTheory.JensenSteelCoveringTerminalFinite.CoveringTerminalPowerCode
import Conjectures.YesMetaSetTheory.JensenSteelCoveringTerminalFinite.CoveringTerminalFinite

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringTerminalFinite :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω κ K W R S H Y P d A f j T q : M.Domain}
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K W R)
    (trans : M.TransitiveSet Y) (owner : YesMetaZFC.SetTheory.Internal.Smem_d I d Y P)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y P)
    (hκY : M.mem κ Y) (inside : M.MemberSubset H Y)
    (hA : M.mem A Y) (names : M.MemberSubset A κ)
    (hS : M.TransitiveSet S) (present : YesMetaZFC.SetTheory.InnerModel.Fn0_d A S f)
    (onto : ∀ x, M.mem x S → ∃ a, M.mem a A ∧ entry a x f)
    (comparison : YesMetaZFC.SetTheory.InnerModel.Fn0_d S H j)
    (fixed : ∀ a, M.mem a κ → entry a a j)
    (preserves : ∀ x y u v, entry x u j → entry y v j → (M.mem x y ↔ M.mem u v))
    (hqW : M.mem q W) (hqY : M.mem q Y)
    (square : M.IsCartesianProduct I T κ κ) (number : M.IsSetInjectionFromTo I q T κ)
    (cover : ∀ C, M.mem C Y → M.MemberSubset C κ → M.mem C W)
    {ne : Nonempty {z // M.mem z Y}} {p : Nat}
    (evaluation : YesMetaZFC.SetTheory.Definitional.Project.BinarySchema p)
    (ρ : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne) p)
    (transport : ∀ (a u : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne).Domain) x,
      entry a.val a.val j → entry a.val x f → entry x u.val j → evaluation.denote ρ a u)
    (single : ∀ (a u v : (YesMetaZFC.SetTheory.InnerModel.rt_model_l Y ne).Domain),
      evaluation.denote ρ a u → evaluation.denote ρ a v → u = v)
    (coverWS : ∀ C, M.mem C W → M.MemberSubset C κ → M.mem C S),
    False := by
  intro M Z
  dsimp only
  intro ω κ K W R S H Y P d A f j T q
  intro root trans owner theory hκY inside hA names hS present onto comparison fixed preserves
  intro hqW hqY square number cover ne p evaluation ρ transport single coverWS
  have terminal := YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_finite_l
    Z root trans owner theory hκY inside hA names hS present onto comparison fixed preserves
    hqW hqY square number cover (ne := ne) (p := p) evaluation ρ transport single
  rcases terminal.2.2 with ⟨D, hDW, hDκ, hDS⟩
  exact hDS (coverWS D hDW hDκ)
