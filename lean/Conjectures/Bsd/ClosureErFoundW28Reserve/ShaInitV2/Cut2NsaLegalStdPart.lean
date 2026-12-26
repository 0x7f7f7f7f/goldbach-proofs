import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1TropNsaShadow
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2ShadowPart
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Internal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.{Saturation,StdPart,ShadowPart,ResidueLaw},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Growth
namespace Grow
export Conjectures.Bsd.ShaAvArenaV2.Growth.Grow (scale_of change base_of_le inv_bounded)
end Grow
namespace AlmostEq
export Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostEq
  (bounded neg sub abs max min congr congr_le inv)
end AlmostEq
namespace AlmostLE
export Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostLE (le_of_gap max_right max_lub)
end AlmostLE
end Growth

namespace NSA
universe u
export Conjectures.Bsd.ShaAvArenaV2.NSA
  (EmbedStd HasSt sts sts_val has_sts bdd_by_real tiny_of_le_real
   HNat HInt HReal HComplex hnatToReal hnatToInt hintToReal hlog hexp hsqrt
   hfloor hceil hnfloor hnceil grow_std trop_std trop_hsqrt hcard_prod hcard_isub
   hnatToReal_le hnatToReal_mul hnatToReal_pow internal_abs internal_dvd
   initial_std saturation_ipred extend_seq extend_fixed extend_seqU extend_fixedU
   ISigma unboxMap unboxMap_spec)
export Conjectures.Bsd.ShaAvArenaV2.NSA
  (std_inj std_injective std_le std_lt std_mono std_zero std_one std_natCast std_intCast
   std_ofNat std_add' std_mul' std_sub std_div std_neg std_inv stdRingHom stdRingHom_apply
   std_pow std_zpow std_abs hnatCast hintCast hratCast hyRingHom hyMap_injective
   hyMap_strictMono hyMap_hpow hnatCast_id hnatCastHom hnatCastHom_apply hnatCast_std
   hnatCast_zero hnatCast_one hnatCast_natCast hnatCast_ofNat hnatCast_add hnatCast_mul
   hnatCast_pow hnatCast_hpow hnatCast_inj hnatCast_strictMono hnatCast_le hnatCast_lt
   hintCast_id hintCastHom hintCastHom_apply hintCast_std hintCast_zero hintCast_one
   hintCast_natCast hintCast_ofNat hintCast_intCast hintCast_neg hintCast_hnatCast
   hintCast_add hintCast_mul hintCast_sub hintCast_pow hintCast_hpow hintCast_inj
   hintCast_strictMono hintCast_le hintCast_lt hratCast_id hratCastHom hratCastHom_apply
   hratCast_std hratCast_zero hratCast_one hratCast_natCast hratCast_ofNat hratCast_intCast
   hratCast_neg hratCast_hnatCast hratCast_hintCast hratCast_add hratCast_mul hratCast_sub
   hratCast_div hratCast_pow hratCast_hpow hratCast_inj hratCast_strictMono hratCast_le
   hratCast_lt hnat_lt hint_lt hnat_std std_lt_idx trop_hnatCast)

theorem std_add {α : Type} [Add α] (x y : α) : std (x+y) = std x + std y := std_add' x y
theorem std_mul {α : Type} [Mul α] (x y : α) : std (x*y) = std x * std y := std_mul' x y
theorem std_strictMono {α : Type} [LinearOrder α] : StrictMono (@std α) := std_mono

export Conjectures.Bsd.ShaInitialV2.W1 (Scale horizonH BelowHorizon scaleSetoid)
export Conjectures.Bsd.ShaInitialV2.W2
  (idx_large horizonN_gt overspill saturation_ipredU sat_small horizon_values
   horizon_inf horizon_two_le testable_iff_card testable_card testable_of_bound
   testable_of_small testable_prod testable_sub testable_sigma germEquiv_ibox
   ipack ipack_apply ipack_apply_of_internal ppred mem_ppred iAll iAll_iff
   plot_ppred plot_ipack plot_iAll plot_internal_forall plot_internal_exists
   legal_ieval_const legal_ieval legal_evalU_const legal_evalU plot_evalU
   plot_ite plot_dite plot_pair plot_fst plot_snd plot_sigma_mk plot_sigma_fst
   plot_sigma_snd plot_subtype_mk plot_val legal_prop_cases legal_truth_unary
   legal_truth_binary legal_and legal_or legal_not legal_iff legal_fact legal_prop_eq
   legal_forall_proof legal_internal_nonempty legal_internal_eq legal_truthData
   legal_abs legal_family_present legal_family_present_iff
   legal_family_presentU legal_family_present_iffU)

theorem saturation {I : Obj.{u}} (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) : ∃ x, ∀ m, P m x :=
  Conjectures.Bsd.ShaInitialV2.W2.saturationU P hp h

namespace ISigma
export Conjectures.Bsd.ShaAvArenaV2.NSA.ISigma
  (mk fst snd fst_mk eta mk_inj apply_mk mk_internal fst_internal snd_internal)
end ISigma

namespace Lift
export Conjectures.Bsd.ShaInitialV2.W2.Lift
  (map map₂ map_eq map₂_eq rep_map rep_map₂ plot_map plot_map₂ legal_map legal_map₂ liftPred_eq)
end Lift

namespace Transfer.Prog
export Conjectures.Bsd.ShaAvArenaV2.NSA.Transfer.Prog
  (plot_push plot_assumeProof plot_readType plot_readProp plot_read)
end Transfer.Prog

namespace EmbedStd
export Conjectures.Bsd.ShaAvArenaV2.NSA.EmbedStd
  (up mono add mul zero one hom ofNat natCast intCast ratCast neg inv abs sub div pow min max
   eq lt le bounded estimates hyper residue gap)
end EmbedStd
namespace HasSt
export Conjectures.Bsd.ShaAvArenaV2.NSA.HasSt
  (bdd eq le lt unique sts_eq of_up ofReal of_std of_approx zero one ofNat natCast intCast
   ratCast neg abs add sub mul pow min max inv div val)
end HasSt
namespace St
export Conjectures.Bsd.ShaAvArenaV2.NSA.St
  (cast_zero cast_one cast_ofNat cast_natCast cast_intCast cast_ratCast cast_neg cast_inv
   cast_abs cast_add cast_mul cast_sub cast_div cast_pow cast_min cast_max cast_mono cast_inj
   cast_le cast_lt estimates)
end St

namespace ShadowPart
export Conjectures.Bsd.ShaAvArenaV2.NSA.ShadowPart (Sharp div imp)
namespace Sharp
export Conjectures.Bsd.ShaAvArenaV2.NSA.ShadowPart.Sharp
  (weaken std_atom residue_atom atom zero one ofNat natCast intCast ratCast neg inv abs
   add mul sub div pow min max eq le lt)
end Sharp
end ShadowPart

namespace Scale
export Conjectures.Bsd.ShaInitialV2.W1.Scale
  (of of_eq_of v v_bot two_le v_pos below of_v v_of le_def lt_def eq_def v_strictMono
   Mod Tiny of_le mod_iff tiny_iff mod_one mod_zero tiny_zero mod_std IsModField
   coefficient std_mem mod_mem nontiny_mem coefficient_surj R res ofReal EqMod LeMod
   res_approx res_val val_ofReal res_std res_zero res_one res_natCast res_intCast
   res_ratCast res_ofNat res_eq_iff res_le_iff res_eq res_of_not_mod res_neg res_add
   res_sub res_max res_min res_abs res_mul res_pow res_inv res_div res_sqrt_props
   res_sqrt Small small_hFinite small_mod)
namespace Mod
export Conjectures.Bsd.ShaInitialV2.W1.Scale.Mod (mono mul neg abs add sub min max pow sqrt)
end Mod
namespace Tiny
export Conjectures.Bsd.ShaInitialV2.W1.Scale.Tiny (mono mod mul_mod neg abs add sub min max)
end Tiny
namespace R
export Conjectures.Bsd.ShaInitialV2.W1.Scale.R
  (val val_injective mod val_zero val_one val_ofNat val_natCast val_intCast val_ratCast
   val_add val_mul val_sub val_div val_neg val_inv val_pow val_zpow val_max val_min
   val_abs val_eq val_le val_lt gap eq_iff le_iff lt_iff sqrt sqrt_props val_sqrt)
end R
namespace Small
export Conjectures.Bsd.ShaInitialV2.W1.Scale.Small (testable)
end Small
export Conjectures.Bsd.ShaInitialV2.W2 (testable_of_bound)
export Conjectures.Bsd.ShaInitialV2.W2.ResidueLaw
  (legal_res_of_mod res' legal_res' legal_binary legal_add legal_sub legal_mul legal_max
   legal_min legal_neg legal_abs legal_pow legal_div_const invNZ legal_invNZ legal_sqrt)
end Scale

export Conjectures.Bsd.ShaInitialV2.W2.ResidueLaw (legal_of_approx)
namespace Legal
export Conjectures.Bsd.ShaInitialV2.W2.ResidueLaw (liftRes approxRes)
end Legal

end NSA
end OAI.NumberTheory.RankCircuits

/- Consumer checks on the four roots, using CUT1's public interface. -/
namespace Conjectures.Bsd.ShaInitialV2.Cut2
open OAI.NumberTheory.RankCircuits.NSA
universe u

example {p : Hy ℕ → Prop} (hp : Legal p) (h : ∀ n, p (std n)) :
    ∃ k, p k ∧ ∀ n, std n ≤ k := overspill hp h

example {n : ℕ} {k : Hy ℕ} (h : k ≤ std n) : ∃ m ≤ n, k = std m := initial_std h

example {I : Obj.{0}} (P : ℕ → IPred I) (h : ∀ n, ∃ x, ∀ m ≤ n, x ∈ P m) :
    ∃ x, ∀ m, x ∈ P m := saturation_ipred P h

example {I : Obj.{u}} (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) : ∃ x, ∀ m, P m x := saturation P hp h

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
example (a : ℝ) : K := EmbedStd.up a
example (x : K) : sts x = sSup {a | EmbedStd.up a ≤ x} := rfl
example {x : K} {a : ℝ} (h : ShadowPart.Sharp x a) : HasSt x a := ShadowPart.Sharp.weaken h
example {x y : K} {a b : ℝ} (h : HasSt x a) (k : ShadowPart.Sharp y b) :
    HasSt (x/y) (a/b) := ShadowPart.div h k
end

variable {G : Scale}
example (z : G.R) : sts z.val = sts z := sts_val z
example (x : G.R) : Scale.R.sqrt x = G.res (hsqrt x.val) := rfl
example {x : Hy ℝ} (h : G.Mod x) :
    0 ≤ G.res (hsqrt x) ∧ (G.res (hsqrt x))^2 = max (G.res x) 0 := Scale.res_sqrt_props h
example (x : G.R) : 0 ≤ x.sqrt ∧ x.sqrt^2 = max x 0 := Scale.R.sqrt_props x
example {x : Hy ℝ} (h : G.Mod x) : G.res (hsqrt x) = (G.res x).sqrt := Scale.res_sqrt h

example : Legal (fun x : G.R => x.sqrt) := W2.ExactResidue.legal_sqrt
open scoped Conjectures.Bsd.ShaInitialV2.W2.ResidueLaw
example : Legal (fun x : G.R => x.sqrt) := Scale.legal_sqrt
example {I : Obj.{0}} {f : I → Hy ℝ} (hf : Legal f) (hm : ∀ i, G.Mod (f i)) :
    Legal (fun i => G.res (f i)) := Scale.legal_res_of_mod hf hm
end Conjectures.Bsd.ShaInitialV2.Cut2
