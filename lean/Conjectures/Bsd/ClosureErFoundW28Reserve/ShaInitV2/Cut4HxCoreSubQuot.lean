import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4PlotQuotient
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4FirstIso
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Wire

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- CUT4 entry point. The exported names refer to the W2 declarations.
   All families use explicit legality proofs and the original W2 carriers. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits

abbrev HX (G : Conjectures.Bsd.ShaInitialV2.W1.Scale)
    (kx : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig G) :=
  Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys G kx

namespace HX
export Conjectures.Bsd.ShaInitialV2.W2.HX
  (EqAt Knobs LeAt Obs ObsOrder Sig StdWire Wire eqAt_top leAt_top vanish_top)
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys
  (Descends LegalOps act_add act_add_map act_comp act_fst act_id act_inl act_inr act_neg
   act_neg_map act_pair act_prod act_snd act_sub act_sub_map act_swap act_wireAdd act_wireSub
   act_zero act_zero_map)
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj
  (Hom)
end HX

namespace HX.Descends
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Descends
  (act act_view add comp comp_act den dim fst fst_act hom hom_apply hom_view id id_act inl inl_act
   inr inr_act legal_act legal_hom legal_pull legal_push mem_pull mem_push mk' neg num pair
   pair_act plot_hom pull pull_eq_preimage push push_eq_image snd snd_act sub zero zone_image
   zone_preimage)
end HX.Descends

namespace HX.EqAt
export Conjectures.Bsd.ShaInitialV2.W2.HX.EqAt
  (refl symm trans)
end HX.EqAt

namespace HX.Hom
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Hom
  (Bijective HomOps Injective Surjective add_apply apply apply_add apply_inv apply_mem_range
   apply_neg apply_sub apply_zero bijective_of_inverse coimageToRange coimageToRange_bijective
   coimageToRange_proj coimageToRange_unique comp comp_apply comp_assoc comp_id congr copair
   copair_apply corestrict desc desc_proj desc_unique dim_graph dim_image_le dim_inf_ker_add_image
   dim_ker_add_range epiDesc epiDesc_spec ext fst fst_apply gc graph graph_inj graph_injective
   homOps id id_apply id_comp image image_bot image_comp image_eq_relImage image_inf_preimage
   image_le image_leAt image_le_iff image_le_range image_mono image_preimage image_sup image_top
   inc_corestrict inc_subMap injective_iff injective_iff_dim_le_rank injective_iff_top inl
   inl_apply inr inr_apply inv inv_apply inv_bijective isGraph ker ker_eq_bot_iff ker_le_preimage
   leak_image legal_add legal_apply legal_comp legal_copair legal_corestrict legal_desc
   legal_epiDesc legal_fst legal_graph legal_id legal_image legal_inl legal_inr legal_inv
   legal_ker legal_monoLift legal_neg legal_pair legal_plus legal_preimage legal_prod legal_quoMap
   legal_range legal_rank legal_restrict legal_snd legal_sub legal_subMap legal_swap legal_zero
   lift_image lift_range map_mem mem_graph mem_image mem_image_of_mem mem_ker mem_preimage
   mem_range monoLift monoLift_spec neg_apply pair pair_apply pair_mem_graph plot_apply plus
   plus_apply preimage preimage_bot preimage_comp preimage_eq_relPreimage preimage_image
   preimage_inf preimage_mono preimage_sup_image preimage_top prod prod_apply quoMap quoMap_comp
   quoMap_proj quoMap_unique range range_eq_top_iff rank rank_le_left rank_le_right rank_nonneg
   restrict restrict_apply snd snd_apply subMap sub_apply surjective_iff
   surjective_iff_dim_le_rank swap swap_apply zero zero_apply)
end HX.Hom

namespace HX.Hom.Bijective
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Hom.Bijective
  (comp dim_eq)
end HX.Hom.Bijective

namespace HX.Hom.Injective
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Hom.Injective
  (apply_mem_image bijective comp dim_image eq_iff ker preimage_image rank)
end HX.Hom.Injective

namespace HX.Hom.Surjective
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Hom.Surjective
  (bijective comp image_preimage range rank)
end HX.Hom.Surjective

namespace HX.Knobs
export Conjectures.Bsd.ShaInitialV2.W2.HX.Knobs
  (Ar Coherent LegalOps add block codiag diag eval fst id inl inr legal_Arr_prod legal_add
   legal_sub legal_swap pi prod single snd sub subtotal swap tuple)
end HX.Knobs

namespace HX.Knobs.Arr
export Conjectures.Bsd.ShaInitialV2.W2.HX.Knobs.Arr
  (comp pair prod)
end HX.Knobs.Arr

namespace HX.LeAt
export Conjectures.Bsd.ShaInitialV2.W2.HX.LeAt
  (antisymm of_le refl trans)
end HX.LeAt

namespace HX.Obj
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj
  (El Sub add_view den dim dim_nonneg dim_prod exists_view forall_view hull legal_add legal_den
   legal_dim legal_hull legal_mk legal_neg legal_num legal_prod legal_sub legal_view legal_wire
   legal_zero lift lift_view mem_hull neg_view num pairEl pairFst pairSnd plot_el plot_prod
   plot_view prod sub_view view view_eq view_eq_zero view_zero wire)
end HX.Obj

namespace HX.Obj.El
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.El
  (eta exists_pair ext ext_iff forall_pair fst fst_add fst_neg fst_pair fst_sub fst_zero ind
   legal_fst legal_pair legal_snd pair pair_add pair_eq_zero pair_inj pair_sub pair_view pair_zero
   snd snd_add snd_neg snd_pair snd_sub snd_zero view_fst view_snd)
end HX.Obj.El

namespace HX.Obj.Sub
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Sub
  (IsGraph add_mem after contains delta desc_inc desc_proj dim dim_bot dim_eq_zero dim_inf_add_sup
   dim_ker_add_range dim_le dim_mono dim_nonneg dim_obj dim_prod dim_quo dim_top dim_vert_add_dom
   dom eqAt_iff eqAt_mem eq_of_le_of_dim_ge exists_inc exists_mem ext graph_toHom inObj inc inc_eq
   inc_eq_zero inc_inObj inc_injective inc_mem inc_range inc_view inv isGraph_iff isGraph_of_iff
   ker leAt_iff leAt_iff_vanish leAt_zone le_iff leak leak_eq leak_eq_zero leak_nonneg leak_zone
   legal_after legal_bot legal_dim legal_dom legal_inObj legal_inc legal_inf legal_inv legal_ker
   legal_leak legal_mk legal_obj legal_pair legal_prod legal_proj legal_quo legal_range
   legal_relImage legal_relPreimage legal_sup legal_toHom legal_top legal_vert legal_zone lift_dom
   mem_after mem_bot mem_dom mem_inf mem_inv mem_ker mem_pair mem_prod mem_range mem_relImage
   mem_relPreimage mem_sup mem_top mem_vert neg_mem neg_mem_iff obj pair plot_inObj plot_inf
   plot_lift_dom plot_lift_range plot_prod prod proj proj_eq proj_eq_zero proj_inc proj_ker
   proj_surjective proj_view quo range relImage relPreimage sub_mem toHom toHom_apply vert
   view_mem zero_mem zone zone_bot zone_dom zone_inf zone_inj zone_injective zone_le zone_range
   zone_sup zone_top)
end HX.Obj.Sub

namespace HX.Obj.Sub.IsGraph
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Sub.IsGraph
  (atObs legal_run mem mem_iff plot_run run run_add run_neg run_sub run_zero)
end HX.Obj.Sub.IsGraph

namespace HX.Obs
export Conjectures.Bsd.ShaInitialV2.W2.HX.Obs
  (Vanish le pos q q_mod small top_q top_unit unit vanish_iff)
end HX.Obs

namespace HX.Pin
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Pin
  (eta exists_pair ext forall_pair fst fst_add fst_neg fst_pair fst_sub fst_zero legal_fst
   legal_neg legal_pair legal_snd legal_sub pair pair_eq_zero pair_inj pair_zero snd snd_add
   snd_neg snd_pair snd_sub snd_zero)
end HX.Pin

namespace HX.StdWire
export Conjectures.Bsd.ShaInitialV2.W2.HX.StdWire
  (hom pi prod)
end HX.StdWire

namespace HX.Wire
export Conjectures.Bsd.ShaInitialV2.W2.HX.Wire
  (Arr G functionWire legal_G legal_functionWire legal_prod prod stdCodiag_single stdComp_codiag
   stdEval stdEval_self stdEval_single_of_ne stdEval_single_self stdEval_tuple stdSingle
   stdSingle_self stdSubtotal stdSubtotal_apply stdSubtotal_empty stdSubtotal_plus stdTuple
   stdTuple_box)
end HX.Wire

namespace HX.Zone
export Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Zone
  (act_mem_image add_mem contains desc_map dim dim_bot dim_eq_of_image dim_eq_zero dim_image_le
   dim_image_of_inj dim_inf_add_sup dim_ker_add_image dim_mono dim_nonneg dim_obj dim_prod
   dim_whereIn eqAt_iff eqAt_mem eq_of_le_of_dim_ge exists_mem ext image image_bot image_le_iff
   image_mono ker ker_bot leAt_iff leAt_iff_vanish le_iff leak leak_eq leak_eq_zero leak_nonneg
   legal_bot legal_dim legal_image legal_inf legal_ker legal_leak legal_map legal_obj legal_prod
   legal_sup legal_val legal_whereIn lift_image map mem_bot mem_botRaw mem_image mem_inf mem_ker
   mem_prod mem_sup mem_whereIn neg_mem neg_mem_iff obj plot_inf plot_prod plot_sup plot_whereIn
   prod prod_image_fst prod_image_snd sub_mem val val_add val_inj val_map val_mem val_neg val_sub
   val_view val_zero view_val whereIn zero_mem)
end HX.Zone

namespace NSA
export Conjectures.Bsd.ShaAvArenaV2.NSA
  (ISections evalSec evalSec_ext eval_pack_sec ibox_itransport packSec sectionCode
   sectionCode_spec)
end NSA

namespace NSA.Dyn
export Conjectures.Bsd.ShaAvArenaV2.NSA.Dyn
  (type type_ibox)
end NSA.Dyn

namespace NSA.Legal
export Conjectures.Bsd.ShaInitialV2.W2.Legal
  (boxed family sections)
end NSA.Legal

end OAI.NumberTheory.RankCircuits

/- Consumer checks for the two roots, using their public names. -/
namespace Conjectures.Bsd.ShaInitialV2.Cut4
open OAI.NumberTheory.RankCircuits
open W2

variable {G : W1.Scale} {kx : HX.Sig G} {C : OAI.NumberTheory.RankCircuits.HX G kx}
  {s : HX.Obs G} {X Y : C.Obj} {A B : kx.Wire}

example (f : HX.Hom X Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) (x : X.El s) :
    HX.Hom.quoMap f U V h (U.proj x) = V.proj (f x) := HX.Hom.quoMap_proj f U V h x

example (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) :
    HX.Descends U.obj V.obj f := HX.Zone.desc_map U V f h

example (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V)
    (x : U.obj.El s) :
    HX.Zone.val V (HX.Zone.map U V f h x) = C.act f (HX.Zone.val U x) :=
  HX.Zone.val_map U V f h x

example {f : kx.Arr X.wire Y.wire} (d : HX.Descends X Y f) (U : X.Sub) :
    (d.hom.image U).zone = U.zone.image f ⊔ Y.den := HX.Descends.zone_image d U

example {f : kx.Arr X.wire Y.wire} (d : HX.Descends X Y f) (V : Y.Sub) :
    (d.hom.preimage V).zone = X.num.whereIn f V.zone := HX.Descends.zone_preimage d V

variable [HX.Knobs.LegalOps kx.toKnobs] [HX.LegalOps C]
  {I : ShaAvArenaV2.NSA.Obj.{0}} [Testable I] {P Q : I → C.Obj}

example (f : ∀ i, HX.Hom (P i) (Q i)) (U : ∀ i, (P i).Sub)
    (y : ∀ i, (Q i).El s) (h : ∀ i, ((f i).image (U i)).contains (y i))
    (hP : Legal P) (hQ : Legal Q) (hf : Legal f) (hU : Legal U) (hy : Legal y) :
    ∃ x : ∀ i, (P i).El s, Legal x ∧ ∀ i, (U i).contains (x i) ∧ f i (x i) = y i :=
  HX.Hom.lift_image f U y h hP hQ hf hU hy

example (f : ∀ i, HX.Hom (P i) (Q i)) (y : ∀ i, (Q i).El s)
    (h : ∀ i, (f i).range.contains (y i))
    (hP : Legal P) (hQ : Legal Q) (hf : Legal f) (hy : Legal y) :
    ∃ x : ∀ i, (P i).El s, Legal x ∧ ∀ i, f i (x i) = y i :=
  HX.Hom.lift_range f y h hP hQ hf hy

end Conjectures.Bsd.ShaInitialV2.Cut4
