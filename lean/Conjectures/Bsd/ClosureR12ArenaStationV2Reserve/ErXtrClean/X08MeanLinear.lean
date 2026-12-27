import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)

namespace Conjectures.Bsd.ErXtrClean

open ScaleExt

variable {I : Obj.{0}} {H : Scale}

private def evalAvg (A : Type) (y : D.{0}) : ℝ := by
  classical
  exact if h : y.type = (A → ℝ) then (∑' i, cast h y.val i) / Nat.card A else 0

private theorem evalAvg_mk {A : Type} (f : A → ℝ) :
    evalAvg A ⟨A → ℝ,f⟩ = (∑' i, f i) / Nat.card A := by
  simp [evalAvg]

private theorem meanMap (u : Arr I (fixed ℝ)) :
    meanInternal u = (germEquiv ℝ).symm (G.map₂ evalAvg I.token (payload u)) := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ a.choose)))
  let r := t.choose
  let us := t.choose_spec.choose
  have hu : payload u = pay r.stage us := t.choose_spec.choose_spec.symm
  rw [atStage h r,hu]
  exact congrArg (germEquiv ℝ).symm
    (congrArg (g r.stage) (funext fun k => (evalAvg_mk (us k)).symm))

theorem meanAt {j : Stage} {A : Sample → Type} (h : I.token = g j A)
    {u : Arr I (fixed ℝ)} {us : ∀ k, A k → ℝ} (hu : payload u = pay j us) :
    meanInternal u = germ j (fun k => (∑' i, us k i) / Nat.card (A k)) := by
  rw [meanMap,h,hu]
  simp only [pay,G.map₂_g,evalAvg_mk]
  rfl

theorem subInternal [fin : HFinite I] (u v : Arr I (fixed ℝ)) :
    ∃ w : Arr I (fixed ℝ), (∀ i, (ieval w i : Hy ℝ) = ieval u i - ieval v i) ∧
      meanInternal w = meanInternal u - meanInternal v := by
  classical
  obtain ⟨j,A,h⟩ := obj_single_tok I
  obtain ⟨r,us,eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨s,vs,ev⟩ := exists_pay ((tok_payload v).trans
    (arrTok (atStage h r) (fixedTok ℝ r.stage)))
  have hi := atStage (atStage h r) s
  have hu := payAt (x := u) eu.symm s
  let ws := fun k i => us (s k) i - vs k i
  let w := pack (arrTok hi (fixedTok ℝ s.stage)) ws
  have hw : payload w = pay s.stage ws := payPack _ _
  refine ⟨w,?_,?_⟩
  · intro i
    obtain ⟨t,x,e⟩ := exists_pay ((tok_payload i).trans hi)
    have hf := fixedTok ℝ t.stage
    have hw' := fixedPay (evalPay hf (payAt hw t) e.symm)
    have hu' := fixedPay (evalPay hf (payAt hu t) e.symm)
    have hv' := fixedPay (evalPay hf (payAt (x := v) ev.symm t) e.symm)
    rw [hw',hu',hv']
    exact (hyMap₂_germ (· - ·) _ _ _).symm
  · rw [meanAt hi hw,meanAt hi hu,meanAt hi ev.symm]
    change _ = hyMap₂ (· - ·) _ _
    rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hi).mp fin.out] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [ws,tsum_fintype,Finset.sum_sub_distrib,sub_div]

theorem Approx.sub [HFinite I] {f h : I → H.R} {u v : Arr I (fixed ℝ)}
    (a : Approx f u) (b : Approx h v) :
    ∃ w, Approx (fun i => f i - h i) w ∧ meanInternal w = meanInternal u - meanInternal v := by
  obtain ⟨w,e,d⟩ := subInternal u v
  refine ⟨w,?_,d⟩
  intro i
  change H.Tiny (ieval w i - ((f i).val - (h i).val))
  rw [e i,show (ieval u i : Hy ℝ) - ieval v i - ((f i).val - (h i).val) =
    (ieval u i - (f i).val) + - (ieval v i - (h i).val) by ring]
  exact tiny_add (a i) (tiny_neg (b i))

theorem mean_between [HFinite I] [Nonempty I] (u : Arr I (fixed ℝ)) :
    ∃ i, |meanInternal u| ≤ |(ieval u i : Hy ℝ)| := by
  obtain ⟨i,j,l,r⟩ := meanInternal_bounds u
  rcases le_total (meanInternal u) 0 with n | n
  · exact ⟨i, by rw [abs_of_nonpos n]; exact (neg_le_neg l).trans (neg_le_abs _)⟩
  · exact ⟨j, by rw [abs_of_nonneg n]; exact r.trans (le_abs_self _)⟩

theorem Approx.mean_mod [HFinite I] [Nonempty I] {f : I → H.R} {u : Arr I (fixed ℝ)}
    (a : Approx f u) : H.Mod (meanInternal u) := by
  obtain ⟨i,b⟩ := mean_between u
  have h : H.Mod (ieval u i) := by
    have z := mod_add (mod_of_tiny (show H.Tiny (ieval u i - (f i).val) from a i))
      (mod_mem (G := H) (f i).property)
    change H.Mod (ieval u i - (f i).val + (f i).val) at z
    rwa [sub_add_cancel] at z
  obtain ⟨n,k⟩ := mod_iff.mp h
  exact mod_iff.mpr ⟨n,b.trans k⟩

/-- Uniform means are independent of the chosen approximating family. -/
theorem Approx.unique [HFinite I] [Nonempty I] {f : I → H.R} {u v : Arr I (fixed ℝ)}
    (a : Approx f u) (b : Approx f v) : H.EqMod (meanInternal u) (meanInternal v) := by
  obtain ⟨w,h,e⟩ := a.sub b
  obtain ⟨i,l⟩ := mean_between w
  have k : H.EqMod (ieval w i) (f i - f i).val := h i
  rw [sub_self] at k
  change H.Tiny (ieval w i - 0) at k
  rw [sub_zero] at k
  change H.Tiny (meanInternal u - meanInternal v)
  rw [← e]
  exact tiny_of_abs_le k l

theorem Approx.ravg_eq [HFinite I] [Nonempty I] {f : I → H.R} {u : Arr I (fixed ℝ)}
    (a : Approx f u) : ravg f = res H (meanInternal u) := by
  classical
  have h : ∃ v, Approx f v := ⟨u,a⟩
  unfold ravg
  rw [dite_eq_left h]
  exact res_of_eqMod (eqMod_trans (h.choose_spec.unique a) (res_approx a.mean_mod))

end Conjectures.Bsd.ErXtrClean
end
