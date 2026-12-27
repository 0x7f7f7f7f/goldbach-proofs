import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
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

/-- A pointwise approximation by an internal real family on the full support. -/
def Approx (f : I → H.R) (u : Arr I (fixed ℝ)) : Prop :=
  ∀ i, H.EqMod (ieval u i) (f i).val

private def avg {A : Type} (f : A → ℝ) : ℝ := (∑' i, f i) / Nat.card A

private theorem avg_between {A : Type} [Nonempty A] [Finite A] (f : A → ℝ) :
    ∃ i j, f i ≤ avg f ∧ avg f ≤ f j := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨j,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [tsum_fintype, Nat.card_eq_fintype_card]
  refine ⟨i,j,(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => f i) (g := f) lo)
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (f := f) (g := fun _ => f j) hi)

/-- Hyperfinite uniform integral. The denominator is the cardinality at
    the same stage as the numerator. -/
def meanInternal (u : Arr I (fixed ℝ)) : Hy ℝ := by
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ a.choose)))
  exact germ t.choose.stage (fun k => avg (t.choose_spec.choose k))

theorem meanInternal_bounds [fin : HFinite I] [ne : Nonempty I] (u : Arr I (fixed ℝ)) :
    ∃ i j, ieval u i ≤ meanInternal u ∧ meanInternal u ≤ ieval u j := by
  classical
  let a := obj_single_tok I
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ a.choose)))
  let r := t.choose
  let us := t.choose_spec.choose
  have hu : payload u = pay r.stage us := t.choose_spec.choose_spec.symm
  obtain ⟨q,y,_⟩ := exists_pay ((tok_payload (Classical.choice ne)).trans (atStage h r))
  have hj := atStage (atStage h r) q
  let A := fun k => a.choose_spec.choose (r (q k))
  have hf : ∀ᶠ k in base q.stage, Finite (A k) := (finiteAt hj).mp fin.out
  have b : ∀ k, ∃ i j : A k, Finite (A k) →
      us (q k) i ≤ avg (us (q k)) ∧ avg (us (q k)) ≤ us (q k) j := by
    intro k
    by_cases hk : Finite (A k)
    · let _ : Nonempty (A k) := ⟨y k⟩
      obtain ⟨i,j,l,m⟩ := avg_between (A := A k) (us (q k))
      exact ⟨i,j,fun _ => ⟨l,m⟩⟩
    · exact ⟨y k,y k,fun h' => (hk h').elim⟩
  choose i j bij using b
  have hm : meanInternal u = germ q.stage (fun k => avg (us (q k))) :=
    congrArg (germEquiv ℝ).symm (g_reidx q (fun k => avg (us k))).symm
  have he (z : ∀ k, A k) :
      (ieval u (pack hj z) : Hy ℝ) = germ q.stage (fun k => us (q k) (z k)) :=
    fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu q) (payPack hj z))
  refine ⟨pack hj i,pack hj j,?_⟩
  rw [he i,he j,hm]
  exact ⟨(hyPred₂_iff (· ≤ ·)).mpr (hf.mono fun k hk => (bij k hk).1),
    (hyPred₂_iff (· ≤ ·)).mpr (hf.mono fun k hk => (bij k hk).2)⟩

/-- Residue uniform average. In the intended case the internal
    approximation exists on the entire finite, nonempty support. -/
def ravg (f : I → H.R) : H.R := by
  classical
  exact if e : ∃ u, Approx f u then res H (meanInternal e.choose) else 0

theorem res_of_eqMod {x : Hy ℝ} {c : H.R} (h : H.EqMod x c.val) : res H x = c := by
  have m : H.Mod x := by
    have := mod_add (mod_of_tiny (show H.Tiny (x - c.val) from h))
      (mod_mem (G := H) c.property)
    change H.Mod (x - c.val + c.val) at this
    rwa [sub_add_cancel] at this
  have k : H.Tiny ((res H x).val - c.val) := by
    rw [show (res H x).val - c.val = (x - c.val) + - (x - (res H x).val) by ring]
    exact tiny_add h (tiny_neg (res_approx m))
  apply Subtype.ext
  by_contra hn
  exact nontiny_mem (H.coefficient.sub_mem (res H x).property c.property)
    (sub_ne_zero.mpr hn) k

theorem approx_const (I : Obj.{0}) (c : H.R) : ∃ u, Approx (I := I) (fun _ => c) u := by
  obtain ⟨j,α,h⟩ := obj_single_tok I
  obtain ⟨r,cs,hc⟩ := exists_pay ((tok_payload (I := fixed ℝ) c.val).trans (fixedTok ℝ j))
  let h' := atStage h r
  let f := fun k (_ : α (r k)) => cs k
  refine ⟨pack (arrTok h' (fixedTok ℝ r.stage)) f, ?_⟩
  intro i
  obtain ⟨q,is,hi⟩ := exists_pay ((tok_payload i).trans h')
  have he : ieval (pack (arrTok h' (fixedTok ℝ r.stage)) f) i = c.val := by
    apply payload_inj (I := fixed ℝ)
    exact (evalPay (fixedTok ℝ q.stage)
      (payAt (payPack (arrTok h' (fixedTok ℝ r.stage)) f) q) hi.symm).trans
        ((pay_reidx q cs).trans hc)
  rw [he]
  exact eqMod_refl _

theorem ravg_const (I : Obj.{0}) [HFinite I] [Nonempty I] (c : H.R) :
    ravg (I := I) (fun _ => c) = c := by
  classical
  have e := approx_const I c
  unfold ravg
  rw [dite_eq_left e]
  obtain ⟨i,j,a,b⟩ := meanInternal_bounds e.choose
  apply res_of_eqMod
  change H.Tiny (meanInternal e.choose - c.val)
  apply tiny_iff.mpr
  intro n
  have l := (abs_lt.mp (tiny_iff.mp
    (show H.Tiny (ieval e.choose i - c.val) from e.choose_spec i) n)).1
  have u := (abs_lt.mp (tiny_iff.mp
    (show H.Tiny (ieval e.choose j - c.val) from e.choose_spec j) n)).2
  exact abs_lt.mpr ⟨lt_of_lt_of_le l (sub_le_sub a le_rfl),
    lt_of_le_of_lt (sub_le_sub b le_rfl) u⟩

end Conjectures.Bsd.ErXtrClean
end
