import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Spec
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07SumBounds

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/{Rebate,Grade,Shrink}.lean.
   These statements operate on the patched W2 types and the W2d sum. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

open Conjectures.Bsd.ShaInitialV2.W2.HX HXSys HXSys.Obj HXSys.Obj.Sub

variable {G : W1.Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Curve C H t} {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'}

open ScaleExt Cut7 Conjectures.Bsd.ShaAvArenaV2.NSA

theorem rebate_nonneg (a : W.Bundle X X') (b : W.Bundle Y Y') (f : Hom X Y)
    (U : X.Sub) (V : Y.Sub) : 0 ≤ a.rebate b f U V :=
  sumOn_nonneg (A := Nat.Primes) t.pays (f := a.refund b f U V) (fun _ _ => refund_nonneg ..)

theorem mod_rebate [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y') (f : Hom X Y)
    (U : X.Sub) (V : Y.Sub) : t.r.Mod (a.rebate b f U V).val := by
  have hl := a.rebate_nonneg b f U V
  unfold rebate at hl ⊢
  rcases sumOn_bounds (A := Nat.Primes) t.pays (a.refund b f U V) with hz | ⟨_,j,_,hj,_,hu⟩
  · rw [hz]
    exact mod_zero _
  · have nn := a.refund_nonneg b f U V j
    have mj : t.r.Mod (a.refund b f U V j).val := by
      unfold refund Sub.leak
      apply dominated (show 0 ≤ (a.refund b f U V j).val from nn)
        _ (b.mod_dim_hot (t.only hj))
      exact (sub_le_self _ (c07_dim_nonneg _)).trans (c07_dim_mono (c07_top _))
    exact dominated (show 0 ≤ (sumOn t.pays (a.refund b f U V)).val from hl)
      (show (sumOn t.pays (a.refund b f U V)).val ≤
        (a.refund b f U V j * res G (hnatToReal (HFinset.card t.pays))).val from hu)
      (mod_mul mj (t.c07_mod_res t.pays_small.bound))

variable {X₀ : HPrime → H.Obj} {a₀ : W.Bundle X X₀}
  {i : ∀ p, Hom (X₀ p) (X' p)}

def wear (a : W.Bundle X X') (i : ∀ p, Hom (X₀ p) (X' p)) (U : X.Sub) (p : HPrime) : G.R :=
  (a.red p U).leak (i p).range

def fee (a : W.Bundle X X') (i : ∀ p, Hom (X₀ p) (X' p)) (U : X.Sub) : G.R :=
  sumOn t.pays (a.wear i U)

theorem wear_nonneg (a : W.Bundle X X') (i : ∀ p, Hom (X₀ p) (X' p)) (U : X.Sub) (p : HPrime) :
    0 ≤ a.wear i U p := c07_leak_nonneg ..

theorem fee_nonneg (a : W.Bundle X X') (i : ∀ p, Hom (X₀ p) (X' p)) (U : X.Sub) :
    0 ≤ a.fee i U :=
  sumOn_nonneg (A := Nat.Primes) t.pays (f := a.wear i U) (fun _ _ => wear_nonneg ..)

theorem wear_top [W.Sound] (a : W.Bundle X X') (i : ∀ p, Hom (X₀ p) (X' p)) (hp : p ∈ t.primes) :
    a.wear i ⊤ p = (X' p).dim - (i p).range.dim := by
  rw [wear,Sound.red_top a hp,leak,c07_inf_comm,c07_inf_of_le (c07_top _)]
  rfl

theorem fee_vanish (a : W.Bundle X X') (U : X.Sub)
    (h : ∀ p ∈ t.pays, a.red p U ≤ (i p).range) : a.fee i U = 0 :=
  sumOn_zero (A := Nat.Primes) t.pays (f := a.wear i U) (fun p hp => c07_leak_zero.mpr (h p hp))

theorem fee_id (a : W.Bundle X X') (U : X.Sub) : a.fee (fun p => Hom.id (X' p)) U = 0 := by
  apply fee_vanish
  intro p _
  rw [Hom.range,Hom.c07_id_image]
  exact c07_top _

theorem rebate_top [W.Sound] (hs : ∀ {p}, p ∈ t.pays → a₀.Spec a p (Hom.id X) (i p)) :
    a₀.rebate a (Hom.id X) ⊤ ⊥ = a.fee i ⊤ := by
  unfold rebate fee
  apply sumOn_congr
  intro p hp
  rw [(hs hp).refund_eq,wear,Hom.pass_bot,Hom.c07_id_image,a.red_bot (t.only hp),
    Hom.pass_bot,Sound.red_top a₀ (t.only hp)]
  rfl

theorem c07_clip_lip {U V S T : X.Sub} {k : t.Speed} (hs : a.Best U S k) (ht : a.Best V T k) :
    |a.clip U k - a.clip V k| ≤ k.rate * U.delta V := by
  have hp := mul_le_mul_of_nonneg_left (delta_triangle V U S) k.nonneg
  rw [delta_comm V U] at hp
  have hq := mul_le_mul_of_nonneg_left (delta_triangle U V T) k.nonneg
  have hu := hs.c07_le_clip T
  have hv := ht.c07_le_clip S
  apply abs_le.mpr
  constructor
  · linarith only [hu,ht.clip,hq]
  · linarith only [hv,hs.clip,hp]

theorem Arrow.c07_grade_of_best [W.Graded] {f f'} (hf : a.Arrow b f f')
    {U U' S : X.Sub} {V V' T : Y.Sub} {k : t.Speed}
    (hu : a.Best U U' k) (hv : b.Best V V' k)
    (hs : a.Best (f.stop U V) S k) (ht : b.Best (f.pass U V) T k) :
    t.h.LeMod (a.d U k + b.d V k + a.rebate b f U' V').val
      (a.d (f.stop U V) k + b.d (f.pass U V) k).val := by
  apply le_error (Graded.grade_mark hf U' V' hu.affordable hv.affordable)
  unfold d
  rw [hu.clip,hv.clip]
  linarith only [mul_le_mul_of_nonneg_left (f.delta_stop_pass U U' V V') k.nonneg,
    hs.c07_le_clip (f.stop U' V'),ht.c07_le_clip (f.pass U' V')]

end Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle
