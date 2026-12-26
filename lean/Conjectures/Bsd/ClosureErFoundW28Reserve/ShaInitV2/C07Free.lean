import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/Free.lean and Base.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

open Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Curve C H t} {X : C.Obj} {X' : HPrime → H.Obj} {p : HPrime}

export Sound (mod_dim mark_bot mark_top mark_upper red_top dim_red red_mono
  arrow_zero arrow_id arrow_inl arrow_inr arrow_fst arrow_snd)
export IsFree (free_red)

variable [HXSys.Rolls H] [W.Sound] [W.IsFree]

theorem free (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (X' p).Free (ScaleExt.res G t.bar) X.dim := by
  have h := IsFree.free_red a hp ⊤
  rw [Sound.red_top a hp] at h
  exact h

end Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle
