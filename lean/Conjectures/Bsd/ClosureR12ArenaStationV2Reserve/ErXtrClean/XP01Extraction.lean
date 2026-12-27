import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X04Focus
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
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
namespace Conjectures.Bsd.ErXtrClean.XTR
open HXSysFixed.Obj
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {P : Recipient E}

namespace Reef

open ScaleExt
variable {I J : Obj.{0}}

/-- Order on the coefficient field is detected on any simultaneous representatives. -/
theorem approx_le {x y : Hy ℝ} {u v : G.R}
    (a : G.EqMod x u.val) (b : G.EqMod y v.val) (l : x ≤ y) : u ≤ v := by
  by_contra h
  have p : 0 < u.val - v.val := sub_pos.mpr (lt_of_not_ge h : v < u)
  have t := tiny_add (tiny_neg (show G.Tiny (x - u.val) from a))
    (show G.Tiny (y - v.val) from b)
  exact nontiny_mem (G.coefficient.sub_mem u.property v.property) p.ne' <|
    tiny_of_abs_le t (by
      change |u.val - v.val| ≤ |-(x - u.val) + (y - v.val)|
      rw [abs_of_pos p]
      exact le_trans (by linarith only [l]) (le_abs_self _))

theorem res_mono {x y : Hy ℝ} (mx : G.Mod x) (my : G.Mod y) (l : x ≤ y) :
    res G x ≤ res G y :=
  approx_le (res_approx mx) (res_approx my) l

end Reef
end Conjectures.Bsd.ErXtrClean.XTR
end
