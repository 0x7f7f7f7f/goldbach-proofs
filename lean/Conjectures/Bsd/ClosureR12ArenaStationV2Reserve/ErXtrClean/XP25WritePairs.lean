import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X05Stack
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X14AfterLocationPlayback
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP21SampleBudget
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP24TokenBounds
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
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
namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open HXSysFixed.Obj ScaleExt
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {I J A : Obj.{0}} {r : Hy ℤ}

open W1.ScaleSeq (QN)
open W3.XTR (Bit)
open scoped Classical

theorem internal_eval (e : Arr I J) : IsInternal (ieval e) := ⟨_,rfl⟩

theorem truth_eq {D : Type} (x y : Hy D) :
    Truth (hyMap₂ (fun a b : D => a = b) x y) ↔ x = y := by
  obtain ⟨j,u,v,rfl,rfl⟩ := hy_pair_germ x y
  rw [hyMap₂_germ,truth_at,germ_eq]
  rfl

theorem bound_twice :
    hintToReal (hnatToInt (1+1) * pathRad) ≤ hintToReal maxRad := by
  have eq (a b : Hy ℕ) : hintToReal (hnatToInt a * hnatToInt b) =
      hnatToReal a * hnatToReal b := by
    obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
    have m (u v : Sample → ℤ) : germ j u * germ j v = germ j (fun i => u i * v i) :=
      hyMap₂_germ (· * ·) _ _ _
    have n (u v : Sample → ℝ) : germ j u * germ j v = germ j (fun i => u i * v i) :=
      hyMap₂_germ (· * ·) _ _ _
    simp only [hnatToReal,hintToReal,hnatToInt,hyMap_germ,m,n,Int.cast_mul,Int.cast_natCast]
  rw [pathRad,maxRad,eq,nat_z_real,real_add_nat,real_one_nat]
  exact (le_abs_self _).trans (q_bound (i := 507300001) (j := 507400000)
    (hi := by decide) (by decide)
    (mod_mul (mod_add (mod_one _) (mod_one _)) (q_mod (i := 507300000) (by decide))))

theorem bound_path : hintToReal pathRad ≤ hintToReal maxRad := by
  rw [pathRad,maxRad,nat_z_real,nat_z_real]
  exact (le_abs_self _).trans (q_bound (i := 507300001) (j := 507400000)
    (hi := by decide) (by decide) (q_mod (i := 507300000) (by decide)))

theorem short_time : (1+1 : Hy ℕ) ≤ iterCap := by
  rw [← real_le_iff,real_add_nat,real_one_nat]
  exact moderate_slack 680000000 (mod_add (mod_one _) (mod_one _))

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
