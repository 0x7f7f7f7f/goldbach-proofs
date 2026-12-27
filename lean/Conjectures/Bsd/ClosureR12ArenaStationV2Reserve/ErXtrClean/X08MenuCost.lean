import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Port
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ShaAvJetsComplete.M09aGrowth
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
open ScaleExt

variable {I U : Obj.{0}} {G : Scale}

private theorem log_size {a i m : ℕ} (h : Real.log (a + 1) + i * Real.log 2 ≤ m * Real.log 2) :
    a * 2^i ≤ 2^m := by
  apply le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  exact h

theorem admissible {a i m : Hy ℕ}
    (h : hlog (hnatToReal a + 1) + hnatToReal i * hlog 2 ≤ hnatToReal m * hlog 2) :
    a * SAM.powTwo i ≤ SAM.powTwo m := by
  obtain ⟨j,x,y,z,rfl,rfl,rfl⟩ := hy_triple_germ a i m
  have one : (1 : Hy ℝ) = germ j (fun _ => 1) := (germ_const _ _).symm
  have two : (2 : Hy ℝ) = germ j (fun _ => 2) := by
    rw [germ_const, show (2 : ℝ) = 1 + 1 by norm_num]
    change (2 : Hy ℝ) = std (1+1 : ℝ)
    rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]
    exact hyMap₂_std (· + ·) (1 : ℝ) 1
  have mulR (u v : Sample → ℝ) : germ j u * germ j v = germ j (fun k => u k * v k) :=
    hyMap₂_germ (· * ·) _ _ _
  have addR (u v : Sample → ℝ) : germ j u + germ j v = germ j (fun k => u k + v k) :=
    hyMap₂_germ (· + ·) _ _ _
  simp only [one,two,hnatToReal,hlog,hyMap_germ,mulR,addR] at h
  unfold SAM.powTwo
  rw [hyMap_germ,hyMap_germ]
  change hyMap₂ (· * ·) _ _ ≤ _
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr
    (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => log_size hk)

theorem nat_moderate {a b : Hy ℕ} (h : a ≤ b) (mb : G.Mod (hnatToReal b)) :
    G.Mod (hnatToReal a) := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  have e : |hnatToReal (germ j x)| ≤ |hnatToReal (germ j y)| := by
    rw [hnatToReal,hnatToReal,hyMap_germ,hyMap_germ]
    have nn (z : Sample → ℕ) : (0 : Hy ℝ) ≤ germ j (fun k => (z k : ℝ)) := by
      change std 0 ≤ _
      rw [← germ_const j 0]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    rw [abs_of_nonneg (nn x),abs_of_nonneg (nn y)]
    exact (hyPred₂_iff (· ≤ ·)).mpr
      (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => Nat.cast_le.mpr hk)
  obtain ⟨s,l⟩ := mod_iff.mp mb
  exact mod_iff.mpr ⟨s,e.trans l⟩

theorem length_cost {m a : Hy ℕ} (mm : G.Mod (hnatToReal m)) (ma : G.Mod (hnatToReal a)) :
    G.Mod (hnatToReal (hlength m a + 1)) := by
  have eq : hnatToReal (hlength m a + 1) = (2*2*hnatToReal a) *
      ((hnatToReal m + 1) * (hnatToReal m + 1 + hnatToReal m)) + 1 := by
    obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ m a
    have one : (1 : Hy ℝ) = germ j (fun _ => 1) := (germ_const _ _).symm
    have oneN : (1 : Hy ℕ) = germ j (fun _ => 1) := (germ_const _ _).symm
    have two : (2 : Hy ℝ) = germ j (fun _ => 2) := by
      rw [germ_const,show (2 : ℝ) = 1 + 1 by norm_num,show (2 : Hy ℝ) = 1 + 1 by norm_num]
      exact hyMap₂_std (· + ·) (1 : ℝ) 1
    have mulR (u v : Sample → ℝ) : germ j u * germ j v = germ j (fun k => u k * v k) :=
      hyMap₂_germ (· * ·) _ _ _
    have addR (u v : Sample → ℝ) : germ j u + germ j v = germ j (fun k => u k + v k) :=
      hyMap₂_germ (· + ·) _ _ _
    have addN (u v : Sample → ℕ) : germ j u + germ j v = germ j (fun k => u k + v k) :=
      hyMap₂_germ (· + ·) _ _ _
    simp only [one,oneN,two,hnatToReal,hlength,hyMap₂_germ,hyMap_germ,mulR,addR,addN]
    apply congrArg (germ j)
    funext k
    norm_num [Lookup.length]
  rw [eq]
  have m1 := mod_add mm (mod_one G)
  exact mod_add (mod_mul (mod_mul (mod_mul (mod_two G) (mod_two G)) ma)
    (mod_mul m1 (mod_add m1 mm))) (mod_one G)

/-- Compile the actual internal menu once at a prescribed address width.
    Only the address capacity, space and scale bounds are used here. -/
theorem compile_menu [HFinite I] [HFinite U] (source : Menu I) (m : Hy ℕ)
    (fee : hlog (hnatToReal (HFinset.card source) + 1) + hnatToReal (hcard I) * hlog 2 ≤
      hnatToReal m * hlog 2)
    (room : m*(m+1) + hcard I ≤ hcard U)
    (mm : locTier.Mod (hnatToReal m)) (mi : locTier.Mod (hnatToReal (hcard I))) :
    ∃ l : Menu U, RepresentativeScripts source l m ∧ locTier.Mod (hnatToReal (HFinset.card l)) := by
  obtain ⟨l,s⟩ := scripts_at source m (admissible fee) room
  exact ⟨l,s,nat_moderate s.1 (length_cost mm mi)⟩

end Conjectures.Bsd.ErXtrClean.XTR
end
