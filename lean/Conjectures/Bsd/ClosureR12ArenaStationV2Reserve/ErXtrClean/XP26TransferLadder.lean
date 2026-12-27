import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02Empirical
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08LookupAndSpool
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XW01WritesAndCarries
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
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

namespace Conjectures.Bsd.ErXtrClean.XTR.Lab
open HXSysFixed.Obj ScaleExt Player
variable {G H T : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {W : C.Obj} {V : E.Obj} {p : G.R} {q : H.R} {L : Hy ℝ}

/- Lab/Lift, literal transfer on the fixed carrier. -/

theorem change_growth {x y z w : Hy ℝ} (h : W1.Grow y x 1)
    (k : W1.Grow x z w) : W1.Grow y z w := by
  obtain ⟨m,hm⟩ := k
  obtain ⟨n,hn⟩ := h
  rw [abs_one,mul_one] at hn
  have a : (1 : Hy ℝ) ≤ max 2 |y| := le_trans (by norm_num) (le_max_left _ _)
  have b : max 2 |x| ≤ max 2 |y| ^ max 1 n := by
    apply max_le
    · exact (le_max_left (2 : Hy ℝ) |y|).trans
        ((pow_one _).symm.le.trans (pow_le_pow_right₀ a (le_max_left _ _)))
    · exact hn.trans (pow_le_pow_right₀ a (le_max_right _ _))
  refine ⟨max 1 n * m, ?_⟩
  rw [pow_mul]
  exact hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) b m) (abs_nonneg _))

theorem mod_horizon {x : Hy ℝ} (m : G.Mod x) : |x| < W1.horizonH := by
  have eq : Scale.of G.cls.out G.bound = G := by
    cases G
    simp [Scale.of]
  have h := (scaleOf_mod G.bound).mp (show (Scale.of G.cls.out G.bound).Mod x by
    rw [eq]; exact m)
  by_contra! u
  apply G.bound
  obtain ⟨n,hn⟩ := h
  exact ⟨n,(abs_of_nonneg (real_nat_nn W1.horizonN)).le.trans (u.trans hn)⟩

theorem near_growth {x y : Hy ℝ} (h : |x-y| ≤ 1) : W1.Grow y x 1 := by
  refine ⟨2,?_⟩
  rw [abs_one,mul_one]
  have e : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
  have a : (2 : Hy ℝ) ≤ max 2 |y| := le_max_left _ _
  have b : |y| ≤ max 2 |y| := le_max_right _ _
  exact e.trans ((add_le_add (h.trans (le_trans (by norm_num) a)) b).trans
    (by rw [← two_mul,sq]; exact mul_le_mul_of_nonneg_right a (le_trans (by norm_num) a)))

theorem res_growth (h : T ≤ G) :
    W1.Grow T.v (res G T.v).val 1 ∧ W1.Grow (res G T.v).val T.v 1 := by
  have e : G.Tiny (T.v - (res G T.v).val) := res_approx (show G.Mod T.v from h)
  have u : |T.v - (res G T.v).val| ≤ 1 := by
    simpa using (tiny_iff.mp e 0).le
  exact ⟨near_growth (by rw [abs_sub_comm]; exact u),near_growth u⟩

theorem scale_moderate (T : Scale) : T.Mod T.v :=
  mod_iff.mpr ⟨1,by rw [abs_of_pos (v_pos _),pow_one]⟩

theorem qscale_order {i j : ℕ} {hi : i ≤ 510000000} {hj : j ≤ 510000000}
    (l : i < j) : W3.XTR.qScale i hi ≤ W3.XTR.qScale j hj :=
  promote (hi := hi) (hj := hj) l (scale_moderate _)

end Conjectures.Bsd.ErXtrClean.XTR.Lab

namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open HXSysFixed.Obj ScaleExt Lab
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {W : C.Obj} {V : E.Obj}

abbrev polish := W3.XTR.qScale 509000000
abbrev peak (G : Scale) := res G polish.v

/- Play/Band and Play/Target. The variance proxy has both of the
    original size restrictions at certificate accuracy. -/
open W1.ScaleSeq (Q QN)
open scoped Classical

/- Play/Round and Play/Page. A stage program uses the seating map itself,
    with integer floor, truncation and zero extension on unused slots. -/

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
