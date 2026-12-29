import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartResidue
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ArmTest
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Pivots

noncomputable section
open scoped Classical
open Polynomial
namespace ETS
open ChartAux

section

variable {k : Type} [Field k] {a b : ℕ} {u y v z : Pol k} {x w r c x' w' r' : Vec k}

private theorem add_br_cong (hx : vcong a x x') (hw : vcong a w w') (r : Vec k) :
    vcong a (w + br (x - x') r) w' := by
  rw [br_sub_left]
  have h := vcong_br hx (vcong.refl _ r)
  simpa only [sub_self, add_zero] using hw.add (h.sub (vcong.refl _ (br x' r)))

-- The product of two discarded tails is divisible by X to the power a+b.
private theorem br_diff_cong (hx : vcong a x x') (hr : vcong b r r') :
    vcong (a+b) (br (x-x') r) (br (x-x') r') := by
  change divs (a+b) (br (x-x') r - br (x-x') r')
  rw [← br_sub_right]
  exact divs_br (show divs a (x-x') from hx) (show divs b (r-r') from hr)

private theorem vs_cong (a : ℕ) (w c : Vec k) : vcong a (w + vs a c) w := by
  change divs a (w + vs a c - w)
  rw [add_sub_cancel_left]
  exact fun i => dvd_mul_right _ _

private theorem valid_makeW (ha : b ≤ a) (hu : ordOk a u y)
    (v z : Pol k) (c : Vec k) : valid (a+b) (makeW a b u y v z c) := by
  refine ⟨vsmall_vtr _ _, ?_⟩
  by_cases h : a = 0
  · have h' : b = 0 := by omega
    subst a
    subst b
    intro i
    simp [makeW, vtr, trunc, pack]
  · apply divs_vtr
    have he := add_br_cong (vcong_vtr a (tx u y)).symm
      (vs_cong a (tw u y) c) (vtr b (tx v z))
    exact (he.mono (show 1 ≤ a by omega)).divs_iff.mpr (table_divs hu).2

variable [CharP k 2]

private theorem lift_table (hw : vsmall (a+b) w) (hp : vcong a w (tw u y))
    (hg : good a b (vtr a (tx u y)) w (vtr b (tx v z))) :
    let c := coordC a b u y v z w
    good a b (tx u y) (tw u y + vs a c) (tx v z) ∧ w = makeW a b u y v z c := by
  intro c
  have hx := vcong_vtr a (tx u y)
  have hr := vcong_vtr b (tx v z)
  have he : vcong (a+b) (w + br (vtr a (tx u y) - tx u y) (vtr b (tx v z)))
      (tw u y + vs a c) := residual_lift b (add_br_cong hx hp _)
  constructor
  · exact transport hg hx hr (he.symm.trans ((vcong.refl _ w).add (br_diff_cong hx hr)))
  · have hm := (transfer_br _ _ _ _ _ _).mp he
    have ht := (vcong_trunc_iff _ _ _).mp hm
    rw [hw.vtr_eq] at ht
    exact ht
end

variable {k : Type} [Field k] [CharP k 2] {a b : ℕ} {u y v z : Pol k} {x w r c : Vec k}

theorem recoverC (ha : b ≤ a) (hx : valid a x) (hw : valid (a+b) w) (hr : valid b r)
    (hg : good a b x w r) :
    let u := x 0
    let y := x 4
    let v := r 0
    let z := r 4
    let c := coordC a b u y v z w
    x = vtr a (tx u y) ∧ r = vtr b (tx v z) ∧
    ordOk a u y ∧ ordOk b v z ∧ compat b u y v z ∧ vsmall b c ∧
    vcong b c (pivot u y v z (c 0) (c 3)) ∧ eqn a b u y v z (mix (c 3) (c 0)) ∧
    w = makeW a b u y v z c := by
  intro u y v z c
  obtain ⟨hxt, hwt, hu⟩ := (arm_iff a x w hx.2).mp ⟨hg.1, good_middle hg⟩
  have hswap := (good_swap a b x w r).mp hg
  obtain ⟨hrt, hot, hv⟩ := (arm_iff b r (other x w r) hr.2).mp
    ⟨hswap.1, good_middle hswap⟩
  have hcompat : compat b u y v z :=
    (vcong_other (hxt.mono ha) (hwt.mono ha) hrt).symm.trans hot
  have hex : x = vtr a (tx u y) :=
    (hxt.trans (vcong_vtr _ _).symm).eq_of_small hx.1 (vsmall_vtr _ _)
  have her : r = vtr b (tx v z) :=
    (hrt.trans (vcong_vtr _ _).symm).eq_of_small hr.1 (vsmall_vtr _ _)
  have hgt : good a b (vtr a (tx u y)) w (vtr b (tx v z)) := by
    rw [← hex, ← her]
    exact hg
  obtain ⟨hfull, hmake⟩ := lift_table hw.1 hwt hgt
  obtain ⟨hp, he⟩ := (joint_pivot ha hu hv c).mp hfull.2.1
  exact ⟨hex, her, hu, hv, hcompat, vsmall_vtr _ _, hp, he, hmake⟩

theorem constructC (ha : b ≤ a) (hu : ordOk a u y) (hv : ordOk b v z)
    (hc : compat b u y v z) (hsm : vsmall b c)
    (hp : vcong b c (pivot u y v z (c 0) (c 3))) (he : eqn a b u y v z (mix (c 3) (c 0))) :
    let x := vtr a (tx u y)
    let w := makeW a b u y v z c
    let r := vtr b (tx v z)
    valid a x ∧ valid (a+b) w ∧ valid b r ∧ good a b x w r ∧ coordC a b u y v z w = c := by
  intro x w r
  refine ⟨⟨vsmall_vtr _ _, divs_vtr a (table_divs hu).1⟩, valid_makeW ha hu v z c,
    ⟨vsmall_vtr _ _, divs_vtr b (table_divs hv).1⟩, ?_, read_makeW a u y v z hsm⟩
  have hw := vs_cong a (tw u y) c
  have ho := vcong_other (vcong.refl b (tx u y)) (hw.mono ha) (vcong.refl b (tx v z))
  have hg : good a b (tx u y) (tw u y + vs a c) (tx v z) := by
    refine ⟨?_, (joint_pivot ha hu hv c).mpr ⟨hp, he⟩, ?_⟩
    · exact (vcong_arm (vcong.refl _ _) hw).divs_iff.mpr (arm_table hu).1
    · exact (vcong_arm (vcong.refl _ _) (ho.trans hc)).divs_iff.mpr (arm_table hv).1
  exact transport hg (vcong_vtr _ _).symm (vcong_vtr _ _).symm (vcong_vtr _ _)

end ETS
