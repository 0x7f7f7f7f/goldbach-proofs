import Conjectures.TriangleLogSaving.Eu06.Entropy
import Conjectures.TriangleLogSaving.Eu06.Growth
import Conjectures.TriangleLogSaving.Eu06.Lift
import Mathlib.NumberTheory.Bertrand
open Finset Real Filter
open scoped Classical
noncomputable section

namespace EU6.Final

theorem solve (ss : Supply) (mx : Mixing) (fl : Flow) (sg : Signs) (bo : Bounds) : Achieve := by
  obtain ⟨d,hd,η,hη,he⟩ := Cost.exists_entropy
  obtain ⟨δ,hδ,hflow⟩ := fl d η hd hη he
  obtain ⟨Q,M,C,u,hq,hqe,hM,hC,hsep,hu,hwt⟩ := sg d
  obtain ⟨κ,hκ,hprod⟩ := ss d Q C hq hC hsep
  obtain ⟨c,hc,hmix⟩ := mx d Q κ hq hκ
  obtain ⟨Nmin,hflux⟩ := hflow.exists_forall_of_atTop
  refine ⟨δ*c/(24*(M:ℝ)^16),by positivity,?_⟩
  intro N
  obtain ⟨Y,hprod',hmix',hwt',hbound,hgr,hY,hY',hbig⟩ :=
    (hprod.and (hmix.and (hwt.and ((bo M hM).and ((growth hc).and
      ((eventually_ge_atTop (max 4 N)).and ((eventually_ge_atTop Nmin).and
      (eventually_gt_atTop (12*M^16))))))))).exists
  have hy : 2 ≤ Y := by omega
  obtain ⟨P,hp,hP,hP'⟩ := Nat.exists_prime_lt_and_le_two_mul (100*Y^2000) (by positivity)
  rw [← mul_assoc,show 2*100=200 by decide] at hP'
  letI : NeZero P := ⟨hp.ne_zero⟩
  obtain ⟨⟨A⟩,⟨B⟩⟩ := hprod' P hp hP hP'
  obtain ⟨n,hm,hr⟩ := hmix' P hp hP hP' A.toSide B.toSide
  let E := graph A.toSide B.toSide n
  obtain ⟨hym, hreg⟩ := hgr E.card hm
  obtain ⟨hn,hn',hev⟩ := graph_range hP hqe
    (show E.Nonempty from card_pos.mp ((show 0 < Y by omega).trans_le hym))
  have h' : Reg E A.v (fun x => B.v (n-x)) A.col B.col ((E.card:ℝ)^(1-1/20000:ℝ)) :=
    fun i k => ⟨(hr i k).1.trans hreg,(hr i k).2.trans hreg⟩
  obtain ⟨j,H,hh,hcard,hbal⟩ := hflux E.card (hY'.trans hym)
    E A.v (fun x => B.v (n-x)) A.col B.col rfl h'
  obtain ⟨ho,_,hu'⟩ := hu j
  obtain ⟨hub,U,V,ht,ha⟩ := transport A B hP hqe hy hbig hbound
    (show Stamp Y Q C u from hwt') hn hn' j ho hu' H hh hbal
  have hz : 0 < u j := by obtain ⟨k,hk⟩ := ho; omega
  have hyn : Y ≤ u j*n.val := by
    have h := Nat.le_self_pow (by decide : (2000:ℕ) ≠ 0) Y
    exact (show Y ≤ n.val by omega).trans (Nat.le_mul_of_pos_left _ hz)
  exact ⟨_,hY.trans hyn,hev.mul_left _,U,V,ht,density hδ hc hM hy hyn hub hm hcard ha⟩

end EU6.Final
