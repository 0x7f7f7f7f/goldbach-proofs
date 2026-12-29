import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Radical

noncomputable section
namespace Loop
open QME RankOne

variable {K : Type} [Field K]

lemma vecA (r : K) : A r =
    E (a 0) + r • (E (a 9) + E (flip (a 9)) + E (a 10)) := by
  simp only [A,rootVec,
    ite_eq_left (show flip (a 0) = a 0 by decide +kernel),
    ite_eq_right (show flip (a 9) ≠ a 9 by decide +kernel),
    ite_eq_left (show flip (a 10) = a 10 by decide +kernel)]

lemma vecY (r : K) : Y r =
    E (a 3) + (E (a 4) + E (flip (a 4))) + r • E (a 13) := by
  simp only [Y,rootVec,
    ite_eq_left (show flip (a 3) = a 3 by decide +kernel),
    ite_eq_right (show flip (a 4) ≠ a 4 by decide +kernel),
    ite_eq_left (show flip (a 13) = a 13 by decide +kernel)]

lemma vecZ (r : K) : Z r =
    E (-rb) + (E (-rc) + E (-rd)) + r • (E rb + (E rc + E rd)) := by
  simp only [Z,rootVec,rd,pFlipNeg,neg_inj,
    ite_eq_left (show flip rb = rb by decide +kernel),
    ite_eq_right (show flip rc ≠ rc by decide +kernel)]

def partA (r x : K) : M K →ₗ[K] M K :=
  (T (a 0) x).comp ((T (flip (a 9)) (r*x)).comp ((T (a 9) (r*x)).comp (T (a 10) (r*x))))

def partY (r y : K) : M K →ₗ[K] M K :=
  (T (a 3) y).comp ((T (flip (a 4)) y).comp ((T (a 4) y).comp (T (a 13) (r*y))))

lemma part_upper (r x y z : K) (X : M K) :
    act (upper r x y z) X = partA r x (partY r y (T θ z X)) := by
  simp only [upper_exp,partA,partY,LinearMap.comp_apply]

lemma mid_stay (s t : D) (h : root s ∧ root t ∧ 0 ≤ b s t) (z : K) :
    T s z (E t) = E t := turn_stay h.1 h.2.1 h.2.2 z

lemma mid_shift (s t u : D) (h : root s ∧ root t ∧ s+t=u ∧ root u) (z : K) :
    T s z (E t) = E t + z • E u := turn_shift h.1 h.2.1 h.2.2.1 h.2.2.2 z

lemma mid_opp (s : D) (hs : root s) (z : K) :
    T s z (E (-s)) = E (-s) + z • H s + z^2 • E s := Residual.wi_opposite hs z

lemma mid_h0 (s t : D) (h : root s ∧ b t s = 0) (z : K) :
    T s z (H t) = H t := by
  rw [T_apply,br_EH _ _ h.1,h.2,Int.cast_zero,cf_H]
  simp

lemma mid_h1 (s t : D) (h : root s ∧ b t s = 1) (z : K) :
    T s z (H t) = H t + z • E s := by
  rw [T_apply,br_EH _ _ h.1,h.2,Int.cast_one,cf_H]
  simp

lemma mid_hadd (s t : D) : H (s+t) = (H s + H t : M K) := by
  apply Prod.ext
  · funext i; simp [H]
  · simp [H]

variable [CharP K 2]

lemma mid_hcancel (s t u v : D) (h : s+t+u+v = θ+θ) :
    (H s + H t + H u + H v : M K) = 0 := by
  rw [← mid_hadd,← mid_hadd,← mid_hadd,h,mid_hadd,double0]

lemma mid_swap (s t : D) (h : root s ∧ Residual.reflect θ s = t) :
    act (sw K) (E s) = E t := by
  have hw : sw K = Residual.weyl θ (1 : K) := by simp [sw,Residual.weyl]
  rw [hw,Residual.wi_n_E root_theta h.1,h.2]

lemma vecB (r : K) : act (sw K) (A r) =
    E (-a 13) + r • (E (-QME.flip (a 4)) + E (-a 4) + E (-a 3)) := by
  rw [vecA]
  simp only [map_add,map_smul,
    mid_swap (K:=K) (a 0) (-a 13) (by decide +kernel),
    mid_swap (K:=K) (a 9) (-QME.flip (a 4)) (by decide +kernel),
    mid_swap (K:=K) (flip (a 9)) (-a 4) (by decide +kernel),
    mid_swap (K:=K) (a 10) (-a 3) (by decide +kernel)]

lemma vecD (r : K) : act (sw K) (Y r) =
    E (-a 10) + (E (-QME.flip (a 9)) + E (-a 9)) + r • E (-a 0) := by
  rw [vecY]
  simp only [map_add,map_smul,
    mid_swap (K:=K) (a 3) (-a 10) (by decide +kernel),
    mid_swap (K:=K) (a 4) (-QME.flip (a 9)) (by decide +kernel),
    mid_swap (K:=K) (flip (a 4)) (-a 9) (by decide +kernel),
    mid_swap (K:=K) (a 13) (-a 0) (by decide +kernel)]

lemma vecZ_swap (r : K) : act (sw K) (Z r) = Z r := by
  simp only [vecZ,map_add,map_smul,
    mid_swap (K:=K) (-rb) (-rb) (by decide +kernel),
    mid_swap (K:=K) (-rc) (-rc) (by decide +kernel),
    mid_swap (K:=K) (-rd) (-rd) (by decide +kernel),
    mid_swap (K:=K) (rb) (rb) (by decide +kernel),
    mid_swap (K:=K) (rc) (rc) (by decide +kernel),
    mid_swap (K:=K) (rd) (rd) (by decide +kernel)]

lemma vecH_swap : act (sw K) (H θ) = H θ := by
  have h := Residual.wi_turn_H ((root_neg_iff _).mpr root_theta) (1 : K)
  rw [H_neg] at h
  rw [sw_exp,Residual.wi_turn_H root_theta,h,Residual.wi_turn_H root_theta]

end Loop
end

noncomputable section
namespace Loop
open QME RankOne
variable {K : Type} [Field K] [CharP K 2]
omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_AA (r x : K) :
    partA r x (A r) = A r := by
  rw [vecA]
  simp only [partA,LinearMap.comp_apply,map_add,map_smul,
    mid_stay (a 10) (a 0) (by decide +kernel),
    mid_stay (a 10) (a 9) (by decide +kernel),
    mid_stay (a 10) (flip (a 9)) (by decide +kernel),
    mid_stay (a 10) (a 10) (by decide +kernel),
    mid_stay (a 9) (a 0) (by decide +kernel),
    mid_stay (a 9) (a 9) (by decide +kernel),
    mid_stay (a 9) (flip (a 9)) (by decide +kernel),
    mid_stay (a 9) (a 10) (by decide +kernel),
    mid_stay (flip (a 9)) (a 0) (by decide +kernel),
    mid_stay (flip (a 9)) (a 9) (by decide +kernel),
    mid_stay (flip (a 9)) (flip (a 9)) (by decide +kernel),
    mid_stay (flip (a 9)) (a 10) (by decide +kernel),
    mid_stay (a 0) (a 0) (by decide +kernel),
    mid_stay (a 0) (a 9) (by decide +kernel),
    mid_stay (a 0) (flip (a 9)) (by decide +kernel),
    mid_stay (a 0) (a 10) (by decide +kernel)]

set_option maxHeartbeats 1600000 in
lemma mid_AY (r x : K) :
    partA r x (Y r) = Y r := by
  rw [vecY]
  simp only [partA,LinearMap.comp_apply,map_add,map_smul,
    mid_shift (a 10) (a 3) (θ) (by decide +kernel),
    mid_stay (a 10) (a 4) (by decide +kernel),
    mid_stay (a 10) (flip (a 4)) (by decide +kernel),
    mid_stay (a 10) (a 13) (by decide +kernel),
    mid_stay (a 9) (a 3) (by decide +kernel),
    mid_stay (a 9) (a 4) (by decide +kernel),
    mid_shift (a 9) (flip (a 4)) (θ) (by decide +kernel),
    mid_stay (a 9) (a 13) (by decide +kernel),
    mid_stay (a 9) (θ) (by decide +kernel),
    mid_stay (flip (a 9)) (a 3) (by decide +kernel),
    mid_shift (flip (a 9)) (a 4) (θ) (by decide +kernel),
    mid_stay (flip (a 9)) (flip (a 4)) (by decide +kernel),
    mid_stay (flip (a 9)) (a 13) (by decide +kernel),
    mid_stay (flip (a 9)) (θ) (by decide +kernel),
    mid_stay (a 0) (a 3) (by decide +kernel),
    mid_stay (a 0) (a 4) (by decide +kernel),
    mid_stay (a 0) (flip (a 4)) (by decide +kernel),
    mid_shift (a 0) (a 13) (θ) (by decide +kernel),
    mid_stay (a 0) (θ) (by decide +kernel)]
  let extra : M K := (r*x) • E (θ) + (r*x) • E (θ)
  refine Eq.trans (b := (E (a 3) + (E (a 4) + E (flip (a 4))) + r • E (a 13)) + (extra + extra)) ?_ ?_
  · dsimp only [extra]
    module
  · simp only [double0,add_zero]

set_option maxHeartbeats 1600000 in
lemma mid_AB (r x : K) :
    partA r x (act (sw K) (A r)) = act (sw K) (A r) + (r*r*x*x) • Y r := by
  rw [vecB,vecY]
  simp only [partA,LinearMap.comp_apply,map_add,map_smul,
    mid_shift (a 10) (-a 13) (-rb) (by decide +kernel),
    mid_shift (a 10) (-QME.flip (a 4)) (rc) (by decide +kernel),
    mid_shift (a 10) (-a 4) (rd) (by decide +kernel),
    mid_stay (a 10) (-a 3) (by decide +kernel),
    mid_shift (a 9) (-a 13) (-rd) (by decide +kernel),
    mid_stay (a 9) (-QME.flip (a 4)) (by decide +kernel),
    mid_shift (a 9) (-a 4) (rb) (by decide +kernel),
    mid_shift (a 9) (-a 3) (rc) (by decide +kernel),
    mid_shift (a 9) (-rb) (a 4) (by decide +kernel),
    mid_stay (a 9) (rc) (by decide +kernel),
    mid_shift (a 9) (rd) (a 13) (by decide +kernel),
    mid_shift (flip (a 9)) (-a 13) (-rc) (by decide +kernel),
    mid_shift (flip (a 9)) (-QME.flip (a 4)) (rb) (by decide +kernel),
    mid_stay (flip (a 9)) (-a 4) (by decide +kernel),
    mid_shift (flip (a 9)) (-a 3) (rd) (by decide +kernel),
    mid_shift (flip (a 9)) (-rb) (flip (a 4)) (by decide +kernel),
    mid_shift (flip (a 9)) (rc) (a 13) (by decide +kernel),
    mid_stay (flip (a 9)) (rd) (by decide +kernel),
    mid_shift (flip (a 9)) (-rd) (a 3) (by decide +kernel),
    mid_stay (flip (a 9)) (rb) (by decide +kernel),
    mid_shift (flip (a 9)) (a 4) (θ) (by decide +kernel),
    mid_stay (flip (a 9)) (a 13) (by decide +kernel),
    mid_stay (a 0) (-a 13) (by decide +kernel),
    mid_shift (a 0) (-QME.flip (a 4)) (-rd) (by decide +kernel),
    mid_shift (a 0) (-a 4) (-rc) (by decide +kernel),
    mid_shift (a 0) (-a 3) (-rb) (by decide +kernel),
    mid_stay (a 0) (-rb) (by decide +kernel),
    mid_shift (a 0) (rc) (a 4) (by decide +kernel),
    mid_shift (a 0) (rd) (flip (a 4)) (by decide +kernel),
    mid_stay (a 0) (-rd) (by decide +kernel),
    mid_shift (a 0) (rb) (a 3) (by decide +kernel),
    mid_stay (a 0) (a 4) (by decide +kernel),
    mid_shift (a 0) (a 13) (θ) (by decide +kernel),
    mid_stay (a 0) (-rc) (by decide +kernel),
    mid_stay (a 0) (flip (a 4)) (by decide +kernel),
    mid_stay (a 0) (a 3) (by decide +kernel),
    mid_stay (a 0) (θ) (by decide +kernel)]
  let extra : M K := (r*r*r*x*x*x) • E (θ) + (r*r*r*x*x*x) • E (θ) + (r*r*x*x) • E (flip (a 4)) + (r*r*x*x) • E (a 3) + (r*r*x*x) • E (a 4) + (r*x) • E (-rb) + (r*x) • E (-rc) + (r*x) • E (-rd) + (r*r*r*x*x) • E (a 13) + (r*r*x) • E (rd) + (r*r*x) • E (rb) + (r*r*x) • E (rc)
  refine Eq.trans (b := (E (-a 13) + r • (E (-QME.flip (a 4)) + E (-a 4) + E (-a 3))) + (r*r*x*x) • (E (a 3) + (E (a 4) + E (flip (a 4))) + r • E (a 13)) + (extra + extra)) ?_ ?_
  · dsimp only [extra]
    module
  · simp only [double0,add_zero]

set_option maxHeartbeats 1600000 in
lemma mid_AD (r x : K) :
    partA r x (act (sw K) (Y r)) = act (sw K) (Y r) + (r*x*x) • A r := by
  rw [vecD,vecA]
  simp only [partA,LinearMap.comp_apply,map_add,map_smul,
    mid_opp (a 10) (by decide +kernel),
    mid_stay (a 10) (-QME.flip (a 9)) (by decide +kernel),
    mid_stay (a 10) (-a 9) (by decide +kernel),
    mid_stay (a 10) (-a 0) (by decide +kernel),
    mid_stay (a 9) (-a 10) (by decide +kernel),
    mid_stay (a 9) (-QME.flip (a 9)) (by decide +kernel),
    mid_opp (a 9) (by decide +kernel),
    mid_stay (a 9) (-a 0) (by decide +kernel),
    mid_h0 (a 9) (a 10) (by decide +kernel),
    mid_stay (a 9) (a 10) (by decide +kernel),
    mid_stay (flip (a 9)) (-a 10) (by decide +kernel),
    mid_opp (flip (a 9)) (by decide +kernel),
    mid_stay (flip (a 9)) (-a 9) (by decide +kernel),
    mid_stay (flip (a 9)) (-a 0) (by decide +kernel),
    mid_h0 (flip (a 9)) (a 10) (by decide +kernel),
    mid_stay (flip (a 9)) (a 10) (by decide +kernel),
    mid_h0 (flip (a 9)) (a 9) (by decide +kernel),
    mid_stay (flip (a 9)) (a 9) (by decide +kernel),
    mid_stay (a 0) (-a 10) (by decide +kernel),
    mid_stay (a 0) (-QME.flip (a 9)) (by decide +kernel),
    mid_stay (a 0) (-a 9) (by decide +kernel),
    mid_opp (a 0) (by decide +kernel),
    mid_h0 (a 0) (a 10) (by decide +kernel),
    mid_stay (a 0) (a 10) (by decide +kernel),
    mid_h0 (a 0) (a 9) (by decide +kernel),
    mid_stay (a 0) (a 9) (by decide +kernel),
    mid_h0 (a 0) (flip (a 9)) (by decide +kernel),
    mid_stay (a 0) (flip (a 9)) (by decide +kernel)]
  have hh := mid_hcancel (K:=K) (a 0) (flip (a 9)) (a 9) (a 10) (by decide +kernel)
  refine Eq.trans (b := (E (-a 10) + (E (-QME.flip (a 9)) + E (-a 9)) + r • E (-a 0)) + (r*x*x) • (E (a 0) + r • (E (a 9) + E (flip (a 9)) + E (a 10))) + (r*x) • (H (a 0) + H (flip (a 9)) + H (a 9) + H (a 10))) ?_ ?_
  · module
  · simp only [hh,smul_zero,add_zero]

omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_AH (r x : K) :
    partA r x (H θ) = H θ + (x) • A r := by
  rw [vecA]
  simp only [partA,LinearMap.comp_apply,map_add,map_smul,
    mid_h1 (a 10) (θ) (by decide +kernel),
    mid_h1 (a 9) (θ) (by decide +kernel),
    mid_stay (a 9) (a 10) (by decide +kernel),
    mid_h1 (flip (a 9)) (θ) (by decide +kernel),
    mid_stay (flip (a 9)) (a 10) (by decide +kernel),
    mid_stay (flip (a 9)) (a 9) (by decide +kernel),
    mid_h1 (a 0) (θ) (by decide +kernel),
    mid_stay (a 0) (a 10) (by decide +kernel),
    mid_stay (a 0) (a 9) (by decide +kernel),
    mid_stay (a 0) (flip (a 9)) (by decide +kernel)]
  module

set_option maxHeartbeats 1600000 in
lemma mid_AZ (r x : K) :
    partA r x (Z r) = Z r + (r*x) • Y r := by
  rw [vecZ,vecY]
  simp only [partA,LinearMap.comp_apply,map_add,map_smul,
    mid_stay (a 10) (-rb) (by decide +kernel),
    mid_shift (a 10) (rb) (a 13) (by decide +kernel),
    mid_shift (a 10) (-rc) (flip (a 4)) (by decide +kernel),
    mid_shift (a 10) (-rd) (a 4) (by decide +kernel),
    mid_stay (a 10) (rc) (by decide +kernel),
    mid_stay (a 10) (rd) (by decide +kernel),
    mid_shift (a 9) (-rb) (a 4) (by decide +kernel),
    mid_stay (a 9) (rb) (by decide +kernel),
    mid_shift (a 9) (-rc) (a 3) (by decide +kernel),
    mid_stay (a 9) (-rd) (by decide +kernel),
    mid_stay (a 9) (rc) (by decide +kernel),
    mid_shift (a 9) (rd) (a 13) (by decide +kernel),
    mid_stay (a 9) (a 13) (by decide +kernel),
    mid_shift (a 9) (flip (a 4)) (θ) (by decide +kernel),
    mid_stay (a 9) (a 4) (by decide +kernel),
    mid_shift (flip (a 9)) (-rb) (flip (a 4)) (by decide +kernel),
    mid_stay (flip (a 9)) (rb) (by decide +kernel),
    mid_stay (flip (a 9)) (-rc) (by decide +kernel),
    mid_shift (flip (a 9)) (-rd) (a 3) (by decide +kernel),
    mid_shift (flip (a 9)) (rc) (a 13) (by decide +kernel),
    mid_stay (flip (a 9)) (rd) (by decide +kernel),
    mid_stay (flip (a 9)) (a 13) (by decide +kernel),
    mid_stay (flip (a 9)) (flip (a 4)) (by decide +kernel),
    mid_shift (flip (a 9)) (a 4) (θ) (by decide +kernel),
    mid_stay (flip (a 9)) (a 3) (by decide +kernel),
    mid_stay (flip (a 9)) (θ) (by decide +kernel),
    mid_stay (a 0) (-rb) (by decide +kernel),
    mid_shift (a 0) (rb) (a 3) (by decide +kernel),
    mid_stay (a 0) (-rc) (by decide +kernel),
    mid_stay (a 0) (-rd) (by decide +kernel),
    mid_shift (a 0) (rc) (a 4) (by decide +kernel),
    mid_shift (a 0) (rd) (flip (a 4)) (by decide +kernel),
    mid_shift (a 0) (a 13) (θ) (by decide +kernel),
    mid_stay (a 0) (flip (a 4)) (by decide +kernel),
    mid_stay (a 0) (a 4) (by decide +kernel),
    mid_stay (a 0) (a 3) (by decide +kernel),
    mid_stay (a 0) (θ) (by decide +kernel)]
  let extra : M K := (r*r*x*x) • E (θ) + (r*r*x*x) • E (θ) + (r*r*x*x) • E (θ) + (r*x) • E (flip (a 4)) + (r*x) • E (a 4) + (r*x) • E (a 3) + (r*r*x) • E (a 13)
  refine Eq.trans (b := (E (-rb) + (E (-rc) + E (-rd)) + r • (E rb + (E rc + E rd))) + (r*x) • (E (a 3) + (E (a 4) + E (flip (a 4))) + r • E (a 13)) + (extra + extra)) ?_ ?_
  · dsimp only [extra]
    module
  · simp only [double0,add_zero]

set_option maxHeartbeats 1600000 in
lemma mid_YA (r y : K) :
    partY r y (A r) = A r := by
  rw [vecA]
  simp only [partY,LinearMap.comp_apply,map_add,map_smul,
    mid_shift (a 13) (a 0) (θ) (by decide +kernel),
    mid_stay (a 13) (a 9) (by decide +kernel),
    mid_stay (a 13) (flip (a 9)) (by decide +kernel),
    mid_stay (a 13) (a 10) (by decide +kernel),
    mid_stay (a 4) (a 0) (by decide +kernel),
    mid_stay (a 4) (a 9) (by decide +kernel),
    mid_shift (a 4) (flip (a 9)) (θ) (by decide +kernel),
    mid_stay (a 4) (a 10) (by decide +kernel),
    mid_stay (a 4) (θ) (by decide +kernel),
    mid_stay (flip (a 4)) (a 0) (by decide +kernel),
    mid_shift (flip (a 4)) (a 9) (θ) (by decide +kernel),
    mid_stay (flip (a 4)) (flip (a 9)) (by decide +kernel),
    mid_stay (flip (a 4)) (a 10) (by decide +kernel),
    mid_stay (flip (a 4)) (θ) (by decide +kernel),
    mid_stay (a 3) (a 0) (by decide +kernel),
    mid_stay (a 3) (a 9) (by decide +kernel),
    mid_stay (a 3) (flip (a 9)) (by decide +kernel),
    mid_shift (a 3) (a 10) (θ) (by decide +kernel),
    mid_stay (a 3) (θ) (by decide +kernel)]
  let extra : M K := (r*y) • E (θ) + (r*y) • E (θ)
  refine Eq.trans (b := (E (a 0) + r • (E (a 9) + E (flip (a 9)) + E (a 10))) + (extra + extra)) ?_ ?_
  · dsimp only [extra]
    module
  · simp only [double0,add_zero]

omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_YY (r y : K) :
    partY r y (Y r) = Y r := by
  rw [vecY]
  simp only [partY,LinearMap.comp_apply,map_add,map_smul,
    mid_stay (a 13) (a 3) (by decide +kernel),
    mid_stay (a 13) (a 4) (by decide +kernel),
    mid_stay (a 13) (flip (a 4)) (by decide +kernel),
    mid_stay (a 13) (a 13) (by decide +kernel),
    mid_stay (a 4) (a 3) (by decide +kernel),
    mid_stay (a 4) (a 4) (by decide +kernel),
    mid_stay (a 4) (flip (a 4)) (by decide +kernel),
    mid_stay (a 4) (a 13) (by decide +kernel),
    mid_stay (flip (a 4)) (a 3) (by decide +kernel),
    mid_stay (flip (a 4)) (a 4) (by decide +kernel),
    mid_stay (flip (a 4)) (flip (a 4)) (by decide +kernel),
    mid_stay (flip (a 4)) (a 13) (by decide +kernel),
    mid_stay (a 3) (a 3) (by decide +kernel),
    mid_stay (a 3) (a 4) (by decide +kernel),
    mid_stay (a 3) (flip (a 4)) (by decide +kernel),
    mid_stay (a 3) (a 13) (by decide +kernel)]

set_option maxHeartbeats 1600000 in
lemma mid_YB (r y : K) :
    partY r y (act (sw K) (A r)) = act (sw K) (A r) + (r*y*y) • Y r := by
  rw [vecB,vecY]
  simp only [partY,LinearMap.comp_apply,map_add,map_smul,
    mid_opp (a 13) (by decide +kernel),
    mid_stay (a 13) (-QME.flip (a 4)) (by decide +kernel),
    mid_stay (a 13) (-a 4) (by decide +kernel),
    mid_stay (a 13) (-a 3) (by decide +kernel),
    mid_stay (a 4) (-a 13) (by decide +kernel),
    mid_stay (a 4) (-QME.flip (a 4)) (by decide +kernel),
    mid_opp (a 4) (by decide +kernel),
    mid_stay (a 4) (-a 3) (by decide +kernel),
    mid_h0 (a 4) (a 13) (by decide +kernel),
    mid_stay (a 4) (a 13) (by decide +kernel),
    mid_stay (flip (a 4)) (-a 13) (by decide +kernel),
    mid_opp (flip (a 4)) (by decide +kernel),
    mid_stay (flip (a 4)) (-a 4) (by decide +kernel),
    mid_stay (flip (a 4)) (-a 3) (by decide +kernel),
    mid_h0 (flip (a 4)) (a 13) (by decide +kernel),
    mid_stay (flip (a 4)) (a 13) (by decide +kernel),
    mid_h0 (flip (a 4)) (a 4) (by decide +kernel),
    mid_stay (flip (a 4)) (a 4) (by decide +kernel),
    mid_stay (a 3) (-a 13) (by decide +kernel),
    mid_stay (a 3) (-QME.flip (a 4)) (by decide +kernel),
    mid_stay (a 3) (-a 4) (by decide +kernel),
    mid_opp (a 3) (by decide +kernel),
    mid_h0 (a 3) (a 13) (by decide +kernel),
    mid_stay (a 3) (a 13) (by decide +kernel),
    mid_h0 (a 3) (a 4) (by decide +kernel),
    mid_stay (a 3) (a 4) (by decide +kernel),
    mid_h0 (a 3) (flip (a 4)) (by decide +kernel),
    mid_stay (a 3) (flip (a 4)) (by decide +kernel)]
  have hh := mid_hcancel (K:=K) (a 3) (flip (a 4)) (a 4) (a 13) (by decide +kernel)
  refine Eq.trans (b := (E (-a 13) + r • (E (-QME.flip (a 4)) + E (-a 4) + E (-a 3))) + (r*y*y) • (E (a 3) + (E (a 4) + E (flip (a 4))) + r • E (a 13)) + (r*y) • (H (a 3) + H (flip (a 4)) + H (a 4) + H (a 13))) ?_ ?_
  · module
  · simp only [hh,smul_zero,add_zero]

set_option maxHeartbeats 1600000 in
lemma mid_YD (r y : K) :
    partY r y (act (sw K) (Y r)) = act (sw K) (Y r) + (y*y) • A r := by
  rw [vecD,vecA]
  simp only [partY,LinearMap.comp_apply,map_add,map_smul,
    mid_shift (a 13) (-a 10) (rb) (by decide +kernel),
    mid_shift (a 13) (-QME.flip (a 9)) (rc) (by decide +kernel),
    mid_shift (a 13) (-a 9) (rd) (by decide +kernel),
    mid_stay (a 13) (-a 0) (by decide +kernel),
    mid_shift (a 4) (-a 10) (-rd) (by decide +kernel),
    mid_stay (a 4) (-QME.flip (a 9)) (by decide +kernel),
    mid_shift (a 4) (-a 9) (-rb) (by decide +kernel),
    mid_shift (a 4) (-a 0) (rc) (by decide +kernel),
    mid_shift (a 4) (rb) (a 9) (by decide +kernel),
    mid_stay (a 4) (rc) (by decide +kernel),
    mid_shift (a 4) (rd) (a 10) (by decide +kernel),
    mid_shift (flip (a 4)) (-a 10) (-rc) (by decide +kernel),
    mid_shift (flip (a 4)) (-QME.flip (a 9)) (-rb) (by decide +kernel),
    mid_stay (flip (a 4)) (-a 9) (by decide +kernel),
    mid_shift (flip (a 4)) (-a 0) (rd) (by decide +kernel),
    mid_shift (flip (a 4)) (rb) (flip (a 9)) (by decide +kernel),
    mid_shift (flip (a 4)) (rc) (a 10) (by decide +kernel),
    mid_stay (flip (a 4)) (rd) (by decide +kernel),
    mid_shift (flip (a 4)) (-rd) (a 0) (by decide +kernel),
    mid_stay (flip (a 4)) (-rb) (by decide +kernel),
    mid_shift (flip (a 4)) (a 9) (θ) (by decide +kernel),
    mid_stay (flip (a 4)) (a 10) (by decide +kernel),
    mid_stay (a 3) (-a 10) (by decide +kernel),
    mid_shift (a 3) (-QME.flip (a 9)) (-rd) (by decide +kernel),
    mid_shift (a 3) (-a 9) (-rc) (by decide +kernel),
    mid_shift (a 3) (-a 0) (rb) (by decide +kernel),
    mid_stay (a 3) (rb) (by decide +kernel),
    mid_shift (a 3) (rc) (a 9) (by decide +kernel),
    mid_shift (a 3) (rd) (flip (a 9)) (by decide +kernel),
    mid_stay (a 3) (-rd) (by decide +kernel),
    mid_shift (a 3) (-rb) (a 0) (by decide +kernel),
    mid_stay (a 3) (a 9) (by decide +kernel),
    mid_shift (a 3) (a 10) (θ) (by decide +kernel),
    mid_stay (a 3) (-rc) (by decide +kernel),
    mid_stay (a 3) (flip (a 9)) (by decide +kernel),
    mid_stay (a 3) (a 0) (by decide +kernel),
    mid_stay (a 3) (θ) (by decide +kernel)]
  let extra : M K := (r*y*y*y) • E (θ) + (r*y*y*y) • E (θ) + (r*y*y) • E (flip (a 9)) + (y*y) • E (a 0) + (r*y*y) • E (a 9) + (r*y) • E (rb) + (y) • E (-rc) + (y) • E (-rd) + (r*y*y) • E (a 10) + (r*y) • E (rd) + (y) • E (-rb) + (r*y) • E (rc)
  refine Eq.trans (b := (E (-a 10) + (E (-QME.flip (a 9)) + E (-a 9)) + r • E (-a 0)) + (y*y) • (E (a 0) + r • (E (a 9) + E (flip (a 9)) + E (a 10))) + (extra + extra)) ?_ ?_
  · dsimp only [extra]
    module
  · simp only [double0,add_zero]

omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_YH (r y : K) :
    partY r y (H θ) = H θ + (y) • Y r := by
  rw [vecY]
  simp only [partY,LinearMap.comp_apply,map_add,map_smul,
    mid_h1 (a 13) (θ) (by decide +kernel),
    mid_h1 (a 4) (θ) (by decide +kernel),
    mid_stay (a 4) (a 13) (by decide +kernel),
    mid_h1 (flip (a 4)) (θ) (by decide +kernel),
    mid_stay (flip (a 4)) (a 13) (by decide +kernel),
    mid_stay (flip (a 4)) (a 4) (by decide +kernel),
    mid_h1 (a 3) (θ) (by decide +kernel),
    mid_stay (a 3) (a 13) (by decide +kernel),
    mid_stay (a 3) (a 4) (by decide +kernel),
    mid_stay (a 3) (flip (a 4)) (by decide +kernel)]
  module

set_option maxHeartbeats 1600000 in
lemma mid_YZ (r y : K) :
    partY r y (Z r) = Z r + (y) • A r := by
  rw [vecZ,vecA]
  simp only [partY,LinearMap.comp_apply,map_add,map_smul,
    mid_shift (a 13) (-rb) (a 10) (by decide +kernel),
    mid_stay (a 13) (rb) (by decide +kernel),
    mid_shift (a 13) (-rc) (flip (a 9)) (by decide +kernel),
    mid_shift (a 13) (-rd) (a 9) (by decide +kernel),
    mid_stay (a 13) (rc) (by decide +kernel),
    mid_stay (a 13) (rd) (by decide +kernel),
    mid_stay (a 4) (-rb) (by decide +kernel),
    mid_shift (a 4) (rb) (a 9) (by decide +kernel),
    mid_shift (a 4) (-rc) (a 0) (by decide +kernel),
    mid_stay (a 4) (-rd) (by decide +kernel),
    mid_stay (a 4) (rc) (by decide +kernel),
    mid_shift (a 4) (rd) (a 10) (by decide +kernel),
    mid_stay (a 4) (a 10) (by decide +kernel),
    mid_shift (a 4) (flip (a 9)) (θ) (by decide +kernel),
    mid_stay (a 4) (a 9) (by decide +kernel),
    mid_stay (flip (a 4)) (-rb) (by decide +kernel),
    mid_shift (flip (a 4)) (rb) (flip (a 9)) (by decide +kernel),
    mid_stay (flip (a 4)) (-rc) (by decide +kernel),
    mid_shift (flip (a 4)) (-rd) (a 0) (by decide +kernel),
    mid_shift (flip (a 4)) (rc) (a 10) (by decide +kernel),
    mid_stay (flip (a 4)) (rd) (by decide +kernel),
    mid_stay (flip (a 4)) (a 10) (by decide +kernel),
    mid_stay (flip (a 4)) (flip (a 9)) (by decide +kernel),
    mid_shift (flip (a 4)) (a 9) (θ) (by decide +kernel),
    mid_stay (flip (a 4)) (a 0) (by decide +kernel),
    mid_stay (flip (a 4)) (θ) (by decide +kernel),
    mid_shift (a 3) (-rb) (a 0) (by decide +kernel),
    mid_stay (a 3) (rb) (by decide +kernel),
    mid_stay (a 3) (-rc) (by decide +kernel),
    mid_stay (a 3) (-rd) (by decide +kernel),
    mid_shift (a 3) (rc) (a 9) (by decide +kernel),
    mid_shift (a 3) (rd) (flip (a 9)) (by decide +kernel),
    mid_shift (a 3) (a 10) (θ) (by decide +kernel),
    mid_stay (a 3) (flip (a 9)) (by decide +kernel),
    mid_stay (a 3) (a 9) (by decide +kernel),
    mid_stay (a 3) (a 0) (by decide +kernel),
    mid_stay (a 3) (θ) (by decide +kernel)]
  let extra : M K := (r*y*y) • E (θ) + (r*y*y) • E (θ) + (r*y*y) • E (θ) + (r*y) • E (flip (a 9)) + (r*y) • E (a 9) + (y) • E (a 0) + (r*y) • E (a 10)
  refine Eq.trans (b := (E (-rb) + (E (-rc) + E (-rd)) + r • (E rb + (E rc + E rd))) + (y) • (E (a 0) + r • (E (a 9) + E (flip (a 9)) + E (a 10))) + (extra + extra)) ?_ ?_
  · dsimp only [extra]
    module
  · simp only [double0,add_zero]

omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_TA (r z : K) :
    T θ z (A r) = A r := by
  rw [vecA]
  simp only [map_add,map_smul,
    mid_stay (θ) (a 0) (by decide +kernel),
    mid_stay (θ) (a 9) (by decide +kernel),
    mid_stay (θ) (flip (a 9)) (by decide +kernel),
    mid_stay (θ) (a 10) (by decide +kernel)]

omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_TY (r z : K) :
    T θ z (Y r) = Y r := by
  rw [vecY]
  simp only [map_add,map_smul,
    mid_stay (θ) (a 3) (by decide +kernel),
    mid_stay (θ) (a 4) (by decide +kernel),
    mid_stay (θ) (flip (a 4)) (by decide +kernel),
    mid_stay (θ) (a 13) (by decide +kernel)]

set_option maxHeartbeats 1600000 in
lemma mid_TB (r z : K) :
    T θ z (act (sw K) (A r)) = act (sw K) (A r) + (z) • A r := by
  rw [vecB,vecA]
  simp only [map_add,map_smul,
    mid_shift (θ) (-a 13) (a 0) (by decide +kernel),
    mid_shift (θ) (-QME.flip (a 4)) (a 9) (by decide +kernel),
    mid_shift (θ) (-a 4) (flip (a 9)) (by decide +kernel),
    mid_shift (θ) (-a 3) (a 10) (by decide +kernel)]
  module

set_option maxHeartbeats 1600000 in
lemma mid_TD (r z : K) :
    T θ z (act (sw K) (Y r)) = act (sw K) (Y r) + (z) • Y r := by
  rw [vecD,vecY]
  simp only [map_add,map_smul,
    mid_shift (θ) (-a 10) (a 3) (by decide +kernel),
    mid_shift (θ) (-QME.flip (a 9)) (a 4) (by decide +kernel),
    mid_shift (θ) (-a 9) (flip (a 4)) (by decide +kernel),
    mid_shift (θ) (-a 0) (a 13) (by decide +kernel)]
  module

set_option maxHeartbeats 1600000 in
lemma mid_TH (z : K) :
    T θ z (H θ) = H θ := by
  exact Residual.wi_turn_H root_theta z

omit [CharP K 2] in
set_option maxHeartbeats 1600000 in
lemma mid_TZ (r z : K) :
    T θ z (Z r) = Z r := by
  rw [vecZ]
  simp only [map_add,map_smul,
    mid_stay (θ) (-rb) (by decide +kernel),
    mid_stay (θ) (rb) (by decide +kernel),
    mid_stay (θ) (-rc) (by decide +kernel),
    mid_stay (θ) (-rd) (by decide +kernel),
    mid_stay (θ) (rc) (by decide +kernel),
    mid_stay (θ) (rd) (by decide +kernel)]

end Loop
end

namespace Loop
open QME RankOne

variable {K : Type} [Field K] {r : K}

private lemma mid_mem (r : K) :
    A r ∈ mid r ∧ Y r ∈ mid r ∧ act (sw K) (A r) ∈ mid r ∧
    act (sw K) (Y r) ∈ mid r ∧ Z r ∈ mid r ∧ H θ ∈ mid r := by
  unfold mid
  refine ⟨Submodule.subset_span ?_,Submodule.subset_span ?_,Submodule.subset_span ?_,
    Submodule.subset_span ?_,Submodule.subset_span ?_,Submodule.subset_span ?_⟩ <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,eq_self,true_or,or_true]

private lemma mid_pres (f : M K →ₗ[K] M K)
    (hA : f (A r) ∈ mid r) (hY : f (Y r) ∈ mid r)
    (hB : f (act (sw K) (A r)) ∈ mid r) (hD : f (act (sw K) (Y r)) ∈ mid r)
    (hZ : f (Z r) ∈ mid r) (hH : f (H θ) ∈ mid r) {X : M K} (hx : X ∈ mid r) :
    f X ∈ mid r := by
  have h : mid r ≤ (mid r).comap f := by
    apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    change f v ∈ mid r
    rcases hv with h|h|h|h|h|h
    · rw [h]; exact hA
    · rw [h]; exact hY
    · rw [h]; exact hB
    · rw [h]; exact hD
    · rw [h]; exact hZ
    · rw [h]; exact hH
  exact h hx

variable [CharP K 2]

lemma mid_sw {X : M K} (hx : X ∈ mid r) : act (sw K) X ∈ mid r := by
  obtain ⟨ha,hy,hb,hd,hz,hh⟩ := mid_mem r
  have inv (X : M K) : act (sw K) (act (sw K) X) = X := by
    rw [show sw K = Residual.weyl θ (1 : K) by simp [sw,Residual.weyl],
      Residual.wi_weyl_inv root_theta]
  refine mid_pres _ hb hd ?_ ?_ ?_ ?_ hx
  · rw [inv]; exact ha
  · rw [inv]; exact hy
  · rw [vecZ_swap]; exact hz
  · rw [vecH_swap]; exact hh

lemma mid_partA (x : K) {X : M K} (hx : X ∈ mid r) : partA r x X ∈ mid r := by
  obtain ⟨ha,hy,hb,hd,hz,hh⟩ := mid_mem r
  refine mid_pres (partA r x) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rw [mid_AA]; exact ha
  · rw [mid_AY]; exact hy
  · rw [mid_AB]; exact (mid r).add_mem hb ((mid r).smul_mem _ hy)
  · rw [mid_AD]; exact (mid r).add_mem hd ((mid r).smul_mem _ ha)
  · rw [mid_AZ]; exact (mid r).add_mem hz ((mid r).smul_mem _ hy)
  · rw [mid_AH]; exact (mid r).add_mem hh ((mid r).smul_mem _ ha)

lemma mid_partY (y : K) {X : M K} (hx : X ∈ mid r) : partY r y X ∈ mid r := by
  obtain ⟨ha,hy,hb,hd,hz,hh⟩ := mid_mem r
  refine mid_pres (partY r y) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rw [mid_YA]; exact ha
  · rw [mid_YY]; exact hy
  · rw [mid_YB]; exact (mid r).add_mem hb ((mid r).smul_mem _ hy)
  · rw [mid_YD]; exact (mid r).add_mem hd ((mid r).smul_mem _ ha)
  · rw [mid_YZ]; exact (mid r).add_mem hz ((mid r).smul_mem _ ha)
  · rw [mid_YH]; exact (mid r).add_mem hh ((mid r).smul_mem _ hy)

lemma mid_partT (z : K) {X : M K} (hx : X ∈ mid r) : T θ z X ∈ mid r := by
  obtain ⟨ha,hy,hb,hd,hz,hh⟩ := mid_mem r
  refine mid_pres (T θ z) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rw [mid_TA]; exact ha
  · rw [mid_TY]; exact hy
  · rw [mid_TB]; exact (mid r).add_mem hb ((mid r).smul_mem _ ha)
  · rw [mid_TD]; exact (mid r).add_mem hd ((mid r).smul_mem _ hy)
  · rw [mid_TZ]; exact hz
  · rw [mid_TH]; exact hh

lemma mid_upper (x y z : K) {X : M K} (hx : X ∈ mid r) : act (upper r x y z) X ∈ mid r := by
  rw [part_upper]
  exact mid_partA x (mid_partY y (mid_partT z hx))

lemma mid_cell (p : Cell K) {X : M K} (hx : X ∈ mid r) : act (cell r p) X ∈ mid r := by
  simp only [cell]
  split
  · rw [act_append,act_append]
    exact mid_sw (mid_upper _ _ _ (mid_sw hx))
  · exact mid_upper _ _ _ hx

lemma mid_cells (r : K) (v : List (Cell K)) (X : M K) (hx : X ∈ mid r) : G r v X ∈ mid r := by
  induction v with
  | nil => exact hx
  | cons p w ih =>
    rw [G,List.flatMap_cons,act_append]
    exact mid_cell p ih

end Loop
