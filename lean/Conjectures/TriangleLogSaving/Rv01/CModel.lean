import Conjectures.TriangleLogSaving.Rv01.CGrid

/-! A model for a fixed choice of the low phases. The relative error is
charged only to the row, so vanishing real interpolation parameters and
zero row weights are allowed. -/
noncomputable section
namespace TriangleRv01.Rising
open Osc Finset Complex MeasureTheory
open PrimeRows (X coord)
open Many (Tune Safe Rapid)

variable {K : ℕ}

def brighten (g : Grid K) (subject : X K → ℂ → ℂ) (x : X K) (z : ℂ) :=
  (g.gain:ℂ) * subject x z

def responseRow (g : Grid K) (wing : ℂ → ℕ → ℂ → Bool → ℂ)
    (z : ℂ) (k : Bool) (r : ℕ) :=
  oscillate (g.rise r * wing z r I k) (g.rise r * wing z r (-I) k)

def see (subject : X K → ℂ → ℂ) (z : ℂ) (k : Bool) (x : X K) :=
  if k then deriv (subject x) z else subject x z

def translate (_g : Grid K) (s : ℕ → Finset ℕ) (a : ℝ → ℕ → ℂ)
    (j : ℝ) (r : ℕ) (F : ℝ → Vec) : Vec :=
  ∑ l ∈ s r, a j l • F (freq (Real.log K) (r*l))

def carrier (η : ℕ → ℂ) (K : ℕ) (j : ℝ) (r : ℕ) :=
  η r * cis (j * freq (Real.log K) r)

def loadRow (p : Ray) := 1+2*‖arrow p‖

structure Spec (K : ℕ) where
  g : Grid K
  c : ℝ
  d : Tune
  target : ℕ
  η : ℕ → ℂ
  eta_norm : ∀ r, ‖η r‖ = 1
  C : ℝ → ℂ
  D : ℝ → ℂ
  main_le : ∀ j, ‖C j‖ ≤ g.budget
  D_le : ∀ j, ‖D j‖ ≤ g.budget
  local_two : ∀ j k : ℝ, |j-k| ≤ 10 →
    ‖C k-C j‖ ≤ g.budget * (|j-k|/Real.log K)^2 + ‖D j‖*(|j-k|/Real.log K)
  guard : ∀ j : ℝ, |j| ≤ 40*Real.log K → ∀ r : ℝ, Safe target d r (c+j/Real.log K) →
    r^3 ≤ g.budget * ‖C j‖ ∧ ‖D j‖ ≤ g.budget/r * ‖C j‖
  upperTag : ℝ → ℕ → ℂ
  tag_bound : ∀ j r, ‖upperTag j r‖ ≤ g.budget
  tag_lip : ∀ {j k : ℝ} {r : ℕ}, r ∈ g.right → |j-k| ≤ 10 →
    ‖upperTag j r - upperTag k r‖ ≤ g.budget*(g.debt/Real.log K)
  support : ℕ → Finset ℕ
  coeff : ℝ → ℕ → ℂ
  basic : ∀ {j : ℝ}, |j| ≤ 40*Real.log K → ∀ {r : ℕ}, 0 < r → r < g.stop →
    ∀ {F : ℝ → Vec} {B : ℝ}, Tame 1 B F →
    ‖translate g support coeff j r F - C j • F (freq (Real.log K) r)‖ ≤
      g.budget * (g.debt / Real.log K) * B
  sharp : ∀ {j : ℝ}, |j| ≤ 40*Real.log K → ∀ {r : ℕ}, 0 < r → r < g.stop →
    ∀ {F : ℝ → Vec} {B : ℝ}, Tame 1 B F → Rapid B F →
    ‖translate g support coeff j r F - C j • F (freq (Real.log K) r)‖ ≤
      g.budget * (B / Real.log K^2) + ‖D j‖/Real.log K*B
  top : ∀ {j : ℝ}, |j| ≤ 40*Real.log K → ∀ {r : ℕ}, r ∈ g.right →
    ∀ {F : ℝ → Vec} {B : ℝ}, Tame 1 B F →
    ‖carrier η K j r • translate g support coeff j r F - upperTag j r • F 0‖ ≤
      g.budget * (g.debt / Real.log K) * B
  wing : ℂ → ℕ → ℂ → Bool → ℂ
  wing_le : ∀ {z : ℂ}, Site K c z → ∀ {r : ℕ}, 0 < r →
    ∀ {v : ℂ}, v=I ∨ v= -I → ∀ k : Bool, ‖wing z r v k‖ ≤ g.budget
  flat : ∀ {p : Ray}, Site K c p.1 → ∀ {j : ℝ}, |j| ≤ 40*Real.log K →
    ∀ r : ℕ, 0 < r →
    ‖leg p (wing p.1 r I) (wing p.1 r (-I)) -
      carrier η K j r • translate g support coeff j r (port j p)‖ ≤ loadRow p * g.flaw
  subject : X K → ℂ → ℂ
  pack : ∀ {j : ℝ}, Osc.Cell K c j → Pack (tile j 4) (brighten g subject)
  table : ∀ {j : ℝ}, Osc.Cell K c j → Table (tile j 4) (brighten g subject)
  patches : ∀ z : ℂ, ∃ P : Tiny.Patch (fun x => (brighten g subject x z).re),
    (K:ℝ) ≤ g.gain^2 * P.ids.card
  continuous : ∀ {z : ℂ}, Site K c z → ∀ k, Continuous (see subject z k)
  slope : ∀ {z : ℂ}, Site K c z →
    Mom (law K) 4 (fun x => deriv (subject x) z) (g.fieldRate * Real.log K)
  split : ∀ {z : ℂ}, Site K c z → ∀ k (x : X K),
    see subject z k x = small K (Real.log K) (chart (Real.log K) c z) k +
      responseRow g wing z k 1 0 +
      ∑ r ∈ Many.axes g.Q K, responseRow g wing z k r (coord x r)

namespace Spec
variable (S : Spec K)

def arg (j : ℝ) := S.c+j/Real.log K
def amp (j : ℝ) := ‖S.C j‖
def spin (j : ℝ) (r : ℕ) := S.η r * cis (j * freq (Real.log K) r)
def arm (p : Ray) := S.wing p.1
def raw (p : Ray) (r : ℕ) := leg p (S.arm p r I) (S.arm p r (-I))
def rev (p : Ray) (r : ℕ) := back (S.raw p r)
def jointRow (p q : Ray) := S.raw p + S.rev q
def bright := brighten S.g S.subject

lemma amp_le (j : ℝ) : S.amp j ≤ S.g.budget := S.main_le _
lemma spin_norm (j : ℝ) (r : ℕ) : ‖S.spin j r‖ = 1 := by
  rw [spin, norm_mul, S.eta_norm, cis_norm, one_mul]

structure Aligned (j : ℝ) (f : ℕ → Vec) (F : ℝ → Vec) (L : ℝ) : Prop where
  nn : 0 ≤ L
  near : |j| ≤ 40*Real.log K
  err : ∀ r, 0 < r →
    ‖f r - S.spin j r • translate S.g S.support S.coeff j r F‖ ≤ L*S.g.flaw

variable {p q : Ray}
lemma aligned (hp : Site K S.c p.1) {j : ℝ} (hj : |j| ≤ 40*Real.log K) :
    S.Aligned j (S.raw p) (port j p) (loadRow p) :=
  ⟨by unfold loadRow; positivity, hj, S.flat (p:=p) hp hj⟩

lemma aligned_rev (hp : Site K S.c p.1) {j : ℝ} (hj : |j| ≤ 40*Real.log K) :
    S.Aligned j (S.rev p) (stern j p) (loadRow p) := by
  have ha := S.aligned (p:=p) hp hj
  refine ⟨ha.nn,hj,fun r hr => ?_⟩
  have he : back (translate S.g S.support S.coeff j r (port j p)) =
      translate S.g S.support S.coeff j r (stern j p) := by
    simp only [translate, back_sum, back_smul, stern]
  rw [rev,← he,← back_smul,back_dist]
  exact ha.err r hr

lemma aligned_joint (hp : Site K S.c p.1) (hq : Site K S.c q.1) {j : ℝ}
    (hj : |j| ≤ 40*Real.log K) :
    S.Aligned j (S.jointRow p q) (spanVec j p q) (loadRow p+loadRow q) := by
  have ha := S.aligned (p:=p) hp hj
  have hb := S.aligned_rev (p:=q) hq hj
  refine ⟨add_nonneg ha.nn hb.nn,hj,fun r hr => ?_⟩
  have he : translate S.g S.support S.coeff j r (spanVec j p q) =
      translate S.g S.support S.coeff j r (port j p) +
      translate S.g S.support S.coeff j r (stern j q) := by
    simp only [translate, spanVec, smul_add, sum_add_distrib]
  rw [jointRow,Pi.add_apply,he,smul_add,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha.err r hr) (hb.err r hr))

def errRate (L B : ℝ) := L*S.g.flaw + S.g.budget*(S.g.debt/Real.log K)*B
def tightRate (j L B : ℝ) :=
  L*S.g.flaw + (S.g.budget*(B/Real.log K^2) + ‖S.D j‖/Real.log K*B)
variable {S : Spec K} {j L B : ℝ} {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}
def unitC (S : Spec K) (j : ℝ) := (S.amp j:ℂ)⁻¹*S.C j
def col (S : Spec K) (j : ℝ) (f : ℕ → Vec) (r : ℕ) := (S.amp j:ℂ)⁻¹ • f r
lemma amp_cast (S : Spec K) (j : ℝ) : ‖(S.amp j:ℂ)‖ = S.amp j := by
  rw [norm_real,Real.norm_eq_abs,amp,abs_of_nonneg (norm_nonneg _)]
lemma unitC_norm (hc : 0 < S.amp j) : ‖S.unitC j‖ = 1 := by
  rw [unitC,norm_mul,norm_inv,amp_cast];exact inv_mul_cancel₀ hc.ne'
lemma col_norm (S : Spec K) (j : ℝ) (f : ℕ → Vec) (r : ℕ) :
    ‖S.col j f r‖ = ‖f r‖ / S.amp j := by
  rw [col,norm_smul,norm_inv,amp_cast,div_eq_mul_inv,mul_comm]
lemma col_sum (S : Spec K) (j : ℝ) (f h : ℕ → Vec) : S.col j (f+h) = S.col j f+S.col j h := by
  ext1;simp [col,smul_add]

lemma Aligned.fit (ha : S.Aligned j f F L)
    (hf : Tame 1 B F) (hr : 0 < r) (ht : r < S.g.stop) :
    ‖f r - (S.spin j r * S.C j) • F (freq (Real.log K) r)‖ ≤ S.errRate L B := by
  rw [errRate,mul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (ha.err r hr) ?_
  rw [← smul_sub,norm_smul,spin_norm,one_mul]
  exact S.basic ha.near hr ht hf

lemma Aligned.tight (ha : S.Aligned j f F L)
    (hf : Tame 1 B F) (hu : Rapid B F) (hr : 0 < r) (ht : r < S.g.stop) :
    ‖f r - (S.spin j r * S.C j) • F (freq (Real.log K) r)‖ ≤ S.tightRate j L B := by
  rw [tightRate,mul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (ha.err r hr) ?_
  rw [← smul_sub,norm_smul,spin_norm,one_mul]
  exact S.sharp ha.near hr ht hf hu

lemma Aligned.top (ha : S.Aligned j f F L)
    (hf : Tame 1 B F) (hr : r ∈ S.g.right) :
    ‖f r - S.upperTag j r • F 0‖ ≤ S.errRate L B := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  exact add_le_add (ha.err r (Many.axes_mem.mp (S.g.right_sub hr)).1.le) (S.top ha.near hr hf)

lemma Aligned.bottom (ha : S.Aligned j f F L)
    (hf : Tame 1 B F) (hr : 0 < r) (ht : r < S.g.stop) :
    ‖f r‖ ≤ S.errRate L B + S.amp j * B := by
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (ha.fit hf hr ht) ?_
  rw [norm_smul,norm_mul,spin_norm,one_mul]
  exact mul_le_mul_of_nonneg_left (hf.val _ (S.g.freq_mem hr (ht.le.trans S.g.stop_le))) (norm_nonneg _)
end Spec
end TriangleRv01.Rising
