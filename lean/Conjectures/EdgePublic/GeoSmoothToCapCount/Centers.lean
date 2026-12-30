import Conjectures.EdgePublic.GeoSmoothToCapCount.Energy

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



def meanK (d : ℕ) (p : ℝ) := radialMean d (CapScale.K (2*p))
def Hrow (p : ℝ) (x : Fin N → S d) (i : Fin N) := row (2*p) x i (x i)
def Utotal (p : ℝ) (x : Fin N → S d) := pot (particles x) (2*p)

lemma aeFree (hd : 2 ≤ d) (x : Fin N → S d) : ∀ᵐ y ∂sigma d, ∀ i, y ≠ x i :=
  ae_all_iff.mpr fun i => ae_ne_sphere hd (x i)

lemma rowBelow (ho : Opt (2*p) x) (i : Fin N) (y : S d)
    (hy : 0 ≤ 2*p → ∀ j, y ≠ x j) :
    Hrow p x i + CapScale.K (2*p) (dist y (x i)) ≤ Utotal p x y := by
  have h := contact ho i y (fun h j _ => (hy h j).symm)
  unfold Utotal pot
  rw [particlesInt,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact add_le_add_left h _

lemma rowAbove (hd : 2 ≤ d) (hp : 2*p < d) (ho : Opt (2*p) x) (i : Fin N) :
    Hrow p x i ≤ ((N:ℝ)-1) * meanK d p := by
  let A := Finset.univ.erase i
  have hi (j : Fin N) (_ : j ∈ A) := Kint hd (x j) hp
  have he := integral_mono_ae (integrable_const (Hrow p x i))
    (integrable_finsetSum A hi) ((aeFree hd x).mono fun y hy =>
      contact ho i y (fun _ j _ => (hy j).symm))
  rw [integral_finsetSum A hi, integral_const,probReal_univ,one_smul] at he
  have hN : 1 ≤ N := by have := i.isLt;omega
  simpa only [radialEq,A,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hN,Nat.cast_one,meanK] using he

lemma rowNeg (hp : p < 0) (i : Fin N) :
    Utotal p x (x i) = Hrow p x i := by
  unfold Utotal pot Hrow row
  rw [particlesInt,← Finset.sum_erase_add _ _ (Finset.mem_univ i),dist_self]
  simp [CapScale.K,show ¬0 < 2*p by linarith,show 2*p ≠ 0 by linarith,
    Real.zero_rpow (show -(2*p) ≠ 0 by linarith)]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



variable [NeZero N]
def growth (p : ℝ) : ℝ := if 0 < p then 0 else if p = 0 then 1 / 2 else 1
def penalty (p B r : ℝ) := if p = 0 then Real.log (B+r) else 0
def shift (p B : ℝ) := if p = 0 then -Real.log B else 0
def radiusU (p B : ℝ) := B^(-(2*p))
def distanceErr (p B : ℝ) (x y : S d) := 10 * radiusU p B * W (-(growth p)) B x y
def Cover (x : Fin N → S d) (B : ℝ) := ∀ z : S d, ∃ i, dist z (x i) ≤ B

def nearPt (x : Fin N → S d) (z : S d) : Fin N :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun i => dist z (x i)) Finset.univ_nonempty)

lemma near_bound (h : Cover x B) (z : S d) : dist z (x (nearPt x z)) ≤ B := by
  obtain ⟨i,hi⟩ := h z
  exact ((Classical.choose_spec (Finset.exists_min_image Finset.univ (fun i => dist z (x i))
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)).trans hi

def highPt (x : Fin N → S d) (p B : ℝ) (z : S d) : Fin N :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i => Hrow p x i - penalty p B (dist z (x i))) Finset.univ_nonempty)

def tagPt (x : Fin N → S d) (p B : ℝ) (z : S d) :=
  if p < 0 then nearPt x z else highPt x p B z

def anchor (x : Fin N → S d) (p B : ℝ) (z : S d) :=
  Hrow p x (tagPt x p B z) - penalty p B (dist z (x (tagPt x p B z)))

lemma anchorHigh (hp : 0 ≤ p) (B : ℝ) (z : S d) (i : Fin N) :
    Hrow p x i - penalty p B (dist z (x i)) ≤ anchor x p B z := by
  unfold anchor tagPt
  rw [ite_eq_right (not_lt.mpr hp)]
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i => Hrow p x i - penalty p B (dist z (x i))) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

lemma anchorLow (hp : p < 0) (B : ℝ) (z : S d) :
    anchor x p B z = Hrow p x (nearPt x z) := by simp [anchor,tagPt,hp,penalty,hp.ne]

lemma anchorSite (hp : p < 0) (B : ℝ) (hx : Function.Injective x) (i : Fin N) :
    anchor x p B (x i) = Hrow p x i := by
  rw [anchorLow hp]
  have he := (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun j => dist (x i) (x j)) Finset.univ_nonempty)).2 i (Finset.mem_univ i)
  change dist (x i) (x (nearPt x (x i))) ≤ dist (x i) (x i) at he
  rw [dist_self,dist_le_zero] at he
  rw [← hx he]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



lemma growthPos (p : ℝ) : 0 ≤ growth p := by unfold growth;split_ifs <;> norm_num
lemma growthSmall (p : ℝ) : growth p ≤ 1 := by unfold growth;split_ifs <;> norm_num

lemma radPos (p : ℝ) (hb : 0 < B) : 0 < radiusU p B := Real.rpow_pos_of_pos hb _
lemma errPos (p : ℝ) (hb : 0 < B) (x y : S d) : 0 < distanceErr p B x y :=
  mul_pos (mul_pos (by norm_num) (radPos p hb)) (Wpos _ _ _ _)

lemma negDist (hl : -1 < p) (hp : p < 0) (hb : 0 < B)
    (x y : S d) (hr : 0 ≤ r) (h : r ≤ 2*B + dist x y) :
    r^(-(2*p)) ≤ distanceErr p B x y := by
  have h1 : r / B ≤ 2 + dist x y / B := by
    rw [div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne']
    exact h
  have h2 : 0 ≤ r / B := by positivity
  have he : (r / B)^(-(2*p)) ≤ 10 * (1 + (dist x y / B)^2) := by
    rcases le_total (r / B) 1 with hr'|hr'
    · exact (Real.rpow_le_one h2 hr' (by linarith : 0 ≤ -(2*p))).trans (by nlinarith [sq_nonneg (dist x y / B)])
    apply (Real.rpow_le_rpow_of_exponent_le hr' (show -(2*p) ≤ 2 by linarith)).trans
    rw [Real.rpow_two]
    nlinarith [pow_le_pow_left₀ h2 h1 2,sq_nonneg (dist x y / B-1)]
  have h3 := mul_le_mul_of_nonneg_left he (radPos p hb).le
  rw [Real.div_rpow hr hb.le,show radiusU p B = B ^ (-(2*p)) by rfl,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb (-(2*p))).ne'] at h3
  simp only [distanceErr,growth,not_lt.mpr hp.le,hp.ne,ite_false,W,weightR,neg_neg,
    Real.rpow_one,bracket,radiusU]
  linarith

lemma logDist (hb : 0 < B) (x y : S d) (ha : 0 < a) (hb' : B ≤ b) (h : a ≤ b + dist x y) :
    Real.log a - Real.log b ≤ distanceErr 0 B x y := by
  have h1 := hb.trans_le hb'
  have h2 := (Real.log_le_sub_one_of_pos (div_pos ha h1))
  rw [Real.log_div ha.ne' h1.ne'] at h2
  have h3 : a / b ≤ 1 + dist x y / B := by
    apply (div_le_div_of_nonneg_right h h1.le).trans
    rw [add_div,div_self h1.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left dist_nonneg hb hb') _
  simp only [distanceErr,radiusU,mul_zero,neg_zero,Real.rpow_zero,growth,lt_self_iff_false,
    ite_true,ite_false,W,weightR,neg_neg,← Real.sqrt_eq_rpow]
  have he : dist x y / B ≤ Real.sqrt (bracket (dist x y / B)) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  linarith [Real.sqrt_nonneg (bracket (dist x y / B))]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]


lemma anchorLower (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (y z : S d) (hy : 0 ≤ 2*p → ∀ j, y ≠ x j) :
    anchor x p B z ≤ Utotal p x y + distanceErr p B y z := by
  let i := tagPt x p B z
  have hh := rowBelow ho i y hy
  change Hrow p x i - penalty p B (dist z (x i)) ≤ _
  rcases lt_trichotomy p 0 with hp|hp|hp
  · have he : dist z (x i) ≤ B := by simpa [i,tagPt,hp] using near_bound hc z
    have h := negDist hl hp hb y z (dist_nonneg (x:=y) (y:=x i))
      (by linarith [dist_triangle y z (x i)])
    simp only [CapScale.K,show ¬0 < 2*p by linarith,show 2*p ≠ 0 by linarith,ite_false] at hh
    simp only [penalty,hp.ne,ite_false]
    linarith
  · subst p
    have hm := logDist hb y z (dist_pos.mpr (hy (by norm_num) i))
      (show B ≤ B + dist z (x i) from le_add_of_nonneg_right dist_nonneg)
      (by linarith [dist_triangle y z (x i)])
    simp only [CapScale.K,mul_zero,lt_self_iff_false,ite_false,ite_true] at hh
    simp only [penalty,ite_true]
    linarith
  simp only [CapScale.K,show 0 < 2*p by linarith,ite_true] at hh
  simp only [penalty,hp.ne',ite_false]
  linarith [errPos p hb y z,Real.rpow_nonneg (dist_nonneg (x:=y) (y:=x i)) (-(2*p))]

lemma anchorUpper (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (i : Fin N) (z : S d) :
    Hrow p x i + shift p B ≤ anchor x p B z + distanceErr p B (x i) z := by
  by_cases hp : p < 0
  · have hh := rowBelow ho i (x (nearPt x z)) (fun hh => by linarith)
    rw [rowNeg hp] at hh
    have he := near_bound hc z
    have ht := dist_triangle (x i) z (x (nearPt x z))
    rw [dist_comm (x i) (x (nearPt x z))] at ht
    have h := negDist hl hp hb (x i) z (dist_nonneg (x:=x (nearPt x z)) (y:=x i)) (by linarith)
    simp only [CapScale.K,show ¬0 < 2*p by linarith,show 2*p ≠ 0 by linarith,ite_false] at hh
    rw [anchorLow hp]
    simp only [shift,hp.ne,ite_false]
    linarith
  have hh := anchorHigh (not_lt.mp hp) B z (x:=x) i
  by_cases h0 : p = 0
  · subst p
    have hs := logDist hb (x i) z (show 0 < B+dist z (x i) by positivity) le_rfl
      (by rw [dist_comm])
    simp only [penalty,shift,ite_true] at hh ⊢
    linarith
  simp only [penalty,shift,h0,ite_false] at hh ⊢
  linarith [errPos p hb (x i) z]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]


lemma anchorMove (hl : -1 < p) (ho : Opt (2*p) x) (hb : 0 < B) (hc : Cover x B)
    (w z : S d) :
    anchor x p B w ≤ anchor x p B z + distanceErr p B w z := by
  by_cases hp : p < 0
  · have hh := rowBelow ho (nearPt x w) (x (nearPt x z)) (fun hh => by linarith)
    rw [rowNeg hp] at hh
    have h := negDist hl hp hb w z (dist_nonneg (x:=x (nearPt x z)) (y:=x (nearPt x w))) (by
      have ha := dist_triangle (x (nearPt x z)) z w
      rw [dist_comm (x (nearPt x z)) z,dist_comm z w] at ha
      linarith [dist_triangle (x (nearPt x z)) w (x (nearPt x w)),near_bound hc w,near_bound hc z])
    simp only [CapScale.K,show ¬0 < 2*p by linarith,show 2*p ≠ 0 by linarith,ite_false] at hh
    rw [anchorLow hp,anchorLow hp]
    linarith
  have hh := anchorHigh (not_lt.mp hp) B z (x:=x) (tagPt x p B w)
  unfold anchor at *
  by_cases h0 : p = 0
  · subst p
    let i := tagPt x 0 B w
    have hs := logDist hb w z (show 0 < B+dist z (x i) by positivity)
      (le_add_of_nonneg_right (dist_nonneg (x:=w) (y:=x i))) (by
        rw [dist_comm w z];linarith [dist_triangle z w (x i)])
    dsimp [i] at hs
    simp only [penalty,ite_true] at hh ⊢
    linarith
  simp only [penalty,h0,ite_false] at hh ⊢
  linarith [errPos p hb w z]

lemma anchorStep (hb : 0 < B) (p : ℝ) (x : Fin N → S d) (z : S d) :
    |anchor x p (B / 2) z - anchor x p B z| ≤ radiusU p B := by
  by_cases hp : p < 0
  · rw [anchorLow hp,anchorLow hp,sub_self,abs_zero]
    exact (radPos p hb).le
  have h (i : Fin N) : 0 ≤ penalty p B (dist z (x i)) - penalty p (B / 2) (dist z (x i)) ∧
      penalty p B (dist z (x i)) - penalty p (B / 2) (dist z (x i)) ≤ radiusU p B := by
    by_cases h0 : p = 0
    · subst p
      simp only [penalty,ite_true,radiusU,mul_zero,neg_zero,Real.rpow_zero]
      have h1 : 0 < B + dist z (x i) := by positivity
      have h2 : 0 < B / 2 + dist z (x i) := by positivity
      refine ⟨sub_nonneg.mpr (Real.log_le_log h2 (by linarith)),?_⟩
      rw [← Real.log_div h1.ne' h2.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans
      rw [sub_le_iff_le_add,div_le_iff₀ h2]
      linarith [dist_nonneg (x:=z) (y:=x i)]
    simp [penalty,h0,(radPos p hb).le]
  have hh := anchorHigh (not_lt.mp hp) B z (x:=x) (tagPt x p (B / 2) z)
  have he := anchorHigh (not_lt.mp hp) (B / 2) z (x:=x) (tagPt x p B z)
  unfold anchor at hh he ⊢
  rw [abs_le]
  constructor <;> linarith [(h (tagPt x p (B / 2) z)).2,(h (tagPt x p B z)).1,radPos p hb]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]


lemma coverTwo (x : Fin N → S d) : Cover x 2 :=
  fun z => ⟨0,sphere_dist_le_two z (x 0)⟩

lemma errTwo (p : ℝ) (x y : S d) :
    distanceErr p 2 x y ≤ 20 * radiusU p 2 := by
  have he := Wanti (t:=2) (neg_le_neg (growthSmall p)) x y
  simp only [W,weightR,neg_neg,Real.rpow_one,bracket] at he
  have he' : W (-(growth p)) 2 x y ≤ 2 := by
    unfold W weightR bracket
    rw [neg_neg]
    apply he.trans
    have hh : dist x y ≤ 2 := sphere_dist_le_two x y
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  unfold distanceErr
  linarith [mul_le_mul_of_nonneg_left he' (radPos p two_pos).le]

lemma anchorBelowCoarse (hd : 2 ≤ d) (hl : -1 < p) (ho : Opt (2*p) x)
    (ht : 0 < t) (z : S d) :
    (N:ℝ) * traceR d p 0 t ≤ anchor x p 2 z +
      (20 * radiusU p 2 - shift p 2 + basic p (t^2)) := by
  have hu (i : Fin N) (_ : i ∈ Finset.univ) :
      row (2*p) x i (x i) ≤ anchor x p 2 z + (20 * radiusU p 2 - shift p 2) := by
    change Hrow p x i ≤ _
    linarith [anchorUpper hl ho two_pos (coverTwo x) i z,errTwo p (x i) z]
  have he := Finset.sum_le_sum hu
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  linarith [energyLower hl (no_repeat hd (by linarith) ho) ht]

lemma anchorAboveCoarse (hd : 2 ≤ d) (hp : 2*p < d) (ho : Opt (2*p) x) (z : S d) :
    anchor x p 2 z ≤ ((N:ℝ)-1)*meanK d p := by
  unfold anchor
  apply le_trans _ (rowAbove hd hp ho (tagPt x p 2 z))
  apply sub_le_self
  unfold penalty
  split_ifs
  · exact Real.log_nonneg (by linarith [dist_nonneg (x:=z) (y:=x (tagPt x p 2 z))])
  exact le_rfl

lemma anchorNear (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] {x : Fin N → S d}, C ≤ N → Opt (2*p) x →
      ∀ z, |N * meanK d p - anchor x p 2 z| ≤ ε*N := by
  have h := (traceLim hd hl hp 0).eventually (lt_mem_nhds
    (show meanK d p - ε / 2 < radialMean d (CapScale.K (2*p)) by unfold meanK;linarith))
  obtain ⟨t,ht,hh⟩ := (eventually_mem_set.mpr self_mem_nhdsWithin |>.and h).exists
  change meanK d p - ε / 2 < traceR d p 0 t at hh
  let A := 20 * radiusU p 2 - shift p 2 + basic p (t^2)
  refine ⟨max (A / (ε / 2)) (-meanK d p / ε),?_⟩
  intro N _ x hN ho z
  obtain ⟨ha,hb⟩ := max_le_iff.mp hN
  rw [div_le_iff₀ (half_pos he)] at ha
  rw [div_le_iff₀ he] at hb
  dsimp [A] at ha
  rw [abs_le]
  constructor
  · linarith [anchorAboveCoarse hd hp ho z]
  linarith [anchorBelowCoarse hd hl ho ht z,mul_lt_mul_of_pos_left hh (show (0:ℝ)<N by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]


lemma meanKne (hd : 2 ≤ d) (hp : 2*p < d) (h0 : p ≠ 0) : meanK d p ≠ 0 := by
  have hi := distPowerInt hd (e0 d) (-(2*p)) (by linarith)
  have he : (∫ y, dist y (e0 d) ^ (-(2*p)) ∂sigma d) ≠ 0 := by
    intro h
    have h' := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _) hi).mp h
    obtain ⟨y,hy,hz⟩ := (h'.and (ae_ne_sphere hd (e0 d))).exists
    exact (Real.rpow_pos_of_pos (dist_pos.mpr hz) (-(2*p))).ne' hy
  by_cases h : 0 < 2*p
  · simpa only [meanK,radialMean,CapScale.K,h,ite_true] using he
  simp only [meanK,radialMean,CapScale.K,h,show 2*p ≠ 0 by exact mul_ne_zero two_ne_zero h0,
    ite_false,integral_neg,neg_ne_zero]
  exact he

lemma anchorFixed (hp : p ≠ 0) (x : Fin N → S d) (B : ℝ) (z : S d) :
    anchor x p B z = anchor x p 2 z := by
  by_cases hn : p < 0
  · rw [anchorLow hn,anchorLow hn]
  have h1 := anchorHigh (not_lt.mp hn) 2 z (x:=x) (tagPt x p B z)
  have h2 := anchorHigh (not_lt.mp hn) B z (x:=x) (tagPt x p 2 z)
  simp only [anchor,penalty,hp,ite_false] at h1 h2 ⊢
  exact le_antisymm h1 h2

lemma sizePos (N : ℕ) [NeZero N] : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

def Backed (x : Fin N → S d) (p : ℝ) : Prop :=
  ∀ B z, ∃ R c : ℝ, N ≤ 2*R ∧ R ≤ 2*N ∧
    anchor x p B z = R * meanK d p - c ∧ Adjusted (particles x) (flat d R) p c

lemma flatReal (hr : 0 ≤ R) : (flat d R).real Set.univ = R := by
  simpa using flatInt (d:=d) hr (fun _ => (1:ℝ))

lemma getBacked (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] {x : Fin N → S d}, C ≤ N → Opt (2*p) x → Backed x p := by
  by_cases h0 : p = 0
  · refine ⟨0,?_⟩
    intro N _ x _ _ B z
    refine ⟨N,N * meanK d p - anchor x p B z,by linarith [sizePos N],by linarith [sizePos N],
      by ring,fun _ => ?_,fun h => (h h0).elim⟩
    rw [particlesReal,flatReal (Nat.cast_nonneg _)]
  have hI := meanKne hd hp h0
  obtain ⟨C,hC⟩ := anchorNear hd hl hp (half_pos (abs_pos.mpr hI))
  refine ⟨C,?_⟩
  intro N _ x hn ho B z
  have hh := hC hn ho z
  rw [← anchorFixed h0 x B z] at hh
  let R := anchor x p B z / meanK d p
  have hr : R * meanK d p = anchor x p B z := div_mul_cancel₀ _ hI
  have h : |(N:ℝ)-R| ≤ N / 2 := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hI)
    rw [← abs_mul,sub_mul,hr]
    linarith
  rw [abs_le] at h
  exact ⟨R,0,by linarith,by linarith [sizePos N],by rw [hr,sub_zero],fun h => (h0 h).elim,fun _ => rfl⟩

end CapScale
end
