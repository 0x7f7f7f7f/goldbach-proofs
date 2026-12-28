import Mathlib

/-!
# Sharp weighted Gaussian projections

Optimization constant 3b. Background: T. Shin, arXiv:2612.36044v1,
Theorem 4.1 (scalar Gaussian maximum). This proof establishes a separate
weighted inequality for arbitrary covariance blocks and real parameters.

FrameJensen proves a scalar inequality on the disk of projection coefficients.
PositiveDet supplies a conditional determinant comparison. FrameDet pays for
the sum covariance error in a basis where both marginal blocks are diagonal.
ProjectionLaw evaluates the resulting bound on the requested real directions.
-/

open Real
namespace FrameJensen

/-- Logarithmic gap from the chord through two positive endpoints. -/
noncomputable def gap (l h t : ℝ) : ℝ :=
  log ((1-t)*l + t*h) - ((1-t)*log l + t*log h)

variable {l h t u : ℝ}

theorem gap_nonneg (hl : 0 < l) (hh : 0 < h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ gap l h t := by
  exact sub_nonneg.mpr (strictConcaveOn_log_Ioi.concaveOn.2 hl hh
    (sub_nonneg.mpr ht.2) ht.1 (by ring))

/-- Lower bound the gap at any point by a tent under the graph. -/
theorem gap_tent (hl : 0 < l) (hh : 0 < h)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    min t (1-t) * gap l h u ≤ gap l h t := by
  let w := min t (1-t)
  have wh : w ≤ 1-t := min_le_right _ _
  have wl : w ≤ t := min_le_left _ _
  have wn : 0 ≤ w := le_min ht.1 (sub_nonneg.mpr ht.2)
  have wd : 0 < 1-w := by linarith
  let b := (t - w*u)/(1-w)
  have hb : b ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right wn hu.2).trans wl)) wd.le
    · exact (div_le_iff₀ wd).mpr (by nlinarith [hu.1])
  have pos {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < (1-s)*l + s*h := by
    rcases hs.1.eq_or_lt with rfl | hsp
    · simpa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hl.le)
        (mul_pos hsp hh)
  have cm : w * log ((1-u)*l + u*h) + (1-w) * log ((1-b)*l + b*h) ≤
       log (w*((1-u)*l + u*h) + (1-w)*((1-b)*l + b*h)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (pos hu) (pos hb) wn wd.le
    (by ring : w + (1-w) = 1)
  have wb : (1-w)*b = t - w*u := mul_div_cancel₀ _ wd.ne'
  have comb (x y : ℝ) :
      w*((1-u)*x + u*y) + (1-w)*((1-b)*x + b*y) = (1-t)*x + t*y := by
    linear_combination (y-x) * wb
  rw [comb] at cm
  change w * _ ≤ _
  have hm := mul_nonneg wd.le (gap_nonneg hl hh hb)
  unfold gap at hm ⊢
  linarith only [hm, cm, comb (log l) (log h)]

variable {a b c v p α β γ : ℝ}

/-- Three points of mean one-half carry at least half a tent. -/
theorem tent_sum (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hs : a+b+c = 3/2) :
    1 ≤ 2 * (min a (1-a) + min b (1-b) + min c (1-c)) := by
  simp only [min_def]
  split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

theorem three_gaps (hl : 0 < l) (hh : 0 < h)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hs : a+b+c = 3/2) (hα : 2 ≤ α) (hβ : 2 ≤ β) (hγ : 2 ≤ γ) :
    gap l h v ≤ α * gap l h a + β * gap l h b + γ * gap l h c := by
  have d := mul_le_mul_of_nonneg_right (tent_sum ha hb hc hs) (gap_nonneg hl hh hv)
  have one {x q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hq : 2 ≤ q) :
      2 * (min x (1-x) * gap l h v) ≤ q * gap l h x :=
    (mul_le_mul_of_nonneg_left (gap_tent hl hh hx hv) (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right hq (gap_nonneg hl hh hx))
  linarith only [d, one ha hα, one hb hβ, one hc hγ]

/-- A weighted log majorization. The last observation may lie anywhere
in the interval, provided the mass and first moment balance. -/
theorem chord {x y z : ℝ} (hl : 0 < l) (hlh : l ≤ h)
    (hx : x ∈ Set.Icc l h) (hy : y ∈ Set.Icc l h)
    (hz : z ∈ Set.Icc l h) (hv : v ∈ Set.Icc l h)
    (hs : x+y+z = 3*(l+h)/2) (hα : 2 ≤ α) (hβ : 2 ≤ β) (hγ : 2 ≤ γ)
    (mass : α+β+γ = 1 + 2*p)
    (moment : α*x + β*y + γ*z = v + p*(l+h)) :
    log v + p * log (l*h) ≤ α * log x + β * log y + γ * log z := by
  have hh := hl.trans_le hlh
  rw [log_mul hl.ne' hh.ne']
  rcases hlh.eq_or_lt with rfl | hlt
  · rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1,
        le_antisymm hz.2 hz.1, le_antisymm hv.2 hv.1]
    exact le_of_eq (by linear_combination -log l * mass)
  have decomp {x : ℝ} (h₀ : x ∈ Set.Icc l h) :
      ∃ r ∈ Set.Icc (0:ℝ) 1, (1-r)*l + r*h = x := by
    have hp := sub_pos.mpr hlt
    refine ⟨(x-l)/(h-l), ⟨div_nonneg (sub_nonneg.mpr h₀.1) hp.le,
      (div_le_iff₀ hp).mpr (by linarith [h₀.2])⟩, ?_⟩
    field_simp
    ring
  obtain ⟨a,ha,xa⟩ := decomp hx
  obtain ⟨b,hb,yb⟩ := decomp hy
  obtain ⟨c,hc,zc⟩ := decomp hz
  obtain ⟨d,hd,vd⟩ := decomp hv
  have he := sub_ne_zero.mpr hlt.ne'
  have sum : a+b+c = 3/2 := by
    apply mul_left_cancel₀ he
    linear_combination xa + yb + zc + hs
  have weighted : α*a + β*b + γ*c = d+p := by
    apply mul_left_cancel₀ he
    linear_combination α * xa + β * yb + γ * zc - vd + moment - l * mass
  have w := three_gaps hl hh ha hb hc hd sum hα hβ hγ
  unfold gap at w
  rw [xa,yb,zc,vd] at w
  linarith only [w, congrArg (· * log l) mass, congrArg (· * log l) weighted,
    congrArg (· * log h) weighted]

/-- Determinant of a two-coordinate covariance from the variances
of its inputs and their sum. -/
noncomputable def area (x y z : ℝ) := x*y - ((z-x-y)/2)^2

noncomputable def mid (x y z : ℝ) := (x+y+z)/3

variable {x y z : ℝ}

theorem strip (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1) :
    (a*x+b*y+c*z - mid x y z)^2 ≤ (mid x y z)^2 - 4/3 * area x y z := by
  let R := (x-y)^2+(y-z)^2+(z-x)^2
  have hn : 0 ≤ R := by unfold R; positivity
  have hw := mul_nonneg (sub_nonneg.mpr norm) hn
  unfold R at hw
  unfold mid area
  have e := sq_nonneg (a*(y-z)+b*(z-x)+c*(x-y))
  have g : a = 1-b-c := by linarith only [sum]
  rw [g] at hw e ⊢
  linarith only [hw, e]

/-- Coefficients in the disk spanned by the three projection directions.
The boundary includes all normalized real linear forms. -/
theorem scalar (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < area x y z)
    (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1)
    (hα : 2 ≤ 2*p/3+a) (hβ : 2 ≤ 2*p/3+b) (hγ : 2 ≤ 2*p/3+c) :
    0 < a*x+b*y+c*z ∧
    log (a*x+b*y+c*z) + p * log (4/3 * area x y z) ≤
      (2*p/3+a) * log x + (2*p/3+b) * log y + (2*p/3+c) * log z := by
  let m := mid x y z
  let r := Real.sqrt (m^2 - 4/3 * area x y z)
  have bound : (a*x+b*y+c*z - m)^2 ≤ m^2 - 4/3 * area x y z :=
    strip sum norm
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = m^2 - 4/3 * area x y z :=
    Real.sq_sqrt ((sq_nonneg _).trans bound)
  have hm : 0 < m := by unfold m mid; positivity
  have h₀ : 0 < m-r := by nlinarith
  have inrange {w : ℝ} (h : (w-m)^2 ≤ m^2 - 4/3 * area x y z) :
      w ∈ Set.Icc (m-r) (m+r) := by
    constructor <;> nlinarith
  have hx' : x ∈ Set.Icc (m-r) (m+r) := by
    apply inrange
    simpa using strip (x:=x) (y:=y) (z:=z)
      (a:=1) (b:=0) (c:=0) (by norm_num) (by norm_num)
  have hy' : y ∈ Set.Icc (m-r) (m+r) := by
    apply inrange
    simpa using strip (x:=x) (y:=y) (z:=z)
      (a:=0) (b:=1) (c:=0) (by norm_num) (by norm_num)
  have hz' : z ∈ Set.Icc (m-r) (m+r) := by
    apply inrange
    simpa using strip (x:=x) (y:=y) (z:=z)
      (a:=0) (b:=0) (c:=1) (by norm_num) (by norm_num)
  have hv := inrange bound
  refine ⟨h₀.trans_le hv.1, ?_⟩
  rw [show 4/3 * area x y z = (m-r)*(m+r) by linarith only [hr2]]
  apply chord h₀ (by linarith only [hr]) hx' hy' hz' hv _ hα hβ hγ (p:=p)
  · linarith only [sum]
  · unfold m mid
    ring
  · unfold m mid
    ring

theorem quarter (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1) :
    -(1:ℝ)/3 ≤ a ∧ a ≤ 1 := by
  have aux := sq_nonneg (b-c)
  have subsq : (1-a)^2 = (b+c)^2 := by rw [show 1-a = b+c by linarith]
  constructor <;> nlinarith

/-- Automatic lower and upper bounds at the Gaussian parameter. -/
theorem weights (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1) (hp : 7/2 ≤ p) :
    2 ≤ 2*p/3+a ∧ 2*p/3+a ≤ p := by
  constructor <;> linarith [quarter sum norm]

end FrameJensen

open Real Matrix
open scoped MatrixOrder
noncomputable section
namespace PositiveDet
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B : Matrix ι ι ℝ}

/-- Pull a positive quadratic form back along a nonsingular linear map. -/
def pull (U A : Matrix ι ι ℝ) : Matrix ι ι ℝ := Uᴴ * A * U

theorem pd (h : A.PosDef) {U : Matrix ι ι ℝ} (hu : IsUnit U) :
    (pull U A).PosDef :=
  h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)

theorem det_pull (U A : Matrix ι ι ℝ) :
    (pull U A).det = A.det * U.det^2 := by
  simp only [pull, det_mul, det_conjTranspose, star_trivial]
  ring

theorem log_pull (h : A.PosDef) {U : Matrix ι ι ℝ} (hu : IsUnit U) :
    log (pull U A).det = log A.det + 2 * log U.det := by
  have he : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [det_pull, log_mul h.det_pos.ne' (pow_ne_zero 2 he), log_pow]
  norm_num

theorem rotate (h : A.PosDef) :
    ∃ (U : Matrix ι ι ℝ) (v : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      pull U A = diagonal v ∧ ∀ i, 0 < v i := by
  let V := h.isHermitian.eigenvectorUnitary
  refine ⟨V, h.isHermitian.eigenvalues, V.property.1, V.property.2, ?_, h.eigenvalues_pos⟩
  simpa only [pull, V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
    RCLike.ofReal_real_eq_id, Function.id_comp] using
      h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

theorem unit_of_orth {U : Matrix ι ι ℝ} (h : Uᴴ * U = 1) : IsUnit U := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have a := congrArg Matrix.det h
  rw [det_mul, det_one, det_conjTranspose, star_trivial] at a
  exact isUnit_iff_ne_zero.mpr (by intro eq; simp [eq] at a)

theorem uniformize (h : A.PosDef) :
    ∃ U : Matrix ι ι ℝ, IsUnit U ∧ pull U A = 1 := by
  let U := CFC.sqrt A⁻¹
  have hU : U * U = A⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr h.inv.posSemidef)
  have hu : IsUnit U := by
    have h' : IsUnit (U*U) := hU.symm ▸ h.inv.isUnit
    exact isUnit_of_mul_isUnit_left h'
  have sym : Uᴴ = U := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian.eq
  refine ⟨U, hu, ?_⟩
  apply hu.mul_left_cancel
  unfold pull
  rw [sym, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), Matrix.one_mul,
    Matrix.mul_one]

theorem align (ha : A.PosDef) (hb : B.PosDef) :
    ∃ (U : Matrix ι ι ℝ) (x y : ι → ℝ),
      IsUnit U ∧ pull U A = diagonal x ∧ pull U B = diagonal y := by
  obtain ⟨V,hv,e⟩ := uniformize ha
  obtain ⟨W,y,hw,_,f,_⟩ := rotate (pd hb hv)
  refine ⟨V*W, fun _ => 1, y, hv.mul (unit_of_orth hw), ?_, ?_⟩
  · have eq : pull (V*W) A = Wᴴ * pull V A * W := by
      simp only [pull, conjTranspose_mul, Matrix.mul_assoc]
    rw [eq, e, Matrix.mul_one, hw, diagonal_one]
  · rw [← f]
    simp only [pull, conjTranspose_mul, Matrix.mul_assoc]

theorem log_diag {v : ι → ℝ} (h : (diagonal v).PosDef) :
    log (diagonal v).det = ∑ i, log (diagonal v i i) := by
  have h₀ (i : ι) : 0 < v i := by simpa using (h.diag_pos (i:=i))
  simp only [det_diagonal, diagonal_apply_eq]
  exact log_prod (fun i _ => (h₀ i).ne')

/-- Logarithmic Hadamard inequality over an arbitrary finite index. -/
theorem hadamard (ha : A.PosDef) : log A.det ≤ ∑ i, log (A i i) := by
  obtain ⟨U,v,hL,hR,hv,hp⟩ := rotate ha
  have hq : U.det * U.det = 1 := by
    simpa only [det_mul, det_conjTranspose, star_trivial, det_one] using congrArg det hL
  have e : U * diagonal v * Uᴴ = A := by
    rw [← hv, pull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul,
      Matrix.mul_assoc, hR, Matrix.mul_one]
  have hdet : A.det = ∏ i, v i := by
    have d := congrArg det hv
    rw [det_pull, sq, hq, mul_one, det_diagonal] at d
    exact d
  have rows (i : ι) : ∑ j, (U i j)^2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun R => R i i) hR
  have cols (j : ι) : ∑ i, (U i j)^2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun R => R j j) hL
  have trace (i : ι) : ∑ j, (U i j)^2 * v j = A i i := by
    rw [← e, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, conjTranspose_apply, star_trivial]
    ring
  rw [hdet, log_prod (fun i _ => (hp i).ne')]
  calc
    _ = ∑ i, ∑ j, U i j ^ 2 * log (v j) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, cols, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (w := fun j => U i j ^ 2) (p := v) (fun _ _ => sq_nonneg _) (rows i)
        (fun j _ => hp j)
      simpa only [smul_eq_mul, trace i] using h

theorem det_eq
    {T : Matrix ι ι ℝ} (ht : Tᴴ*T = 1) (M : Matrix ι ι ℝ) :
    (pull T M).det = M.det := by
  have k := congrArg det ht
  rw [det_mul, det_one, det_conjTranspose, star_trivial] at k
  rw [det_pull, sq, k, mul_one]

/-- Keep one diagonal block intact when bounding the determinant of
a positive definite block matrix by scalar entries of the other block. -/
theorem first_block {P : Matrix ι ι ℝ} {Q : Matrix ι κ ℝ}
    {R : Matrix κ ι ℝ} {S : Matrix κ κ ℝ}
    (h : (fromBlocks P Q R S).PosDef) :
    log (fromBlocks P Q R S).det ≤ log P.det + ∑ i, log (S i i) := by
  have hp : P.PosDef := h.submatrix Sum.inl_injective
  obtain ⟨U,v,hL,_,hu,_⟩ := rotate hp
  let D := fromBlocks U 0 0 (1 : Matrix κ κ ℝ)
  have hD : Dᴴ * D = 1 := by
    unfold D
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_zero, conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, zero_add, add_zero, hL, fromBlocks_one]
  have hd := hadamard (pd h (unit_of_orth hD))
  rw [det_eq hD, Fintype.sum_sum_type] at hd
  have hdg := pd hp (unit_of_orth hL)
  rw [hu] at hdg
  rw [← det_eq hL P, hu, log_diag hdg]
  unfold pull at hu
  simpa only [pull, D, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add, hu, fromBlocks_apply₁₁, fromBlocks_apply₂₂] using hd

/-- Condition each coordinate of the second block on the corresponding
coordinate of the first. No diagonal structure is needed in either block. -/
theorem regress {P Q R S : Matrix ι ι ℝ} (h : (fromBlocks P Q R S).PosDef) :
    (∀ i, 0 < S i i - (Q i i)^2 / P i i) ∧
    log (fromBlocks P Q R S).det ≤
      log P.det + ∑ i, log (S i i - (Q i i)^2 / P i i) := by
  let d := fun i => -(Q i i / P i i)
  let D := diagonal d
  let U := fromBlocks (1 : Matrix ι ι ℝ) D 0 (1 : Matrix ι ι ℝ)
  have hu : U.det = 1 := by simp [U]
  have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hu]; exact isUnit_one)
  have symm (i : ι) : R i i = Q i i := by
    simpa using congrArg (fun M => M (Sum.inl i) (Sum.inr i)) h.isHermitian.eq
  have swap : Dᴴ = D := by simp [D]
  let T := (D*P + R)*D + (D*Q + S)
  have e : pull U (fromBlocks P Q R S) =
      fromBlocks P (P*D + Q) (D*P + R) T := by
    simp only [pull, U, T, fromBlocks_conjTranspose, fromBlocks_multiply, swap,
      conjTranspose_zero, conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, add_zero]
  have scene := pd h unit
  rw [e] at scene
  have he (i : ι) : T i i = S i i - (Q i i)^2 / P i i := by
    have he' : 0 < P i i := h.diag_pos (i:=Sum.inl i)
    simp only [T, D, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, symm, d]
    field_simp
    ring
  constructor
  · intro i
    rw [← he]
    exact scene.diag_pos (i:=Sum.inr i)
  · have w := first_block scene
    rw [← e, det_pull, hu, one_pow, mul_one] at w
    simpa only [he] using w

end PositiveDet
end

open Matrix Real PositiveDet FrameJensen
noncomputable section
namespace FrameDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X Y C : Matrix ι ι ℝ} {a b c p : ℝ}

def joint (X Y C : Matrix ι ι ℝ) := fromBlocks X C Cᴴ Y
def total (X Y C : Matrix ι ι ℝ) := X + Y + C + Cᴴ
def mix (X Y S : Matrix ι ι ℝ) (a b c : ℝ) := a • X + b • Y + c • S

theorem sum_coordinates (h : (joint X Y C).PosDef) :
    (total X Y C).PosDef ∧
    (∀ i, 0 < area (X i i) (Y i i) (total X Y C i i)) ∧
    log (joint X Y C).det ≤ log (total X Y C).det +
      ∑ i, (log (area (X i i) (Y i i) (total X Y C i i)) - log (total X Y C i i)) := by
  let U := fromBlocks (1 : Matrix ι ι ℝ) 0 1 (1 : Matrix ι ι ℝ)
  have hu : U.det = 1 := by simp [U]
  have unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hu]; exact isUnit_one)
  have shear : pull U (joint X Y C) =
      fromBlocks (total X Y C) (C + Y) (Cᴴ + Y) Y := by
    simp only [pull, U, total, joint, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_zero, conjTranspose_one, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, Matrix.zero_mul]
    congr 1
    abel
  have h' := pd h unit
  rw [shear] at h'
  have hs : (total X Y C).PosDef := h'.submatrix Sum.inl_injective
  obtain ⟨hq,he⟩ := regress h'
  have q (i : ι) :
      Y i i - (C + Y) i i ^ 2 / total X Y C i i =
        area (X i i) (Y i i) (total X Y C i i) / total X Y C i i := by
    have ne : total X Y C i i ≠ 0 := hs.diag_pos.ne'
    field_simp
    simp only [area, total, Matrix.add_apply, conjTranspose_apply, star_trivial]
    ring
  have ha (i : ι) : 0 < area (X i i) (Y i i) (total X Y C i i) :=
    (div_pos_iff_of_pos_right hs.diag_pos).mp ((q i) ▸ hq i)
  refine ⟨hs,ha,?_⟩
  rw [← shear, det_pull, hu, one_pow, mul_one] at he
  refine he.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [q, log_div (ha i).ne' hs.diag_pos.ne']

theorem move_joint {U : Matrix ι ι ℝ} (hu : IsUnit U) (h : (joint X Y C).PosDef) :
    (joint (pull U X) (pull U Y) (pull U C)).PosDef ∧
    log (joint (pull U X) (pull U Y) (pull U C)).det =
      log (joint X Y C).det + 4 * log U.det := by
  let V := fromBlocks U 0 0 U
  have he : V.det = U.det * U.det := by simp [V]
  have unit : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, he]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).mul ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have eq : pull V (joint X Y C) = joint (pull U X) (pull U Y) (pull U C) := by
    simp only [pull, V, joint, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul,
      conjTranspose_zero, conjTranspose_conjTranspose, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.mul_assoc]
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [← eq]
  refine ⟨pd h unit, ?_⟩
  rw [log_pull h unit, he, log_mul hn hn]
  ring

omit [DecidableEq ι] in
theorem total_pull (U X Y C : Matrix ι ι ℝ) :
    total (pull U X) (pull U Y) (pull U C) = pull U (total X Y C) := by
  simp only [total, pull, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem mix_pull (U X Y S : Matrix ι ι ℝ) (a b c : ℝ) :
    mix (pull U X) (pull U Y) (pull U S) a b c = pull U (mix X Y S a b c) := by
  simp only [mix, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem mix_pos (h : (joint X Y C).PosDef)
    (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1) :
    (mix X Y (total X Y C) a b c).PosDef := by
  have hx : X.PosDef := h.submatrix Sum.inl_injective
  have hy : Y.PosDef := h.submatrix Sum.inr_injective
  have hs := (sum_coordinates h).1
  have herm : (mix X Y (total X Y C) a b c).IsHermitian :=
    ((hx.isHermitian.smul (show IsSelfAdjoint a from rfl)).add (hy.isHermitian.smul (show IsSelfAdjoint b from rfl))).add (hs.isHermitian.smul (show IsSelfAdjoint c from rfl))
  rw [herm.posDef_iff_eigenvalues_pos]
  intro i
  let U : Matrix ι ι ℝ := herm.eigenvectorUnitary
  have hu : IsUnit U := unit_of_orth (show Uᴴ * U = 1 from herm.eigenvectorUnitary.property.1)
  have e : pull U (mix X Y (total X Y C) a b c) = diagonal herm.eigenvalues := by
    simpa only [pull, U, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose, RCLike.ofReal_real_eq_id,
      Function.id_comp] using herm.conjStarAlgAut_star_eigenvectorUnitary
  have aux := sum_coordinates (move_joint hu h).1
  have ha := weights sum norm (le_rfl : (7:ℝ)/2 ≤ 7/2)
  have hb := weights (a:=b) (b:=c) (c:=a) (by linarith) (by linarith)
    (le_rfl : (7:ℝ)/2 ≤ 7/2)
  have hc := weights (a:=c) (b:=a) (c:=b) (by linarith) (by linarith)
    (le_rfl : (7:ℝ)/2 ≤ 7/2)
  have hp := (scalar (pd hx hu).diag_pos (pd hy hu).diag_pos aux.1.diag_pos
    (aux.2.1 i) sum norm ha.1 hb.1 hc.1).1
  rw [← mix_pull, ← total_pull] at e
  rw [← diagonal_apply_eq herm.eigenvalues i, ← e]
  exact hp

/-- For diagonal marginal blocks, a single conditional determinant
bound absorbs the entire loss from the non-diagonal sum covariance. -/
theorem aligned {x y : ι → ℝ} (h : (joint (diagonal x) (diagonal y) C).PosDef)
    (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1) (hp : 7/2 ≤ p) :
    let S := total (diagonal x) (diagonal y) C
    log (mix (diagonal x) (diagonal y) S a b c).det +
        p * (log (joint (diagonal x) (diagonal y) C).det +
          Fintype.card ι * log (4/3)) ≤
      (2*p/3+a) * log (diagonal x).det +
      (2*p/3+b) * log (diagonal y).det +
      (2*p/3+c) * log S.det := by
  let X := diagonal x
  let Y := diagonal y
  let S := total X Y C
  let V := mix X Y S a b c
  have hx : X.PosDef := h.submatrix Sum.inl_injective
  have hy : Y.PosDef := h.submatrix Sum.inr_injective
  obtain ⟨hs,ht,hj⟩ := sum_coordinates h
  have ha := weights sum norm hp
  have hb := weights (a:=b) (b:=c) (c:=a) (by linarith) (by linarith) hp
  have hc := weights (a:=c) (b:=a) (c:=b) (by linarith) (by linarith) hp
  let z := fun i => area (X i i) (Y i i) (S i i)
  have scalarRow (i : ι) :
      log (V i i) + p * (log (4/3) + log (z i)) ≤
        (2*p/3+a)*log (X i i) + (2*p/3+b)*log (Y i i) + (2*p/3+c)*log (S i i) := by
    rw [← log_mul (by norm_num : (4/3:ℝ) ≠ 0) (ht i).ne']
    exact (scalar hx.diag_pos hy.diag_pos hs.diag_pos (ht i) sum norm ha.1 hb.1 hc.1).2
  have w := Finset.sum_le_sum (s:=Finset.univ) fun i _ => scalarRow i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at w
  rw [Finset.sum_sub_distrib] at hj
  have hv := hadamard (mix_pos h sum norm)
  have d := mul_le_mul_of_nonneg_left hj (show 0 ≤ p by linarith only [hp])
  have l := mul_le_mul_of_nonneg_left (hadamard hs) (sub_nonneg.mpr hc.2)
  dsimp only
  rw [log_diag hx, log_diag hy]
  unfold z V S Y X at w
  linarith only [w, d, l, hv]

/-- A weighted determinant theorem for the complete disk of normalized
projections, with no restriction on the off-diagonal covariance block. -/
theorem det_frame (h : (joint X Y C).PosDef)
    (sum : a+b+c = 1) (norm : a^2+b^2+c^2 ≤ 1) (hp : 7/2 ≤ p) :
    let S := total X Y C
    log (mix X Y S a b c).det +
        p * (log (joint X Y C).det + Fintype.card ι * log (4/3)) ≤
      (2*p/3+a) * log X.det + (2*p/3+b) * log Y.det + (2*p/3+c) * log S.det := by
  have hx : X.PosDef := h.submatrix Sum.inl_injective
  have hy : Y.PosDef := h.submatrix Sum.inr_injective
  obtain ⟨U,x,y,hu,e,f⟩ := align hx hy
  obtain ⟨hj,hdet⟩ := move_joint hu h
  rw [e,f] at hj
  have w := aligned hj sum norm hp
  dsimp only at w ⊢
  rw [← e, ← f, total_pull, mix_pull, log_pull (mix_pos h sum norm) hu,
    hdet, log_pull hx hu, log_pull hy hu, log_pull (sum_coordinates h).1 hu] at w
  linarith only [w, congrArg (· * log U.det) sum]

end FrameDet
end

namespace ProjectionLaw
open Matrix Real FrameDet FrameJensen

/-- The scalar direction (u,v) determines a boundary point of the disk. -/
theorem direction {u v q : ℝ} (hq : 0 < q) (e : q = u^2-u*v+v^2) :
    u*(u-v)/q + v*(v-u)/q + u*v/q = 1 ∧
    (u*(u-v)/q)^2 + (v*(v-u)/q)^2 + (u*v/q)^2 = 1 := by
  constructor <;> field_simp <;> rw [e] <;> ring

/-- Sharp weighted projection bound for arbitrary vector dimension. -/
theorem all_directions : (by
  classical
  exact
    ∀ (n : ℕ) (X Y C : Matrix (Fin n) (Fin n) ℝ),
      let J := Matrix.fromBlocks X C (Matrix.transpose C) Y
      J.PosDef →
      ∀ u v p : ℝ, let q := u^2 - u*v + v^2
      0 < q → 7/2 ≤ p →
      let S := X + Y + C + Matrix.transpose C
      let V := (u^2) • X + (v^2) • Y + (u*v) • (C + Matrix.transpose C)
      Real.log V.det + p * Real.log J.det ≤
        (2*p/3 + u*(u-v)/q) * Real.log X.det +
        (2*p/3 + v*(v-u)/q) * Real.log Y.det +
        (2*p/3 + u*v/q) * Real.log S.det +
        n * (Real.log q - p * Real.log (4/3))) := by
  intro n X Y C J h u v p q hq hp
  let a := u*(u-v)/q
  let b := v*(v-u)/q
  let c := u*v/q
  have hJ : (joint X Y C).PosDef := by
    simpa only [joint, conjTranspose_eq_transpose_of_trivial] using h
  obtain ⟨sum,norm⟩ := direction (u:=u) (v:=v) hq rfl
  have ht := det_frame hJ sum norm.le hp
  let S := total X Y C
  let V := mix X Y S a b c
  have hv : V.PosDef := mix_pos hJ sum norm.le
  have eq : (u^2) • X + (v^2) • Y + (u*v) • (C + Matrix.transpose C) = q • V := by
    ext i j
    simp only [V, mix, S, total, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      conjTranspose_apply, star_trivial, Matrix.transpose_apply, a, b, c]
    field_simp
    ring
  have hj' : J = joint X Y C := by simp only [J,joint,conjTranspose_eq_transpose_of_trivial]
  have hs' : X+Y+C+Matrix.transpose C = S := by
    simp only [S,total,conjTranspose_eq_transpose_of_trivial]
  dsimp only
  rw [eq, hj', hs', det_smul, log_mul (pow_pos hq _).ne' hv.det_pos.ne',
    log_pow, Fintype.card_fin]
  dsimp only [V, S, a, b, c] at *
  rw [Fintype.card_fin] at ht
  linarith only [ht]

end ProjectionLaw

theorem Conjectures.OptimizationConstants.GaussianProjections : (by
  classical
  exact
    ∀ (n : ℕ) (X Y C : Matrix (Fin n) (Fin n) ℝ),
      let J := Matrix.fromBlocks X C (Matrix.transpose C) Y
      J.PosDef →
      ∀ u v p : ℝ, let q := u^2 - u*v + v^2
      0 < q → 7/2 ≤ p →
      let S := X + Y + C + Matrix.transpose C
      let V := (u^2) • X + (v^2) • Y + (u*v) • (C + Matrix.transpose C)
      Real.log V.det + p * Real.log J.det ≤
        (2*p/3 + u*(u-v)/q) * Real.log X.det +
        (2*p/3 + v*(v-u)/q) * Real.log Y.det +
        (2*p/3 + u*v/q) * Real.log S.det +
        n * (Real.log q - p * Real.log (4/3))) :=
  ProjectionLaw.all_directions
