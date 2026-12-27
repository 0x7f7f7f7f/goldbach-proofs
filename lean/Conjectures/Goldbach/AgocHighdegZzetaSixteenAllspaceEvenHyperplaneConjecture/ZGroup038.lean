import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup032
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup037

-- SPDX-License-Identifier: Apache-2.0

section
-- GramForm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {P : Matrix E E ℂ} {a b t R δ : ℝ} {X Y : V × E → ℝ}

def byRow (h : V × E → ℂ) (v : V) (i : E) := h (v,i)

def along (P : Matrix E E ℂ) (h : V × E → ℂ) (u : V × E) :=
  (P *ᵥ byRow h u.1) u.2

def across (H : Matrix V V ℂ) (g : V × E → ℂ) (u : V × E) :=
  (H *ᵥ byCol g u.2) u.1

def liftCol (H : Matrix V V ℂ) (X : V × E → ℝ) (g : V × E → ℂ) (u : V × E) :=
  (X u : ℂ) * across H g u

lemma colTerm_eq (P : Matrix E E ℂ) (H : Matrix V V ℂ) (X : V × E → ℝ)
    (g : V × E → ℂ) (i j : E) :
    colTerm P H X g i j =
      ∑ v, star (liftCol H X g (v,i)) * (P i j * liftCol H X g (v,j)) := by
  rw [colTerm,pinch,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  simp only [diagX,dotProduct,Pi.star_apply,Matrix.mulVec_diagonal,colProd,
    Complex.ofReal_mul,liftCol,across,star_mul',Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma sqVol_star (h : E → ℂ) : (sqVol h : ℂ) = star h ⬝ᵥ h := by
  simp only [sqVol,dotProduct,Complex.ofReal_sum,Pi.star_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rfl

lemma sqVol_mat (hp : Compression P a) (h : E → ℂ) :
    (sqVol (P *ᵥ h) : ℂ) = ∑ i, ∑ j, star (h i) * (P i j * h j) := by
  rw [sqVol_star,Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,hp.same]
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]

lemma row_total (h : V × E → ℂ) : sqVol h = ∑ v, sqVol (byRow h v) := by
  simp only [sqVol,byRow,Fintype.sum_prod_type]

lemma gram_value (hp : Compression P a) (H : Matrix V V ℂ) (X : V × E → ℝ)
    (g : V × E → ℂ) :
    (sqVol (along P (liftCol H X g)) : ℂ) = ∑ i, ∑ j, colTerm P H X g i j := by
  rw [row_total,Complex.ofReal_sum]
  have he (v : V) : byRow (along P (liftCol H X g)) v = P *ᵥ byRow (liftCol H X g) v := rfl
  simp only [he,sqVol_mat hp,colTerm_eq,byRow]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram_bound (hp : Compression P a) (hh : Compression H b)
    (hr : 0 ≤ R) (hy : ∀ u, |Y u| ≤ R)
    (h : ∀ i j, ‖pinch H (entry X Y i j)‖ ≤ t) (g : V × E → ℂ) :
    sqVol (along P (liftCol H X g)) ≤ (Fintype.card E * t + a*R) * sqVol g := by
  have hd := total_cost hp hh hr hy h g
  rw [← gram_value hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqVol_nonneg _)] at hd
  exact hd

end
end Sixteen.Front.Project

end

section
-- CrossForm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {P : Matrix E E ℂ} {a b t R δ : ℝ} {X Y : V × E → ℝ}

lemma along_move (hp : Compression P a) (h f : V × E → ℂ) :
    star (along P h) ⬝ᵥ f = star h ⬝ᵥ along P f := by
  have he (v : V) : star (P *ᵥ byRow h v) ⬝ᵥ byRow f v =
      star (byRow h v) ⬝ᵥ (P *ᵥ byRow f v) := by
    rw [Matrix.star_mulVec,hp.star,Matrix.dotProduct_mulVec]
  simp only [dotProduct,Fintype.sum_prod_type]
  exact sum_congr rfl fun v _ => he v

lemma dot_cost (h f : V → ℂ) :
    ‖star h ⬝ᵥ f‖^2 ≤ sqVol h * sqVol f := by
  rw [dotProduct]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [norm_mul,Pi.star_apply,norm_star]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

lemma dot_scaled (h f g : V → ℂ) (hd : 0 ≤ δ) (he : sqVol f ≤ δ^2 * sqVol g) :
    ‖star h ⬝ᵥ f‖ ≤ δ / 2 * (sqVol h + sqVol g) := by
  have hh := sqVol_nonneg h
  have hg := sqVol_nonneg g
  refine le_of_sq_le_sq ((dot_cost h f).trans
    ((mul_le_mul_of_nonneg_left he hh).trans ?_)) (by positivity)
  nlinarith only [mul_nonneg (sq_nonneg δ) (sq_nonneg (sqVol h - sqVol g))]

def CrossBound (P : Matrix E E ℂ) (H : Matrix V V ℂ) (X : V × E → ℝ) (δ : ℝ) :=
  ∀ h g : V × E → ℂ,
    ‖∑ u, star (along P h u) * ((X u:ℂ) * across H g u)‖ ≤
      δ / 2 * (sqVol h + sqVol g)

theorem cross_bound (hp : Compression P a) (hh : Compression H b)
    (hr : 0 ≤ R) (hy : ∀ u, |Y u| ≤ R)
    (h : ∀ i j, ‖pinch H (entry X Y i j)‖ ≤ t) (hd : 0 ≤ δ)
    (hc : (Fintype.card E:ℝ)*t + a*R ≤ δ^2) : CrossBound P H X δ := by
  intro f g
  change ‖star (along P f) ⬝ᵥ liftCol H X g‖ ≤ _
  rw [along_move hp]
  exact dot_scaled _ _ _ hd ((gram_bound hp hh hr hy h g).trans
    (mul_le_mul_of_nonneg_right hc (sqVol_nonneg _)))

end
end Sixteen.Front.Project

end

section
-- CrossTail
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve WedgeWalk
variable {E : Type*} [Fintype E] [DecidableEq E] {A J : Row} {g : Row → ℝ}
  {D k n s : ℕ} {L r ε m : ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
variable {F : Ideal O → Type*} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : (V × E) → ∀ P, F P}
variable {Ω : Type*} {S : Finset Ω} {w : Ω → ℝ} {a : Ω → ∀ P, F P}
variable {P : Matrix E E ℂ} {u t δ : ℝ}

lemma placeY_abs (hs : RangeInfo A L) (hg : Centered A D L g)
    (x : Ω) (v : V × E) : |placeY J A g a y x v| ≤ L^67 := by
  rw [placeY,abs_mul,abs_of_nonneg (variance_nn hs.prime _)]
  refine (mul_le_of_le_one_left (variance_nn hs.prime g) ?_).trans hg.price
  rw [unitAvoids,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by split <;> norm_num)

def crossFails (P : Matrix E E ℂ) (H : Matrix V V ℂ) (A J : Row) (g : Row → ℝ)
    (a : Ω → ∀ P, F P) (y : (V × E) → ∀ P, F P) (δ : ℝ) (x : Ω) : Prop :=
  ¬ CrossBound P H (placeX J A g a y x) δ

lemma fail_tail (hs : RangeInfo A L) (hg : Centered A D L g)
    (hp : Compression P u) (hh : Compression H r)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2)
    (x : Ω) (hx : crossFails P H A J g a y δ x) (n : ℕ) :
    t^n ≤ ∑ i, ∑ j, ‖pinch H (sampler A J g a y i j x)‖^n := by
  have hv : ¬ ∀ i j, ‖pinch H (sampler A J g a y i j x)‖ ≤ t := by
    have hL : 0 ≤ L := by linarith [hs.two]
    exact fun hb => hx (cross_bound hp hh (by positivity) (placeY_abs hs hg x) hb hd hc)
  push Not at hv
  obtain ⟨i,j,h⟩ := hv
  refine (pow_le_pow_left₀ ht h.le n).trans ?_
  refine le_trans ?_ (single_le_sum
    (f:=fun i => ∑ j, ‖pinch H (sampler A J g a y i j x)‖^n)
    (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ i))
  exact single_le_sum (f:=fun j => ‖pinch H (sampler A J g a y i j x)‖^n)
    (fun _ _ => by positivity) (mem_univ j)

theorem Sample.tail [Nonempty V] {q : ℕ} (hq : 1 ≤ q) (h : Sample A J D (2*(s+1)) k L ε m S w a y)
    (hg : Centered A D L g) (hp : Compression P u) (hh : Compression H r)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2) :
    (∑ x ∈ S.filter (crossFails P H A J g a y δ), w x) * t^(2*(s+1)) ≤
      (Fintype.card E:ℝ)^2 * momentPrice (Fintype.card V) r L s k q ε m := by
  let f (x : Ω) (i j : E) := w x * ‖pinch H (sampler A J g a y i j x)‖^(2*(s+1))
  have hf (x : Ω) (hx : x ∈ S) (i j : E) : 0 ≤ f x i j :=
    mul_nonneg (h.nn x hx) (by positivity)
  rw [Finset.sum_mul]
  refine le_trans (b:=∑ x ∈ S, ∑ i, ∑ j, f x i j) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (crossFails P H A J g a y δ) S)
      (fun x hx _ => sum_nonneg fun i _ => sum_nonneg fun j _ => hf x hx i j))
    exact sum_le_sum fun x hx => by
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      simpa only [f,Finset.mul_sum] using mul_le_mul_of_nonneg_left
        (fail_tail h.large hg hp hh hd ht hc x hx' (2*(s+1))) (h.nn x hx)
  rw [sum_comm]
  have he : (Fintype.card E:ℝ)^2 * momentPrice (Fintype.card V) r L s k q ε m =
      ∑ _ : E, ∑ _ : E, momentPrice (Fintype.card V) r L s k q ε m := by
    simp [sq,mul_assoc]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => h.moment hq hh hg i j

end
end Sixteen.Front.Project

end

section
-- MaskForm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V : Type} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  {r ε d a b : ℝ} {s : Finset (AddChar V ℂ)}

def mask (s : Finset (AddChar V ℂ)) : Matrix V V ℂ :=
  Matrix.of fun x y => 𝔼 ξ, if ξ ∈ s then ξ (y-x) else 0

def slice (s : Finset (AddChar V ℂ)) (f : V → ℂ) (ξ : AddChar V ℂ) : ℂ :=
  if ξ ∈ s then fiberFourier f ξ else 0

lemma mask_apply (s : Finset (AddChar V ℂ)) (x y : V) :
    mask s x y = 𝔼 ξ, if ξ ∈ s then ξ (y-x) else 0 := rfl

lemma mask_mul (s : Finset (AddChar V ℂ)) (f : V → ℂ) :
    mask s *ᵥ f = wedgeInv (slice s f) := by
  funext x
  rw [Matrix.mulVec,dotProduct,wedgeInv]
  simp only [mask_apply,expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun ξ _ => ?_
  by_cases h : ξ ∈ s
  · simp only [slice,h,ite_true,fiberFourier,Finset.sum_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp [slice,h]

lemma mask_fourier (s : Finset (AddChar V ℂ)) (f : V → ℂ) (ξ : AddChar V ℂ) :
    fiberFourier (mask s *ᵥ f) ξ = slice s f ξ := by
  rw [mask_mul,wedge_fourier_inv]

lemma mask_star (s : Finset (AddChar V ℂ)) : (mask s)ᴴ = mask s := by
  ext i j : 1
  rw [Matrix.conjTranspose_apply,mask_apply,mask_apply,Complex.star_def,map_expect]
  refine expect_congr rfl fun ξ _ => ?_
  split
  · rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,neg_sub]
  · exact map_zero _

lemma mask_idem (s : Finset (AddChar V ℂ)) : mask s * mask s = mask s := by
  apply Matrix.ext
  intro i j
  have hf : mask s *ᵥ (mask s *ᵥ fun v => if v=j then 1 else 0) =
      mask s *ᵥ fun v => if v=j then 1 else 0 := by
    rw [mask_mul,mask_mul]
    congr 1
    funext ξ
    by_cases h : ξ ∈ s <;> simp [slice,wedge_fourier_inv,h]
  rw [Matrix.mulVec_mulVec] at hf
  simpa [Matrix.mulVec,dotProduct] using congrFun hf i

lemma mask_diag (s : Finset (AddChar V ℂ)) (x : V) :
    (mask s x x).re = (s.card:ℝ) / Fintype.card (AddChar V ℂ) := by
  rw [mask_apply,Complex.re_expect,Fintype.expect_eq_sum_div_card]
  simp [apply_ite Complex.re,← sum_filter]

lemma mask_compress [DecidableEq V] (hr : 0 < r)
    (hs : (s.card : ℝ) ≤ r * Fintype.card (AddChar V ℂ)) : Compression (mask s) r := by
  refine ⟨hr,fun x => ?_,by rw [mask_star,mask_idem],mask_idem s⟩
  rw [breadth,mask_star,mask_idem,mask_diag]
  exact (div_le_iff₀ (by positivity)).mpr hs

end
end Sixteen.Front.Project

end

section
-- ShiftForm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V : Type} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  {r ε d a b : ℝ} {s : Finset (AddChar V ℂ)}

lemma shift_fourier (f : V → ℂ) (a : V) (c : ℂ) (ξ : AddChar V ℂ) :
    fiberFourier (fun v => f (v+a) - c*f v) ξ =
    (ξ (-a) - c) * fiberFourier f ξ := by
  simp only [fiberFourier,sub_mul,sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.addRight a) (fun v => ξ (-a) * (f v * ξ v))]
    refine sum_congr rfl fun v _ => ?_
    simp only [Equiv.coe_addRight,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv]
    have hn : ξ a ≠ 0 := norm_pos_iff.mp (by rw [AddChar.norm_apply]; exact zero_lt_one)
    field_simp
  simp only [Finset.mul_sum,mul_assoc]

lemma defect_eq (f : V → ℂ) (a : V) (c : ℂ) :
    (𝔼 ξ : AddChar V ℂ, ‖ξ (-a) - c‖^2 * ‖fiberFourier f ξ‖^2) =
      ∑ v, ‖f (v+a)-c*f v‖^2 := by
  rw [← fiber_fourier_parseval (fun v => f (v+a) - c*f v)]
  simp only [shift_fourier,norm_mul,mul_pow]

lemma approx_error (s : Finset (AddChar V ℂ)) (f : V → ℂ) :
    sqVol (f - mask s *ᵥ f) =
      𝔼 ξ, if ξ ∈ s then 0 else ‖fiberFourier f ξ‖^2 := by
  rw [sqVol,← fiber_fourier_parseval]
  refine expect_congr rfl fun ξ _ => ?_
  have he : fiberFourier (f - mask s *ᵥ f) ξ = fiberFourier f ξ - slice s f ξ := by
    rw [← mask_fourier]
    simp only [fiberFourier,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [he]
  by_cases h : ξ ∈ s <;> simp [slice,h]

lemma mask_cost (s : Finset (AddChar V ℂ)) (f : V → ℂ) :
    sqVol (mask s *ᵥ f) ≤ sqVol f := by
  unfold sqVol
  rw [← fiber_fourier_parseval,← fiber_fourier_parseval f]
  refine expect_le_expect fun ξ _ => ?_
  rw [mask_fourier,slice]
  split
  · exact le_rfl
  · simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity

lemma expect_sq {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

end
end Sixteen.Front.Project

end

section
-- WaveForm
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V : Type} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  {r ε d a b : ℝ} {s : Finset (AddChar V ℂ)}
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {K : J → I → V} {c : J → I → ℂ} {f : V → ℂ}

lemma gap_sq (p : J → I → ℝ) (hd : 0 ≤ d) (h : d ≤ 𝔼 i, 𝔼 u, p i u) :
    d^2 ≤ 𝔼 i, 𝔼 u, p i u ^ 2 :=
  (pow_le_pow_left₀ hd h 2).trans ((expect_sq _).trans
    (expect_le_expect fun i _ => expect_sq (p i)))

lemma loss_mask (hd : 0 ≤ d)
    (h : ∀ ξ ∉ s, d ≤ 𝔼 i, 𝔼 u, ‖ξ (-K i u) - c i u‖)
    (hf : ∀ i u, (∑ v, ‖f (v+K i u) - c i u*f v‖^2) ≤ ε) :
    d^2 * sqVol (f - mask s *ᵥ f) ≤ ε := by
  rw [approx_error,mul_expect]
  refine le_trans (b:=𝔼 ξ : AddChar V ℂ, 𝔼 i, 𝔼 u,
    ‖ξ (-K i u) - c i u‖^2 * ‖fiberFourier f ξ‖^2) ?_ ?_
  · refine expect_le_expect fun ξ _ => ?_
    by_cases hx : ξ ∈ s
    · rw [ite_eq_left hx,mul_zero]
      exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by positivity
    rw [ite_eq_right hx]
    simp only [← expect_mul]
    exact mul_le_mul_of_nonneg_right
      (gap_sq (fun i u => ‖ξ (-K i u) - c i u‖) hd (h ξ hx)) (sq_nonneg _)
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun u _ => ?_
  rw [defect_eq]
  exact hf i u

def step (U : Batch) (φ : O →+ V) (z : O) (i : Fin 8) (u : U.I) :=
  φ (z * direction i * (U.raw u - 1))

lemma intensity_gap (U : Batch) (φ : O →+ V) (z : O) (ξ : AddChar V ℂ)
    (ψ : O →+ G) (w : O) (χ : AddChar G ℂ) :
    U.intensity ψ w χ - U.intensity φ z ξ ≤ 𝔼 i, 𝔼 u,
      ‖ξ (-step U φ z i u) - χ (-step U ψ w i u)‖ := by
  rw [Batch.intensity,Batch.intensity,score,score,← expect_sub_distrib]
  refine expect_le_expect fun i _ => ?_
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  refine expect_le_expect fun u _ => ?_
  rw [AddChar.map_neg_eq_inv,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,
    AddChar.inv_apply_eq_conj,← map_sub,RCLike.norm_conj,norm_sub_rev]
  exact le_rfl

lemma loss_intensity (U : Batch) (φ : O →+ V) (z : O)
    (ψ : O →+ G) (w : O) (χ : AddChar G ℂ) (hd : 0 ≤ d)
    (h : a+d ≤ U.intensity ψ w χ)
    (hf : ∀ i u, (∑ v, ‖f (v+step U φ z i u) - χ (-step U ψ w i u)*f v‖^2) ≤ ε) :
    d^2 * sqVol (f - mask (spectrum U.u a φ z) *ᵥ f) ≤ ε := by
  refine loss_mask hd ?_ hf
  intro ξ hξ
  have hn : U.intensity φ z ξ < a :=
    lt_of_not_ge fun h => hξ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact le_trans (by linarith) (intensity_gap U φ z ξ ψ w χ)

end
end Sixteen.Front.Project

end

section
-- GridLifts
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold
variable {G : Type} [AddCommGroup G] [Fintype G] {n B : ℕ} [Fintype (Γ n)]
  {b a d ε : ℝ} {r z y : O} {φ : O →+ G}

lemma torus_card (n : ℕ) [Fintype (Γ n)] : Fintype.card (Γ n) = n^8 := by
  rw [← principal_grid_norm,Ideal.absNorm_apply,Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card]

lemma torus_pos (n : ℕ) [Fintype (Γ n)] : 0 < n := by
  have h := Fintype.card_pos (α:=Γ n)
  rw [torus_card] at h
  by_contra! hx
  simp [Nat.eq_zero_of_le_zero hx] at h

lemma strict_inj (n : ℕ) : Set.InjOn (gridMap n) (↑(cubeBase n):Set O) := by
  intro x hx y hy he
  refine gridMap_eq_of_ht ?_ he
  have hn := (cube_mem n _).mp hx (Classical.arbitrary _)
  have hp : 0 < n := by omega
  have h : ht (x-y) ≤ ((n-1:ℕ):ℝ) := by
    rw [ht_le_iff (by positivity)]
    intro i
    have h₁ := (cube_mem n _).mp hx i
    have h₂ := (cube_mem n _).mp hy i
    rw [coord_sub]
    exact_mod_cast (show |coord x i - coord y i| ≤ ((n-1:ℕ):ℤ) from abs_le.mpr (by omega))
  exact h.trans_lt (by exact_mod_cast (show n-1 < n by omega))

lemma torus_cover (n : ℕ) [Fintype (Γ n)] : (cubeBase n).image (gridMap n) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (strict_inj n),cube_card,torus_card]

lemma torus_lift (v : Γ n) : ∃ x ∈ cubeBase n, gridMap n x = v :=
  mem_image.mp (by rw [torus_cover]; exact mem_univ v : v ∈ (cubeBase n).image (gridMap n))

def lift (v : Γ n) : O := (torus_lift v).choose

lemma lift_mem (v : Γ n) : lift v ∈ cubeBase n := (torus_lift v).choose_spec.1

lemma lift_eq (v : Γ n) : gridMap n (lift v) = v := (torus_lift v).choose_spec.2

lemma lift_grid {x : O} (hx : x ∈ cubeBase n) : lift (gridMap n x) = x :=
  strict_inj n (lift_mem _) hx (lift_eq _)

lemma lift_inj (n : ℕ) [Fintype (Γ n)] : Function.Injective (lift (n:=n)) :=
  Function.LeftInverse.injective (g:=gridMap n) lift_eq

lemma torus_sum (f : Γ n → ℝ) : ∑ v, f v = ∑ x ∈ cubeBase n, f (gridMap n x) := by
  rw [← torus_cover n, sum_image (strict_inj n)]

end
end Sixteen.Front.Project

end

section
-- GridError
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold
variable {G : Type} [AddCommGroup G] [Fintype G] {n B : ℕ} [Fintype (Γ n)]
  {b a d ε : ℝ} {r z y : O} {φ : O →+ G}

lemma omission (hr : ht r ≤ B) (f : Γ n → ℝ) (hf : ∀ v, |f v| ≤ 4)
    (h : ∀ v, lift (v+gridMap n r) = lift v + r → f v = 0) :
    (∑ v, f v) ≤ Fintype.card (Γ n) * (64 * B / n) := by
  let e := (Equiv.addRight (cubeBias B)).toEmbedding
  have he : (cubeBase (n-2*B)).map e ⊆ cubeBase n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (cube_overlap hr hx).1
  have ho := sum_omitted _ _ (fun x => f (gridMap n x)) (fun _ => hf _) he
  have hz : (∑ x ∈ (cubeBase (n-2*B)).map e, f (gridMap n x)) = 0 := by
    rw [sum_map]
    refine sum_eq_zero fun x hx => h _ ?_
    have hm := cube_overlap hr hx
    rw [show e x = x + cubeBias B from rfl]
    rw [← map_add,lift_grid hm.2,lift_grid hm.1]
  rw [hz,sub_zero,card_map,cube_card,cube_card,Nat.cast_pow,Nat.cast_pow,← torus_sum] at ho
  have hn := torus_pos n
  have hc := cubeLoss_le n B hn
  rw [cubeLoss,div_le_iff₀ (by positivity)] at hc
  rw [torus_card,Nat.cast_pow]
  refine ((le_abs_self _).trans ho).trans ?_
  convert mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> ring

def localChar (φ : O →+ G) (z : O) (χ : AddChar G ℂ) (v : Γ n) :=
  χ (-φ (z * lift v))

lemma local_defect (hr : ht r ≤ B) (φ : O →+ G) (z : O) (χ : AddChar G ℂ) :
    (∑ v : Γ n, ‖localChar φ z χ (v+gridMap n r) -
      χ (-φ (z*r))*localChar φ z χ v‖^2) ≤ Fintype.card (Γ n) * (64*B/n) := by
  refine omission hr _ ?_ ?_
  · intro v
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    norm_num [localChar,norm_mul,AddChar.norm_apply]
  intro v hv
  simp only [localChar,hv,mul_add,map_add,neg_add_rev,AddChar.map_add_eq_mul,
    sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]


def sizeFits (U : Batch) (r : O) (B : ℕ) : Prop :=
  ∀ i u, ht (r * direction i * (U.raw u - 1)) ≤ B

def frame (n : ℕ) [Fintype (Γ n)] (U : Batch) (r : O) (a : ℝ) :=
  mask (spectrum U.u a (gridMap n) r)

lemma local_mask {U : Batch} (hr : sizeFits U r B) (hd : 0 < d)
    {χ : AddChar G ℂ} (h : a+d ≤ U.intensity φ (z*r) χ) :
    sqVol (localChar φ z χ - frame n U r a *ᵥ localChar φ z χ) ≤
    Fintype.card (Γ n) * (64*B/n/d^2) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (d^2)]
  refine loss_intensity U (gridMap n) r φ (z*r) χ hd.le h ?_
  intro i u
  simpa only [step,mul_assoc] using local_defect (n:=n) (hr i u) φ z χ

end
end Sixteen.Front.Project

end

section
-- Slide
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V E : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Fintype E]
  {α : V → G} {β : E → G} {M : Matrix V V ℂ} {P : Matrix E E ℂ}
  {f g : G → ℂ} {R δ ε η : ℝ}

def slide (α : V → G) (f : G → ℂ) (x : G) (v : V) := f (x+α v)
def phasor (α : V → G) (ξ : AddChar G ℂ) (v : V) := ξ (-α v)
def spill (M : Matrix V V ℂ) (h : V → ℂ) := h - M *ᵥ h

lemma slide_fourier (α : V → G) (f : G → ℂ) (v : V) (ξ : AddChar G ℂ) :
    fiberFourier (fun x => slide α f x v) ξ = phasor α ξ v * fiberFourier f ξ := by
  simpa only [slide,phasor,zero_mul,sub_zero] using shift_fourier f (α v) 0 ξ

lemma linear_fourier (h : G → V → ℂ) (M : Matrix V V ℂ) (v : V) (ξ : AddChar G ℂ) :
    fiberFourier (fun x => (M *ᵥ h x) v) ξ =
      (M *ᵥ fun u => fiberFourier (fun x => h x u) ξ) v := by
  simp only [fiberFourier,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

lemma spill_fourier (M : Matrix V V ℂ) (α : V → G) (f : G → ℂ)
    (v : V) (ξ : AddChar G ℂ) :
    fiberFourier (fun x => spill M (slide α f x) v) ξ =
      spill M (phasor α ξ) v * fiberFourier f ξ := by
  have sub (p q : G → ℂ) : fiberFourier (fun x => p x - q x) ξ =
      fiberFourier p ξ - fiberFourier q ξ := by
    simp [fiberFourier,sub_mul,sum_sub_distrib]
  simp only [spill,Pi.sub_apply,sub,linear_fourier,slide_fourier]
  simp only [sub_mul,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

lemma slide_energy (M : Matrix V V ℂ) (α : V → G) (f : G → ℂ) :
    ∑ x, sqVol (spill M (slide α f x)) =
      𝔼 ξ, sqVol (spill M (phasor α ξ)) * ‖fiberFourier f ξ‖^2 := by
  unfold sqVol
  rw [sum_comm]
  simp only [Finset.sum_mul]
  rw [expect_sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← fiber_fourier_parseval (fun x => spill M (slide α f x) v)]
  simp only [spill_fourier,norm_mul,mul_pow]

def Captures (M : Matrix V V ℂ) (α : V → G) (f : G → ℂ) (ε : ℝ) : Prop :=
  ∑ x, sqVol (spill M (slide α f x)) ≤ Fintype.card V * ε * sqVol f

lemma captures_of_freq (h : ∀ ξ, fiberFourier f ξ ≠ 0 →
    sqVol (spill M (phasor α ξ)) ≤ Fintype.card V * ε) : Captures M α f ε := by
  rw [Captures,slide_energy,sqVol,← fiber_fourier_parseval,mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  by_cases hx : fiberFourier f ξ = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (h ξ hx) (sq_nonneg _)

end
end Sixteen.Front.Project

end

section
-- FrameCapture
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V E : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Fintype E]
  {α : V → G} {β : E → G} {M : Matrix V V ℂ} {P : Matrix E E ℂ}
  {f g : G → ℂ} {R δ ε η : ℝ}
variable {n B : ℕ} [Fintype (Γ n)] {U : Batch} {r z : O} {φ : O →+ G} {a d : ℝ}

def axis (φ : O →+ G) (z : O) (v : Γ n) := φ (z * lift v)


def Weak (f : G → ℂ) (U : Batch) (φ : O →+ G) (z : O) (a ε : ℝ) : Prop :=
  (𝔼 ξ, if U.intensity φ z ξ < a then ‖fiberFourier f ξ‖^2 else 0) ≤ ε

lemma spill_le (s : Finset (AddChar (Γ n) ℂ)) (f : Γ n → ℂ) :
    sqVol (spill (mask s) f) ≤ sqVol f := by
  rw [spill,approx_error,sqVol,← fiber_fourier_parseval]
  refine expect_le_expect fun ξ _ => ?_
  split <;> simp [sq_nonneg]

lemma phasor_vol (α : V → G) (ξ : AddChar G ℂ) :
    sqVol (phasor α ξ) = Fintype.card V := by
  simp [phasor,sqVol,AddChar.norm_apply]

def Captured (M : Matrix V V ℂ) (α : V → G) (f : G → ℂ) (ε R : ℝ) : Prop :=
  ∑ x, sqVol (spill M (slide α f x)) ≤ Fintype.card V * (ε * sqVol f + R)

lemma frame_capture (hr : sizeFits U r B) (hd : 0 < d) (h : Weak f U φ (z*r) (a+d) R) :
    Captured (frame n U r a) (axis φ z) f (64*B/n/d^2) R := by
  let e : ℝ := 64*B/n/d^2
  have he : 0 ≤ e := by unfold e; positivity
  unfold Captured
  rw [slide_energy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right h
    (e * sqVol f)) (Nat.cast_nonneg (Fintype.card (Γ n))))
  rw [show sqVol f = _ from (fiber_fourier_parseval f).symm, mul_expect,← expect_add_distrib,mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  by_cases hξ : U.intensity φ (z*r) ξ < a+d
  · rw [ite_eq_left hξ]
    have hs : sqVol (spill (frame n U r a) (phasor (axis φ z) ξ)) ≤ Fintype.card (Γ n) :=
      (spill_le _ _).trans_eq (phasor_vol _ _)
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [ite_eq_right hξ,add_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (local_mask hr hd (le_of_not_gt hξ)) (sq_nonneg _)

end
end Sixteen.Front.Project

end

section
-- Sheet
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V E : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Fintype E]
  {α : V → G} {β : E → G} {M : Matrix V V ℂ} {P : Matrix E E ℂ}
  {f g : G → ℂ} {R δ ε η : ℝ}

def sheet (α : V → G) (β : E → G) (f : G → ℂ) (x : G) (u : V × E) :=
  f (x+α u.1+β u.2)

lemma sheet_total (α : V → G) (β : E → G) (f : G → ℂ) :
    ∑ x, sqVol (sheet α β f x) = Fintype.card (V×E) * sqVol f := by
  unfold sqVol
  rw [sum_comm]
  have h (u : V × E) : ∑ x, ‖sheet α β f x u‖^2 = ∑ x, ‖f x‖^2 := by
    simp only [sheet,add_assoc]
    exact Equiv.sum_comp (Equiv.addRight _) (fun x => ‖f x‖^2)
  simp [h]

lemma sheet_rows (α : V → G) (β : E → G) (f : G → ℂ)
    (x : G) (v : V) : byRow (sheet α β f x) v = slide β f (x+α v) := rfl

lemma sheet_cols (α : V → G) (β : E → G) (f : G → ℂ)
    (x : G) (i : E) : byCol (sheet α β f x) i = slide α f (x+β i) := by
  funext v
  simp only [byCol,sheet,slide,add_right_comm]

lemma Captured.horizontal (h : Captured P β f ε R) (α : V → G) :
    (∑ x, sqVol (sheet α β f x - along P (sheet α β f x))) ≤
      Fintype.card (V×E) * (ε*sqVol f + R) := by
  have hv (x : G) (v : V) :
      byRow (sheet α β f x - along P (sheet α β f x)) v = spill P (slide β f (x+α v)) := rfl
  simp only [row_total,hv]
  rw [sum_comm, Fintype.card_prod,Nat.cast_mul,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun v _ => (Equiv.sum_comp (Equiv.addRight (α v))
    (fun x => sqVol (spill P (slide β f x)))).trans_le h

lemma Captured.vertical (h : Captured M α g ε R) (β : E → G) :
    (∑ x, sqVol (sheet α β g x - across M (sheet α β g x))) ≤
      Fintype.card (V×E) * (ε*sqVol g + R) := by
  have hv (x : G) (i : E) :
      byCol (sheet α β g x - across M (sheet α β g x)) i = spill M (slide α g (x+β i)) := by
    change spill M (byCol (sheet α β g x) i) = _
    rw [sheet_cols]
  simp only [← col_total,hv]
  rw [sum_comm,Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card V:ℝ),
    mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun i _ => (Equiv.sum_comp (Equiv.addRight (β i))
    (fun x => sqVol (spill M (slide α g x)))).trans_le h

end
end Sixteen.Front.Project

end

section
-- Pairing
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V E : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Fintype E]
  {α : V → G} {β : E → G} {M : Matrix V V ℂ} {P : Matrix E E ℂ}
  {f g : G → ℂ} {R δ ε η : ℝ}
variable {A : Type} [Fintype A] {X : A → ℝ} {h k : A → ℂ} {C D a : ℝ}

def form (X : A → ℝ) (h k : A → ℂ) :=
  ∑ v, star (h v) * ((X v:ℂ) * k v)

def Bounded (h : A → ℂ) (D : ℝ) := ∀ v, ‖h v‖ ≤ D

lemma form_trivial (hx : ∀ v, |X v| ≤ R) (hh : Bounded h D) (hk : Bounded k C) :
    ‖form X h k‖ ≤ Fintype.card A * (D * (R*C)) := by
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  rw [norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hh v)
    (mul_le_mul (hx v) (hk v) (norm_nonneg _) ((abs_nonneg _).trans (hx v)))
    (by positivity) ((norm_nonneg _).trans (hh v))

lemma form_price (h k : A → ℂ) (hx : ∀ v, |X v| ≤ R) (hc : 0 ≤ C) (hd : 0 < D)
    (hp : R^2 ≤ C*D) : ‖form X h k‖ ≤ C*sqVol h + D*sqVol k := by
  rw [sqVol,sqVol,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  rw [norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hx v) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (sq_nonneg _)) (sq_nonneg _)).trans ?_
  nlinarith only [sq_nonneg (C*‖h v‖^2),sq_nonneg (D*‖k v‖^2),
    mul_nonneg (mul_nonneg hc hd.le) (mul_nonneg (sq_nonneg ‖h v‖) (sq_nonneg ‖k v‖))]

lemma form_swap (X : A → ℝ) (h k : A → ℂ) : ‖form X h k‖ = ‖form X k h‖ := by
  rw [← norm_star (form X h k)]
  congr 1
  rw [form,star_sum]
  exact sum_congr rfl fun v _ => by
    simp [Complex.star_def]
    ring

lemma form_split (X : A → ℝ) (h k f g : A → ℂ) :
    form X h k = form X f g + form X (h-f) k + form X f (k-g) := by
  simp only [form,← sum_add_distrib,Pi.sub_apply,star_sub]
  exact sum_congr rfl fun _ _ => by ring

lemma along_contract [DecidableEq E] (hp : Compression P a) (h : V × E → ℂ) :
    sqVol (along P h) ≤ sqVol h := by
  rw [row_total,row_total h]
  refine sum_le_sum fun v _ => ?_
  let g : EuclideanSpace ℂ E := (EuclideanSpace.equiv _ _).symm (byRow h v)
  let l : EuclideanSpace ℂ E := (EuclideanSpace.equiv _ _).symm (P *ᵥ g)
  have hb : ‖l‖ ≤ ‖g‖ := (P.l2_opNorm_mulVec g).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp.norm)
  have he := pow_le_pow_left₀ (norm_nonneg l) hb 2
  rw [l.norm_sq_eq,g.norm_sq_eq] at he
  exact he


theorem CrossBound.cost [DecidableEq E] {X : V × E → ℝ}
    (hc : CrossBound P M X δ) (hp : Compression P a) (hx : ∀ v, |X v| ≤ R)
    (hC : 0 ≤ C) (hD : 0 < D) (hr : R^2 ≤ C*D) (h k : V × E → ℂ) :
    ‖form X h k‖ ≤ (δ/2+D)*(sqVol h+sqVol k) +
      C*(sqVol (h-along P h)+sqVol (k-across M k)) := by
  have hm : ‖form X (along P h) (across M k)‖ ≤ δ/2*(sqVol h+sqVol k) := hc h k
  rw [form_split X h k (along P h) (across M k)]
  refine (norm_add_le _ _).trans ?_
  rw [form_swap X (along P h) (k-across M k)]
  refine (add_le_add (norm_add_le _ _)
    (form_price (k-across M k) (along P h) hx hC hD hr)).trans ?_
  linarith only [hm, form_price (h-along P h) k hx hC hD hr,
    mul_le_mul_of_nonneg_left (along_contract hp h) hD.le]

end
end Sixteen.Front.Project

end
