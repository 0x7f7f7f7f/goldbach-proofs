import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Step

noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {R : Type} [CommRing R] [IsDomain R] [CharZero R]

def dn (q : D.H) : D.T := D.op (D.sm q)

@[simp] lemma root_dn (q : D.H) : D.root (.inr (D.dn q)) = -D.e q := by simp [dn]

def rep (q : D.H) (t u : R) : D.Mat R :=
  D.x (D.dn q) t * D.x (D.sm q) (-u) * D.x (D.dn q) t

lemma dn_lower (law : D.Jacobi) (q : D.H) (t : R) : D.Lower (D.x (D.dn q) t) :=
  D.x_lower law _ (by simp) _

lemma rep_inv (q : D.H) (t u : R) : D.rep q t u * D.rep q (-t) (-u) = 1 := by
  unfold rep
  rw [neg_neg,← mul_assoc,← mul_assoc, mul_assoc _ (D.x (D.dn q) t),x_inv',mul_one,
    mul_assoc _ (D.x (D.sm q) (-u)),x_inv,mul_one,x_inv']

lemma rep_inv' (q : D.H) (t u : R) : D.rep q (-t) (-u) * D.rep q t u = 1 := by
  simpa only [neg_neg] using D.rep_inv q (-t) (-u)

omit [IsDomain R] [CharZero R] in
private lemma cart_formula (a b c d z t u : R) (h : t*u = 1) :
    a - c * (-z*t) - d * (z * (-u)) -
      (c + (b - c * (-2*t)) * (-u) - d * (-u)^2) * (-z*t) = a - z*b := by
  linear_combination -(z * (b + 2*c*t + d*u)) * h

lemma rep_flip (law : D.Jacobi) (q : D.H) {t u : R} (h : t * u = 1) :
    D.Flip q (D.rep q t u) := by
  refine ⟨D.pres_mul (D.pres_mul (D.x_pres law _ _) (D.x_pres law _ _))
    (D.x_pres law _ _),?_⟩
  intro p s
  have hc : ∀ i, D.cor (D.root (.inr (D.sm q))) i = if q = i then 1 else 0 :=
    fun i => by rw [root_sm,cor_e]
  unfold rep
  rw [mul_x_cart,mul_x_cart,show D.dn q = D.op (D.sm q) from rfl,
    D.mul_x_opp _ q (D.sm q) 1 hc,x_cart,x_cart,x_self]
  simp only [root_op,root_sm,w_neg,w_e,Int.cast_neg,Int.cast_ofNat,Int.cast_one ,one_mul]
  have ht (z : R) : (if s = Sum.inr (D.op (D.sm q)) then z else 0) =
      (if s = Sum.inr (D.op (D.sm q)) then 1 else 0) * z := by split <;> simp
  rw [ht (-↑(D.w (D.e q) p) * t),ht (-2 * t)]
  exact cart_formula _ _ _ _ _ _ _ h

lemma rep_slide (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1)
    (i : D.T) (z : R) : ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧
      ∃ w : R, D.rep q t u * D.x i z = D.x j w * D.rep q t u :=
  D.x_slide (D.rep_flip law q h) (D.rep_inv' q t u) i z

lemma rep_back (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1)
    (i : D.T) (z : R) : ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧
      ∃ w : R, D.x i z * D.rep q t u = D.rep q t u * D.x j w := by
  obtain ⟨j,hj,w,he⟩ := D.rep_slide law q (show (-t)*(-u) = 1 by rw [neg_mul_neg,h]) i z
  refine ⟨j,hj,w,?_⟩
  calc
    _ = D.rep q t u * (D.rep q (-t) (-u) * D.x i z) * D.rep q t u := by
      rw [← mul_assoc,rep_inv,one_mul]
    _ = _ := by rw [he,mul_assoc,mul_assoc,rep_inv',mul_one]

lemma rep_swap (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1) (z : R) :
    ∃ w, D.rep q t u * D.x (D.sm q) z = D.x (D.dn q) w * D.rep q t u := by
  obtain ⟨j,hj,w,he⟩ := D.rep_slide law q h (D.sm q) z
  have h' : j = D.dn q := D.root_inj (by rw [hj,root_sm,refl_e,root_dn])
  exact ⟨w,h' ▸ he⟩

lemma split_dn (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1) :
    ∃ v, D.x (D.dn q) t = D.x (D.sm q) v * D.rep q t u * D.x (D.sm q) u := by
  obtain ⟨j,hj,v,he⟩ := D.rep_slide law q h (D.dn q) (-t)
  have h' : j = D.sm q := D.root_inj (by rw [hj,root_dn,refl_neg,refl_e,neg_neg,root_sm])
  subst j
  refine ⟨v,?_⟩
  rw [← he,rep,mul_assoc _ (D.x (D.dn q) t),x_inv',mul_one,mul_assoc,x_inv,mul_one]

lemma rep_cross (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1)
    {g : D.Mat R} (hg : D.Lower g) :
    ∃ p : D.Mat R, D.Lower p ∧ ∃ z : R,
      D.rep q t u * g = p * (D.rep q t u * D.x (D.dn q) z) := by
  let z := g (.inl q) (.inr (D.sm q))
  let f := g * D.x (D.dn q) z
  have hf : D.Lower f := hg.mul (D.dn_lower law q z)
  have hz : ∀ i : D.T, D.root (.inr i) = -D.e q → ∀ p, f (.inr i) (.inl p) = 0 := by
    intro i hi p
    have he : i = D.dn q := D.root_inj (by rw [hi,root_dn])
    subst i
    unfold f
    rw [mul_x_cart,hg.diag,one_mul,root_dn,w_neg,Int.cast_neg,neg_mul,sub_neg_eq_add]
    exact hg.simple q (D.root_sm q) (D.root_dn q) p
  have hh : (-t)*(-u) = 1 := by rw [neg_mul_neg,h]
  refine ⟨_,(D.rep_flip law q h).cross (D.rep_flip law q hh) (D.rep_inv q t u) hf hz,-z,?_⟩
  rw [← mul_assoc,mul_assoc _ (D.rep q (-t) (-u)),rep_inv',mul_one]
  unfold f
  rw [mul_assoc,mul_assoc,x_inv',mul_one]

end WJS.Data
