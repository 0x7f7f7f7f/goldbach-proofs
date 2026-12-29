import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Reflection

/-!
A double coset argument with lower unipotent factors on both sides.
For the word induction compare the Apache-2.0 Goldbach proofs
E8IntegralCartanObstruction.Bruhat and ExtremeJetPositiveOrbits.PositiveWords.
Here all root operations are obtained from Jacobi, including in small characteristic.
-/

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R k : Type} [CommRing R] [Field k] (φ : R →+* k)

lemma map_x (i : D.T) (z : R) : φ.mapMatrix (D.x i z) = D.x i (φ z) := by
  ext s j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,x_apply,map_sum,map_mul,map_intCast,map_pow]

def Normal (n : D.Mat k) : Prop := ∃ ψ : D.V →+ D.V,
    (∀ s j, n s j ≠ 0 → D.root j = ψ (D.root s)) ∧ ∀ i : D.T,
    ∃ j : D.T, D.root (.inr j) = ψ (D.root (.inr i)) ∧
      (∀ f : D.J → k, Matrix.vecMul f n (.inr j) = 0 → f (.inr i) = 0) ∧
      ∀ t : R, ∃ u : R, φ.mapMatrix (D.x i t) * n = n * φ.mapMatrix (D.x j u)

def Split (g : D.Mat k) : Prop := ∃ a : D.Mat R, D.Lower a ∧
  ∃ n : D.Mat k, D.Normal φ n ∧ ∃ b : D.Mat R, D.Lower b ∧
    g = φ.mapMatrix a * n * φ.mapMatrix b

lemma normal_one : D.Normal φ 1 := by
  refine ⟨AddMonoidHom.id _,?_,fun i => ⟨i,rfl,?_,fun t => ⟨t,by simp⟩⟩⟩
  · intro s j h
    by_cases hs : s = j
    · subst s; rfl
    · exact False.elim (h (by simp [hs]))
  · simp

lemma split_one : D.Split φ 1 :=
  ⟨1,D.lower_one,1,D.normal_one φ,1,D.lower_one,by simp⟩

variable {D φ}

lemma Normal.mul {g h : D.Mat k} (hg : D.Normal φ g) (hh : D.Normal φ h) :
    D.Normal φ (g*h) := by
  obtain ⟨ψ,wψ,hψ⟩ := hg
  obtain ⟨θ,wθ,hθ⟩ := hh
  refine ⟨θ.comp ψ,?_,fun i => ?_⟩
  · intro s j h
    rw [Matrix.mul_apply] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [wθ _ _ (right_ne_zero_of_mul hb),wψ _ _ (left_ne_zero_of_mul hb)];rfl
  obtain ⟨j,hj,hf,hx⟩ := hψ i
  obtain ⟨l,hl,hf',hx'⟩ := hθ j
  refine ⟨l,by rw [hl,hj];rfl,?_,?_⟩
  · intro f he
    rw [← Matrix.vecMul_vecMul] at he
    exact hf f (hf' _ he)
  · intro t
    obtain ⟨u,hu⟩ := hx t
    obtain ⟨v,hv⟩ := hx' u
    exact ⟨v,by rw [← mul_assoc,hu,mul_assoc,hv,mul_assoc]⟩

variable [IsDomain R] [CharZero R]

lemma Split.left {a : D.Mat R} {g : D.Mat k} (ha : D.Lower a) (hg : D.Split φ g) :
    D.Split φ (φ.mapMatrix a * g) := by
  obtain ⟨b,hb,n,hn,c,hc,rfl⟩ := hg
  exact ⟨a*b,ha.mul hb,n,hn,c,hc,by simp only [map_mul,mul_assoc]⟩

lemma Split.right {a : D.Mat R} {g : D.Mat k} (hg : D.Split φ g) (ha : D.Lower a) :
    D.Split φ (g * φ.mapMatrix a) := by
  obtain ⟨b,hb,n,hn,c,hc,rfl⟩ := hg
  exact ⟨b,hb,n,hn,c*a,hc.mul ha,by rw [map_mul,mul_assoc]⟩

variable (D φ)

def reflHom (q : D.H) : D.V →+ D.V where
  toFun := D.refl q
  map_zero' := D.refl_zero q
  map_add' u v := by
    have hw : D.w (u+v) q = D.w u q + D.w v q := by
      rw [← sub_neg_eq_add,w_sub,w_neg,sub_neg_eq_add]
    rw [refl,refl,refl,hw,add_smul]
    abel

lemma rep_normal (law : D.Jacobi) (q : D.H) {t u : R} (hu : t * u = 1) :
    D.Normal φ (φ.mapMatrix (D.rep q t u)) := by
  refine ⟨D.reflHom q,?_,fun i => ?_⟩
  · intro s j h
    apply (D.rep_flip law q hu).weight
    intro he
    exact h (by simp only [RingHom.mapMatrix_apply,Matrix.map_apply,he,map_zero])
  have hi := D.rep_flip law q (show (-t)*(-u) = 1 by rw [neg_mul_neg,hu])
  obtain ⟨j,hj,_,hz⟩ := hi.monomial (D.rep_inv q t u) i
  refine ⟨j,hj,?_,?_⟩
  · intro f hf
    have he : Matrix.vecMul f (φ.mapMatrix (D.rep q t u) * φ.mapMatrix (D.rep q (-t) (-u))) =
        f := by rw [← map_mul,rep_inv,map_one,Matrix.vecMul_one]
    conv_lhs => rw [← he,← Matrix.vecMul_vecMul]
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s = .inr j
    · rw [hs]
      exact mul_eq_zero_of_left hf _
    · apply mul_eq_zero_of_right
      change φ (D.rep q (-t) (-u) s (.inr i)) = 0
      rw [hz s hs,map_zero]
  · intro z
    obtain ⟨l,hl,w,hw⟩ := D.rep_back law q hu i z
    have h' := D.root_inj (hl.trans hj.symm)
    subst l
    exact ⟨w,by rw [← map_mul,hw,map_mul]⟩

def HasInverses : Prop := ∀ z : R, φ z ≠ 0 → ∃ u : R, z * u = 1

lemma split_middle (law : D.Jacobi) (inv : HasInverses φ) (q : D.H) {t u : R}
    (hu : t * u = 1) (z : R) {m : D.Mat k} (hm : D.Normal φ m) :
    D.Split φ (φ.mapMatrix (D.rep q t u) * φ.mapMatrix (D.x (D.dn q) z) * m) := by
  have hn := D.rep_normal φ law q hu
  by_cases hz : φ z = 0
  · refine ⟨1,D.lower_one,_,hn.mul hm,1,D.lower_one,?_⟩
    rw [D.map_x,hz,x_zero,mul_one,map_one,one_mul,mul_one]
  obtain ⟨ψ,wψ,hψ⟩ := hm
  obtain ⟨a,ha,_,hx⟩ := hψ (D.dn q)
  rcases lt_or_gt_of_ne (D.ht_ne (D.rt_root a)) with hlt|hgt
  · obtain ⟨v,hv⟩ := hx z
    refine ⟨1,D.lower_one,_,hn.mul ⟨ψ,wψ,hψ⟩,_,D.x_lower law _ hlt v,?_⟩
    rw [map_one,one_mul,mul_assoc,hv,mul_assoc]
  obtain ⟨b,hb,_,hx'⟩ := hψ (D.sm q)
  have hneg : D.root (.inr a) = -D.root (.inr b) := by rw [ha,hb,root_dn,root_sm,map_neg]
  rw [hneg,ht_neg] at hgt
  obtain ⟨w,hw⟩ := inv z hz
  obtain ⟨v,hv⟩ := D.split_dn law q hw
  obtain ⟨y,hy⟩ := D.rep_swap law q hu v
  obtain ⟨x,hx''⟩ := hx' w
  refine ⟨_,D.dn_lower law q y,_,(hn.mul (D.rep_normal φ law q hw)).mul ⟨ψ,wψ,hψ⟩,
    _,D.x_lower law b (by omega) x,?_⟩
  rw [hv,map_mul,map_mul,← mul_assoc,← mul_assoc,← map_mul,hy,map_mul]
  simp only [mul_assoc,hx'']

lemma split_rep (law : D.Jacobi) (inv : HasInverses φ) (q : D.H) {t u : R}
    (hu : t*u = 1) {g : D.Mat k} (hg : D.Split φ g) :
    D.Split φ (φ.mapMatrix (D.rep q t u) * g) := by
  obtain ⟨b,hb,n,hn,c,hc,rfl⟩ := hg
  obtain ⟨a,ha,z,hz⟩ := D.rep_cross law q hu hb
  rw [← mul_assoc,← mul_assoc,← map_mul,hz,map_mul,map_mul,mul_assoc (φ.mapMatrix a)]
  exact Split.right (Split.left ha (D.split_middle φ law inv q hu z hn)) hc

lemma split_root (law : D.Jacobi) (inv : HasInverses φ) (i : D.T) (z : R)
    {g : D.Mat k} (hg : D.Split φ g) : D.Split φ (φ.mapMatrix (D.x i z) * g) := by
  rcases lt_or_gt_of_ne (D.ht_ne (D.rt_root i)) with hlt|hgt
  · exact Split.left (D.x_lower law _ hlt z) hg
  obtain ⟨q,hq⟩ := D.refl_descend (D.rt_root i) hgt
  have hu : (1 : R) * 1 = 1 := one_mul _
  obtain ⟨j,hj,v,hv⟩ := D.rep_slide law q hu i z
  have h₁ := D.split_rep φ law inv q hu hg
  have h₂ := split_root law inv j v h₁
  have h₃ := D.split_rep φ law inv q (show (-1 : R) * -1 = 1 by simp) h₂
  rw [← mul_assoc (φ.mapMatrix (D.x j v)),← map_mul,← hv,map_mul,← mul_assoc,← mul_assoc,
    ← map_mul,rep_inv',map_one,one_mul] at h₃
  exact h₃
termination_by (D.ht (D.root (.inr i))).toNat
decreasing_by rw [hj];omega

lemma split_list (law : D.Jacobi) (inv : HasInverses φ) (f : D.I → R) (l : List D.I) :
    D.Split φ (l.map fun i => D.x (true,i) (φ (f i))).prod := by
  induction l with
  | nil => exact D.split_one φ
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,← D.map_x]
    exact D.split_root φ law inv _ _ ih

end WJS.Data
