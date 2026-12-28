import Mathlib

section
namespace H16
noncomputable section
abbrev M (F : Type*) (a : ℕ) := Matrix (Fin a) (Fin a) F
variable {F : Type*} [Field F] {a : ℕ}
abbrev P (w : Fin a → ℤ) := {k : Fin a × Fin a // w k.1 > w k.2}
abbrev E (F : Type*) (w : Fin a → ℤ) := P w → F
def ad (Z : M F a) : Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
def D (Z : M F a) := (Matrix.charpoly (ad Z)).coeff a
def bl (w : Fin a → ℤ) (Z : M F a) : Matrix (P w) (P w) F :=
  (ad Z).submatrix (fun i : P w => i.val) (fun i : P w => i.val)
def proj (w : Fin a → ℤ) (Z : M F a) : M F a :=
  fun i j => if w i>w j then 0 else Z i j
def inc (w : Fin a → ℤ) (x : E F w) : M F a :=
  fun i j => if h : w i > w j then x ⟨(i,j),h⟩ else 0
def pr (w : Fin a → ℤ) (Z : M F a) : E F w := fun k => Z k.val.1 k.val.2
def eta (w : Fin a → ℤ) (x : E F w) : M F a := 1 + inc w x
def conj (w : Fin a → ℤ) (Z : M F a) (x : E F w) : M F a := (eta w x)⁻¹ * Z * eta w x
def f (w : Fin a → ℤ) (Z : M F a) (x : E F w) : E F w := pr w (conj w Z x)
def df (w : Fin a → ℤ) (Z : M F a) (x : E F w) : E F w := pr w (Z * inc w x - inc w x * Z)
end
end H16
end

section
namespace H16
noncomputable section
open MvPolynomial
abbrev Vrs (a : ℕ) := Fin a × Fin a
variable {a : ℕ} {F : Type*} [NontriviallyNormedField F] {B : ℝ}

def estimate (B : ℝ) (g : M F a → F) : Prop :=
  ∃ c:ℝ, 1 ≤ c ∧ ∀ X:M F a, (∀ i j, ‖X i j‖ ≤ B) → ‖g X‖ ≤ c ∧
    ∀ Y:M F a, (∀ i j, ‖Y i j‖ ≤ B) → ∀ r:ℝ, 0 ≤ r →
      (∀ i j, ‖X i j - Y i j‖ ≤ r) → ‖g X - g Y‖ ≤ c*r

def ev (Y : M F a) : MvPolynomial (Vrs a) F →+* F :=
  eval fun i => Y i.1 i.2

theorem estPoly (hB:1≤B) (p : MvPolynomial (Vrs a) F) :
    estimate B (fun Y => ev Y p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨max 1 ‖c‖, le_max_left _ _, fun x _ => ?_⟩
    simp only [ev,eval_C,le_max_right,true_and,sub_self,norm_zero]
    intro y _ r hr _
    positivity
  | add p q hp hq =>
    obtain ⟨c,hc,Hc⟩ := hp
    obtain ⟨d,hd,Hd⟩ := hq
    refine ⟨c+d,by linarith,fun X hX => ?_⟩
    simp only [map_add]
    constructor
    · exact (norm_add_le _ _).trans (add_le_add (Hc X hX).1 (Hd X hX).1)
    intro Y hY r hr h
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((Hc X hX).2 Y hY r hr h)
      ((Hd X hX).2 Y hY r hr h))
  | mul_X p i hp =>
    obtain ⟨c,hc,Hc⟩ := hp
    have h0 : 0 ≤ B := by linarith
    have hc0 : 0 ≤ c := by linarith
    refine ⟨c*B+c,by nlinarith,fun X hX => ?_⟩
    have hei (Z : M F a) : ev Z (MvPolynomial.X i) = Z i.1 i.2 := eval_X _
    simp only [map_mul,hei]
    constructor
    · rw [norm_mul]
      exact (mul_le_mul (Hc X hX).1 (hX _ _) (norm_nonneg _) hc0).trans (by linarith)
    intro Y hY r hr h
    rw [show ev X p * X i.1 i.2 - ev Y p * Y i.1 i.2 =
        (ev X p - ev Y p) * X i.1 i.2 + ev Y p * (X i.1 i.2 - Y i.1 i.2) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,add_mul,mul_right_comm c B r]
    exact add_le_add (mul_le_mul ((Hc X hX).2 Y hY r hr h) (hX _ _) (norm_nonneg _)
      (mul_nonneg hc0 hr)) (mul_le_mul (Hc Y hY).1 (h _ _) (norm_nonneg _) hc0)

variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def ap (F : Type*) [Field F] (u : ι → Vrs a) :
    Matrix ι ι (MvPolynomial (Vrs a) F) := fun i j =>
  MvPolynomial.X ((u i).1,(u j).1) * (if (u j).2=(u i).2 then 1 else 0) -
    (if (u i).1=(u j).1 then 1 else 0) * MvPolynomial.X ((u j).2,(u i).2)

omit [Fintype ι] [DecidableEq ι] in
theorem evAp (u : ι → Vrs a) (Y:M F a) :
    (ap F u).map (ev Y) = (ad Y).submatrix u u := by
  ext i j
  simp only [Matrix.map_apply,Matrix.submatrix_apply,ap,ad,ev,map_sub,map_mul,eval_X]
  split_ifs <;> simp

theorem estChar (u : ι → Vrs a) (hB : 1≤B) :
    estimate B (fun Y:M F a => ((ad Y).submatrix u u).charpoly.coeff a) := by
  have he := estPoly hB ((ap F u).charpoly.coeff a)
  simpa only [← Polynomial.coeff_map,← Matrix.charpoly_map,evAp] using he

theorem estD (a : ℕ) (hB : 1≤B) : estimate B (D (F:=F) (a:=a)) :=
  estChar (fun k : Vrs a => k) hB

theorem estDet (w : Fin a → ℤ) (hB : 1≤B) :
    estimate B (fun Z:M F a => (bl w Z).det) := by
  let u : P w → Vrs a := Subtype.val
  have he := estPoly hB (ap F u).det
  simp only [RingHom.map_det,RingHom.mapMatrix_apply,evAp] at he
  exact he

theorem estAdj (w : Fin a → ℤ) (hB : 1≤B) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Z:M F a), (∀ i j, ‖Z i j‖ ≤ B) →
      ∀ i j, ‖(bl w Z).adjugate i j‖ ≤ c := by
  classical
  let u : P w → Vrs a := Subtype.val
  have h (i j:P w) : estimate B (fun Z:M F a => (bl w Z).adjugate i j) := by
    have he := estPoly hB ((ap F u).adjugate i j)
    have h' (Z:M F a) : ev Z ((ap F u).adjugate i j) = (bl w Z).adjugate i j := by
      change (ev Z).mapMatrix (ap F u).adjugate i j = _
      rw [RingHom.map_adjugate,RingHom.mapMatrix_apply,evAp]
      rfl
    simpa only [h'] using he
  unfold estimate at h
  choose c hc h using h
  obtain ⟨b,hb⟩ := Set.finite_range (fun i : P w × P w => c i.1 i.2) |>.bddAbove
  exact ⟨max 1 b,le_max_left _ _, fun Z hz i j =>
    (h i j Z hz).1.trans ((hb ⟨(i,j),rfl⟩).trans (le_max_right _ _))⟩

end
end H16
end

section
namespace H16
noncomputable section
open scoped Classical
open Polynomial
variable {F : Type*} [Field F] {a : ℕ}
abbrev Nc (w : Fin a → ℤ) := {k : Fin a × Fin a // ¬ w k.1 > w k.2}
def nb (w : Fin a → ℤ) (Z : M F a) : Matrix (Nc w) (Nc w) F :=
  (ad Z).submatrix (fun i : Nc w => i.val) (fun i : Nc w => i.val)

private lemma split_ad (w : Fin a → ℤ) (Z : M F a) (h : Z.BlockTriangular w) :
    (ad Z).charpoly = (bl w Z).charpoly * (nb w Z).charpoly := by
  let e : P w ⊕ Nc w ≃ Fin a × Fin a := Equiv.sumCompl (fun k : Fin a × Fin a => w k.1 > w k.2)
  let T := (ad Z).submatrix (fun i : Nc w => i.val) (fun j : P w => j.val)
  have he : Matrix.reindex e.symm e.symm (ad Z) =
      Matrix.fromBlocks (bl w Z) 0 T (nb w Z) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change ad Z i.val j.val = 0
        have hi : w i.val.1 > w i.val.2 := i.property
        have hj : ¬ w j.val.1 > w j.val.2 := j.property
        unfold ad
        have h₁ : Z i.val.1 j.val.1 * (if j.val.2 = i.val.2 then 1 else 0) = 0 := by
          split
          · rename_i hx
            rw [hx] at hj
            rw [h (by omega : w j.val.1 < w i.val.1),zero_mul]
          · exact mul_zero _
        have h₂ : (if i.val.1 = j.val.1 then 1 else 0) * Z j.val.2 i.val.2 = 0 := by
          split
          · rename_i hx
            rw [hx] at hi
            rw [h (by omega : w i.val.2 < w j.val.2),mul_zero]
          · exact zero_mul _
        rw [h₁,h₂,sub_zero]
    | inr i => cases j <;> rfl
  rw [← Matrix.charpoly_reindex e.symm,he,Matrix.charpoly_fromBlocks_zero₁₂]

lemma ad_sum (Z Y : M F a) (i : Fin a × Fin a) :
    (∑ j, ad Z i j * Y j.1 j.2) = (Z * Y - Y * Z) i.1 i.2 := by
  simp only [ad,sub_mul,Finset.sum_sub_distrib,Fintype.sum_prod_type,
    mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,Finset.sum_ite_eq',
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.sub_apply,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private lemma pow_ker (w : Fin a → ℤ) (Z : M F a) (h : Z.BlockTriangular w) (k : ℕ) :
    (fun i : Nc w => (Z^k) i.val.1 i.val.2) ∈ LinearMap.ker (nb w Z).toLin' := by
  rw [LinearMap.mem_ker,Matrix.toLin'_apply]
  funext i
  let p := fun j : Fin a × Fin a => w j.1 > w j.2
  let f := fun j : Fin a × Fin a => ad Z i.val j * (Z^k) j.1 j.2
  have hz : ∑ j : P w, f j.val = 0 := by
    exact Finset.sum_eq_zero fun j _ => by
      unfold f
      rw [(h.pow k) j.property,mul_zero]
  have hs := Fintype.sum_subtype_add_sum_subtype p f
  rw [hz,zero_add] at hs
  change ∑ j : Nc w, f j.val = 0
  rw [hs]
  unfold f
  rw [ad_sum,← pow_succ',← pow_succ,sub_self]
  rfl

private def witness {R : Type*} [CommRing R] (Z : M R a) : M R a :=
  fun i j => (Z^j.val) i i

private lemma good_zero (w : Fin a → ℤ) (Z : M F a) (h : Z.BlockTriangular w)
    (hw : (witness Z).det ≠ 0) : X ^ a ∣ (nb w Z).charpoly := by
  let V := LinearMap.ker (nb w Z).toLin'
  let v : Fin a → V := fun j => ⟨_,pow_ker w Z h j.val⟩
  let L : V →ₗ[F] (Fin a → F) := LinearMap.pi (fun i =>
    (LinearMap.proj (⟨(i,i),lt_irrefl (w i)⟩ : Nc w)).comp V.subtype)
  have hl : LinearIndependent F (L ∘ v) := by
    change LinearIndependent F (witness Z).col
    exact Matrix.linearIndependent_col_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw))
  have hv : LinearIndependent F v := LinearIndependent.of_comp L hl
  have hk := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hk
  have hm := LinearMap.finrank_eigenspace_le (nb w Z).toLin' 0
  rw [Module.End.eigenspace_zero,Matrix.charpoly_toLin'] at hm
  have hd := pow_rootMultiplicity_dvd (nb w Z).charpoly 0
  rw [map_zero,sub_zero] at hd
  exact (pow_dvd_pow X (hk.trans hm)).trans hd

private def nbRing {R : Type*} [CommRing R] (w : Fin a → ℤ) (Z : M R a) :
    Matrix (Nc w) (Nc w) R := fun i j =>
  Z i.val.1 j.val.1 * (if j.val.2 = i.val.2 then 1 else 0) -
    (if i.val.1 = j.val.1 then 1 else 0) * Z j.val.2 i.val.2

private lemma map_nb_coeff {R : Type*} [CommRing R] (φ : R →+* F)
    (w : Fin a → ℤ) (Y : M R a) (d : ℕ) :
    φ ((nbRing w Y).charpoly.coeff d) = (nb w (Y.map φ)).charpoly.coeff d := by
  have he : (nbRing w Y).map φ = nb w (Y.map φ) := by
    ext i j
    simp only [Matrix.map_apply,nbRing,nb,ad,Matrix.submatrix_apply,
      map_sub,map_mul,apply_ite φ,map_one,map_zero]
  rw [← he,Matrix.charpoly_map,coeff_map]

private lemma map_wit_det {R : Type*} [CommRing R] (φ : R →+* F) (Y : M R a) :
    φ (witness Y).det = (witness (Y.map φ)).det := by
  rw [φ.map_det]
  congr 1
  ext i j
  change φ ((Y^j.val) i i) = ((Y.map φ)^j.val) i i
  rw [← Matrix.map_pow]
  rfl

private lemma nb_dvd [Infinite F] (w : Fin a → ℤ) (Z : M F a) (h : Z.BlockTriangular w) :
    X ^ a ∣ (nb w Z).charpoly := by
  let v : Fin a → F := fun i => Infinite.natEmbedding F i.val
  have hv : Function.Injective v := (Infinite.natEmbedding F).injective.comp Fin.val_injective
  let Y : M F[X] a := fun i j =>
    (1-X) * C (Matrix.diagonal v i j) + X * C (Z i j)
  have hY (t : F) : (Y.map (evalRingHom t)).BlockTriangular w := by
    intro i j hij
    have hne : i ≠ j := by intro hh; subst j; exact lt_irrefl _ hij
    change evalRingHom t (Y i j) = 0
    simp [Y,Matrix.diagonal_apply_ne _ hne,h hij]
  have hzero : Y.map (evalRingHom 0) = Matrix.diagonal v := by
    ext i j
    change evalRingHom 0 (Y i j) = Matrix.diagonal v i j
    simp [Y]
  have hone : Y.map (evalRingHom 1) = Z := by
    ext i j
    change evalRingHom 1 (Y i j) = Z i j
    simp [Y]
  have hW : (witness Y).det ≠ 0 := by
    intro hz
    have he := map_wit_det (evalRingHom 0) Y
    rw [hzero,hz,map_zero] at he
    have heq : witness (Matrix.diagonal v) = Matrix.vandermonde v := by
      ext i j
      simp [witness,Matrix.diagonal_pow,Matrix.vandermonde_apply]
    rw [heq] at he
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv he.symm
  apply X_pow_dvd_iff.mpr
  intro d hd
  have hz : (witness Y).det * (nbRing w Y).charpoly.coeff d = 0 := by
    apply Polynomial.funext
    intro t
    rw [← coe_evalRingHom]
    rw [map_mul,map_wit_det,map_nb_coeff,map_zero]
    by_cases ht : (witness (Y.map (evalRingHom t))).det = 0
    · rw [ht,zero_mul]
    · rw [X_pow_dvd_iff.mp (good_zero w _ (hY t) ht) d hd,mul_zero]
  have he := map_nb_coeff (evalRingHom 1) w Y d
  rw [hone,(mul_eq_zero.mp hz).resolve_left hW,map_zero] at he
  exact he.symm

theorem factor [Infinite F] (w : Fin a → ℤ) (Z : M F a)
    (h : ∀ i j, w i > w j → Z i j = 0) :
    D Z = (-1:F)^Fintype.card (P w) * (bl w Z).det * (nb w Z).charpoly.coeff a := by
  have ht : Z.BlockTriangular w := fun {i j} => h i j
  obtain ⟨p,hp⟩ := nb_dvd w Z ht
  have hc (q : F[X]) : (X^a * q).coeff a = q.coeff 0 := by
    simpa using coeff_X_pow_mul q a 0
  have hs : (-1:F)^Fintype.card (P w) * (-1:F)^Fintype.card (P w) = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [D,split_ad w Z ht,hp,mul_left_comm (bl w Z).charpoly,hc,hc,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    Matrix.det_eq_sign_charpoly_coeff,← mul_assoc,hs,one_mul]
end
end H16
end

section
namespace H16
variable {a : ℕ} {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {q B : ℝ}

theorem qneg (hq : 1 < q) (n : ℕ) : q ^ (-(n:ℝ)) = (q ^ n)⁻¹ := by
  rw [Real.rpow_neg (by linarith : 0 ≤ q),Real.rpow_natCast]

theorem qdown (hq : 1 < q) {j k : ℕ} (h : j ≤ k) :
    q^(-(k:ℝ)) ≤ q^(-(j:ℝ)) := by
  rw [qneg hq,qneg hq]
  have hq0 : 0 < q := by linarith
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hq.le h)

omit [IsUltrametricDist F] in
theorem pbound (w : Fin a → ℤ) {Z:M F a} (hz : ∀ i j, ‖Z i j‖ ≤ B)
    (hB : 1 ≤ B) : ∀ i j, ‖proj w Z i j‖ ≤ B := by
  intro i j
  unfold proj
  split
  · rw [norm_zero];linarith
  exact hz _ _

omit [IsUltrametricDist F] in
theorem polyStable (w : Fin a → ℤ) (hq:1<q) (hB:1≤B)
    {g:M F a → F} (he : estimate B g) :
    ∃ C:ℕ, ∀ (n L:ℕ) (Z:M F a), n+C<L →
      (∀ i j, ‖Z i j‖ ≤ B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
      ‖g (proj w Z) - g Z‖ < q^(-(n:ℝ)) := by
  obtain ⟨c,hc,h⟩ := he
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt (c*B) hq
  have hq0 : 0 < q := by linarith
  refine ⟨C,?_⟩
  intro n L Z hL hz he'
  have hem (i j:Fin a) : ‖proj w Z i j - Z i j‖ ≤ B*q^(-(L:ℝ)) := by
    unfold proj
    split_ifs with h'
    · rw [zero_sub,norm_neg]
      exact he' i j h'
    rw [sub_self,norm_zero]
    positivity
  apply ((h _ (pbound w hz hB)).2 Z hz _ (by positivity) hem).trans_lt
  rw [qneg hq,qneg hq,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity),
    ← div_eq_inv_mul,lt_div_iff₀ (by positivity),mul_comm (c * B)]
  exact (mul_lt_mul_of_pos_left hC (pow_pos hq0 n)).trans_le
    (by rw [← pow_add]; exact pow_le_pow_right₀ hq.le hL.le)

theorem sameN {x y:F} (h:‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [sub_eq_add_neg] at h
  have h' : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by rw [norm_neg];exact h.trans_le (le_max_right _ _)
  simpa only [norm_neg] using IsUltrametricDist.norm_eq_of_add_norm_lt_max h'

theorem lowDet (w : Fin a → ℤ) (hq:1<q) (hB:1≤B)
    (hfac : ∃ d:ℝ, 1≤d ∧ ∀ Z:M F a, (∀ i j,‖Z i j‖≤B) →
      (∀ i j,w i>w j → Z i j=0) → ‖D Z‖ ≤ ‖(bl w Z).det‖*d) :
    ∃ C:ℕ, ∀ (n L:ℕ) (Z:M F a), n+C<L →
      (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
      q^(-(n:ℝ))≤‖D Z‖ →
      ‖D (proj w Z)‖=‖D Z‖ ∧ q^(-((n+C:ℕ):ℝ))≤‖(bl w (proj w Z)).det‖ ∧
      q^(-((n+C:ℕ):ℝ))≤‖(bl w Z).det‖ := by
  obtain ⟨d,hd,hfac⟩ := hfac
  obtain ⟨C₀,h₀⟩ := polyStable w hq hB (estD (F:=F) a hB)
  obtain ⟨C₁,h₁⟩ := polyStable w hq hB (estDet (F:=F) w hB)
  obtain ⟨C₂,h₂⟩ := pow_unbounded_of_one_lt d hq
  have hq0 : 0 < q := by linarith
  refine ⟨C₀+C₁+C₂,?_⟩
  intro n L Z hL hz he hv
  have hd' := sameN ((h₀ n L Z (by omega) hz he).trans_le hv)
  have hm : q^(-((n+C₂:ℕ):ℝ)) ≤ ‖(bl w (proj w Z)).det‖ := by
    have hu := hfac _ (pbound w hz hB) (by intro i j hij;simp [proj,hij])
    rw [hd'] at hu
    rw [qneg hq,pow_add,mul_inv,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    rw [qneg hq] at hv
    exact (hv.trans hu).trans (mul_le_mul_of_nonneg_left h₂.le (norm_nonneg _))
  have he' := h₁ (n+C₂) L Z (by omega) hz he
  rw [norm_sub_rev] at he'
  have hbl := sameN (he'.trans_le hm)
  rw [hbl]
  have hlo := (qdown hq (show n+C₂ ≤ n+(C₀+C₁+C₂) by omega)).trans hm
  exact ⟨hd',hlo,hlo⟩
end H16
end

section
namespace H16
variable {F:Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {a:ℕ} {B q:ℝ}

theorem both (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] (w:Fin a→ℤ)
    (hq:1<q) (hB:1≤B) :
    ∃ C:ℕ, ∀ (n L:ℕ) (Z:M F a), n+C<L →
      (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
      q^(-(n:ℝ))≤‖D Z‖ →
      ‖D (proj w Z)‖=‖D Z‖ ∧ q^(-((n+C:ℕ):ℝ))≤‖(bl w (proj w Z)).det‖ ∧
      q^(-((n+C:ℕ):ℝ))≤‖(bl w Z).det‖ := by
  apply lowDet w hq hB
  obtain ⟨c,hc,h⟩ := estChar (F:=F) (fun i : Nc w => i.val) hB
  refine ⟨c,hc,?_⟩
  intro Z hz h'
  rw [factor w Z h',norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left (h Z hz).1 (norm_nonneg _)

omit [IsUltrametricDist F] in
theorem blVec (w:Fin a→ℤ) (Z:M F a) (x:E F w) : (bl w Z).mulVec x = df w Z x := by
  funext i
  let p := fun j : Fin a × Fin a => w j.1 > w j.2
  let g := fun j : Fin a × Fin a => ad Z i.val j * inc w x j.1 j.2
  have hz : ∑ j : Nc w, g j.val = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp only [g,inc,dite_eq_right j.property,mul_zero]
  have h := Fintype.sum_subtype_add_sum_subtype p g
  rw [hz,add_zero] at h
  change ∑ j:P w, bl w Z i j * x j = _
  rw [show df w Z x i = ∑ j : Fin a × Fin a, g j from (ad_sum Z (inc w x) i.val).symm,← h]
  apply Finset.sum_congr rfl
  intro j _
  unfold g inc
  rw [dite_eq_left j.property]
  rfl

theorem invNorm {ι:Type*} [Fintype ι] [DecidableEq ι] (Y:Matrix ι ι F)
    (A:(ι→F) ≃L[F] (ι→F)) (hA:∀ x,A x=Y.mulVec x) (hy:Y.det≠0)
    {c:ℝ} (hc:0≤c) (he:∀ i j,‖Y.adjugate i j‖≤c) :
    ‖A.symm.toContinuousLinearMap‖ ≤ ‖Y.det‖⁻¹*c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hi : A.symm x = (Y⁻¹).mulVec x := by
    apply A.injective
    rw [A.apply_symm_apply,hA,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy),
      Matrix.one_mulVec]
  change ‖A.symm x‖ ≤ _
  rw [hi]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro j _
  change ‖(Y⁻¹) i j * x j‖ ≤ _
  rw [norm_mul,Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv, norm_smul,norm_inv]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (he _ _) (by positivity)) (norm_le_pi_norm x _)
    (norm_nonneg _) (by positivity)

theorem mkEquiv (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (w:Fin a→ℤ) (hq:1<q) (hB:1≤B) :
    ∃ C:ℕ, ∀ (n L:ℕ) (Z:M F a), n+C<L →
      (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
      q^(-(n:ℝ))≤‖D Z‖ →
      ∃ A : E F w ≃L[F] E F w, (∀ x, A x=df w Z x) ∧
         ‖A.symm.toContinuousLinearMap‖ ≤ q^(n+C) := by
  obtain ⟨c,hc,h⟩ := estAdj (F:=F) w hB
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt c hq
  obtain ⟨C,hC⟩ := both F w hq hB
  have h0 : 0<q := by linarith
  refine ⟨C+r,?_⟩
  intro n L Z hL hz he hv
  have hdet := (hC n L Z (by omega) hz he hv).2.2
  rw [qneg hq] at hdet
  have hn := (show 0 < (q^(n+C))⁻¹ by positivity).trans_le hdet
  have hy := norm_pos_iff.mp hn
  let Y := bl w Z
  let A := (Y.toLinearEquiv' ((Matrix.isUnit_iff_isUnit_det Y).mpr
    (isUnit_iff_ne_zero.mpr hy)).invertible).toContinuousLinearEquiv
  have hA (x:E F w) : A x = Y.mulVec x := rfl
  refine ⟨A,fun x => (hA x).trans (blVec w Z x),?_⟩
  apply (invNorm Y A hA hy (by linarith : 0≤c) (h Z hz)).trans
  rw [← Nat.add_assoc,pow_add q (n+C) r]
  have hi : ‖Y.det‖⁻¹ ≤ q^(n+C) := by
    simpa only [inv_inv] using (inv_le_inv₀ hn (by positivity)).mpr hdet
  exact mul_le_mul hi hr.le (by linarith) (by positivity)

end H16
end

section
namespace H16
open Filter Metric
open scoped Topology
theorem detStable (F V:Type*) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [NormedAddCommGroup V] [NormedSpace F V] :
    ∃ ε:ℝ, 0<ε ∧ ∀ (A:V ≃L[F] V) (Y:V →L[F] V),
      ‖A.symm.toContinuousLinearMap‖ * ‖Y-A.toContinuousLinearMap‖ < ε →
      ‖LinearMap.det Y.toLinearMap‖ = ‖LinearMap.det A.toLinearMap‖ := by
  let I := ContinuousLinearMap.id F V
  have he : (LinearMap.det I.toLinearMap) = 1 := LinearMap.det_id
  have h : Continuous (fun T:V →L[F] V => LinearMap.det T.toLinearMap) :=
    ContinuousLinearMap.continuous_det
  have h1 := h.continuousAt (x:=I)
  obtain ⟨ε,hε,h'⟩ := Metric.continuousAt_iff.mp h1 1 zero_lt_one
  refine ⟨ε,hε,?_⟩
  intro A Y ha
  let T := A.symm.toContinuousLinearMap.comp Y
  have ht : dist T I < ε := by
    have hi : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = I := by
      ext x
      exact A.symm_apply_apply x
    rw [dist_eq_norm,← hi]
    unfold T
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ha
  have hn := h' ht
  rw [dist_eq_norm,he] at hn
  have hd : ‖LinearMap.det T.toLinearMap‖ = 1 := by
    simpa only [norm_one] using sameN (x:=LinearMap.det T.toLinearMap) (y:=1)
      (by simpa only [norm_one] using hn)
  have hY : Y.toLinearMap = A.toLinearMap.comp T.toLinearMap := by
    ext x
    exact (A.apply_symm_apply (Y x)).symm
  rw [hY,LinearMap.det_comp,norm_mul,hd,mul_one]

theorem qsmall {q b ε:ℝ} (C:ℕ) (hq:1<q) (hb:1≤b) (hε:0<ε) :
    ∃ c:ℕ, 1≤c ∧ ∀ c':ℕ,c≤c' → ∀ n s:ℕ, let m:=c'*(n+s+1)
      let r:= q^(-(m:ℝ))
      r ≤ 1/b ∧ q^(n+C)*(b*r)<ε ∧ q^(n+C)*(b*r) ≤ 1/2 := by
  let t := min ε (1/2)
  have ht : 0<t := lt_min hε (by norm_num)
  have hq0 : 0<q := by linarith
  have hb0 : 0<b := by linarith
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (b/t) hq
  refine ⟨C+d+1,by omega,?_⟩
  intro c' hc' n s m r
  have hm : n+C+d ≤ m := by
    unfold m
    calc
      n+C+d ≤ (C+d+1)*(n+s+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ hc'
  have h : q^(n+C)*(b*r)<t := by
    unfold r
    rw [qneg hq,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    calc
      q^(n+C)*b < q^(n+C)*(q^d*t) :=
        mul_lt_mul_of_pos_left ((div_lt_iff₀ ht).mp hd) (by positivity)
      _ = t*q^(n+C+d) := by rw [pow_add];ring
      _ ≤ t*q^m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hm) ht.le
  have hu : 1≤q^(n+C) := one_le_pow₀ hq.le
  have hh := h.le.trans (min_le_right ε (1/2))
  refine ⟨?_,h.trans_le (min_le_left _ _),hh⟩
  have hr : 0 < r := Real.rpow_pos_of_pos hq0 _
  rw [le_div_iff₀ hb0, mul_comm r]
  apply le_trans (le_mul_of_one_le_left (mul_pos hb0 hr).le hu)
  linarith
end H16
end

section
namespace H16
noncomputable section
open scoped Matrix.Norms.Elementwise Topology
open Filter IsUltrametricDist
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {a : ℕ}
    {w : Fin a → ℤ} {x y z : E F w} {Z : M F a} {B : ℝ}

private theorem plusBound {U W : M F a} {s : ℝ} (hu : ‖U‖ ≤ s) (hw : ‖W‖ ≤ s) :
    ‖U + W‖ ≤ s := by
  refine (Matrix.norm_le_iff ((norm_nonneg _).trans hu)).mpr fun i j => ?_
  exact (norm_add_le_max (U i j) (W i j)).trans
    (max_le (U.norm_apply_le_norm.trans hu) (W.norm_apply_le_norm.trans hw))

private theorem minusBound {U W : M F a} {s : ℝ} (hu : ‖U‖ ≤ s) (hw : ‖W‖ ≤ s) :
    ‖U - W‖ ≤ s := by
  rw [sub_eq_add_neg]
  exact plusBound hu (by rwa [norm_neg])

private theorem timesBound {U W : M F a} {s t : ℝ} (hu : ‖U‖ ≤ s) (hw : ‖W‖ ≤ t) :
    ‖U * W‖ ≤ s*t := by
  have hs := (norm_nonneg _).trans hu
  have ht := (norm_nonneg _).trans hw
  refine (Matrix.norm_le_iff (mul_nonneg hs ht)).mpr fun i j => ?_
  rw [Matrix.mul_apply]
  have hn : (Finset.univ : Finset (Fin a)).Nonempty := ⟨i,Finset.mem_univ _⟩
  refine (hn.norm_sum_le_sup'_norm (fun k => U i k * W k j)).trans ?_
  refine Finset.sup'_le _ _ fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (U.norm_apply_le_norm.trans hu)
    (W.norm_apply_le_norm.trans hw) (norm_nonneg _) hs

omit [IsUltrametricDist F] in
private theorem incBound (x : E F w) : ‖inc w x‖ ≤ ‖x‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j => ?_
  unfold inc
  split
  · exact norm_le_pi_norm x _
  simp

omit [IsUltrametricDist F] in
private theorem prBound (U : M F a) (w : Fin a → ℤ) : ‖pr w U‖ ≤ ‖U‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => U.norm_apply_le_norm

omit [IsUltrametricDist F] in
private theorem incSub (x y : E F w) : inc w (x-y) = inc w x - inc w y := by
  ext i j
  by_cases h : w i > w j <;> simp [inc,h]

omit [IsUltrametricDist F] in
private theorem etaSub (x y : E F w) : eta w x - eta w y = inc w (x-y) := by
  rw [eta,eta,incSub,add_sub_add_left_eq_sub]

private theorem etaBound (hx : ‖x‖ < 1) : ‖eta w x‖ ≤ 1 := by
  apply plusBound _ ((incBound x).trans hx.le)
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

private theorem etaNorm (hx : ‖x‖ < 1) (U : M F a) : ‖U‖ ≤ ‖eta w x * U‖ := by
  by_contra! he
  have hp : 0 < ‖U‖ := (norm_nonneg _).trans_lt he
  have hl := (timesBound (incBound x) (le_refl ‖U‖)).trans_lt
    (mul_lt_of_lt_one_left hp hx)
  have heq : eta w x * U - inc w x * U = U := by
    rw [eta,add_mul,one_mul,add_sub_cancel_right]
  have hh := minusBound (le_max_left ‖eta w x * U‖ ‖inc w x * U‖)
    (le_max_right ‖eta w x * U‖ ‖inc w x * U‖)
  rw [heq] at hh
  exact (max_lt he hl).not_ge hh

omit [IsUltrametricDist F] in
theorem etaDet (w : Fin a → ℤ) (x : E F w) : (eta w x).det = 1 := by
  let b := fun i => - w i
  have hb : (eta w x).BlockTriangular b := by
    intro i j hij
    have h : w i < w j := neg_lt_neg_iff.mp hij
    have hne : i ≠ j := fun e => h.ne (congrArg w e)
    simp [eta,inc,hne,h.not_gt]
  have he (k : ℤ) : (eta w x).toSquareBlock b k = 1 := by
    ext i j
    have heq : w i.val = w j.val := neg_injective (i.property.trans j.property.symm)
    change eta w x i.val j.val = (1 : Matrix _ _ F) i j
    simp [eta,inc,Matrix.one_apply,heq,Subtype.ext_iff]
  rw [hb.det]
  simp [he]

omit [IsUltrametricDist F] in
private theorem etaInv (x : E F w) : eta w x * (eta w x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [etaDet]; exact isUnit_one)

omit [IsUltrametricDist F] in
private theorem conjEq (Z : M F a) (x : E F w) :
    eta w x * conj w Z x = Z * eta w x := by
  rw [conj,← mul_assoc,← mul_assoc,etaInv,one_mul]

private theorem conjBound (hZ : ‖Z‖ ≤ B) (hx : ‖x‖ < 1) : ‖conj w Z x‖ ≤ B := by
  refine (etaNorm hx _).trans ?_
  rw [conjEq]
  simpa only [mul_one] using timesBound hZ (etaBound hx)

omit [IsUltrametricDist F] in
private theorem conjDiff (Z : M F a) (x y : E F w) :
    eta w x * (conj w Z x - conj w Z y) =
      Z * inc w (x-y) - inc w (x-y) * conj w Z y := by
  rw [← etaSub,mul_sub,conjEq,mul_sub,sub_mul,conjEq]
  abel

private theorem conjLip (hZ : ‖Z‖ ≤ B) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖conj w Z x - conj w Z y‖ ≤ B * ‖x-y‖ := by
  refine (etaNorm hx _).trans ?_
  rw [conjDiff]
  apply minusBound (timesBound hZ (incBound _))
  rw [mul_comm B]
  exact timesBound (incBound _) (conjBound hZ hy)

private def dM (w : Fin a → ℤ) (Z : M F a) (x v : E F w) : M F a :=
  (eta w x)⁻¹ * (Z * inc w v - inc w v * conj w Z x)

omit [IsUltrametricDist F] in
private theorem dMEq (Z : M F a) (x v : E F w) :
    eta w x * dM w Z x v = Z * inc w v - inc w v * conj w Z x := by
  rw [dM,← mul_assoc,etaInv,one_mul]

private theorem dMBound (hZ : ‖Z‖ ≤ B) (hx : ‖x‖ < 1) (v : E F w) :
    ‖dM w Z x v‖ ≤ B * ‖v‖ := by
  refine (etaNorm hx _).trans ?_
  rw [dMEq]
  apply minusBound (timesBound hZ (incBound _))
  rw [mul_comm B]
  exact timesBound (incBound _) (conjBound hZ hx)

private theorem transfer (hZ : ‖Z‖ ≤ B) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (v : E F w) (U : M F a) (hu : ‖U‖ ≤ B * ‖v‖)
    (he : eta w x * U = Z * inc w v - inc w v * conj w Z y)
    {r : ℝ} (h1 : ‖x-z‖ ≤ r) (h2 : ‖y-z‖ ≤ r) :
    ‖U - dM w Z z v‖ ≤ B * r * ‖v‖ := by
  have hb := (norm_nonneg _).trans hZ
  have ht : eta w z * (U - dM w Z z v) =
      inc w (z-x) * U + inc w v * (conj w Z z - conj w Z y) := by
    rw [← etaSub,sub_mul,he,mul_sub,dMEq,mul_sub]
    abel
  refine (etaNorm hz _).trans ?_
  rw [ht]
  apply plusBound
  · rw [mul_comm B r,mul_assoc]
    exact timesBound ((incBound _).trans ((norm_sub_rev z x).le.trans h1)) hu
  rw [mul_comm (B*r)]
  exact timesBound (incBound _) ((conjLip hZ hz hy).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev z y).le.trans h2) hb))

omit [IsUltrametricDist F] in
private theorem incAdd (u v : E F w) : inc w (u+v) = inc w u + inc w v := by
  ext i j
  by_cases h : w i > w j <;> simp [inc,h]

omit [IsUltrametricDist F] in
private theorem incSmul (c : F) (u : E F w) : inc w (c • u) = c • inc w u := by
  ext i j
  by_cases h : w i > w j <;> simp [inc,h]

variable [CompleteSpace F]

private def dF (w : Fin a → ℤ) (Z : M F a) (x : E F w) : E F w →L[F] E F w :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => pr w (dM w Z x v)
      map_add' := by
        intro u v
        unfold dM
        rw [incAdd,mul_add,add_mul,add_sub_add_comm,mul_add]
        rfl
      map_smul' := by
        intro c v
        unfold dM
        rw [incSmul,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.mul_smul]
        rfl }

private theorem taylor (hZ : ‖Z‖ ≤ B) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    {r : ℝ} (h1 : ‖x-z‖ ≤ r) (h2 : ‖y-z‖ ≤ r) :
    ‖f w Z x - f w Z y - dF w Z z (x-y)‖ ≤ B * r * ‖x-y‖ :=
  (prBound _ w).trans (transfer hZ hy hz (x-y) _ (conjLip hZ hx hy) (conjDiff Z x y) h1 h2)

private theorem dFLip (hZ : ‖Z‖ ≤ B) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1)
    {r : ℝ} (h1 : ‖x-z‖ ≤ r) : ‖dF w Z x - dF w Z z‖ ≤ B * r := by
  have hr := (norm_nonneg _).trans h1
  have hb := (norm_nonneg _).trans hZ
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb hr) fun v => ?_
  exact (prBound _ w).trans (transfer hZ hx hz v _ (dMBound hZ hx v) (dMEq Z x v) h1 h1)

private theorem strict (hB : 0 < B) (hZ : ‖Z‖ ≤ B) (hz : ‖z‖ < 1) :
    HasStrictFDerivAt (f w Z) (dF w Z z) z := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have hu : ∀ᶠ x in 𝓝 z, ‖x‖ < 1 ∧ ‖x-z‖ ≤ c/B := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz),
      Metric.ball_mem_nhds z (div_pos hc hB)] with x hx h
    exact ⟨hx,le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using h)⟩
  rw [nhds_prod_eq]
  filter_upwards [hu.prod_mk hu] with p hp
  have ht := taylor hZ hp.1.1 hp.2.1 hz hp.1.2 hp.2.2
  rw [mul_div_cancel₀ _ hB.ne'] at ht
  exact ht

private theorem atZero (w : Fin a → ℤ) (Z : M F a) : conj w Z 0 = Z ∧
    ∀ v, dF w Z 0 v = df w Z v := by
  have hi : inc w (0:E F w) = 0 := by ext i j; simp [inc]
  have he : eta w (0:E F w) = 1 := by rw [eta,hi,add_zero]
  have heinv : (eta w (0:E F w))⁻¹ = 1 := by
    simpa only [he,one_mul] using etaInv (w := w) (0:E F w)
  have hc : conj w Z 0 = Z := by rw [conj,heinv,he,one_mul,mul_one]
  refine ⟨hc,fun v => ?_⟩
  change pr w (dM w Z 0 v) = _
  rw [dM,heinv,hc,one_mul]
  rfl

end
open scoped Matrix.Norms.Elementwise

theorem deriv {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [ProperSpace F] {a : ℕ} (w : Fin a → ℤ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ Z : M F a, (∀ i j, ‖Z i j‖ ≤ B) → ∀ r : ℝ, 0 < r → r ≤ 1/c →
      (∀ x : E F w, ‖x‖ ≤ r → HasStrictFDerivAt (f w Z) (fderiv F (f w Z) x) x ∧
        ∀ i j, ‖(conj w Z x-Z) i j‖ ≤ c*r) ∧
      (∀ x : E F w, fderiv F (f w Z) 0 x = df w Z x) ∧
      (∀ x : E F w, ‖x‖ ≤ r → ‖fderiv F (f w Z) x - fderiv F (f w Z) 0‖ ≤ c*r) ∧
      (∀ x : E F w, ‖x‖ ≤ r → ∀ y : E F w, ‖y‖ ≤ r →
        ‖f w Z x - f w Z y - df w Z (x-y)‖ ≤ c*r*‖x-y‖) := by
  refine ⟨B+1,by linarith,?_⟩
  intro Z hZ r hr hr'
  have hb : 0 < B := by linarith
  have hz := (Matrix.norm_le_iff hb.le).mpr hZ
  have hr1 : r < 1 := hr'.trans_lt ((div_lt_one (by linarith : 0 < B+1)).mpr (by linarith))
  have h0 : ‖(0:E F w)‖ < 1 := by simp
  have H (x : E F w) (hx : ‖x‖ < 1) := strict hb hz hx
  have he (x : E F w) (hx : ‖x‖ < 1) := (H x hx).hasFDerivAt.fderiv
  have hl : B*r ≤ (B+1)*r := by nlinarith
  obtain ⟨hconj,hdf⟩ := atZero w Z
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    have hs := hx.trans_lt hr1
    rw [he x hs]
    refine ⟨H x hs,fun i j => ?_⟩
    have ht := conjLip hz hs h0
    rw [hconj,sub_zero] at ht
    exact (Matrix.norm_apply_le_norm _).trans (ht.trans
      ((mul_le_mul_of_nonneg_left hx hb.le).trans hl))
  · rw [he 0 h0]
    exact hdf
  · intro x hx
    have hs := hx.trans_lt hr1
    rw [he x hs,he 0 h0]
    exact (dFLip hz hs h0 (by rwa [sub_zero] : ‖x-0‖ ≤ r)).trans hl
  intro x hx y hy
  rw [← hdf]
  exact (taylor hz (hx.trans_lt hr1) (hy.trans_lt hr1) h0 (by rwa [sub_zero] : ‖x-0‖ ≤ r)
    (by rwa [sub_zero])).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

end H16
end

section
namespace H16
open IsUltrametricDist
open scoped NNReal

theorem bijBall {F V : Type*} [NontriviallyNormedField F] [NormedAddCommGroup V]
    [NormedSpace F V] [IsUltrametricDist V] [CompleteSpace V]
    (A : V ≃L[F] V) (f : V → V) (r : ℝ) (hr : 0 < r)
    (he : ∀ x : V, ‖x‖ ≤ r → ∀ y : V, ‖y‖ ≤ r →
      ‖A.symm (f x - f y) - (x-y)‖ ≤ (1/2:ℝ)*‖x-y‖) :
    Set.InjOn f {x : V | ‖x‖ ≤ r} ∧
    (f '' {x : V | ‖x‖ ≤ r} = {y : V | ∃ x, ‖x‖ ≤ r ∧ y = f 0 + A x}) ∧
    (∀ x : V, ‖x‖ ≤ r → ∀ y : V, ‖y‖ ≤ r →
      dist (A.symm (f x)) (A.symm (f y)) = dist x y) := by
  have hz : ‖(0:V)‖ ≤ r := by simpa using hr.le
  have hi (x : V) (hx : ‖x‖ ≤ r) (y : V) (hy : ‖y‖ ≤ r) :
      dist (A.symm (f x)) (A.symm (f y)) = dist x y := by
    by_cases h : x = y
    · simp [h]
    have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hlt : ‖A.symm (f x - f y) - (x-y)‖ < ‖x-y‖ :=
      (he x hx y hy).trans_lt (by linarith)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← norm_neg (x-y)]
    apply norm_eq_of_add_norm_lt_max
    rw [norm_neg, ← sub_eq_add_neg]
    exact hlt.trans_le (le_max_right _ _)
  refine ⟨?_,?_,hi⟩
  · intro x hx y hy h
    have ht := hi x hx y hy
    rw [h,dist_self] at ht
    exact dist_eq_zero.mp ht.symm
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨A.symm (f x - f 0),?_,?_⟩
    · rw [map_sub,← dist_eq_norm,hi x hx 0 hz,dist_zero_right]
      exact hx
    rw [A.apply_symm_apply]
    abel
  rintro ⟨x,hx,rfl⟩
  let B := {y : V | ‖y‖ ≤ r}
  let T := fun y => x - A.symm (f y - f 0) + y
  have hself : Set.MapsTo T B B := by
    intro y hy
    change ‖T y‖ ≤ r
    have heq : T y = x + (y - A.symm (f y - f 0)) := by unfold T; abel
    rw [heq]
    refine (norm_add_le_max _ _).trans (max_le hx ?_)
    rw [norm_sub_rev]
    have hu := he y hy 0 hz
    rw [sub_zero] at hu
    exact hu.trans (by change ‖y‖ ≤ r at hy; linarith)
  have hc : ContractingWith (1/2:ℝ≥0) (hself.restrict T B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    change dist (T y.val) (T z.val) ≤ ((↑(1/2:ℝ≥0)):ℝ) * dist y.val z.val
    have heq : T y - T z = (y.val - z.val) - A.symm (f y - f z) := by
      unfold T
      simp only [map_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm,heq,norm_sub_rev]
    simpa using he y.val y.property z.val z.property
  have hcomplete : IsComplete B := (isClosed_le continuous_norm continuous_const).isComplete
  obtain ⟨z,hz',hfix,_⟩ := hc.exists_fixedPoint' hcomplete hself (show (0:V) ∈ B from hz)
    (edist_ne_top _ _)
  have heq : x = A.symm (f z - f 0) := sub_eq_zero.mp (add_eq_right.mp hfix.eq)
  refine ⟨z,hz',?_⟩
  rw [heq,A.apply_symm_apply]
  abel

end H16
end

section
namespace H16
open Set MeasureTheory Metric TopologicalSpace
variable {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V] [ProperSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

private lemma pushBall (g : V → V) (r : ℝ)
    (hi : ∀ x ∈ closedBall (0:V) r, ∀ y ∈ closedBall (0:V) r,
      dist (g x) (g y) = dist x y)
    (he : g '' closedBall (0:V) r = closedBall (g 0) r)
    (μ : Measure V) [μ.IsAddHaarMeasure] (hm : AEMeasurable g (μ.restrict (closedBall 0 r))) :
    (μ.restrict (closedBall 0 r)).map g = μ.restrict (closedBall (g 0) r) := by
  classical
  have : IsFiniteMeasure (μ.restrict (closedBall (g 0) r)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let C : Set (Set V) := {S | ∃ (y : V) (t : ℝ), 0 < t ∧ S = ball y t}
  have hc : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨y,t,_,rfl⟩
      exact isOpen_ball
    intro y W hy hw
    obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp hw y hy
    exact ⟨_,⟨y,t,ht,rfl⟩,mem_ball_self ht,ht'⟩
  have hp : IsPiSystem C := by
    rintro _ ⟨y,t,ht,rfl⟩ _ ⟨z,u,hu,rfl⟩ hn
    rcases IsUltrametricDist.ball_subset_trichotomy y z t u with h|h|h
    · exact ⟨y,t,ht,inter_eq_self_of_subset_left h⟩
    · exact ⟨z,u,hu,inter_eq_self_of_subset_right h⟩
    exact (hn.ne_empty (disjoint_iff_inter_eq_empty.mp h)).elim
  symm
  apply ext_of_generate_finite C (BorelSpace.measurable_eq.trans hc.borel_eq_generateFrom) hp
  · rintro _ ⟨y,s,_,rfl⟩
    rw [Measure.restrict_apply measurableSet_ball,Measure.map_apply_of_aemeasurable hm
      measurableSet_ball,Measure.restrict_apply' measurableSet_closedBall]
    rcases (ball y s ∩ closedBall (g 0) r).eq_empty_or_nonempty with he'|⟨z,hy,hz⟩
    · have hem : g ⁻¹' ball y s ∩ closedBall (0:V) r = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro z ⟨hb,hz⟩
        have h : g z ∈ ball y s ∩ closedBall (g 0) r :=
          ⟨hb,he ▸ mem_image_of_mem g hz⟩
        rw [he'] at h
        exact h
      rw [he',hem]
    rw [← he] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    have h' : g x ∈ closedBall (g 0) r := by rw [← he]; exact mem_image_of_mem _ hx
    rw [IsUltrametricDist.ball_eq_of_mem hy,IsUltrametricDist.closedBall_eq_of_mem h']
    have hp' : g ⁻¹' ball (g x) s ∩ closedBall (0:V) r = ball x s ∩ closedBall x r := by
      rw [← IsUltrametricDist.closedBall_eq_of_mem hx]
      ext z
      simp only [mem_inter_iff,mem_preimage,mem_ball]
      exact and_congr_left fun hz => by rw [hi z hz x hx]
    rw [hp']
    have ht : (fun z => g x - x + z) ⁻¹' (ball (g x) s ∩ closedBall (g x) r) =
        ball x s ∩ closedBall x r := by
      ext z
      have hd : dist (g x - x + z) (g x) = dist z x := by
        simpa using dist_add_left (g x - x) z x
      simp only [mem_preimage,mem_inter_iff,mem_ball,mem_closedBall,hd]
    rw [← ht,measure_preimage_add]
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,univ_inter]
    have ht : (fun z => g 0 + z) ⁻¹' closedBall (g 0) r = closedBall (0:V) r := by
      ext z
      simp [mem_closedBall]
    rw [← ht,measure_preimage_add]

theorem pushIso {F V : Type*} [NontriviallyNormedField F] [NormedAddCommGroup V] [NormedSpace F V]
    [IsUltrametricDist V] [ProperSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (A : V ≃L[F] V) (f : V → V) (r : ℝ) (_hr : 0 < r)
    (hi : ∀ x : V, ‖x‖ ≤ r → ∀ y : V, ‖y‖ ≤ r →
      dist (A.symm (f x)) (A.symm (f y)) = dist x y)
    (he : f '' {x : V | ‖x‖ ≤ r} = {y : V | ∃ x, ‖x‖ ≤ r ∧ y = f 0 + A x}) :
    ∀ (μ : Measure V) [μ.IsAddHaarMeasure], ∃ k : NNReal, 0 < k ∧
      Measure.map f (μ.restrict {x : V | ‖x‖ ≤ r}) =
        k • μ.restrict (f '' {x : V | ‖x‖ ≤ r}) := by
  intro μ _
  let g := fun x => A.symm (f x)
  have hb : {x : V | ‖x‖ ≤ r} = closedBall 0 r := by ext; simp
  rw [hb] at he ⊢
  have hd (x : V) (hx : x ∈ closedBall (0:V) r) (y : V) (hy : y ∈ closedBall (0:V) r) :
      dist (g x) (g y) = dist x y := hi x (by simpa using hx) y (by simpa using hy)
  have hl : LipschitzOnWith 1 g (closedBall (0:V) r) := by
    exact lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by simp [hd x hx y hy]
  have hm := hl.continuousOn.aemeasurable (μ := μ) measurableSet_closedBall
  have hfg : A ∘ g = f := by ext; simp [g]
  have ha : A '' closedBall (g 0) r = f '' closedBall (0:V) r := by
    rw [he]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z - g 0,by simpa [mem_closedBall,dist_eq_norm] using hz,
        by simp [g,map_sub]⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨g 0 + x,by simpa using hx,by simp [g]⟩
  have hg : g '' closedBall (0:V) r = closedBall (g 0) r := by
    apply Set.image_injective.mpr A.injective
    rw [image_image,← Function.comp_def,hfg,ha]
  have hA : (μ.map A).IsAddHaarMeasure := A.isAddHaarMeasure_map μ
  refine ⟨Measure.addHaarScalarFactor (μ.map A) μ,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,?_⟩
  have hs := ((isCompact_closedBall (g 0) r).image A.continuous).measurableSet
  have hmap := AEMeasurable.map_map_of_aemeasurable A.continuous.measurable.aemeasurable hm
  rw [hfg,pushBall g r hd hg μ hm] at hmap
  rw [← hmap,← ha,← Measure.restrict_smul,← Measure.isAddLeftInvariant_eq_smul (μ.map A) μ,
    Measure.restrict_map A.continuous.measurable hs,Set.preimage_image_eq _ A.injective]
end H16
end

section
namespace H16
open scoped Classical in
theorem plus : ((∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
 [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ) (w:Fin a → ℤ) (q B:ℝ), 1<a → 1<q → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 let E := P → F
 let ι : E → M := fun x i j => if h:w i>w j then x ⟨(i,j),h⟩ else 0
 let pr := fun Z:M => fun k:P => Z k.val.1 k.val.2
 let η := fun x:E => (1:M)+ι x
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 ∃ c C:ℕ, 1≤c ∧ ∀ c':ℕ, c≤c' → ∀ (n s L:ℕ) (Z:M), n+C<L →
 (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let m := c'*(n+s+1)
 let ball := {x:E | ‖x‖≤q^(-(m:ℝ))}
 let f := fun x:E => pr ((η x)⁻¹*Z*η x)
 ∃ A:E ≃L[F] E,
 (∀ x,A x=pr (Z*ι x-ι x*Z)) ∧
 HasStrictFDerivAt f A.toContinuousLinearMap 0 ∧
 ‖A.symm.toContinuousLinearMap‖≤q^(((n+C:ℕ):ℝ)) ∧
 Set.InjOn f ball ∧
 f '' ball={y:E | ∃ x∈ball,y=f 0+A x} ∧
 (∀ y:E,‖y-f 0‖≤q^(-((m+n+C:ℕ):ℝ)) → y∈f '' ball) ∧
 (∀ x∈ball,HasStrictFDerivAt f (fderiv F f x) x ∧
   ‖LinearMap.det (fderiv F f x).toLinearMap‖=‖LinearMap.det A.toLinearMap‖) ∧
 ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
 ∃ k:NNReal,0<k ∧ MeasureTheory.Measure.map f (μ.restrict ball)=k • μ.restrict (f '' ball))) := by
  classical
  intro F _ _ _ _ _ _ a w q B _ hq hB
  obtain ⟨C,hC⟩ := mkEquiv F w hq hB
  obtain ⟨b,hb,hder⟩ := deriv (F:=F) w hB
  obtain ⟨ε,hε,hstable⟩ := detStable F (E F w)
  obtain ⟨c,hc,hs⟩ := qsmall C hq hb hε
  refine ⟨c,C,hc,?_⟩
  intro c' hc' n s L Z hL hz he hv
  obtain ⟨A,hA,hA'⟩ := hC n L Z hL hz he hv
  let m := c'*(n+s+1)
  let r := q^(-(m:ℝ))
  have hq0 : 0<q := by linarith
  have hr : 0<r := Real.rpow_pos_of_pos hq0 _
  obtain ⟨hrb,hrε,hrh⟩ := hs c' hc' n s
  obtain ⟨hd,hD,hD',hd'⟩ := hder Z hz r hr hrb
  have ha : fderiv F (f w Z) 0 = A.toContinuousLinearMap := by
    ext x
    exact congrFun ((hD x).trans (hA x).symm) _
  have hi : ‖A.symm.toContinuousLinearMap‖ * (b*r) ≤ q^(n+C)*(b*r) :=
    mul_le_mul_of_nonneg_right hA' (by positivity)
  have hball (x:E F w) (hx:‖x‖≤r) (y:E F w) (hy:‖y‖≤r) :
      ‖A.symm (f w Z x - f w Z y) - (x-y)‖ ≤ (1/2:ℝ)*‖x-y‖ := by
    have hl := hd' x hx y hy
    rw [← hA] at hl
    have heq : A.symm (f w Z x - f w Z y) - (x-y) =
        A.symm (f w Z x - f w Z y - A (x-y)) := by rw [map_sub A.symm _ (A (x-y)), A.symm_apply_apply]
    rw [heq]
    apply (A.symm.toContinuousLinearMap.le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hi.trans hrh) (norm_nonneg _)
  obtain ⟨hinj,himage,hiso⟩ := bijBall A (f w Z) r hr hball
  have hd0 := (hd 0 (by simpa using hr.le)).1
  rw [ha] at hd0
  refine ⟨A,hA,hd0,?_,hinj,himage,?_,?_,pushIso A (f w Z) r hr hiso himage⟩
  · rwa [Real.rpow_natCast]
  · intro y hy
    change y ∈ f w Z '' {x | ‖x‖ ≤ r}
    change ‖y - f w Z 0‖ ≤ q^(-((m+n+C:ℕ):ℝ)) at hy
    rw [himage]
    refine ⟨A.symm (y-f w Z 0),?_,?_⟩
    · apply (A.symm.toContinuousLinearMap.le_opNorm _).trans
      apply (mul_le_mul hA' hy (norm_nonneg _) (by positivity)).trans
      rw [qneg hq,Nat.add_assoc m n C,pow_add q m (n+C),mul_inv, mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
      exact le_of_eq (qneg hq m).symm
    · rw [A.apply_symm_apply,add_sub_cancel]
  · intro x hx
    refine ⟨(hd x hx).1,hstable A _ ?_⟩
    have hD'' := hD' x hx
    rw [ha] at hD''
    exact (mul_le_mul_of_nonneg_left hD'' (norm_nonneg _)).trans_lt (hi.trans_lt hrε)
end H16
end

section
namespace H16
open MeasureTheory Set

theorem avgZero {X K : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure K) [IsProbabilityMeasure ν] (D : Set X) (hD : IsCompact D)
    (f : X → K → ℂ) (hf : Continuous (Function.uncurry f)) (z : ℂ)
    (h0 : ∀ x ∈ D, (∫ k, f x k ∂ν) = 0)
    (hz : ∀ k, (∫ x in D, f x k ∂μ) = z) : z = 0 := by
  have hint (v : ContinuousMap K ℂ) : Integrable v ν :=
    integrableOn_univ.mp (v.continuous.continuousOn.integrableOn_compact isCompact_univ)
  let L : ContinuousMap K ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun v => ∫ k, v k ∂ν
      map_add' := fun v w => integral_add (hint v) (hint w)
      map_smul' := fun c v => integral_smul c v }
  have hL (v : ContinuousMap K ℂ) : ‖L v‖ ≤ 1 * ‖v‖ := by
    change ‖∫ k, v k ∂ν‖ ≤ 1 * ‖v‖
    simpa only [probReal_univ,mul_one,one_mul] using
      norm_integral_le_of_norm_le_const (μ := ν) (f := v) (ae_of_all _ v.norm_coe_le_norm)
  let av := L.mkContinuous 1 hL
  let v : X → ContinuousMap K ℂ := fun x =>
    ⟨f x,hf.comp (continuous_const (y:=x) |>.prodMk continuous_id)⟩
  have hv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry v hf
  have hi : Integrable v (μ.restrict D) := hv.continuousOn.integrableOn_compact hD
  have he (k : K) : (∫ x in D, v x ∂μ) k = z :=
    (ContinuousMap.integral_apply hi k).trans (hz k)
  have h : (∫ x in D, av (v x) ∂μ) = 0 := by
    exact setIntegral_eq_zero_of_forall_eq_zero h0
  rw [av.integral_comp_comm hi] at h
  change (∫ k, (∫ x in D, v x ∂μ) k ∂ν) = 0 at h
  simpa only [he,integral_const,probReal_univ,one_smul] using h

end H16
end

section
namespace H16
open MeasureTheory Set
noncomputable section

theorem scaleChoice {q d : ℝ} (hq : 1 < q) (hd : 1 ≤ d) (c₀ C h R : ℕ) :
    ∃ c A : ℕ, c₀ ≤ c ∧ 1 ≤ c ∧ 1 ≤ A ∧ ∀ n s L : ℕ, A*(n+s+1) < L →
      let m := c*(n+s+1)
      n+C < L ∧ R+m+n+C ≤ L ∧ q^(-(m:ℝ)) ≤ 1/d ∧
      q^(s:ℝ)*(d*q^(-(m:ℝ))) ≤ q^(-(h:ℝ)) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt d hq
  let c := c₀ + N + h + 1
  refine ⟨c,c+(C+R+1),by unfold c;omega,by unfold c;omega,by omega,?_⟩
  intro n s L hL m
  have hm : N+h+s ≤ m := by
    dsimp [m,c]
    rw [Nat.mul_add,Nat.mul_one]
    have h' := Nat.mul_le_mul_right (n+s) (show 1 ≤ c₀ + N + h + 1 by omega)
    omega
  have hl : m + n + C + R < L := by
    rw [Nat.add_mul,Nat.mul_add (C+R+1),Nat.mul_one] at hL
    have h' := Nat.mul_le_mul_right (n+s) (show 1 ≤ C+R+1 by omega)
    dsimp [m]
    omega
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdb : d * q^(-(m:ℝ)) ≤ q^(-(h:ℝ) - s) := by
    calc
      _ ≤ q^(N:ℝ) * q^(-(m:ℝ)) :=
        mul_le_mul_of_nonneg_right (by rw [Real.rpow_natCast]; exact hN.le) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        have h' : (N:ℝ) + h + s ≤ m := by exact_mod_cast hm
        linarith
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [le_div_iff₀ (zero_lt_one.trans_le hd),mul_comm]
    exact hdb.trans (Real.rpow_le_one_of_one_le_of_nonpos hq.le (by
      have : (0:ℝ) ≤ h := by positivity
      have : (0:ℝ) ≤ s := by positivity
      linarith))
  · apply (mul_le_mul_of_nonneg_left hdb (show 0 ≤ q^(s:ℝ) by positivity)).trans
    rw [← Real.rpow_add hq0,add_sub_cancel]

variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}
def twist (π : F) (l : Fin a → ℤ) (Z : M F a) : M F a :=
  (Matrix.diagonal fun i => π^(l i))⁻¹ * Z * (Matrix.diagonal fun i => π^(l i))

theorem twistEntry {π : F} (hπ : π ≠ 0) (l : Fin a → ℤ) (Z : M F a) (i j : Fin a) :
    twist π l Z i j = π^(l j-l i) * Z i j := by
  have he : (Matrix.diagonal fun r => π^(l r))⁻¹ =
      Matrix.diagonal fun r => (π^(l r))⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [hπ,zpow_ne_zero]
  unfold twist
  rw [he,Matrix.mul_diagonal,Matrix.diagonal_mul,zpow_sub₀ hπ,div_eq_mul_inv]
  ring

theorem twistNorm {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (l : Fin a → ℤ) (Z : M F a) (i j : Fin a) :
    ‖twist π l Z i j‖ = q^((l i:ℝ)-l j) * ‖Z i j‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : π ≠ 0 := norm_pos_iff.mp (by rw [hπ]; positivity)
  rw [twistEntry hπ0,norm_mul,norm_zpow,hπ,← Real.rpow_intCast,Real.inv_rpow hq0.le,
    ← Real.rpow_neg hq0.le,Int.cast_sub,neg_sub]

theorem twistSmall {π : F} {q d : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    {w l : Fin a → ℤ} {s L : ℕ}
    (hL : ∀ i j, w i > w j → (L:ℤ) ≤ l i - l j)
    (hs : ∀ i j, w i = w j → |l i - l j| ≤ (s:ℤ))
    {Z : M F a} (hZ : ∀ i j, ‖Z i j‖ ≤ d) (i j : Fin a) (hij : w i ≤ w j) :
    ‖twist π l Z i j‖ ≤ q^(s:ℝ) * d := by
  have hb : l i-l j ≤ (s:ℤ) := by
    rcases hij.eq_or_lt with e|e
    · exact (le_abs_self _).trans (hs i j e)
    · have := hL j i e
      omega
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [twistNorm hq hπ]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hb))
    (hZ i j) (norm_nonneg _) (by positivity)

theorem smallShift {π : F} {q : ℝ} (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    {w l : Fin a → ℤ} {L R d : ℕ} (hd : R+d ≤ L)
    (hL : ∀ i j, w i > w j → (L:ℤ) ≤ l i - l j)
    {U : M F a} (hu : ∀ i j,w i ≤ w j → U i j = 0) (hb : ∀ i j, ‖U i j‖ ≤ q^(R:ℝ)) :
    ∃ v : E F w, ‖v‖ ≤ q^(-(d:ℝ)) ∧ twist π l (inc w v) = U := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : π ≠ 0 := norm_pos_iff.mp (by rw [hπ]; positivity)
  let W := twist π (-l) U
  refine ⟨pr w W, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,?_⟩
  · rintro ⟨⟨i,j⟩,hij⟩
    change ‖twist π (-l) U i j‖ ≤ _
    rw [twistNorm hq hπ]
    apply (mul_le_mul_of_nonneg_left (hb i j) (by positivity)).trans
    rw [← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    simp only [Pi.neg_apply, Int.cast_neg]
    have h₁ : (L:ℝ) ≤ (l i:ℝ)-l j := by exact_mod_cast hL i j hij
    have h₂ : (R:ℝ) + d ≤ L := by exact_mod_cast hd
    linarith
  · ext i j
    rw [twistEntry hπ0]
    by_cases hij : w i > w j
    · simp only [inc,hij,↓reduceDIte,pr,W,twistEntry hπ0,Pi.neg_apply]
      rw [← mul_assoc, ← zpow_add₀ hπ0,show l j - l i + (-l j - -l i) = 0 by omega,zpow_zero,one_mul]
    · simp [inc,hij,hu i j (le_of_not_gt hij)]

end
end H16
end

section
namespace H16
open MeasureTheory Set

private theorem stable {F X : Type*} [NontriviallyNormedField F] [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedSpace F X]
    (D : Set X) (b : X) (A : X ≃L[F] X) (r δ : ℝ)
    (him : D = {y : X | ∃ x, ‖x‖ ≤ r ∧ y = b+A x})
    (hin : ∀ y : X, ‖y-b‖ ≤ δ → y ∈ D)
    (v : X) (hv : ‖v‖ ≤ δ) : (fun x => x+v) ⁻¹' D = D := by
  have hstep (u : X) (hu : ‖u‖ ≤ δ) (y : X) (hy : y ∈ D) : y+u ∈ D := by
    have hz := hin (b+u) (by simpa)
    rw [him] at hz hy ⊢
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨z,hz,ze⟩ := hz
    have hu' := add_left_cancel ze
    exact ⟨x+z,(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hz),
      by rw [map_add,hu',add_assoc]⟩
  ext y
  exact ⟨fun hy => by simpa using hstep (-v) (by simpa) (y+v) hy,hstep v hv y⟩

variable {F : Type*} [NontriviallyNormedField F] {a : ℕ} {w : Fin a → ℤ}

private theorem replaceLow {π : F} (hπ : π ≠ 0) (l : Fin a → ℤ)
    {τ : M F a → ℂ} {ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ X V : M F a, (∀ i j, ‖V i j‖ ≤ ε) → τ (X+V) = τ X)
    (Z Y : M F a)
    (hb : ∀ i j, w i ≤ w j → ‖twist π l (Y-Z) i j‖ ≤ ε) :
    τ (twist π l Y) = τ (twist π l (proj w Z + inc w (pr w Y))) := by
  let W := proj w Z + inc w (pr w Y)
  have h : ∀ i j, ‖(twist π l Y - twist π l W) i j‖ ≤ ε := by
    intro i j
    rw [Matrix.sub_apply,twistEntry hπ,twistEntry hπ,←mul_sub]
    by_cases hij : w i > w j
    · simpa [W,proj,inc,pr,hij] using he
    · have hh := hb i j (le_of_not_gt hij)
      simpa [W,proj,inc,hij,twistEntry hπ] using hh
  simpa using ht (twist π l W) _ h

theorem pushZero [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
    {π : F} (hπ : π ≠ 0) (l : Fin a → ℤ) (Z : M F a)
    (K : AddSubgroup (M F a)) [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] (hK : IsCompact (K : Set (M F a)))
    (τ : M F a → ℂ) (ht : IsLocallyConstant τ)
    {ε : ℝ} (he : 0 ≤ ε)
    (htv : ∀ X V : M F a, (∀ i j, ‖V i j‖ ≤ ε) → τ (X+V) = τ X)
    (ht0 : ∀ X : M F a, (∫ U : K, τ (X+(U:M F a)) ∂ν) = 0)
    (r δ : ℝ) (A : E F w ≃L[F] E F w)
    (hsmall : ∀ U ∈ K, ∃ v : E F w, ‖v‖ ≤ δ ∧ twist π l (inc w v) = U)
    (hbound : ∀ x : E F w, ‖x‖ ≤ r → ∀ i j, w i ≤ w j →
      ‖twist π l (conj w Z x - Z) i j‖ ≤ ε)
    (μ : Measure (E F w)) [μ.IsAddHaarMeasure]
    (him : f w Z '' {x | ‖x‖ ≤ r} = {y | ∃ x, ‖x‖ ≤ r ∧ y = f w Z 0 + A x})
    (hin : ∀ y : E F w, ‖y-f w Z 0‖ ≤ δ → y ∈ f w Z '' {x | ‖x‖ ≤ r})
    (hf : ContinuousOn (f w Z) {x | ‖x‖ ≤ r})
    (hmap : ∃ k : NNReal, 0 < k ∧ Measure.map (f w Z) (μ.restrict {x | ‖x‖ ≤ r}) =
      k • μ.restrict (f w Z '' {x | ‖x‖ ≤ r})) :
    (∫ x in {x : E F w | ‖x‖ ≤ r}, τ (twist π l (conj w Z x)) ∂μ) = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := {x : E F w | ‖x‖ ≤ r}
  let D := f w Z '' B
  have hB : IsCompact B := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0:E F w) r
  have hD : IsCompact D := hB.image_of_continuousOn hf
  let W := fun y : E F w => twist π l (proj w Z + inc w y)
  have hw : Continuous W := by
    have hinc : Continuous (inc (F:=F) w) := by
      apply continuous_matrix
      intro i j
      by_cases hij : w i > w j
      · simp only [inc,hij,↓reduceDIte]
        exact continuous_apply _
      · simp only [inc,hij,↓reduceDIte]
        exact continuous_const
    exact (continuous_const.matrix_mul (continuous_const.add hinc)).matrix_mul continuous_const
  let T := fun y => τ (W y)
  have ht' : Continuous T := ht.continuous.comp hw
  have hz : (∫ y in D, T y ∂μ) = 0 := by
    apply avgZero μ ν D hD (fun y U => τ (W y + (U:M F a))) _
      _ (fun y _ => ht0 (W y))
    · intro U
      obtain ⟨v,hv,heq⟩ := hsmall U.val U.property
      have hinc (y : E F w) : inc w (y+v) = inc w y + inc w v := by
        ext i j
        by_cases hij : w i > w j <;> simp [inc,hij]
      have hW (y : E F w) : W y + (U:M F a) = W (y+v) := by
        unfold W
        rw [← heq,hinc,← add_assoc]
        unfold twist
        simp only [mul_add,add_mul]
      have hde : (MeasurableEquiv.addRight v) ⁻¹' D = D :=
        stable D (f w Z 0) A r δ him hin v hv
      have htr := setIntegral_map_equiv (μ:=μ) (MeasurableEquiv.addRight v) T D
      rw [hde,show Measure.map (MeasurableEquiv.addRight v) μ = μ from
        map_add_right_eq_self μ v] at htr
      simp_rw [hW]
      exact htr.symm
    · exact ht.continuous.comp ((hw.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨k,_,hk⟩ := hmap
  calc
    _ = ∫ x in B, T (f w Z x) ∂μ :=
      setIntegral_congr_fun hB.measurableSet fun x hx =>
        replaceLow (w:=w) hπ l he htv Z _ (hbound x hx)
    _ = ∫ y, T y ∂Measure.map (f w Z) (μ.restrict B) :=
      (integral_map (hf.aemeasurable hB.measurableSet) ht'.aestronglyMeasurable).symm
    _ = 0 := by
      unfold B
      rw [hk,integral_smul_nnreal_measure,hz,smul_zero]

end H16
end

section
open scoped Classical in
private theorem hcb16p0 : ((∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 (a:ℕ) (w:Fin a → ℤ) (q B:ℝ), 1<a → 1<q → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 ∃ C:ℕ, ∀ (n L:ℕ) (Z:M), n+C<L →
 (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let p:M := fun i j => if w i>w j then 0 else Z i j
 ‖D p‖=‖D Z‖ ∧ q^(-((n+C:ℕ):ℝ))≤
   ‖Matrix.det ((ad p).submatrix (fun i:P => i.val) (fun i:P => i.val))‖)) := by
  classical
  intro F _ _ a w q B _ hq hB
  obtain ⟨C,hC⟩ := H16.both F w hq hB
  refine ⟨C,?_⟩
  intro n L Z hL hz he hv
  obtain ⟨h,h',_⟩ := hC n L Z hL hz he hv
  exact ⟨h,h'⟩
end

section
open scoped Classical in
theorem hcb16p1 : ((∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
 [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ) (w:Fin a → ℤ) (q B:ℝ), 1<a → 1<q → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 let E := P → F
 let ι : E → M := fun x i j => if h:w i>w j then x ⟨(i,j),h⟩ else 0
 let pr := fun Z:M => fun k:P => Z k.val.1 k.val.2
 let η := fun x:E => (1:M)+ι x
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 ∃ c C:ℕ, 1≤c ∧ ∀ (n s L:ℕ) (Z:M), n+C<L →
 (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let m := c*(n+s+1)
 let ball := {x:E | ‖x‖≤q^(-(m:ℝ))}
 let f := fun x:E => pr ((η x)⁻¹*Z*η x)
 ∃ A:E ≃L[F] E,
 (∀ x,A x=pr (Z*ι x-ι x*Z)) ∧
 HasStrictFDerivAt f A.toContinuousLinearMap 0 ∧
 ‖A.symm.toContinuousLinearMap‖≤q^(((n+C:ℕ):ℝ)) ∧
 Set.InjOn f ball ∧
 f '' ball={y:E | ∃ x∈ball,y=f 0+A x} ∧
 (∀ y:E,‖y-f 0‖≤q^(-((m+n+C:ℕ):ℝ)) → y∈f '' ball) ∧
 (∀ x∈ball,HasStrictFDerivAt f (fderiv F f x) x ∧
   ‖LinearMap.det (fderiv F f x).toLinearMap‖=‖LinearMap.det A.toLinearMap‖) ∧
 ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
 ∃ k:NNReal,0<k ∧ MeasureTheory.Measure.map f (μ.restrict ball)=k • μ.restrict (f '' ball))) := by
  classical
  intro F _ _ _ _ _ _ a w q B ha hq hB
  obtain ⟨c,C,hc,h⟩ := H16.plus F a w q B ha hq hB
  exact ⟨c,C,hc,h c le_rfl⟩
end

section
open scoped Classical in
private theorem hcb16p2 : ((∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
 [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ) (w:Fin a → ℤ) (π:F) (q B:ℝ) (h R:ℕ),
 1<a → 1<q → ‖π‖=q⁻¹ → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 let E := P → F
 let ι : E → M := fun x i j => if hx:w i>w j then x ⟨(i,j),hx⟩ else 0
 let η := fun x:E => (1:M)+ι x
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 ∃ c A:ℕ, 1≤c ∧ 1≤A ∧
 ∀ K:AddSubgroup M,
 letI : MeasurableSpace K := borel K
 ∀ (ν:MeasureTheory.Measure K) [ν.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure ν]
 (τ:M → ℂ), IsCompact (K:Set M) → IsLocallyConstant τ →
 (∀ U∈K,(∀ i j,w i≤w j → U i j=0) ∧ ∀ i j,‖U i j‖≤q^(R:ℝ)) →
 (∀ X V:M,(∀ i j,‖V i j‖≤q^(-(h:ℝ))) → τ (X+V)=τ X) →
 (∀ X:M,(∫ U:K,τ (X+(U:M)) ∂ν)=0) →
 ∀ (n s L:ℕ) (lam:Fin a → ℤ) (Z:M), A*(n+s+1)<L →
 (∀ i j,w i>w j → (L:ℤ)≤lam i-lam j) →
 (∀ i j,w i=w j → |lam i-lam j|≤(s:ℤ)) →
 let t:M := Matrix.diagonal (fun i => π^(lam i))
 (∀ i j,‖Z i j‖≤B ∧ ‖(t⁻¹*Z*t) i j‖≤B) →
 (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let m := c*(n+s+1)
 (∀ x:E,‖x‖≤q^(-(m:ℝ)) → ∀ i j,w i≤w j →
   ‖(t⁻¹*((η x)⁻¹*Z*η x-Z)*t) i j‖≤q^(-(h:ℝ))) ∧
 ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
 (∫ x in {x:E | ‖x‖≤q^(-(m:ℝ))},τ (t⁻¹*(η x)⁻¹*Z*η x*t) ∂μ)=0)) := by
  classical
  intro F _ _ _ _ _ _ a w π q B h R ha hq hπ hB M P E ι η ad D
  obtain ⟨c₀,C,_,hp⟩ := H16.plus F a w q B ha hq hB
  obtain ⟨d,hd,hclose⟩ := H16.deriv (F:=F) w hB
  obtain ⟨c,A,hc₀,hc,hA,hscale⟩ := H16.scaleChoice hq hd c₀ C h R
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hπ0 : π ≠ 0 := norm_pos_iff.mp (by rw [hπ]; positivity)
  refine ⟨c,A,hc,hA,?_⟩
  intro K
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  intro ν _ _ τ hK ht hu htv ht0 n s L lam Z hL hgap hsame t hZ hZap hD m
  obtain ⟨hLC,hshift,hr,hbound⟩ := hscale n s L hL
  have hb (i j : Fin a) : ‖Z i j‖ ≤ B := (hZ i j).1
  let r := q^(-(m:ℝ))
  have hcj := (hclose Z hb r (by unfold r; positivity) hr).1
  have hsmall (x : E) (hx : ‖x‖ ≤ r) (i j : Fin a) (hij : w i ≤ w j) :
      ‖H16.twist π lam (H16.conj w Z x - Z) i j‖ ≤ q^(-(h:ℝ)) :=
    (H16.twistSmall hq hπ hgap hsame (hcj x hx).2 i j hij).trans hbound
  refine ⟨hsmall,?_⟩
  intro μ _
  obtain ⟨T,_,_,_,_,him,hin,hf,hmap⟩ := hp c hc₀ n s L Z hLC hb hZap hD
  have hs (U : M) (hU : U ∈ K) : ∃ v : E,
      ‖v‖ ≤ q^(-((m+n+C:ℕ):ℝ)) ∧ H16.twist π lam (H16.inc w v) = U :=
    H16.smallShift hq hπ (by omega : R+(m+n+C)≤L) hgap (hu U hU).1 (hu U hU).2
  have hf' : ContinuousOn (H16.f w Z) {x : E | ‖x‖ ≤ r} :=
    fun x hx => (hf x hx).1.continuousAt.continuousWithinAt
  have hh := H16.pushZero hπ0 lam Z K ν hK τ ht (by positivity : 0 ≤ q^(-(h:ℝ)))
    htv ht0 r (q^(-((m+n+C:ℕ):ℝ))) T hs hsmall μ him hin hf' (hmap μ)
  simpa only [H16.twist,H16.conj,mul_assoc] using! hh
end

section
open MeasureTheory in

open scoped Classical in
private theorem hcb16p3 : (∀ (G:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
 (H:Subgroup G),
 letI : MeasurableSpace H := borel H
 ∀ (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
 (ν:MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure ν] (f:G → ℂ),
 IsCompact (H:Set G) → Continuous f →
 (∀ g:G,(∫ x:H,f (g*x.val) ∂ν)=0) → (∫ g:G,f g ∂μ)=0) := by
  classical
  intro G _ _ _ _ _ _ _ H
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  intro μ _ _ ν _ f hH hf h0
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  refine H16.avgZero μ ν Set.univ isCompact_univ (fun g k => f (g*k.val)) ?_
    (∫ g, f g ∂μ) (fun g _ => h0 g) ?_
  · exact hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  · intro k
    rw [setIntegral_univ]
    exact integral_mul_right_eq_self f k.val
end

theorem Conjectures.EdgePublic.HcLieAffineImagesAndGapVanishing : (by
  classical
  exact ((∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 (a:ℕ) (w:Fin a → ℤ) (q B:ℝ), 1<a → 1<q → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 ∃ C:ℕ, ∀ (n L:ℕ) (Z:M), n+C<L →
 (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let p:M := fun i j => if w i>w j then 0 else Z i j
 ‖D p‖=‖D Z‖ ∧ q^(-((n+C:ℕ):ℝ))≤
   ‖Matrix.det ((ad p).submatrix (fun i:P => i.val) (fun i:P => i.val))‖) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
 [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ) (w:Fin a → ℤ) (q B:ℝ), 1<a → 1<q → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 let E := P → F
 let ι : E → M := fun x i j => if h:w i>w j then x ⟨(i,j),h⟩ else 0
 let pr := fun Z:M => fun k:P => Z k.val.1 k.val.2
 let η := fun x:E => (1:M)+ι x
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 ∃ c C:ℕ, 1≤c ∧ ∀ (n s L:ℕ) (Z:M), n+C<L →
 (∀ i j,‖Z i j‖≤B) → (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let m := c*(n+s+1)
 let ball := {x:E | ‖x‖≤q^(-(m:ℝ))}
 let f := fun x:E => pr ((η x)⁻¹*Z*η x)
 ∃ A:E ≃L[F] E,
 (∀ x,A x=pr (Z*ι x-ι x*Z)) ∧
 HasStrictFDerivAt f A.toContinuousLinearMap 0 ∧
 ‖A.symm.toContinuousLinearMap‖≤q^(((n+C:ℕ):ℝ)) ∧
 Set.InjOn f ball ∧
 f '' ball={y:E | ∃ x∈ball,y=f 0+A x} ∧
 (∀ y:E,‖y-f 0‖≤q^(-((m+n+C:ℕ):ℝ)) → y∈f '' ball) ∧
 (∀ x∈ball,HasStrictFDerivAt f (fderiv F f x) x ∧
   ‖LinearMap.det (fderiv F f x).toLinearMap‖=‖LinearMap.det A.toLinearMap‖) ∧
 ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
 ∃ k:NNReal,0<k ∧ MeasureTheory.Measure.map f (μ.restrict ball)=k • μ.restrict (f '' ball)) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
 [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
 (a:ℕ) (w:Fin a → ℤ) (π:F) (q B:ℝ) (h R:ℕ),
 1<a → 1<q → ‖π‖=q⁻¹ → 1≤B →
 let M := Matrix (Fin a) (Fin a) F
 let P := {k:Fin a × Fin a // w k.1>w k.2}
 let E := P → F
 let ι : E → M := fun x i j => if hx:w i>w j then x ⟨(i,j),hx⟩ else 0
 let η := fun x:E => (1:M)+ι x
 let ad : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F := fun Z i j =>
   Z i.1 j.1*(if j.2=i.2 then 1 else 0)-(if i.1=j.1 then 1 else 0)*Z j.2 i.2
 let D := fun Z:M => (Matrix.charpoly (ad Z)).coeff a
 ∃ c A:ℕ, 1≤c ∧ 1≤A ∧
 ∀ K:AddSubgroup M,
 letI : MeasurableSpace K := borel K
 ∀ (ν:MeasureTheory.Measure K) [ν.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure ν]
 (τ:M → ℂ), IsCompact (K:Set M) → IsLocallyConstant τ →
 (∀ U∈K,(∀ i j,w i≤w j → U i j=0) ∧ ∀ i j,‖U i j‖≤q^(R:ℝ)) →
 (∀ X V:M,(∀ i j,‖V i j‖≤q^(-(h:ℝ))) → τ (X+V)=τ X) →
 (∀ X:M,(∫ U:K,τ (X+(U:M)) ∂ν)=0) →
 ∀ (n s L:ℕ) (lam:Fin a → ℤ) (Z:M), A*(n+s+1)<L →
 (∀ i j,w i>w j → (L:ℤ)≤lam i-lam j) →
 (∀ i j,w i=w j → |lam i-lam j|≤(s:ℤ)) →
 let t:M := Matrix.diagonal (fun i => π^(lam i))
 (∀ i j,‖Z i j‖≤B ∧ ‖(t⁻¹*Z*t) i j‖≤B) →
 (∀ i j,w i>w j → ‖Z i j‖≤B*q^(-(L:ℝ))) →
 q^(-(n:ℝ))≤‖D Z‖ →
 let m := c*(n+s+1)
 (∀ x:E,‖x‖≤q^(-(m:ℝ)) → ∀ i j,w i≤w j →
   ‖(t⁻¹*((η x)⁻¹*Z*η x-Z)*t) i j‖≤q^(-(h:ℝ))) ∧
 ∀ (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
 (∫ x in {x:E | ‖x‖≤q^(-(m:ℝ))},τ (t⁻¹*(η x)⁻¹*Z*η x*t) ∂μ)=0) ∧
∀ (G:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
 (H:Subgroup G),
 letI : MeasurableSpace H := borel H
 ∀ (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
 (ν:MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure ν] (f:G → ℂ),
 IsCompact (H:Set G) → Continuous f →
 (∀ g:G,(∫ x:H,f (g*x.val) ∂ν)=0) → (∫ g:G,f g ∂μ)=0)) := by
  exact ⟨hcb16p0,hcb16p1,hcb16p2,hcb16p3⟩
