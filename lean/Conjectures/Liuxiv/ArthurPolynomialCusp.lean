import Mathlib

/-! Successive minima give the normal form. Its positive-height stabilizer
rescales the translation parameter, so averaging all residues defines a linear
projection. The adjoint calculation pairs each translation with its inverse. -/

namespace PolynomialCusp

open Polynomial Matrix Finset
open scoped Classical
variable {k : Type} [Field k] [DecidableEq k]
abbrev Vec (k : Type) [Field k] := Fin 2 → Polynomial k
abbrev Gr (k : Type) [Field k] := Matrix.GeneralLinearGroup (Fin 2) (Polynomial k)
abbrev Forms (k : Type) [Field k] := (Vec k → ℕ) → ℂ

noncomputable def sz (h : ℕ) (a : Polynomial k) := if a = 0 then 0 else a.natDegree+h+1
noncomputable def std (h : ℕ) (v : Vec k) := max (sz 0 (v 0)) (sz h (v 1))
noncomputable def cusp (h : ℕ) (g : Gr k) (t : Polynomial k) (v : Vec k) :=
  let y := g.val *ᵥ v
  max (sz 0 (y 0+t*y 1)) (sz h (y 1))

def Good (N : Vec k → ℕ) :=
  (∀ v, N v = 0 ↔ v = 0) ∧ (∃ v, N v = 1) ∧
  (∀ v w, N (v+w) ≤ max (N v) (N w)) ∧
  (∀ (a : Polynomial k) v, a ≠ 0 → v ≠ 0 → N (a • v) = a.natDegree + N v)

noncomputable def shear (t : Polynomial k) : Gr k :=
  ⟨!![1,t;0,1],!![1,-t;0,1],by apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp,
    by apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp⟩
noncomputable def flip : Gr k :=
  ⟨!![0,1;1,0],!![0,1;1,0],by apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp,
    by apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp⟩

omit [DecidableEq k] in
lemma shear_add (t u : Polynomial k) : shear (t+u) = shear t * shear u := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shear,add_comm]

omit [DecidableEq k] in
@[simp] lemma shear_zero : shear (0 : Polynomial k) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shear]

omit [DecidableEq k] in
lemma shear_apply (t : Polynomial k) (v : Vec k) :
    (shear t).val *ᵥ v = ![v 0 + t*v 1,v 1] := by
  rw [mulVec_fin_two]
  simp [shear]

lemma cusp_shear (h : ℕ) (g : Gr k) (t : Polynomial k) :
    cusp h g t = std h ∘ (shear t * g).val.mulVec := by
  funext v
  rw [Function.comp_apply,Units.val_mul,← mulVec_mulVec,shear_apply]
  rfl

lemma cusp_zero (h : ℕ) (g : Gr k) : cusp h g 0 = std h ∘ g.val.mulVec := by
  rw [cusp_shear,shear_zero,one_mul]

omit [DecidableEq k] in
lemma compose (N : Vec k → ℕ) (g u : Gr k) :
    (N ∘ g.val.mulVec) ∘ u.val.mulVec = N ∘ (g*u).val.mulVec := by
  funext v
  simp only [Function.comp_apply,Units.val_mul,mulVec_mulVec]

omit [DecidableEq k] in
@[simp] lemma undo (g : Gr k) (x : Vec k) :
    (g⁻¹).val *ᵥ (g.val *ᵥ x) = x := by
  rw [mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec]

omit [DecidableEq k] in
@[simp] lemma undo' (g : Gr k) (x : Vec k) :
    g.val *ᵥ ((g⁻¹).val *ᵥ x) = x := by
  rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]

omit [DecidableEq k] in
lemma Good.trans {N : Vec k → ℕ} (h : Good N) (g : Gr k) :
    Good (N ∘ g.val.mulVec) := by
  have zero (v : Vec k) : g.val *ᵥ v = 0 ↔ v = 0 := by
    constructor
    · intro he
      have := congrArg (g⁻¹).val.mulVec he
      simpa only [undo,mulVec_zero] using this
    · rintro rfl;exact mulVec_zero _
  obtain ⟨u,hu⟩ := h.2.1
  refine ⟨fun v => (h.1 _).trans (zero v),⟨(g⁻¹).val *ᵥ u,?_⟩,?_,?_⟩
  · rw [Function.comp_apply,undo',hu]
  · intro v w
    rw [Function.comp_apply,mulVec_add]
    exact h.2.2.1 _ _
  · intro a v ha hv
    rw [Function.comp_apply,mulVec_smul]
    exact h.2.2.2 a _ ha (mt (zero v).mp hv)

lemma size_sum (h : ℕ) (a b : Polynomial k) : sz h (a+b) ≤ max (sz h a) (sz h b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have he := natDegree_add_le a b
  unfold sz
  split_ifs <;> omega

lemma size_mul (h : ℕ) (a b : Polynomial k) (ha : a ≠ 0) (hb : b ≠ 0) :
    sz h (a*b) = a.natDegree + sz h b := by
  simp [sz,mul_ne_zero ha hb,hb,natDegree_mul ha hb,add_assoc]

lemma std_good (h : ℕ) : Good (std (k:=k) h) := by
  refine ⟨?_,⟨![1,0],by simp [std,sz]⟩,?_,?_⟩
  · intro v
    constructor
    · intro he
      have h0 : v 0 = 0 := by unfold std sz at he;split_ifs at he <;> omega
      have h1 : v 1 = 0 := by unfold std sz at he;split_ifs at he <;> omega
      funext i
      fin_cases i <;> assumption
    · rintro rfl;simp [std,sz]
  · intro v w
    have h0 := size_sum 0 (v 0) (w 0)
    have h1 := size_sum h (v 1) (w 1)
    simp only [std,Pi.add_apply]
    omega
  · intro a v ha hv
    simp only [std,Pi.smul_apply,smul_eq_mul]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro hz
        apply hv
        funext i;fin_cases i <;> assumption
      rw [size_mul _ _ _ ha h1,h0,mul_zero]
      simp [sz]
    rw [size_mul _ _ _ ha h0]
    by_cases h1 : v 1 = 0
    · rw [h1,mul_zero];simp [sz]
    rw [size_mul _ _ _ ha h1]
    omega

end PolynomialCusp

namespace PolynomialCusp

open Polynomial Matrix Finset
open scoped Classical
variable {k : Type} [Field k] [DecidableEq k]
noncomputable def e₀ : Vec k := ![1,0]
noncomputable def e₁ : Vec k := ![0,1]

lemma norm_mul (N : Vec k → ℕ) (h : Good N) (v : Vec k) (hv : v ≠ 0) (a : Polynomial k) :
    N (a • v) = sz (N v-1) a := by
  by_cases e : a = 0
  · rw [e,zero_smul,(h.1 _).mpr rfl];simp [sz]
  have hpos : N v ≠ 0 := mt (h.1 _).mp hv
  rw [h.2.2.2 a v e hv,sz,ite_eq_right e]
  omega

lemma normal (N : Vec k → ℕ) (h : Good N) (le : N e₀ ≤ N e₁)
    (red : ∀ a : Polynomial k, N e₁ ≤ N ![a,1]) :
    N = std (N e₁-1) := by
  have n0 : (e₀ : Vec k) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have n1 : (e₁ : Vec k) ≠ 0 := fun e => one_ne_zero (congrFun e 1)
  have p0 : N e₀ ≠ 0 := mt (h.1 _).mp n0
  have p1 : N e₁ ≠ 0 := mt (h.1 _).mp n1
  have hmax (v : Vec k) :
      N v = max (sz (N e₀-1) (v 0)) (sz (N e₁-1) (v 1)) := by
    have form : (v 0) • e₀ + (v 1) • e₁ = v := by
      funext i;fin_cases i <;> simp [e₀,e₁,smul_eq_mul]
    have hu := h.2.2.1 ((v 0) • e₀) ((v 1) • e₁)
    rw [form,norm_mul N h _ n0,norm_mul N h _ n1] at hu
    have h2 : sz (N e₁-1) (v 1) ≤ N v := by
      by_cases hz : v 1 = 0
      · simp [hz,sz]
      have he : v + ((-(v 0 % v 1)) • e₀) = (v 1) • ![v 0/v 1,1] := by
        funext i
        fin_cases i
        · simp [e₀,smul_eq_mul]
          linear_combination -EuclideanDomain.mod_add_div (v 0) (v 1)
        · simp [e₀,smul_eq_mul]
      have hb := h.2.2.1 v ((-(v 0 % v 1)) • e₀)
      have hne : (![v 0/v 1,1] : Vec k) ≠ 0 := fun e => one_ne_zero (congrFun e 1)
      rw [he,h.2.2.2 _ _ hz hne,norm_mul N h _ n0] at hb
      have ht : sz (N e₀-1) (-(v 0 % v 1)) < sz (N e₁-1) (v 1) := by
        by_cases hZ : v 0 % v 1 = 0
        · simp [sz,hZ,hz]
        have hr := natDegree_lt_natDegree hZ (degree_mod_lt (v 0) hz)
        simp only [sz,ite_eq_right (neg_ne_zero.mpr hZ),ite_eq_right hz,natDegree_neg]
        omega
      have hl := red (v 0/v 1)
      have hr : sz (N e₁-1) (v 1) = (v 1).natDegree+N e₁ := by
        rw [sz,ite_eq_right hz]
        omega
      omega
    have eq : v + ((-v 1) • e₁) = (v 0) • e₀ := by
      funext i;fin_cases i <;> simp [e₀,e₁,smul_eq_mul]
    have hh := h.2.2.1 v ((-v 1) • e₁)
    have negsz : sz (N e₁-1) (-v 1) = sz (N e₁-1) (v 1) := by simp [sz]
    rw [eq,norm_mul N h _ n0,norm_mul N h _ n1,negsz] at hh
    omega
  have hmin : N e₀ = 1 := by
    obtain ⟨v,hv⟩ := h.2.1
    have hh := hmax v
    unfold sz at hh
    split_ifs at hh <;> omega
  funext v
  rw [hmax,hmin]
  rfl

lemma smallest {A : Type} (f : A → ℕ) (P : A → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have ex : ∃ n, ∃ a, P a ∧ f a = n := by obtain ⟨a,ha⟩ := h;exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec ex
  exact ⟨a,ha,fun y hy => he.le.trans (Nat.find_min' ex ⟨y,hy,rfl⟩)⟩

lemma reduce (N : Vec k → ℕ) (h : Good N) : ∃ n g, N = cusp n g 0 := by
  let Z (g : Gr k) := N ∘ g.val.mulVec
  obtain ⟨f,_,mi⟩ := smallest (fun g => Z g e₀) (fun _ => True) ⟨1,trivial⟩
  obtain ⟨g,eg,mg⟩ := smallest (fun g => Z g e₁) (fun g => Z g e₀ = Z f e₀) ⟨f,rfl⟩
  have le : Z g e₀ ≤ Z g e₁ := by
    have eq : Z (g*flip) e₀ = Z g e₁ := by
      unfold Z
      rw [Function.comp_apply,Function.comp_apply,Units.val_mul,← mulVec_mulVec]
      have hh : (flip : Gr k).val *ᵥ e₀ = e₁ := by rw [mulVec_fin_two]; simp [flip,e₀,e₁]
      rw [hh]
    exact eg.le.trans ((mi _ trivial).trans_eq eq)
  have red (a : Polynomial k) : Z g e₁ ≤ Z g ![a,1] := by
    have hs : Z (g*shear a) = Z g ∘ (shear a).val.mulVec := (compose _ _ _).symm
    have he : Z (g*shear a) e₀ = Z f e₀ := by
      rw [hs,Function.comp_apply,← eg,shear_apply]
      simp [e₀]
    have e := mg _ he
    rw [hs,Function.comp_apply,shear_apply] at e
    simpa [e₁] using e
  have hn := normal (Z g) (h.trans g) le red
  refine ⟨Z g e₁-1,g⁻¹,?_⟩
  rw [cusp_zero,← hn]
  funext v
  simp only [Z,Function.comp_apply,undo']

lemma transport {h j : ℕ} {g u : Gr k} (he : cusp h g 0 = cusp j u 0) :
    std h = std j ∘ (u*g⁻¹).val.mulVec := by
  rw [cusp_zero,cusp_zero] at he
  rw [← compose,← he]
  funext v
  simp only [Function.comp_apply,undo']

lemma height_le {h j : ℕ} (A : Gr k) (he : std h = std j ∘ A.val.mulVec) : j ≤ h := by
  by_contra! hn
  have hit (v : Vec k) (hv : std h v ≤ h+1) : (A.val *ᵥ v) 1 = 0 := by
    have e : std j (A.val *ᵥ v) ≤ h+1 := (congrFun he v).ge.trans hv
    have h1 := (le_max_right _ _).trans e
    rw [sz] at h1
    split at h1
    · assumption
    · omega
  have ha := hit e₀ (by simp [std,sz,e₀])
  have hb := hit e₁ (by simp [std,sz,e₁])
  rw [mulVec_fin_two] at ha hb
  simp [e₀,e₁] at ha hb
  have hunit : IsUnit A.val.det := (Matrix.GeneralLinearGroup.det A).isUnit
  rw [det_fin_two,ha,hb] at hunit
  simp at hunit

lemma unique_height {h j : ℕ} {g u : Gr k} (he : cusp h g 0 = cusp j u 0) : h = j :=
  le_antisymm (height_le _ (transport he.symm)) (height_le _ (transport he))

lemma classification (N : Vec k → ℕ) :
    Good N ↔ ∃! h : ℕ, ∃ g : Gr k, N = cusp h g 0 := by
  constructor
  · intro h
    obtain ⟨j,g,e⟩ := reduce N h
    exact ⟨j,⟨g,e⟩,fun t ⟨u,hu⟩ => unique_height (hu.symm.trans e)⟩
  · rintro ⟨j,⟨g,rfl⟩,_⟩
    rw [cusp_zero]
    exact (std_good _).trans _

lemma scale_of_stabilizer {h : ℕ} (hh : 0 < h) (A : Gr k)
    (he : std h = std h ∘ A.val.mulVec) :
    ∃ c : k, c ≠ 0 ∧ ∀ t : Polynomial k, shear t*A = A*shear (C c*t) := by
  have e : std h (A.val *ᵥ e₀) = 1 := by
    change (std h ∘ A.val.mulVec) e₀ = 1
    rw [← he]
    simp [std,sz,e₀]
  have hv : sz h ((A.val *ᵥ e₀) 1) ≤ 1 := (le_max_right _ _).trans_eq e
  rw [mulVec_fin_two] at hv
  simp [e₀] at hv
  have hz : A.val 1 0 = 0 := by unfold sz at hv;split at hv <;> first | assumption | omega
  have hunit : IsUnit A.val.det := (Matrix.GeneralLinearGroup.det A).isUnit
  rw [det_fin_two,hz,mul_zero,sub_zero,IsUnit.mul_iff] at hunit
  obtain ⟨a,ha,ea⟩ := Polynomial.isUnit_iff.mp hunit.1
  obtain ⟨b,hb,eb⟩ := Polynomial.isUnit_iff.mp hunit.2
  refine ⟨b/a,div_ne_zero hb.ne_zero ha.ne_zero,fun t => ?_⟩
  have hc : C a*C (b/a) = C b := by rw [← map_mul,mul_div_cancel₀ _ ha.ne_zero]
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [Units.val_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [shear,hz]
  rw [← ea,← eb,← mul_assoc,hc]
  ring

lemma frames {h : ℕ} (hh : 0 < h) {g u : Gr k} (he : cusp h g 0 = cusp h u 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ t, cusp h u t = cusp h g (C c*t) := by
  let A := u*g⁻¹
  have hs : std h = std h ∘ A.val.mulVec := transport he
  obtain ⟨c,hc,hm⟩ := scale_of_stabilizer hh A hs
  refine ⟨c,hc,fun t => ?_⟩
  have eh : shear t*u = A*(shear (C c*t)*g) := by
    rw [← mul_assoc,← hm,mul_assoc]
    simp [A]
  rw [cusp_shear,cusp_shear,eh,← compose,← hs]

end PolynomialCusp

namespace PolynomialCusp

open Polynomial Matrix Finset
open scoped Classical
variable {k : Type} [Field k] [DecidableEq k]
def Cong (P : Polynomial k) (g u : Gr k) := ∀ i j, P ∣ g.val i j - u.val i j

def Level (P : Polynomial k) (f : Forms k) :=
  ∀ (N : Vec k → ℕ) (g u : Gr k), Good N → Cong P g u →
    f (N ∘ g.val.mulVec) = f (N ∘ u.val.mulVec)

def Reps (P : Polynomial k) (S : Finset (Gr k)) :=
  ∀ g : Gr k, ∃! u, u ∈ S ∧ Cong P g u

variable {P : Polynomial k} {g u : Gr k}

omit [DecidableEq k] in
lemma Cong.symm (h : Cong P g u) : Cong P u g :=
  fun i j => by rw [← neg_sub];exact dvd_neg.mpr (h i j)

omit [DecidableEq k] in
lemma Cong.trans {v : Gr k} (h : Cong P g u) (he : Cong P u v) : Cong P g v :=
  fun i j => by simpa only [sub_add_sub_cancel] using dvd_add (h i j) (he i j)

omit [DecidableEq k] in
lemma Cong.left (h : Cong P g u) (v : Gr k) : Cong P (v*g) (v*u) := by
  intro i j
  rw [Units.val_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  apply dvd_sum
  intro l _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h l j) _

omit [DecidableEq k] in
lemma residue_test (hp : 0 < P.natDegree) (a b : Polynomial k) :
    P ∣ a-b ↔ ∀ i : Fin P.natDegree, (a % P).coeff i.val = (b % P).coeff i.val := by
  constructor
  · intro h i
    rw [Polynomial.mod_eq_of_dvd_sub h]
  · intro h
    have e : a % P = b % P := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      by_cases hi : i < P.natDegree
      · exact h ⟨i,hi⟩
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mod_lt a hp.ne').trans_le (not_lt.mp hi)),
        coeff_eq_zero_of_natDegree_lt ((natDegree_mod_lt b hp.ne').trans_le (not_lt.mp hi))]
    have eq := EuclideanDomain.mod_add_div a P
    rw [e] at eq
    refine ⟨a/P - b/P,?_⟩
    linear_combination (EuclideanDomain.mod_add_div b P) - eq

omit [DecidableEq k] in
lemma representatives [Fintype k] (hp : 0 < P.natDegree) : ∃ S, Reps P S := by
  let key := fun (g : Gr k) (i j : Fin 2) (l : Fin P.natDegree) => (g.val i j % P).coeff l.val
  have he (g u : Gr k) : Cong P g u ↔ key g = key u := by
    constructor
    · intro h
      funext i j l
      exact (residue_test hp _ _).mp (h i j) l
    · intro h i j
      exact (residue_test hp _ _).mpr fun l => congrFun (congrFun (congrFun h i) j) l
  choose rep hr using fun y : Set.range key => y.property
  let S := (Set.finite_range rep).toFinset
  have hs (u : Gr k) : u ∈ S ↔ ∃ y, rep y = u := Set.Finite.mem_toFinset _
  refine ⟨S,fun g => ?_⟩
  let a : Set.range key := ⟨key g,g,rfl⟩
  refine ⟨rep a,⟨(hs _).mpr ⟨a,rfl⟩,(he _ _).mpr (hr a).symm⟩,?_⟩
  rintro u ⟨hu,hc⟩
  obtain ⟨y,rfl⟩ := (hs _).mp hu
  exact congrArg rep (Subtype.ext ((hr y).symm.trans ((he _ _).mp hc).symm))

lemma Level.act {f : Forms k} (hf : Level P f) (h : ℕ) (eq : Cong P g u) :
    f (cusp h g 0) = f (cusp h u 0) := by
  rw [cusp_zero,cusp_zero]
  exact hf _ _ _ (std_good h) eq

noncomputable def res {d : ℕ} (a : Fin d → k) := ∑ i, Polynomial.monomial i.val (a i)

omit [DecidableEq k] in
lemma res_add {d : ℕ} (a b : Fin d → k) : res (a+b) = res a + res b := by
  simp [res,sum_add_distrib]

omit [DecidableEq k] in
lemma res_neg {d : ℕ} (a : Fin d → k) : res (-a) = -res a := by
  simp [res,sum_neg_distrib]

omit [DecidableEq k] in
lemma res_scale {d : ℕ} (a : Fin d → k) (c : k) :
    res (fun i => c*a i) = C c * res a := by
  unfold res
  rw [mul_sum]
  exact sum_congr rfl fun i _ => C_mul_monomial.symm

omit [DecidableEq k] in
lemma res_small {d h : ℕ} (a : Fin d → k) (hh : d-1 < h) : (res a).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)

lemma quiet {h : ℕ} {t : Polynomial k} (ht : t.natDegree ≤ h) (g : Gr k) :
    cusp h g t = cusp h g 0 := by
  funext v
  let a := (g.val *ᵥ v) 0
  let b := (g.val *ᵥ v) 1
  change max (sz 0 (a+t*b)) (sz h b) = max (sz 0 (a+0*b)) (sz h b)
  rw [zero_mul,add_zero]
  have cap : sz 0 (t*b) ≤ sz h b := by
    by_cases hb : b = 0
    · simp [sz,hb]
    have h1 := natDegree_mul_le (p:=t) (q:=b)
    unfold sz
    split_ifs <;> omega
  have h1 := size_sum 0 a (t*b)
  have h2 := size_sum 0 (a+t*b) (-(t*b))
  rw [add_neg_cancel_right,show sz 0 (-(t*b)) = sz 0 (t*b) by simp [sz]] at h2
  omega

end PolynomialCusp

namespace PolynomialCusp

open Polynomial Matrix Finset
open scoped Classical
variable {k : Type} [Field k] [DecidableEq k]
variable [Fintype k]
variable {d T h : ℕ} {f : Forms k} {P : Polynomial k} {g : Gr k}

noncomputable def mean (d h : ℕ) (f : Forms k) (g : Gr k) :=
  (Fintype.card (Fin d → k) : ℂ)⁻¹ * ∑ a : Fin d → k, f (cusp h g (res a))

set_option maxHeartbeats 650000 in
lemma mean_congr (d : ℕ) (f : Forms k) {u : Gr k} (hh : 0 < h)
    (e : cusp h g 0 = cusp h u 0) : mean d h f u = mean d h f g := by
  obtain ⟨c,hc,he⟩ := frames hh e
  let B : Equiv.Perm (Fin d → k) := {
    toFun := fun a i => c*a i
    invFun := fun a i => c⁻¹*a i
    left_inv := fun a => by funext i; exact inv_mul_cancel_left₀ hc _
    right_inv := fun a => by funext i; exact mul_inv_cancel_left₀ hc _ }
  unfold mean
  apply congrArg (fun x : ℂ => (Fintype.card (Fin d → k):ℂ)⁻¹ * x)
  refine Eq.trans ?_ (Equiv.sum_comp B (fun a => f (cusp h g (res a))))
  apply sum_congr rfl
  intro a _
  change f (cusp h u (res a)) = f (cusp h g (res (fun i => c*a i)))
  rw [he,res_scale]

set_option maxHeartbeats 650000 in
lemma mean_shift (h : ℕ) (f : Forms k) (g : Gr k) (a : Fin d → k) :
    mean d h f (shear (res a)*g) = mean d h f g := by
  unfold mean
  apply congrArg (fun x : ℂ => (Fintype.card (Fin d → k):ℂ)⁻¹ * x)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight a) (fun b => f (cusp h g (res b))))
  apply sum_congr rfl
  intro b _
  change f (cusp h (shear (res a)*g) (res b)) = f (cusp h g (res (b+a)))
  rw [res_add,cusp_shear,cusp_shear,shear_add,mul_assoc]

lemma mean_fixed (d : ℕ) (hh : d-1 < h) (f : Forms k) (g : Gr k) :
    mean d h f g = f (cusp h g 0) := by
  have H (a : Fin d → k) := quiet (res_small a hh) g
  unfold mean
  simp_rw [H]
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

def Correct (T d : ℕ) (L : Forms k →ₗ[ℂ] Forms k) : Prop :=
  ∀ (f : Forms k) (h : ℕ) (g : Gr k),
    L f (cusp h g 0) = f (cusp h g 0) - if T < h then mean d h f g else 0

lemma truncation (T d : ℕ) : ∃ L : Forms k →ₗ[ℂ] Forms k, Correct T d L := by
  have pick (N : Vec k → ℕ) : ∃ h g, Good N → N = cusp h g 0 := by
    by_cases hn : Good N
    · obtain ⟨h,g,e⟩ := reduce N hn
      exact ⟨h,g,fun _ => e⟩
    exact ⟨0,1,fun h => (hn h).elim⟩
  choose j u hu using pick
  let L : Forms k →ₗ[ℂ] Forms k := {
    toFun := fun f N => f N - if T < j N then mean d (j N) f (u N) else 0
    map_add' := fun f b => by
      funext N
      simp only [Pi.add_apply,mean,sum_add_distrib,mul_add]
      split <;> ring
    map_smul' := fun c f => by
      funext N
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mean,← mul_sum]
      split <;> ring }
  refine ⟨L,?_⟩
  intro f h g
  let N := cusp h g 0
  have hn : Good N := by unfold N;rw [cusp_zero];exact (std_good _).trans _
  have hh := unique_height (hu N hn)
  change f N - (if T < j N then mean d (j N) f (u N) else 0) =
    f N - (if T < h then mean d h f g else 0)
  rw [← hh]
  split
  · next he => rw [mean_congr d f (show 0 < h by omega) (show cusp h g 0 = cusp h (u N) 0 by
      have ef := hu N hn; rw [← hh] at ef;exact ef)]
  · rfl

variable {L : Forms k →ₗ[ℂ] Forms k}

set_option maxHeartbeats 650000 in
lemma Correct.level (hL : Correct T d L) (hf : Level P f) : Level P (L f) := by
  intro N u v hn e
  obtain ⟨j,g,rfl⟩ := reduce _ hn
  have E (a b : Gr k) : cusp j a 0 ∘ b.val.mulVec = cusp j (a*b) 0 := by
    rw [cusp_zero,cusp_zero,compose]
  rw [E,E,hL,hL,hf.act j (e.left g)]
  split
  · unfold mean
    apply congrArg (fun x : ℂ => f (cusp j (g*v) 0) - (Fintype.card (Fin d → k):ℂ)⁻¹ * x)
    apply sum_congr rfl
    intro a _
    rw [cusp_shear,cusp_shear]
    exact hf _ _ _ (std_good _) ((e.left g).left _)
  · rfl

lemma Correct.kill (hL : Correct T d L) (f : Forms k) (g : Gr k) (hh : max T (d-1) < h) :
    L f (cusp h g 0) = 0 := by
  rw [hL,ite_eq_left (show T < h by omega),mean_fixed _ (by omega),sub_self]

lemma Correct.idem (hL : Correct T d L) (f : Forms k) {N : Vec k → ℕ} (hn : Good N) :
    L (L f) N = L f N := by
  obtain ⟨j,g,rfl⟩ := reduce _ hn
  rw [hL (L f)]
  split
  · next hh =>
    have eg (a : Fin d → k) :
        L f (cusp j g (res a)) = f (cusp j g (res a))-mean d j f g := by
      have ec : cusp j g (res a) = cusp j (shear (res a)*g) 0 := by rw [cusp_shear,cusp_zero]
      rw [ec,hL,ite_eq_left hh,mean_shift]
    apply sub_eq_self.mpr
    unfold mean
    simp_rw [eg]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact sub_self _
  · exact sub_zero _

end PolynomialCusp

namespace PolynomialCusp

open Polynomial Matrix Finset
open scoped Classical
variable {k : Type} [Field k] [DecidableEq k]
variable {P : Polynomial k} {f b : Forms k} {S : Finset (Gr k)}

set_option maxHeartbeats 500000 in
lemma shifted_sum (hr : Reps P S) (hf : Level P f) (hb : Level P b)
    (h : ℕ) (t : Polynomial k) :
    (∑ g ∈ S, star (f (cusp h g t)) * b (cusp h g 0)) =
    ∑ g ∈ S, star (f (cusp h g 0)) * b (cusp h g (-t)) := by
  choose u hu using fun g => (hr g).exists
  have uniq (g a : Gr k) (ha : a ∈ S ∧ Cong P g a) : a = u g := (hr g).unique ha (hu g)
  let σ (t : Polynomial k) (g : Gr k) := u (shear t*g)
  have mem (t : Polynomial k) (g : Gr k) : σ t g ∈ S := (hu _).1
  have back (t : Polynomial k) (g : Gr k) : Cong P (shear (-t)*σ t g) g := by
    have he := (hu (shear t*g)).2.symm.left (shear (-t))
    rw [← mul_assoc,← shear_add,neg_add_cancel,shear_zero,one_mul] at he
    exact he
  have inv (t : Polynomial k) (g : Gr k) (hg : g ∈ S) : σ (-t) (σ t g) = g :=
    (uniq _ g ⟨hg,back _ _⟩).symm
  refine sum_bij' (fun g _ => σ t g) (fun g _ => σ (-t) g) (fun _ _ => mem _ _)
    (fun _ _ => mem _ _) (fun g hg => inv t g hg) (fun g hg => by simpa using inv (-t) g hg) ?_
  intro g _
  have e (r : Polynomial k) (a : Gr k) : cusp h a r = cusp h (shear r*a) 0 := by
    rw [cusp_shear,cusp_zero]
  rw [e t g,e (-t) (σ t g),hb.act h (back t g),hf.act h (hu (shear t*g)).2]

variable [Fintype k] {L : Forms k →ₗ[ℂ] Forms k} {T d : ℕ}

set_option maxHeartbeats 650000 in
lemma adj_mean (hr : Reps P S) (hf : Level P f) (hb : Level P b) (d h : ℕ) :
    (∑ g ∈ S, star (mean d h f g) * b (cusp h g 0)) =
    ∑ g ∈ S, star (f (cusp h g 0)) * mean d h b g := by
  let c := (Fintype.card (Fin d → k) : ℂ)⁻¹
  have sc : star c = c := by simp [c]
  let left (g : Gr k) (a : Fin d → k) := star (f (cusp h g (res a))) * b (cusp h g 0)
  let right (g : Gr k) (a : Fin d → k) := star (f (cusp h g 0)) * b (cusp h g (res a))
  have hl (g : Gr k) : star (mean d h f g) * b (cusp h g 0) = c * ∑ a, left g a := by
    change star (c*(∑ a : Fin d → k, f (cusp h g (res a)))) * _ = _
    rw [star_mul,star_sum,sc,mul_comm _ c,mul_assoc,sum_mul]
  have hr' (g : Gr k) : star (f (cusp h g 0)) * mean d h b g = c * ∑ a, right g a := by
    change _ * (c*∑ a : Fin d → k, b (cusp h g (res a))) = _
    rw [mul_left_comm,mul_sum]
  simp_rw [hl,hr',← mul_sum]
  apply congrArg (fun z => c*z)
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_bij' (fun a _ => -a) (fun a _ => -a) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro a _
  unfold left right
  rw [res_neg]
  exact shifted_sum hr hf hb h _

lemma adjoint (hr : Reps P S) (hL : Correct T d L)
    (hf : Level P f) (hb : Level P b) (h : ℕ) :
    (∑ g ∈ S, star (L f (cusp h g 0)) * b (cusp h g 0)) =
    ∑ g ∈ S, star (f (cusp h g 0)) * L b (cusp h g 0) := by
  by_cases hh : T < h
  · simp only [hL f h,hL b h,ite_eq_left hh,star_sub,sub_mul,mul_sub,sum_sub_distrib]
    rw [adj_mean hr hf hb]
  · simp only [hL f h,hL b h,ite_eq_right hh,sub_zero]

end PolynomialCusp

theorem Conjectures.Liuxiv.ArthurPolynomialCusp : (∀ (k : Type) [Field k] [Fintype k] [DecidableEq k],
    let R := Polynomial k
    let V := Fin 2 → R
    let G := Matrix.GeneralLinearGroup (Fin 2) R
    let F := (V → ℕ) → ℂ
    let norm := fun N : V → ℕ =>
      (∀ v, N v = 0 ↔ v = 0) ∧ (∃ v, N v = 1) ∧
      (∀ v w, N (v+w) ≤ max (N v) (N w)) ∧
      (∀ (a : R) v, a ≠ 0 → v ≠ 0 → N (a • v) = a.natDegree + N v)
    let size := fun (h : ℕ) (a : R) => if a = 0 then 0 else a.natDegree + h + 1
    let cusp := fun (h : ℕ) (g : G) (t : R) (v : V) =>
      let y := g.val.mulVec v
      max (size 0 (y 0 + t * y 1)) (size h (y 1))
    ∀ (P : R) (T : ℕ), 0 < P.natDegree →
      let d := P.natDegree
      let res := fun a : Fin d → k => ∑ i, Polynomial.monomial i.val (a i)
      let eqv := fun g u : G => ∀ i j, P ∣ g.val i j - u.val i j
      let level := fun f : F =>
        ∀ (N : V → ℕ) (g u : G), norm N → eqv g u →
          f (N ∘ g.val.mulVec) = f (N ∘ u.val.mulVec)
      (∀ N, norm N ↔ ∃! h : ℕ, ∃ g : G, N = cusp h g 0) ∧
      ∃ (S : Finset G) (L : F →ₗ[ℂ] F),
        (∀ g, ∃! u : G, u ∈ S ∧ eqv g u) ∧
        (∀ f, level f → level (L f) ∧
          (∀ h g, L f (cusp h g 0) = f (cusp h g 0) -
            if T < h then (Fintype.card (Fin d → k) : ℂ)⁻¹ *
              ∑ a : Fin d → k, f (cusp h g (res a)) else 0) ∧
          (∀ h g, max T (d-1) < h → L f (cusp h g 0) = 0) ∧
          (∀ N, norm N → L (L f) N = L f N)) ∧
        ∀ (f b : F) (h : ℕ), level f → level b →
          (∑ g ∈ S, star (L f (cusp h g 0)) * b (cusp h g 0)) =
            ∑ g ∈ S, star (f (cusp h g 0)) * L b (cusp h g 0)) := by
  intro k _ _ _ R V G F norm size cusp P T hp d res eqv level
  obtain ⟨S,hs⟩ := PolynomialCusp.representatives hp
  obtain ⟨L,hl⟩ := PolynomialCusp.truncation (k:=k) T d
  refine ⟨fun N => PolynomialCusp.classification N,S,L,hs,?_,?_⟩
  · intro f hf
    exact ⟨hl.level hf,hl f,fun h g hh => hl.kill f g hh,fun N hn => hl.idem f hn⟩
  · intro f b h hf hb
    exact PolynomialCusp.adjoint hs hl hf hb h
