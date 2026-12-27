import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup002Reciprocity

section zJoin

/-! Adding a single polynomial quotient on the left. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {s t : ℕ}

def kc (u : Kˣ) : K[X] := C (u : K)

@[simp] lemma kc_inv (u : Kˣ) : kc u * kc u⁻¹ = 1 := by
  rw [kc,kc,← map_mul, Units.mul_inv, map_one]

@[simp] lemma inv_kc (u : Kˣ) : kc u⁻¹ * kc u = 1 := by
  rw [kc,kc,← map_mul, Units.inv_mul, map_one]

@[simp] lemma kc_ne (u : Kˣ) : kc u ≠ 0 := C_ne_zero.mpr u.ne_zero

@[simp] lemma kc_mul (u : Kˣ) (v : K[X]) : kc u * (kc u⁻¹ * v) = v := by
  rw [← mul_assoc,kc_inv,one_mul]

@[simp] lemma inv_kc_mul (u : Kˣ) (v : K[X]) : kc u⁻¹ * (kc u * v) = v := by
  rw [← mul_assoc,inv_kc,one_mul]

@[simp] lemma deg_kc (u : Kˣ) (v : K[X]) : (kc u * v).natDegree = v.natDegree :=
  natDegree_C_mul u.ne_zero

namespace Cell
variable [Fintype K]

variable (x : Cell K t) (u : Kˣ) (a : ↥(M K s))

lemma join_det : (a.val*x.z - kc u⁻¹*x.p) * (kc u*x.B) - 1 =
    (a.val*x.B - kc u⁻¹*x.w) * (kc u*x.z) := by
  linear_combination -x.det + (x.w*x.z - x.B*x.p) * (kc_inv u)

def join (hs : 0 < s) : Cell K (t+s) where
  B := a.val*x.B - kc u⁻¹*x.w
  w := kc u*x.B
  z := a.val*x.z - kc u⁻¹*x.p
  hB := M_sub (M_prod a.property x.hB) (V_subset (Nat.le_add_right t s) (V_scale x.hw _))
  hw := mem_iff.mpr (.inr (by rw [deg_kc,x.deg]; omega))
  hz := V_sub (V_prod a.property x.hz) (V_scale (mem_iff.mpr (.inr (by have := x.deg_p; omega))) _)
  hd := ⟨_, x.join_det u a⟩

variable (hs : 0 < s)
@[simp] lemma join_B : (x.join u a hs).B = a.val*x.B - kc u⁻¹*x.w := rfl
@[simp] lemma join_w : (x.join u a hs).w = kc u*x.B := rfl
@[simp] lemma join_z : (x.join u a hs).z = a.val*x.z - kc u⁻¹*x.p := rfl

@[simp] lemma join_p : (x.join u a hs).p = kc u*x.z := by
  apply mul_left_cancel₀ (x.join u a hs).monic.ne_zero
  rw [(x.join u a hs).det]
  exact x.join_det u a

@[simp] lemma join_lc : (x.join u a hs).w.leadingCoeff = (u:K) := by
  rw [join_w,kc,leadingCoeff_mul,leadingCoeff_C,x.monic,mul_one]

@[simp] lemma join_degree : (x.join u a hs).w.natDegree = t := by
  rw [join_w,deg_kc,x.deg]

lemma join_rem : (x.join u a hs).B % x.B = -(kc u⁻¹*x.w) := by
  have h : kc u⁻¹*x.w ∈ V K x.B.natDegree := by
    rw [x.deg]
    exact V_scale x.hw _
  rw [join_B,Polynomial.sub_mod,EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left _ _),
    CuspFiber.lower x.monic.ne_zero h,zero_sub]

lemma join_div : (x.join u a hs).B / x.B = a.val := by
  have h := EuclideanDomain.div_add_mod (x.join u a hs).B x.B
  rw [x.join_rem] at h
  have he : (x.join u a hs).B = x.B * a.val + -(kc u⁻¹*x.w) := by
    rw [join_B,sub_eq_add_neg,mul_comm a.val]
  apply mul_left_cancel₀ x.monic.ne_zero
  exact add_right_cancel (h.trans he)

lemma ext_Bw {y : Cell K t} (hB : x.B = y.B) (hw : x.w = y.w) : x = y := by
  apply Cell.ext hB hw
  have h := y.hd
  rw [← hB, ← hw] at h
  apply det_unique x.monic.ne_zero x.coprime _ _ x.hd h
  · rw [x.deg]; exact x.hz
  · rw [x.deg]; exact y.hz

end Cell
end DSWBlock

end

end zJoin

section zDecompose

/-! Exact multiplicities of the first continued-fraction quotient. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cell
variable {K : Type} [Field K] [Fintype K] {s t : ℕ}

lemma join_inj (hs : 0 < s) {x y : Cell K t} {u v : Kˣ} {a b : ↥(M K s)}
    (h : x.join u a hs = y.join v b hs) : x = y ∧ u = v ∧ a = b := by
  have hu : u = v := by
    apply Units.ext
    rw [← x.join_lc u a hs, h, y.join_lc]
  subst v
  have hB : x.B = y.B := by
    apply mul_left_cancel₀ (kc_ne u)
    rw [← x.join_w u a hs,h,y.join_w]
  have ha : a = b := by
    apply Subtype.ext
    rw [← x.join_div u a hs,h,hB,y.join_div]
  have hw : x.w = y.w := by
    apply mul_left_cancel₀ (kc_ne u⁻¹)
    apply neg_injective
    rw [← x.join_rem u a hs,h,hB,y.join_rem]
  exact ⟨x.ext_Bw hB hw,rfl,ha⟩

lemma quotient_monic {B R : K[X]} (hB : B ∈ M K (t+s)) (hR : R ∈ M K t) :
    B/R ∈ M K s := by
  obtain ⟨hm,he⟩ := mem_M.mp hR
  have hh : R*(B/R) ∈ M K (t+s) := by
    have h := mod_mem hm.ne_zero B
    rw [he] at h
    have hx := M_sub hB (V_subset (Nat.le_add_right t s) h)
    rw [← eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod B R)] at hx
    exact hx
  obtain ⟨ht,hd⟩ := mem_M.mp hh
  have hh' := Monic.of_mul_monic_left hm ht
  rw [natDegree_mul hm.ne_zero hh'.ne_zero,he] at hd
  exact mem_M.mpr ⟨hh', Nat.add_left_cancel hd⟩

lemma join_surj (hs : 0 < s) (x : Cell K (t+s)) (ht : x.w.natDegree = t) :
    ∃ y : Cell K t, ∃ u : Kˣ, ∃ a : ↥(M K s), y.join u a hs = x := by
  have hk : 0 < t+s := by omega
  let u := Units.mk0 x.w.leadingCoeff (leadingCoeff_ne_zero.mpr (x.w_ne hk))
  let R := kc u⁻¹*x.w
  have hR : R ∈ M K t := by
    refine mem_M.mpr ⟨?_, by unfold R; rw [deg_kc,ht]⟩
    exact normalize_monic (x.w_ne hk)
  have hR' := (mem_M.mp hR).1.ne_zero
  have hdeg := (mem_M.mp hR).2
  have hRw : kc u * R = x.w := kc_mul u x.w
  let a : ↥(M K s) := ⟨x.B/R,quotient_monic x.hB hR⟩
  have hw : -(kc u*(x.B % R)) ∈ V K t :=
    V_neg (V_scale (by simpa only [hdeg] using mod_mem hR' x.B) _)
  have hz : kc u⁻¹*x.p ∈ V K t := V_scale (by simpa only [ht] using x.short_p hk) _
  have hdiv : R ∣ kc u⁻¹*x.p * -(kc u*(x.B % R)) - 1 := by
    refine ⟨a.val*x.p - kc u*x.z,?_⟩
    have hmod : R*a.val + x.B % R = x.B := EuclideanDomain.div_add_mod _ _
    rw [mul_neg, mul_mul_mul_comm, inv_kc, one_mul]
    linear_combination -x.det - x.p*hmod + x.z*hRw
  let y : Cell K t := ⟨R,_,_,hR,hw,hz,hdiv⟩
  refine ⟨y,u,a, (y.join u a hs).ext_Bw ?_ hRw⟩
  change a.val*R-kc u⁻¹ * -(kc u*(x.B % R)) = x.B
  rw [mul_neg, inv_kc_mul,sub_neg_eq_add,mul_comm a.val]
  exact EuclideanDomain.div_add_mod _ _

lemma sum_join {E : Type} [AddCommMonoid E] (hs : 0 < s) (F : Cell K (t+s) → E) :
    (∑ x : Cell K (t+s) with x.w.natDegree = t, F x) =
      ∑ y : Cell K t, ∑ u : Kˣ, ∑ a : ↥(M K s), F (y.join u a hs) := by
  symm
  rw [← Fintype.sum_prod_type' (f := fun (y : Cell K t) (u : Kˣ) =>
    ∑ a : ↥(M K s), F (y.join u a hs))]
  rw [← Fintype.sum_prod_type']
  refine sum_bij (fun e _ => e.1.1.join e.1.2 e.2 hs) ?_ ?_ ?_ (by intros; rfl)
  · intro e _
    exact mem_filter.mpr ⟨mem_univ _,join_degree _ _ _ _⟩
  · rintro ⟨⟨y,u⟩,a⟩ _ ⟨⟨z,v⟩,b⟩ _ he
    obtain ⟨rfl,rfl,rfl⟩ := join_inj hs he
    rfl
  · intro x hx
    obtain ⟨y,u,a,h⟩ := join_surj hs x (mem_filter.mp hx).2
    exact ⟨((y,u),a),mem_univ _,h⟩

end DSWBlock.Cell

end

end zDecompose

section zPairs

/-! The action on a finite plane, with its counting-measure inner product. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane

abbrev Vec (R : Type) := EuclideanSpace ℂ (R × R)
abbrev Op (R : Type) := Module.End ℂ (Vec R)

variable {R : Type}

def pull (g : R × R → R × R) : Op R where
  toFun F := WithLp.toLp 2 (fun z => F (g z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pull_eval (g : R × R → R × R) (F : Vec R) (z : R × R) :
    pull g F z = F (g z) := rfl

@[simp] lemma eval_sum {α : Type} (s : Finset α) (F : α → Vec R) (z : R × R) :
    (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, PiLp.add_apply, ih]

lemma pull_inner [Fintype R] (g : R × R ≃ R × R) (F G : Vec R) :
    ⟪pull g F, G⟫_ℂ = ⟪F, pull g.symm G⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv g _ _ (by intro z; simp)

lemma pull_norm [Fintype R] (g : R × R ≃ R × R) (F : Vec R) :
    ‖pull g F‖ = ‖F‖ := by
  have h : ‖pull g F‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv g _ _ (by intro z; rfl)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable [CommRing R]

def hom (F : Vec R) : Prop :=
  ∀ u : Rˣ, ∀ x y : R, F (u*x,u*y) = F (x,y)

lemma hom.scaled {F : Vec R} (hF : hom F) {a : R} (ha : IsUnit a) (x y : R) :
    F (a*x,a*y) = F (x,y) := by
  obtain ⟨u,rfl⟩ := ha
  exact hF u x y

lemma hom.neg {F : Vec R} (hF : hom F) (x y : R) : F (-x,-y) = F (x,y) := by
  simpa using hF (-1) x y

def weyl : R × R ≃ R × R where
  toFun z := (-z.2,z.1)
  invFun z := (z.2,-z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def W : Op R := pull weyl

@[simp] lemma W_eval (F : Vec R) (x y : R) : W F (x,y) = F (-y,x) := rfl

lemma hom.W {F : Vec R} (hF : hom F) : hom (W F) := by
  intro u x y
  simp only [W_eval,← mul_neg,hF u]

lemma WW {F : Vec R} (hF : hom F) : W (W F) = F := by
  exact PiLp.ext fun ⟨x,y⟩ => hF.neg x y

lemma W_inner [Fintype R] (F : Vec R) {G : Vec R} (hG : hom G) :
    ⟪W F,G⟫_ℂ = ⟪F,W G⟫_ℂ := by
  have h : pull weyl.symm G = W G := by
    refine PiLp.ext fun ⟨x,y⟩ => ?_
    change G (y,-x) = G (-y,x)
    simpa using hG.neg (-y) x
  rw [W,pull_inner,h]
  rfl

lemma W_norm [Fintype R] (F : Vec R) : ‖W F‖ = ‖F‖ := pull_norm _ _

def shear (u : R) : R × R ≃ R × R where
  toFun z := (z.1+u*z.2,z.2)
  invFun z := (z.1-u*z.2,z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def T (u : R) : Op R := pull (shear u)

@[simp] lemma T_eval (u : R) (F : Vec R) (x y : R) :
    T u F (x,y) = F (x+u*y,y) := rfl

lemma hom.T {F : Vec R} (hF : hom F) (a : R) : hom (T a F) := by
  intro u x y
  rw [T_eval, T_eval,mul_left_comm a,← mul_add,hF u]

lemma TT (u v : R) (F : Vec R) : T u (T v F) = T (u+v) F := by
  exact PiLp.ext fun ⟨x,y⟩ => by simp [add_mul,add_assoc]

@[simp] lemma T_zero (F : Vec R) : T 0 F = F := by
  exact PiLp.ext fun ⟨x,y⟩ => by simp

lemma T_inner [Fintype R] (u : R) (F G : Vec R) : ⟪T u F,G⟫_ℂ = ⟪F,T (-u) G⟫_ℂ := by
  rw [T,pull_inner]
  have h : pull (shear u).symm G = T (-u) G := by
    refine PiLp.ext fun ⟨x,y⟩ => ?_
    change G (x-u*y,y) = G (x+ -u*y,y)
    simp [sub_eq_add_neg]
  rw [h]

lemma T_norm [Fintype R] (u : R) (F : Vec R) : ‖T u F‖ = ‖F‖ := pull_norm _ _

end DSWBlock.Plane

end

end zPairs
