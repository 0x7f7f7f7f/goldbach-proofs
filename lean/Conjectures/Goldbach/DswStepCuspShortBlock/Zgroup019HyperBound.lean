import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup018LangMatch
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup013FlatChart

section zHyperBound

/-! The cubic character trace over a finite extension is bounded by
twice the square root of the field order. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {a b c : K} {χ : MulChar K ℂ}

omit [Fintype K] in
lemma eval_orbit (a : K) (x : E) :
    eval a (orbitPoly K x) = Algebra.norm K (algebraMap K E a - x) := by
  apply (algebraMap K E).injective
  rw [Algebra.norm_eq_prod_automorphisms,← eval₂_at_apply,← eval_map,orbitPoly_map,eval_prod]
  exact prod_congr rfl fun σ _ => by simp

lemma char_unit_norm (χ : MulChar K ℂ) {x : K} (h : x ≠ 0) : ‖χ x‖ = 1 := by
  obtain ⟨u,rfl⟩ := h.isUnit
  exact Complex.norm_eq_one_of_pow_eq_one (show χ (u:K) ^ orderOf u = 1 by
    rw [← map_pow,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one,map_one])
    (orderOf_pos u).ne'

def traceSum (E : Type) [Field E] [Fintype E] [Algebra K E]
    (χ : MulChar K ℂ) (a b c : K) :=
  ∑ x : E, χ (Algebra.norm K ((x-algebraMap K E c) /
    ((x-algebraMap K E a)*(x-algebraMap K E b))))

lemma trace_psi [DecidableEq K] (χ : MulChar K ℂ) (a b c : K) :
    psi (triChar a b c χ) (Module.finrank K E) =
      χ (Algebra.norm K (-1:E)) * traceSum E χ a b c := by
  rw [psi_orbit (E:=E) _ rfl,traceSum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change χ (frac a b c (mk (tri a b c) (orbitPoly K x))) = _
  rw [frac_mk,eval_orbit,eval_orbit,eval_orbit,← map_mul,← map_mul]
  rw [← neg_sub x (algebraMap K E a),← neg_sub x (algebraMap K E b),
    ← neg_sub x (algebraMap K E c),neg_mul_neg]
  by_cases ha : x = algebraMap K E a
  · simp [ha]
  by_cases hb : x = algebraMap K E b
  · simp [hb]
  have hn := mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  congr 1
  rw [div_eq_iff (by simpa using hn),← map_mul,← map_mul,mul_assoc,div_mul_cancel₀ _ hn,neg_one_mul]

theorem trace_bound (E : Type) [Field E] [Fintype E] [Algebra K E] [Module.Finite K E]
    (hχ : χ ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ‖traceSum E χ a b c‖ ≤ 2 * Real.sqrt (Fintype.card E) := by
  have h := weil_psi (tri_monic a b c) (tri_free hab hac hbc) (triChar_ne hχ a b c)
    (show 1 ≤ Module.finrank K E from Module.finrank_pos)
  rw [trace_psi χ a b c,norm_mul,char_unit_norm χ (by simp),one_mul,tri_degree] at h
  have he : Real.sqrt (Fintype.card K) ^ Module.finrank K E =
      Real.sqrt (Fintype.card E) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact_mod_cast (Module.card_eq_pow_finrank (K:=K) (V:=E)).symm
  rw [he] at h
  norm_num at h
  exact h

theorem sum_bound (hχ : χ ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ‖∑ x, χ ((x-c)/((x-a)*(x-b)))‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  simpa [traceSum] using trace_bound K hχ hab hac hbc

end DSWBlock.Hyper

end

end zHyperBound

section zEvenChar

/-! An even multiplicative character gives a trivial root at one.
Separate the zero residue and group the others by monic normalization. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH GammaBezoutAux CuspWindow
open scoped Classical
namespace DSWBlock.Hyper
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}
  {χ : MulChar (AdjoinRoot g) ℂ}

def EvenAt (χ : MulChar (AdjoinRoot g) ℂ) := ∀ a : K, a ≠ 0 → χ (mk g (C a))=1

lemma monic_orbits (n : ℕ) (F : K[X] → ℂ) :
    (∑ u : Kˣ, ∑ p ∈ mon n, F (C (u:K)*p)) =
    ∑ t ∈ (V K (n+1)).erase 0 with t.natDegree=n, F t := by
  rw [← sum_product (f:=fun z : Kˣ × K[X] => F (C (z.1:K)*z.2))]
  refine sum_bij (fun z _ => C (z.1:K)*z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,p⟩ h
    obtain ⟨hp,he⟩ := mem_mon_iff.mp (mem_product.mp h).2
    have hd : (C (u:K)*p).natDegree = n := (natDegree_C_mul u.ne_zero).trans he
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero (C_ne_zero.mpr u.ne_zero) hp.ne_zero,
      CuspWindow.mem_iff.mpr (.inr (Nat.lt_succ_of_le hd.le))⟩,hd⟩
  · rintro ⟨u,p⟩ h ⟨v,q⟩ h' he
    have hp := (mem_mon_iff.mp (mem_product.mp h).2).1
    have hq := (mem_mon_iff.mp (mem_product.mp h').2).1
    change C (u:K)*p=C (v:K)*q at he
    have huv : u=v := Units.ext (by
      simpa [leadingCoeff_mul,hp.leadingCoeff,hq.leadingCoeff] using congrArg leadingCoeff he)
    subst v
    exact Prod.ext rfl (mul_left_cancel₀ (C_ne_zero.mpr u.ne_zero) he)
  intro t ht
  obtain ⟨hm,he⟩ := mem_filter.mp ht
  have hz := (mem_erase.mp hm).1
  let u := Units.mk0 t.leadingCoeff (leadingCoeff_ne_zero.mpr hz)
  exact ⟨(u,normalize t),mem_product.mpr ⟨mem_univ _,mem_mon_iff.mpr
    ⟨monic_normalize hz,natDegree_normalize.trans he⟩⟩,leadingCoeff_mul_normalize t⟩

lemma projective_sum (n : ℕ) (F : K[X] → ℂ) (hF : F 0=0) :
    (∑ t ∈ V K n, F t) = ∑ k ∈ range n, ∑ u : Kˣ, ∑ p ∈ mon k, F (C (u:K)*p) := by
  have he : ∀ t ∈ (V K n).erase 0, t.natDegree ∈ range n := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_erase.mp ht
    exact mem_range.mpr ((CuspWindow.mem_iff.mp hb).resolve_left ha)
  rw [← sum_erase_add _ _ (zero_mem K n),hF,add_zero,
    ← sum_fiberwise_of_maps_to (g:=natDegree) he]
  refine sum_congr rfl fun k hk => ?_
  rw [monic_orbits]
  congr 1
  ext t
  simp only [mem_filter,mem_erase,CuspWindow.mem_iff]
  have := mem_range.mp hk
  constructor
  · rintro ⟨⟨ht,_⟩,hd⟩
    exact ⟨⟨ht,.inr (by omega)⟩,hd⟩
  rintro ⟨⟨ht,_⟩,hd⟩
  exact ⟨⟨ht,.inr (by omega)⟩,hd⟩

lemma even_root (hg : g.Monic) (hd : 0 < g.natDegree) (hn : χ ≠ 1) (he : EvenAt χ) :
    eval 1 (twistPoly χ) = 0 := by
  let := Plane.fin hg.ne_zero
  have := Plane.nontriv_residue hg hd
  have h := MulChar.sum_eq_zero_of_ne_one hn
  rw [Plane.residue_sum hg.ne_zero,projective_sum _ (fun t => χ (mk g t)) (by rw [map_zero,MulChar.map_zero])] at h
  simp only [map_mul,he _ (Units.ne_zero _),one_mul,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum] at h
  have hz : (Fintype.card Kˣ:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [twistPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,charCoeff]
  exact (mul_eq_zero.mp h).resolve_left hz

end DSWBlock.Hyper

end

end zEvenChar

section zProjectiveBound

/-! Remove the trivial reciprocal root from an even character. This
bounds the complete projective sum in every finite extension. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH
open scoped Classical
namespace DSWBlock.Hyper
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}
  {χ : MulChar (AdjoinRoot g) ℂ} {r : ℕ} {α : Fin r → ℂ}

lemma factor_trace (hg : g.Monic) (hn : χ ≠ 1)
    (hf : twistPoly χ = ∏ i, eulerFactor (α i)) (m : ℕ) (hm : 1 ≤ m) :
    psi χ m = powers α m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hx := newton_identity hf m
    simp only [twist_coeff hg hn] at hx
    have he := (tw_log_derivative χ (m+1)).trans hx.symm
    have ht : m+1 ∈ Icc 1 (m+1) := mem_Icc.mpr ⟨by omega,le_rfl⟩
    rw [← sum_erase_add _ _ ht,← sum_erase_add (Icc 1 (m+1))
       (fun k => powers α k * charCoeff χ (m+1-k)) ht, Nat.sub_self,GammaProg.RH.coeff_zero,mul_one,mul_one] at he
    apply add_left_cancel (a := ∑ k ∈ (Icc 1 (m+1)).erase (m+1),
      powers α k * charCoeff χ (m+1-k))
    rw [← he]
    refine congrArg (· + psi χ (m+1)) (sum_congr rfl fun k hk => ?_)
    obtain ⟨he,hk⟩ := mem_erase.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    rw [ih k (by omega) hl]

lemma factor_unit (hg : g.Monic) (hd : 0 < g.natDegree) (hn : χ ≠ 1) (he : EvenAt χ)
    (hf : twistPoly χ = ∏ i, eulerFactor (α i)) : ∃ i, α i = 1 := by
  have hz := even_root hg hd hn he
  rw [hf,eval_prod] at hz
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hz
  exact ⟨i,by symm; simpa [eulerFactor,sub_eq_zero] using hi⟩

theorem even_bound (hg : g.Monic) (hd : 0 < g.natDegree) (hs : Squarefree g)
    (hn : χ ≠ 1) (he : EvenAt χ) {n : ℕ} (ht : 1 ≤ n) :
    ‖psi χ n + 1‖ ≤ ((g.natDegree-2:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n := by
  have hz : (twistPoly χ).coeff 0 = 1 := (twist_coeff hg hn 0).trans (coeff_zero χ)
  obtain ⟨r,hr,α,hf⟩ := factor_polynomial hz
  have hd' : r ≤ g.natDegree - 1 := by
    rw [hr,Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [twist_coeff hg hn,coeff_vanish hg hn (by omega)]
  have h (s : ℕ) (h₁ : 1 ≤ s) : ‖powers α (1*s)‖ ≤
      ((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^(1*s) := by
    rw [one_mul,← factor_trace hg hn hf s h₁]
    exact weil_psi hg hs hn h₁
  have hb := ray_poles (le_refl 1) (by positivity) (by positivity) h
  obtain ⟨i,hi⟩ := factor_unit hg hd hn he hf
  rw [factor_trace hg hn hf n ht,powers,← sum_erase_add _ _ (mem_univ i),hi,one_pow,
    neg_add_cancel_right]
  calc
    _ ≤ ∑ _j ∈ univ.erase i, Real.sqrt (Fintype.card K)^n := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_neg,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb j) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

end DSWBlock.Hyper

end

end zProjectiveBound

section zQuadMaps

/-! Arithmetic of a quadratic extension in coordinates defined by
an arbitrary nonrational point. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Hyper

abbrev bar (K E : Type) [Field K] [Fintype K] [Field E] [Algebra K E] [Module.Finite K E] :=
  FiniteField.frobeniusAlgEquivOfAlgebraic K E

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {x y : E}

def DegreeTwo (K E : Type) [Field K] [Field E] [Algebra K E] :=
  Module.finrank K E = 2

omit [Fintype E] in
lemma bar_scalar (a : K) : bar K E (algebraMap K E a) = algebraMap K E a :=
  (bar K E).commutes a

omit [Module.Finite K E] in
lemma DegreeTwo.card (h : DegreeTwo K E) : Fintype.card E = Fintype.card K ^ 2 :=
  (Module.card_eq_pow_finrank (K:=K) (V:=E)).trans (by rw [show Module.finrank K E = 2 from h])

lemma DegreeTwo.invol (h : DegreeTwo K E) (x : E) : bar K E (bar K E x) = x := by
  change (x ^ Fintype.card K) ^ Fintype.card K = x
  rw [← pow_mul,← sq,← h.card,FiniteField.pow_card]

lemma DegreeTwo.norm (h : DegreeTwo K E) (x : E) :
    algebraMap K E (Algebra.norm K x) = x * bar K E x := by
  rw [Algebra.norm_eq_prod_automorphisms,
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).prod_comp]
  have he : Module.finrank K E = 2 := h
  rw [he,Fin.prod_univ_two]
  simp [bar]

lemma fixed_iff (x : E) : bar K E x = x ↔ ∃ a : K, algebraMap K E a = x := by
  change _ ↔ x ∈ Set.range (algebraMap K E)
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro h σ
    obtain ⟨⟨n,_⟩,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).2 σ
    change ((bar K E)^n) x = x
    clear ‹n < _›
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ]
      change ((bar K E)^n) (bar K E x) = x
      rw [h,ih]
  exact fun h => h _

lemma DegreeTwo.has_point (h : DegreeTwo K E) : ∃ x : E, bar K E x ≠ x := by
  by_contra! ht
  have he : Function.Surjective (algebraMap K E) := fun x => (fixed_iff x).mp (ht x)
  have hl := Fintype.card_le_of_surjective _ he
  rw [h.card] at hl
  have hq := Fintype.one_lt_card (α:=K)
  nlinarith

def coords (x : E) (z : K × K) :=
  algebraMap K E z.1 + algebraMap K E z.2 * x

omit [Fintype E] in
lemma linear_indep (hx : bar K E x ≠ x) {a b : K}
    (he : algebraMap K E a + algebraMap K E b * x = 0) : a=0 ∧ b=0 := by
  have hv := congrArg (bar K E) he
  rw [map_add,map_mul,bar_scalar,bar_scalar,map_zero] at hv
  have hb := (mul_eq_zero.mp (show algebraMap K E b * (bar K E x - x) = 0 by
    linear_combination hv - he)).resolve_right (sub_ne_zero.mpr hx)
  refine ⟨?_,(algebraMap K E).injective (hb.trans (map_zero _).symm)⟩
  rw [hb,zero_mul,add_zero] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

lemma DegreeTwo.coords_bij (h : DegreeTwo K E) (hx : bar K E x ≠ x) :
    Function.Bijective (coords (K:=K) x) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [Fintype.card_prod,h.card,sq]⟩
  intro z w e
  obtain ⟨ha,hb⟩ := linear_indep hx (a:=z.1-w.1) (b:=z.2-w.2) (by
    simp only [map_sub]
    unfold coords at e
    linear_combination e)
  exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

end DSWBlock.Hyper

end

end zQuadMaps

section zTwinQuadratics

/-! Two nonrational points in distinct conjugacy orbits give a
squarefree modulus of degree four. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {x y : E}

structure Apart (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E]
    (x y : E) : Prop where
  left : bar K E x ≠ x
  right : bar K E y ≠ y
  ne : x ≠ y
  other : bar K E x ≠ y

lemma deg_quad (h : DegreeTwo K E) (hx : bar K E x ≠ x) : (minpoly K x).natDegree = 2 := by
  have hi := IsIntegral.of_finite K x
  have hp := minpoly.natDegree_pos hi
  have ht : (minpoly K x).natDegree ∣ Module.finrank K E :=
    ⟨Module.finrank (IntermediateField.adjoin K {x}) E,by rw [← IntermediateField.adjoin.finrank hi,Module.finrank_mul_finrank]⟩
  have hb := Nat.le_of_dvd Module.finrank_pos ht
  have hn : (minpoly K x).natDegree ≠ 1 :=
    fun he => hx ((fixed_iff x).mpr (minpoly.natDegree_eq_one_iff.mp he))
  unfold DegreeTwo at h
  omega

lemma quad_map (h : DegreeTwo K E) (hx : bar K E x ≠ x) :
    (minpoly K x).map (algebraMap K E) = (X-C x)*(X-C (bar K E x)) := by
  let g := minpoly K x
  have hz : eval x (g.map (algebraMap K E)) = 0 := by
    rw [← eval₂_eq_eval_map,← aeval_def]
    exact minpoly.aeval _ _
  have hz' : eval (bar K E x) (g.map (algebraMap K E)) = 0 := by
    rw [← eval₂_eq_eval_map,← aeval_def,← AlgHom.coe_ofClass (bar K E),
      aeval_algHom_apply,show aeval x g = 0 from minpoly.aeval _ _,map_zero]
  have hc : IsCoprime (X-C x) (X-C (bar K E x)) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (Ne.symm hx)).isUnit
  apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C _).mul (monic_X_sub_C _))
    ((minpoly.monic (IsIntegral.of_finite K x)).map _)
    (hc.mul_dvd (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hz'))
  rw [natDegree_map,natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X_sub_C,natDegree_X_sub_C,deg_quad h hx]

def twin (K : Type) [Field K] [Algebra K E] (x y : E) := minpoly K x * minpoly K y

omit [Fintype K] [Fintype E] in
lemma twin_monic (K : Type) [Field K] [Algebra K E] [Module.Finite K E] (x y : E) :
    (twin K x y).Monic :=
  (minpoly.monic (IsIntegral.of_finite K x)).mul (minpoly.monic (IsIntegral.of_finite K y))

lemma Apart.coprime (ha : Apart K x y) (h : DegreeTwo K E) :
    IsCoprime (minpoly K x) (minpoly K y) := by
  apply (minpoly.irreducible (IsIntegral.of_finite K x)).coprime_iff_not_dvd.mpr
  intro hd
  have he : aeval y (minpoly K x) = 0 := by
    obtain ⟨b,hb⟩ := hd
    have hi := minpoly.irreducible (IsIntegral.of_finite K y)
    have hu := (hi.isUnit_or_isUnit hb).resolve_left
      (minpoly.irreducible (IsIntegral.of_finite K x)).not_isUnit
    have hz := minpoly.aeval K y
    rw [hb,map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hu.map (aeval y)).ne_zero
  rw [aeval_def,eval₂_eq_eval_map,quad_map h ha.left,eval_mul,eval_sub,eval_X,eval_C,
    eval_sub,eval_X,eval_C] at he
  exact (mul_ne_zero (sub_ne_zero.mpr ha.ne.symm) (sub_ne_zero.mpr ha.other.symm)) he

lemma Apart.free (ha : Apart K x y) (h : DegreeTwo K E) : Squarefree (twin K x y) :=
  ((PerfectField.separable_of_irreducible (minpoly.irreducible (IsIntegral.of_finite K x))).mul
    (PerfectField.separable_of_irreducible (minpoly.irreducible (IsIntegral.of_finite K y)))
    (ha.coprime h)).squarefree

lemma Apart.degree (ha : Apart K x y) (h : DegreeTwo K E) : (twin K x y).natDegree = 4 := by
  rw [twin,natDegree_mul (minpoly.monic (IsIntegral.of_finite K x)).ne_zero
    (minpoly.monic (IsIntegral.of_finite K y)).ne_zero,deg_quad h ha.left,deg_quad h ha.right]

end DSWBlock.Hyper

end

end zTwinQuadratics

section zTwinChar

/-! Lift the quotient of two evaluation maps to an even character of
the quartic polynomial quotient. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {x y : E} {χ : MulChar E ℂ}

def spec (K : Type) [Field K] [Algebra K E] (g : K[X]) (x : E)
    (hx : aeval x g = 0) : AdjoinRoot g →+* E :=
  AdjoinRoot.lift (algebraMap K E) x (by rwa [aeval_def] at hx)

omit [Fintype K] [Fintype E] [Module.Finite K E] in
@[simp] lemma spec_mk {g : K[X]} {hx : aeval x g = 0} (f : K[X]) :
    spec K g x hx (mk g f) = aeval x f := by rw [spec,lift_mk,aeval_def]

def ratio (K : Type) [Field K] [Algebra K E] (x y : E) (z : AdjoinRoot (twin K x y)) :=
  spec K (twin K x y) x (by simp [twin,minpoly.aeval]) z /
    spec K (twin K x y) y (by simp [twin,minpoly.aeval]) z

omit [Fintype K] [Fintype E] [Module.Finite K E] in
@[simp] lemma ratio_mk (x y : E) (f : K[X]) :
    ratio K x y (mk (twin K x y) f) = aeval x f / aeval y f := by simp [ratio]

omit [Fintype K] [Fintype E] in
lemma ratio_unit {z : AdjoinRoot (twin K x y)} (h : ratio K x y z ≠ 0) : IsUnit z := by
  obtain ⟨f,rfl⟩ := mk_surjective z
  rw [ratio_mk] at h
  have he (a : E) (ha : aeval a f ≠ 0) : IsCoprime (minpoly K a) f := by
    apply (minpoly.irreducible (IsIntegral.of_finite K a)).coprime_iff_not_dvd.mpr
    rintro ⟨p,rfl⟩
    exact ha (by rw [map_mul,minpoly.aeval,zero_mul])
  exact Plane.unit_mk ((he x (fun h' => h (by simp [h']))).mul_left
    (he y (fun h' => h (by simp [h']))))

def twinChar (K : Type) [Field K] [Algebra K E] [Module.Finite K E]
    (x y : E) (χ : MulChar E ℂ) : MulChar (AdjoinRoot (twin K x y)) ℂ where
  toFun z := χ (ratio K x y z)
  map_one' := by simp [ratio]
  map_mul' a b := by
    have h : ratio K x y (a*b) = ratio K x y a * ratio K x y b := by
      simp only [ratio,map_mul,div_eq_mul_inv,mul_inv]
      ring
    rw [h,map_mul]
  map_nonunit' z h := by rw [not_ne_iff.mp (mt ratio_unit h),MulChar.map_zero]

omit [Fintype K] [Fintype E] in
lemma twin_even (x y : E) (χ : MulChar E ℂ) : EvenAt (twinChar K x y χ) := by
  intro a ha
  change χ (ratio K x y (mk _ (C a))) = 1
  rw [ratio_mk,aeval_C,aeval_C,div_self (map_ne_zero_iff _ (algebraMap K E).injective |>.mpr ha),map_one]

lemma eval_surj (h : DegreeTwo K E) (hx : bar K E x ≠ x) (z : E) :
    ∃ f : K[X], aeval x f = z := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (h.coords_bij hx).surjective z
  exact ⟨C a+C b*X,by simp [coords]⟩

lemma twin_ne (h : DegreeTwo K E) (ha : Apart K x y) (hn : χ ≠ 1) :
    twinChar K x y χ ≠ 1 := by
  intro he
  apply hn
  apply MulChar.ext
  intro u
  obtain ⟨f,hf⟩ := eval_surj h ha.left (u:E)
  obtain ⟨a,b,hb⟩ := ha.coprime h
  let p := a*minpoly K x + b*minpoly K y*f
  have hx := congrArg (aeval x) hb
  have hy := congrArg (aeval y) hb
  simp only [map_add,map_mul,minpoly.aeval,mul_zero,zero_add,add_zero,map_one] at hx hy
  have hp : ratio K x y (mk _ p) = (u:E) := by
    rw [ratio_mk]
    simp only [p,map_add,map_mul,minpoly.aeval,hf,mul_zero,zero_mul,zero_add,add_zero,hx,hy,
      one_mul,div_one]
  have hu := ratio_unit (show ratio K x y (mk _ p) ≠ 0 by rw [hp]; exact u.ne_zero)
  have hz : χ (ratio K x y (mk _ p)) = 1 :=
    (congrArg (fun θ : MulChar (AdjoinRoot (twin K x y)) ℂ => θ (mk _ p)) he).trans
      (MulChar.one_apply hu)
  rw [hp] at hz
  exact hz.trans (MulChar.one_apply u.isUnit).symm

end DSWBlock.Hyper

end

end zTwinChar

section zTwinBound

/-! Projective character bound for a quotient of two affine functions
with roots in distinct quadratic conjugacy orbits. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH GammaBezoutAux
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {x y : E} {χ : MulChar E ℂ}

lemma linear_orbit (a : K) : orbitPoly K a = X-C a := by
  have he := orbit_mem K a
  rw [Module.finrank_self,mem_mon_iff] at he
  have hx := he.1.eq_X_add_C he.2
  have hz := orbit_zero K a
  rw [hx] at hz
  simp at hz
  rw [hx,show (orbitPoly K a).coeff 0 = -a from eq_neg_of_add_eq_zero_right hz, map_neg,sub_eq_add_neg]

omit [Fintype E] in
lemma twin_psi [DecidableEq K] (x y : E) (χ : MulChar E ℂ) :
    psi (twinChar K x y χ) 1 =
      ∑ a : K, χ ((algebraMap K E a-x)/(algebraMap K E a-y)) := by
  rw [psi_orbit _ (Module.finrank_self K)]
  refine sum_congr rfl fun a _ => ?_
  change χ (ratio K x y (mk _ (orbitPoly K a))) = _
  rw [ratio_mk,linear_orbit,map_sub,map_sub,aeval_X,aeval_C,aeval_X,aeval_C,
    ← neg_sub x,← neg_sub y,neg_div_neg_eq]

theorem twin_bound (h : DegreeTwo K E) (ha : Apart K x y) (hn : χ ≠ 1) :
    ‖(∑ a : K, χ ((algebraMap K E a-x)/(algebraMap K E a-y))) + 1‖ ≤
      2 * Real.sqrt (Fintype.card K) := by
  have hb := even_bound (twin_monic K x y) (by rw [ha.degree h]; decide)
    (ha.free h) (twin_ne h ha hn) (twin_even x y χ) (le_refl 1)
  rw [twin_psi,ha.degree h,pow_one] at hb
  norm_num at hb
  exact hb

def project (K : Type) [Field K] [Algebra K E] (x y : E) (z : Option K) :=
  match z with
  | none => (1:E)
  | some a => (algebraMap K E a-x)/(algebraMap K E a-y)

theorem ratio_bound (h : DegreeTwo K E) (ha : Apart K x y) (hn : χ ≠ 1) :
    ‖∑ t : Option K, χ (project K x y t)‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  rw [Fintype.sum_option,add_comm]
  simpa only [project,map_one] using twin_bound h ha hn

end DSWBlock.Hyper

end

end zTwinBound

section zSkewCubic

/-! A character of the squarefree cubic with one rational root. -/
noncomputable section
open Polynomial Finset AdjoinRoot GammaProg.RH
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {b : E} {χ : MulChar K ℂ}

variable (K) in
def skew (b : E) : K[X] := X * minpoly K b

variable (K) in
def ratioN (b : E) (x : AdjoinRoot (skew K b)) :=
    value (skew K b) 0 (by simp [skew]) x /
      Algebra.norm K (spec K (skew K b) b (by simp [skew,minpoly.aeval]) x)

omit [Fintype K] [Fintype E] [Module.Finite K E] in
lemma ratioN_mk (b : E) (f : K[X]) :
    ratioN K b (mk (skew K b) f)=eval 0 f / Algebra.norm K (aeval b f) := by simp [ratioN]

omit [Fintype K] [Fintype E] in
lemma ratioN_unit {x : AdjoinRoot (skew K b)} (h : ratioN K b x ≠ 0) : IsUnit x := by
  obtain ⟨f,rfl⟩ := mk_surjective x
  rw [ratioN_mk] at h
  have hp := irreducible_X (R:=K)
  apply Plane.unit_mk
  apply IsCoprime.mul_left
  · apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨p,rfl⟩
    exact h (by simp)
  · apply (minpoly.irreducible (IsIntegral.of_finite K b)).coprime_iff_not_dvd.mpr
    rintro ⟨p,rfl⟩
    exact h (by simp [minpoly.aeval])

def skewChar (b : E) (χ : MulChar K ℂ) : MulChar (AdjoinRoot (skew K b)) ℂ where
  toFun z := χ (ratioN K b z)
  map_one' := by simp [ratioN]
  map_mul' x y := by
    have h : ratioN K b (x*y)=ratioN K b x*ratioN K b y := by
      simp only [ratioN,map_mul,div_eq_mul_inv,mul_inv]
      ring
    rw [h,map_mul]
  map_nonunit' z h := by rw [not_ne_iff.mp (mt ratioN_unit h),MulChar.map_zero]

omit [Fintype K] in
lemma skew_ne (hd : DegreeTwo K E) (hn : χ ≠ 1) (b : E) : skewChar b χ ≠ 1 := by
  intro he
  apply hn
  apply MulChar.ext
  intro u
  let x := mk (skew K b) (C (↑u⁻¹:K))
  have hx : IsUnit x := ((u⁻¹).isUnit.map C).map (mk (skew K b))
  have hv : χ (ratioN K b x) = 1 :=
    (congrArg (fun θ : MulChar (AdjoinRoot (skew K b)) ℂ => θ x) he).trans (MulChar.one_apply hx)
  have hf : ratioN K b x=u := by
    rw [show x = _ from rfl,ratioN_mk,eval_C,aeval_C,Algebra.norm_algebraMap,
      show Module.finrank K E=2 from hd]
    simp only [sq,div_eq_mul_inv,mul_inv,← Units.val_mul,← Units.val_inv_eq_inv_val]
    simp
  rw [hf] at hv
  exact hv.trans (MulChar.one_apply u.isUnit).symm

omit [Fintype E] in
lemma skew_free (hb : (bar K E) b ≠ b) : Squarefree (skew K b) := by
  have hx : IsCoprime (minpoly K b) X := by
    apply (minpoly.irreducible (IsIntegral.of_finite K b)).coprime_iff_not_dvd.mpr
    rintro ⟨p,hp⟩
    have hh := congrArg (aeval b) hp
    rw [aeval_X,map_mul,minpoly.aeval,zero_mul] at hh
    exact hb (by rw [hh,map_zero])
  exact (separable_X.mul (PerfectField.separable_of_irreducible
    (minpoly.irreducible (IsIntegral.of_finite K b))) hx.symm).squarefree

end DSWBlock.Hyper

end

end zSkewCubic
