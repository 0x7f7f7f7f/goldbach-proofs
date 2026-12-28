import Mathlib

section
private lemma hc12eval {F G : Type} [Field F] {d : ℕ} (u : Fin d → G → F)
    (hu : LinearIndependent F u) :
    ∃ x : Fin d → G, Matrix.det (fun i j => u i (x j)) ≠ 0 := by
  classical
  let v := fun x : G => fun i => u i x
  have htop : Submodule.span F (Set.range v) = ⊤ := by
    by_contra h
    obtain ⟨L,hne,hzero⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    let c := fun i : Fin d => L (Pi.single i (1:F))
    have he (z : Fin d → F) : L z = ∑ i, z i * c i := by
      conv_lhs => rw [pi_eq_sum_univ' z,map_sum]
      simp only [map_smul,c,smul_eq_mul]
    have hc : ∑ i, c i • u i = 0 := by
      funext x
      have hv : L (v x) = 0 := hzero (Submodule.subset_span (Set.mem_range_self x))
      rw [he] at hv
      simpa only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        mul_comm] using hv
    have cz := Fintype.linearIndependent_iff.mp hu c hc
    exact hne (LinearMap.ext fun z => by simp [he,cz])
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' F v
  have : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  have hk : Fintype.card κ = d := by
    rw [← finrank_span_eq_card hi,hs,htop]
    simp
  let e := (Fintype.equivFinOfCardEq hk).symm
  let M : Matrix (Fin d) (Fin d) F := fun i j => u i (a (e j))
  have hl : LinearIndependent F M.col := hi.comp e e.injective
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hl)).ne_zero⟩

private lemma hc12recover {F G : Type} [Field F] [Group G] {d : ℕ} (u : Fin d → G → F)
    (x : Fin d → G) (h : Matrix.det (fun i j => u i (x j)) ≠ 0)
    (h1:∀ i, u i 1 = 0) (g:G) (c:F)
    (hc:∀ y : Fin d → G, Matrix.det (fun i j => u i (y j*g)) =
      c * Matrix.det (fun i j => u i (y j))) : ∀ i, u i g = 0 := by
  classical
  let M : Matrix (Fin d) (Fin d) F := fun i j => u i (x j)
  let b := fun i => u i g
  have hcr : M.cramer b = 0 := by
    funext j
    let y := Function.update (fun i => x i * g⁻¹) j 1
    have hm : M.updateCol j b = (fun i k => u i (y k * g)) := by
      ext i k
      by_cases he : k=j
      · subst k; simp [y,b]
      · simp [Matrix.updateCol,he,y,M]
    have hz : Matrix.det (fun i k => u i (y k)) = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp [y,h1])
    rw [Matrix.cramer_apply,hm,hc,hz,mul_zero]
    rfl
  have hz := M.mulVec_cramer b
  rw [hcr,Matrix.mulVec_zero] at hz
  exact fun i => congrFun ((smul_eq_zero.mp hz.symm).resolve_left h) i


open scoped Classical in
private theorem hc12p0 : ((∀ (F G : Type) [Field F] [Group G] (r k : ℕ)
      (f : Fin r → G → F) (a b : Fin r → Fin k → G → F)
      (P : Subgroup G),
      (∀ i x y, f i (x*y) = ∑ j, a i j x*b i j y) →
      (∀ g, (g ∈ P ↔ ∀ i, f i g = 0)) →
      let W := Submodule.span F {h : G → F | ∃ i y, h = fun x => f i (x*y)}
      let I := {h : G → F | h ∈ W ∧ ∀ p ∈ P, h p = 0}
      Module.Finite F W ∧ (∀ h ∈ W, ∀ g, (fun x => h (x*g)) ∈ W) ∧
      ∀ (d : ℕ) (u : Fin d → G → F), LinearIndependent F u →
        (Submodule.span F (Set.range u) : Set (G → F)) = I →
        let wedge := fun x : Fin d → G =>
          Matrix.det (fun i j : Fin d => u i (x j))
        (∃ x, wedge x ≠ 0) ∧ ∀ g, (g ∈ P ↔ ∃ c : F, c ≠ 0 ∧
          ∀ x, wedge (fun i => x i*g) = c*wedge x))) := by
  classical
  intro F G _ _ r k f a b P hf hP W I
  let v : Fin r × Fin k → G → F := fun ij => a ij.1 ij.2
  have hW : W ≤ Submodule.span F (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,y,rfl⟩
    have he : (fun x => f i (x*y)) = ∑ j, b i j y • a i j := by
      funext x
      simp only [hf,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (f:=v) (i,j)))
  have htran (h:G→F) (hh:h∈W) (g:G) : (fun x => h (x*g)) ∈ W := by
    induction hh using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,y,rfl⟩ := hz
      simp only [mul_assoc]
      exact Submodule.subset_span ⟨i,g*y,rfl⟩
    | zero => exact W.zero_mem
    | add _ _ _ _ hx hy => exact W.add_mem hx hy
    | smul a _ _ hx => exact W.smul_mem a hx
  have : Module.Finite F (Submodule.span F (Set.range v)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  refine ⟨Submodule.finiteDimensional_of_le hW,htran,?_⟩
  intro d u hu hI wedge
  obtain ⟨x,hx⟩ := hc12eval u hu
  have huI (i) : u i ∈ I := hI ▸ Submodule.subset_span (Set.mem_range_self i)
  refine ⟨⟨x,hx⟩,?_⟩
  intro g
  constructor
  · intro hg
    have hs (i) : (fun y => u i (y*g)) ∈ Submodule.span F (Set.range u) := by
      change (fun y => u i (y*g)) ∈ (Submodule.span F (Set.range u) : Set (G → F))
      rw [hI]
      exact ⟨htran _ (huI i).1 g,fun p hp => (huI i).2 _ (P.mul_mem hp hg)⟩
    choose C hC using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hs i)
    let M : Matrix (Fin d) (Fin d) F := C
    have he (y:Fin d → G) : wedge (fun j => y j*g) = M.det * wedge y := by
      have hm : (show Matrix (Fin d) (Fin d) F from fun i j => u i (y j*g)) =
          M * (show Matrix (Fin d) (Fin d) F from fun i j => u i (y j)) := by
        ext i j
        rw [Matrix.mul_apply]
        simpa only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,M] using (congrFun (hC i) (y j)).symm
      unfold wedge
      rw [hm,Matrix.det_mul]
    refine ⟨M.det,fun hzero => ?_,he⟩
    have hz := he (fun i => x i*g⁻¹)
    rw [hzero,zero_mul] at hz
    apply hx
    change wedge x = 0
    simpa only [inv_mul_cancel_right] using hz
  · rintro ⟨c,_,hc⟩
    have hg := hc12recover u x hx (fun i => (huI i).2 _ P.one_mem) g c hc
    apply (hP g).mpr
    intro i
    have hi : f i ∈ I := by
      refine ⟨Submodule.subset_span ⟨i,1,?_⟩,fun p hp => (hP p).mp hp i⟩
      simp
    rw [← hI] at hi
    obtain ⟨C,hC⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hi
    simpa only [Finset.sum_apply,Pi.smul_apply,hg,smul_zero,Finset.sum_const_zero]
      using (congrFun hC g).symm
end

section
open scoped Classical in
private theorem hc12p1 : ((∀ (G F : Type) [Group G] [Field F] [TopologicalSpace G]
      (P N : Subgroup G) (r : ℕ) (ρ : G →* Module.End F (Fin r → F)) (v : Fin r → F),
      Dense (Set.image2 (fun n p : G => n*p) (N:Set G) P) →
      (∀ p ∈ P, ∃ a : F, ρ p v = a • v) →
      (∀ ℓ : (Fin r → F) →ₗ[F] F, IsClosed {g : G | ℓ (ρ g v) = 0}) →
      Submodule.span F (Set.range fun g => ρ g v) =
        Submodule.span F (Set.range fun g : N => ρ g.val v))) := by
  classical
  intro G F _ _ _ P N r ρ v hd hp hc
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    by_contra h
    obtain ⟨ℓ,hne,hker⟩ := Submodule.exists_le_ker_of_notMem h
    apply hne
    refine closure_minimal ?_ (hc ℓ) (hd g)
    rintro _ ⟨n,hn,p,hp',rfl⟩
    obtain ⟨a,ha⟩ := hp p hp'
    have hz : ℓ (ρ n v) = 0 := hker (Submodule.subset_span ⟨⟨n,hn⟩,rfl⟩)
    change ℓ (ρ (n*p) v) = 0
    rw [map_mul,mul_apply_eq_comp,ha,map_smul,map_smul,hz,smul_zero]
  · apply Submodule.span_mono
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
end

section
open MvPolynomial in
open scoped Classical in
private theorem hc12p2 : ((∀ (F : Type) [Field F] [Infinite F] (r d : ℕ) (a : Fin d → F)
      (c : F) (T : Module.End F (Fin r → F)) (P : Fin r → MvPolynomial (Fin d) F),
      (∀ x : Fin d → F, T (fun i => MvPolynomial.eval x (P i)) =
        c • (fun i => MvPolynomial.eval (fun j => a j * x j) (P i))) →
      ∀ k : Fin d →₀ ℕ, T (fun i => (P i).coeff k) =
        (c*(∏ j, a j ^ k j)) • (fun i => (P i).coeff k))) := by
  classical
  intro F _ _ r d a c T P he k
  let e (j : Fin r) : Fin r → F := Pi.single j 1
  have hT (v : Fin r → F) (i : Fin r) : T v i = ∑ j, T (e j) i * v j := by
    have hv : v = ∑ j, v j • e j := by
      ext t
      simp [Finset.sum_apply,e,Pi.single_apply]
    conv => lhs;rw [hv]
    simp [map_sum,Finset.sum_apply,mul_comm]
  ext i
  let U := ∑ j, C (T (e j) i) * P j
  let b := fun m : Fin d →₀ ℕ => c*(∏ j, a j ^ m j)*(P i).coeff m
  let V : MvPolynomial (Fin d) F := ∑ m ∈ (P i).support, monomial m (b m)
  have hUV : U = V := by
    apply MvPolynomial.funext
    intro x
    have hx := congrFun (he x) i
    rw [hT,Pi.smul_apply,smul_eq_mul] at hx
    simp only [U,V,map_sum,map_mul,eval_C,eval_monomial]
    rw [hx,eval_eq',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [mul_pow,Finset.prod_mul_distrib,b]
    ring
  rw [hT,Pi.smul_apply,smul_eq_mul]
  change _ = b k
  have hc : (V.coeff k) = b k := by
    unfold V
    rw [coeff_sum]
    simp only [coeff_monomial,Finset.sum_ite_eq']
    by_cases hk : k ∈ (P i).support
    · simp [hk]
    have hz : (P i).coeff k = 0 := by simpa using hk
    simp [hk,b,hz]
  rw [← hc,← hUV]
  simp only [U,coeff_sum,coeff_C_mul]
end

section
open scoped Classical in
private theorem hc12p3 : ((∀ (F : Type) [NontriviallyNormedField F] (m r : ℕ) (q L C : ℝ)
      (α : Fin m → F) (k : Fin r → Fin m → ℕ) (x y : Fin r → F),
      1 < q → 0 ≤ L → (∀ i, ‖α i‖ ≤ q^(-L)) →
      (∀ j, (∃ i, 0 < k j i) ∧ ‖y j‖ ≤ C ∧ x j = y j * ∏ i, α i ^ k j i) →
      ∀ j, ‖x j‖ ≤ C*q^(-L))) := by
  classical
  intro F _ m r q L C α k x y hq hL hα h j
  obtain ⟨⟨i,hi⟩,hy,hx⟩ := h j
  have h1 (a) : ‖α a‖ ≤ 1 :=
    (hα a).trans (Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr hL))
  rw [hx,norm_mul,norm_prod]
  apply mul_le_mul hy _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hy)
  simp only [norm_pow]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  apply (mul_le_of_le_one_left (by positivity)
    (Finset.prod_le_one₀ (fun _ _ => by positivity)
      (fun a _ => pow_le_one₀ (norm_nonneg _) (h1 a)))).trans
  simpa only [pow_one] using (pow_le_pow_of_le_one (norm_nonneg _) (h1 i)
    (show 1 ≤ k j i from hi)).trans (by rw [pow_one]; exact hα i)
end

section
open scoped Classical in
private theorem hc12p4 : ((∀ (G : Type) [TopologicalSpace G] [T2Space G] (K O : Set G) (d : G → ℝ),
      IsCompact K → IsOpen O → Continuous d → (∀ g ∈ K, 0 ≤ d g) →
      (∀ g ∈ K, d g = 0 → g ∈ O) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ B : Set G, IsCompact B ∧ B ⊆ O ∧ ∀ g ∈ K, d g ≤ ε → g ∈ B)) := by
  classical
  intro G _ _ K O d hK hO hd hn hz
  have hp : ∀ g ∈ K ∩ Oᶜ, 0 < d g := fun g hg =>
    lt_of_le_of_ne (hn g hg.1) fun h => hg.2 (hz g hg.1 h.symm)
  obtain ⟨c,hc,hc'⟩ := (hK.inter_right hO.isClosed_compl).exists_forall_le'
    hd.continuousOn hp
  refine ⟨c/2,by positivity,K ∩ {g | d g ≤ c/2},
    hK.inter_right (isClosed_le hd continuous_const),?_,fun _ hk h => ⟨hk,h⟩⟩
  intro g hg
  by_contra h
  exact (not_lt.mpr (hc' g ⟨hg.1,h⟩)) (lt_of_le_of_lt hg.2 (by linarith))
end

section
section
open Matrix
namespace GBcell
variable {F : Type} [NontriviallyNormedField F] {r : ℕ}
noncomputable def block (w : Fin r → ℤ) (l : ℤ) (A : (Matrix (Fin r) (Fin r) F)) :=
  A.submatrix (fun i : {i // w i ≤ l} => i.val) (fun j : {i // w i ≤ l} => j.val)
noncomputable def corr (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) : (Matrix (Fin r) (Fin r) F) := fun i j =>
  if h : w i ≤ w j - 1 then
    ∑ k : {k // w k ≤ w j-1}, (block w (w j-1) A)⁻¹ ⟨i,h⟩ k * A k j
  else 0
noncomputable def half (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) := (1:(Matrix (Fin r) (Fin r) F)) - corr w A
theorem half_upper (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) (i j : Fin r) (hij : w j ≤ w i) :
    half w A i j = (1:(Matrix (Fin r) (Fin r) F)) i j := by
  have hn : ¬ w i ≤ w j - 1 := by omega
  simp [half,corr,hn]

theorem half_solve (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F))
    (ha : ∀ l, IsUnit (block w l A).det) (i j : Fin r) (hij : w i < w j) :
    (A * half w A) i j = 0 := by
  classical
  let l := w j-1
  have hi : w i ≤ l := by unfold l;omega
  let S := {k : Fin r // w k ≤ l}
  let Z := block w l A
  let v : S → F := fun k => A k j
  rw [half,mul_sub,mul_one,Matrix.sub_apply,sub_eq_zero, Matrix.mul_apply]
  let f := fun k => A i k * corr w A k j
  let T := Finset.univ.filter (fun k => w k ≤ l)
  have hfin : ∑ k, f k = ∑ k : S, f k := by
    calc
      _ = ∑ k ∈ T, f k := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro k _ hk
        have hk' : ¬ w k ≤ w j-1 := by simpa [T,l] using hk
        simp only [f,corr,dite_eq_right hk',mul_zero]
      _ = _ := Finset.sum_subtype T (p := fun k => w k ≤ l) (by simp [T]) f
  calc
    A i j = (Z.mulVec (Z⁻¹.mulVec v)) ⟨i,hi⟩ := by
      have hZ : IsUnit Z.det := ha l
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hZ,Matrix.one_mulVec]
    _ = ∑ k : S, f k := by
      rw [Matrix.mulVec,dotProduct]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hk : w k.val ≤ w j-1 := k.property
      unfold f corr
      rw [dite_eq_left hk]
      rfl
    _ = _ := hfin.symm

theorem reg (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) (ha : ∀ l, IsUnit (block w l A).det) :
    IsUnit A.det := by
  obtain ⟨l,hl⟩ := Finite.bddAbove_range w
  let e : {i // w i ≤ l} ≃ Fin r :=
    Equiv.subtypeUnivEquiv (fun i => hl (Set.mem_range_self i))
  rw [← Matrix.det_submatrix_equiv_self e]
  exact ha l
end GBcell
end

section
open Matrix
namespace GBcell
variable {F : Type} [NontriviallyNormedField F] {r : ℕ}
theorem upper (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F))
    (ha : ∀ i j, w j ≤ w i → A i j = (1:(Matrix (Fin r) (Fin r) F)) i j) :
    A.BlockTriangular w ∧ IsUnit A.det ∧
    ∀ i j, w j ≤ w i → A⁻¹ i j = (1:(Matrix (Fin r) (Fin r) F)) i j := by
  classical
  have ht : A.BlockTriangular w := by
    intro i j hij
    rw [ha i j hij.le,Matrix.one_apply_ne (fun h => hij.ne (congrArg w h.symm))]
  have hblock (a : ℤ) : A.toSquareBlock w a = 1 := by
    ext i j
    change A i.val j.val = _
    rw [ha i.val j.val (by rw [i.property,j.property])]
    simp only [Matrix.one_apply,Subtype.val_inj]
  have hd : IsUnit A.det := by
    rw [ht.det]
    simp [hblock]
  refine ⟨ht,hd,?_⟩
  let := Matrix.invertibleOfIsUnitDet A hd
  have hi := Matrix.blockTriangular_inv_of_blockTriangular ht
  intro i j hij
  calc
    _ = ((1:(Matrix (Fin r) (Fin r) F)) * A⁻¹) i j := by rw [one_mul]
    _ = (A * A⁻¹) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : w k ≤ w i
      · rw [ha i k hk]
      rw [hi (lt_of_le_of_lt hij (not_le.mp hk)),mul_zero,mul_zero]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hd]

end GBcell
end

section
open Matrix
namespace GBcell
variable {F : Type} [NontriviallyNormedField F] {r : ℕ}

theorem invCont {A : (Matrix (Fin r) (Fin r) F)} (ha : IsUnit A.det) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ha.ne_zero

theorem uniform (K : Set (Matrix (Fin r) (Fin r) F)) (hk : IsCompact K) (f : (Matrix (Fin r) (Fin r) F) → (Matrix (Fin r) (Fin r) F))
    (hf : ∀ A ∈ K, ContinuousAt f A) (hu : ∀ A ∈ K, IsUnit (f A).det) :
    ∃ C : ℝ, 0 < C ∧ ∀ A ∈ K, ∀ i j, ‖f A i j‖ ≤ C ∧ ‖(f A)⁻¹ i j‖ ≤ C := by
  classical
  let : SeminormedAddCommGroup (Matrix (Fin r) (Fin r) F) := Matrix.seminormedAddCommGroup
  have h1 : ContinuousOn f K := fun A hA => (hf A hA).continuousWithinAt
  have h2 : ContinuousOn (fun A => (f A)⁻¹) K := fun A hA =>
    ((invCont (hu A hA)).comp (hf A hA)).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn h1
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn h2
  refine ⟨max 1 (max C D),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro A hA i j
  exact ⟨(Matrix.norm_apply_le_norm (f A)).trans
      ((hC A hA).trans ((le_max_left C D).trans (le_max_right _ _))),
    (Matrix.norm_apply_le_norm (f A)⁻¹).trans
      ((hD A hA).trans ((le_max_right C D).trans (le_max_right _ _)))⟩
end GBcell
end

section
open Matrix
namespace GBcell
variable {F : Type} [NontriviallyNormedField F] {r : ℕ}

set_option maxHeartbeats 330000 in
theorem halfContinuous (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) (ha : ∀ l, IsUnit (block w l A).det) :
    ContinuousAt (half w) A := by
  classical
  suffices h : ContinuousAt (corr w) A from continuousAt_const.sub h
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  by_cases hij : w i ≤ w j-1
  · simp only [corr,dite_eq_left hij]
    let l := w j-1
    let S := {k : Fin r // w k ≤ l}
    have hblk : Continuous (block w l : (Matrix (Fin r) (Fin r) F) → Matrix S S F) :=
      continuous_id.matrix_submatrix _ _
    have hi : ContinuousAt Inv.inv (block w l A) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (ha l).ne_zero
    have he : Continuous (fun p : (Matrix S S F) × (Matrix (Fin r) (Fin r) F) =>
        ∑ k : S, p.1 ⟨i,hij⟩ k * p.2 k.val j) :=
      continuous_finsetSum _ fun k _ => (continuous_fst.matrix_elem _ _).mul
        (continuous_snd.matrix_elem _ _)
    have hprod := (hi.comp hblk.continuousAt).prodMk (continuousAt_id (x := A))
    have hcomp := he.continuousAt.comp hprod
    simp only [Function.comp_def, id_eq] at hcomp
    exact hcomp
  · simp only [corr,dite_eq_right hij]
    exact continuousAt_const

noncomputable def rowOp (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) := (half w Aᵀ)ᵀ
noncomputable def center (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) := rowOp w A * A * half w A
theorem blockTrans (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) (ha : ∀ l, IsUnit (block w l A).det) :
    ∀ l, IsUnit (block w l Aᵀ).det := by
  intro l
  change IsUnit (block w l A)ᵀ.det
  rw [det_transpose];exact ha l
theorem center_zero (w : Fin r → ℤ) (A : (Matrix (Fin r) (Fin r) F)) (ha : ∀ l, IsUnit (block w l A).det)
    (i j : Fin r) (hne : w i ≠ w j) : center w A i j = 0 := by
  have hm := (upper w (half w A) (half_upper w A)).1
  have hn := (upper w (half w Aᵀ) (half_upper w Aᵀ)).1
  have hr : (rowOp w A*A).BlockTriangular w := by
    intro x y hxy
    have he : rowOp w A*A = (Aᵀ * half w Aᵀ)ᵀ := by
      rw [transpose_mul,transpose_transpose];rfl
    rw [he,transpose_apply]
    exact half_solve w Aᵀ (blockTrans w A ha) y x hxy
  have hl : (A*half w A).BlockTriangular (OrderDual.toDual ∘ w) := by
    intro x y hxy
    exact half_solve w A ha x y hxy
  unfold center
  rcases lt_or_gt_of_ne hne with h|h
  · rw [mul_assoc]
    exact (hn.transpose.mul hl) (i:=i) (j:=j) h
  · exact (hr.mul hm) (i:=i) (j:=j) h
theorem blockDiag (w : Fin r → ℤ) (A A' : (Matrix (Fin r) (Fin r) F)) (t : Fin r → Fˣ)
    (ht : ∀ i j, A' i j = (t i:F)⁻¹*A i j*(t j:F)) (l : ℤ) :
    (block w l A').det = (block w l A).det := by
  classical
  let S := {k : Fin r // w k ≤ l}
  let a := fun k : S => (t k.val:F)
  have he : block w l A' = diagonal (fun k => (a k)⁻¹) * block w l A * diagonal a := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact ht i.val j.val
  have hp : (∏ k : S, a k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => (t k.val).ne_zero
  rw [he,det_mul,det_mul,det_diagonal,det_diagonal,Finset.prod_inv_distrib]
  rw [mul_right_comm, inv_mul_cancel₀ hp, one_mul]
end GBcell
end

section
open Matrix GBcell
set_option maxHeartbeats 1600000 in

open scoped Classical in
private theorem hc12p5 : ((∀ (F : Type) [NontriviallyNormedField F] (r : ℕ) (w : Fin r → ℤ)
      (K : Set (Matrix (Fin r) (Fin r) F)) (B : ℝ),
      let pr := fun (A : Matrix (Fin r) (Fin r) F) (l : ℤ) =>
        Matrix.det (A.submatrix (fun i : {i // w i ≤ l} => i.val) (fun j : {i // w i ≤ l} => j.val))
      let bd := fun (A : Matrix (Fin r) (Fin r) F) (C : ℝ) =>
        ∀ i j, ‖A i j‖ ≤ C ∧ ‖A⁻¹ i j‖ ≤ C
      let fac := fun (A : Matrix (Fin r) (Fin r) F) (C : ℝ) =>
        ∃ L D U : Matrix (Fin r) (Fin r) F, A=L*D*U ∧ IsUnit D.det ∧
        (∀ i j, (w i ≤ w j → L i j = (1:Matrix (Fin r) (Fin r) F) i j) ∧
          (w j ≤ w i → U i j = (1:Matrix (Fin r) (Fin r) F) i j) ∧
          (w i ≠ w j → D i j=0)) ∧ bd L C ∧ bd D C ∧ bd U C
      IsCompact K → 0 < B → ∃ C : ℝ, 0<C ∧
        ∀ A ∈ K, ∀ A' ∈ K, ∀ t : Fin r → Fˣ,
          (∀ i j, A' i j = (t i: F)⁻¹*A i j*(t j:F)) →
          (∀ l : ℤ, B ≤ ‖pr A l‖) →
          (∀ l : ℤ, pr A' l = pr A l) ∧ fac A C ∧ fac A' C)) := by
  classical
  intro F _ r w K B pr bd fac hk hB
  let M := Matrix (Fin r) (Fin r) F
  let S := K ∩ {A | ∀ l, B ≤ ‖pr A l‖}
  have hpr (l) : Continuous (fun A => pr A l) :=
    (continuous_id.matrix_submatrix _ _).matrix_det
  have hs : IsCompact S := by
    apply hk.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le continuous_const (hpr l).norm
  have ha (A) (h : A ∈ S) (l) : IsUnit (block w l A).det :=
    isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (hB.trans_le (h.2 l)))
  have hu (A : M) : IsUnit (half w A).det := (upper w _ (half_upper w A)).2.1
  have hl (A : M) : IsUnit (rowOp w A).det := by
    rw [rowOp,det_transpose];exact hu _
  have hd (A) (h : A ∈ S) : IsUnit (GBcell.center w A).det := by
    rw [GBcell.center,det_mul,det_mul]
    exact ((hl A).mul (reg w A (ha A h))).mul (hu A)
  have huc (A) (h : A ∈ S) : ContinuousAt (half w) A := halfContinuous w A (ha A h)
  have hlc (A) (h : A ∈ S) : ContinuousAt (rowOp w) A := by
    have ht : Continuous (Matrix.transpose : M → M) := continuous_id.matrix_transpose
    have hh := halfContinuous w Aᵀ (blockTrans w A (ha A h))
    exact ht.continuousAt.comp (hh.comp ht.continuousAt)
  have hdc (A) (h : A ∈ S) : ContinuousAt (GBcell.center w) A :=
    ((hlc A h).mul continuousAt_id).mul (huc A h)
  obtain ⟨cl,_,hcl⟩ := GBcell.uniform S hs _ hlc (fun A _ => hl A)
  obtain ⟨cd,hp,hcd⟩ := GBcell.uniform S hs _ hdc hd
  obtain ⟨cu,_,hcu⟩ := GBcell.uniform S hs _ huc (fun A _ => hu A)
  let C := max cd (max cl cu)
  have hcd' : cd ≤ C := le_max_left _ _
  have hcl' : cl ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcu' : cu ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hf (A) (h : A ∈ S) : fac A C := by
    refine ⟨(rowOp w A)⁻¹, GBcell.center w A, (half w A)⁻¹,?_,hd A h,?_,?_,?_,?_⟩
    · unfold GBcell.center
      rw [← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _ (hl A),one_mul,
        mul_assoc,Matrix.mul_nonsing_inv _ (hu A),mul_one]
    · intro i j
      refine ⟨?_,(upper w _ (half_upper w A)).2.2 i j,center_zero w A (ha A h) i j⟩
      intro hij
      rw [rowOp,← transpose_nonsing_inv,transpose_apply]
      rw [(upper w _ (half_upper w Aᵀ)).2.2 j i hij]
      exact congrArg (fun m : M => m i j) (Matrix.transpose_one)
    · intro i j
      rw [Matrix.nonsing_inv_nonsing_inv _ (hl A)]
      exact ⟨(hcl A h i j).2.trans hcl',(hcl A h i j).1.trans hcl'⟩
    · intro i j
      exact ⟨(hcd A h i j).1.trans hcd',(hcd A h i j).2.trans hcd'⟩
    · intro i j
      rw [Matrix.nonsing_inv_nonsing_inv _ (hu A)]
      exact ⟨(hcu A h i j).2.trans hcu',(hcu A h i j).1.trans hcu'⟩
  refine ⟨C,hp.trans_le hcd',?_⟩
  intro A hA A' hA' t ht hh
  have he : ∀ l, pr A' l = pr A l := blockDiag w A A' t ht
  exact ⟨he,hf A ⟨hA,hh⟩,hf A' ⟨hA',fun l => (he l).symm ▸ hh l⟩⟩
end
end

section
open scoped Classical in
private theorem hc12p6 : ((∀ (F : Type) [NontriviallyNormedField F] (q C L : ℝ)
      (d : ℕ) (k : Fin d → ℕ) (u v t : Fin d → F),
      1 < q → (∀ i, ‖u i‖ ≤ C ∧ ‖v i‖ ≤ C ∧ ‖t i‖ ≤ q^(-((k i:ℝ)*L))) →
      ∀ i, ‖t i*u i‖ ≤ C*q^(-((k i:ℝ)*L)) ∧ ‖t i*v i‖ ≤ C*q^(-((k i:ℝ)*L)))) := by
  classical
  intro F _ q C L d k u v t _ h i
  obtain ⟨hu,hv,ht⟩ := h i
  rw [norm_mul,norm_mul,mul_comm C]
  exact ⟨mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht),
    mul_le_mul ht hv (norm_nonneg _) ((norm_nonneg _).trans ht)⟩
end

section
open scoped Classical in
private theorem hc12p7 : ((∀ (F X : Type) [Field F] [TopologicalSpace X] (S : Set X)
      (P N D : X → F) (m : ℕ),
      Dense S → IsClosed {x | N x * D x = (-1:F)^m * P x} →
      (∀ x ∈ S, ∃ a : Fin m → Fˣ, P x = ∏ i, (1-(a i:F)) ∧
        N x = ∏ i, (1-(a i:F)⁻¹) ∧ D x = ∏ i, (a i:F)) →
      ∀ x, N x*D x = (-1:F)^m*P x)) := by
  classical
  intro F X _ _ S P N D m hd hc ha x
  refine closure_minimal ?_ hc (hd x)
  intro y hy
  obtain ⟨a,hP,hN,hD⟩ := ha y hy
  change N y * D y = (-1:F)^m * P y
  rw [hP,hN,hD,← Finset.prod_mul_distrib,
    show (-1:F)^m = ∏ _i : Fin m, (-1:F) by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_mul,one_mul,inv_mul_cancel₀ (a i).ne_zero]
  ring
end

section
open scoped Classical in
private theorem hc12p8 : (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (q C : ℝ), 1<q → 1≤C → ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, ∀ L : ℝ, (n:ℝ)+c ≤ L →
      ∀ z p m m' A D P N : F,
      q^(-(n:ℝ)) ≤ ‖z‖ → ‖z-p‖ ≤ C*q^(-L) → p=m → m=m' → m'=A*P*N →
      ‖N‖*‖D‖ = ‖P‖ → ‖D‖ ≠ 0 → ‖D⁻¹‖ ≤ C → ‖A‖ ≤ C →
      ‖z‖=‖m‖ ∧ ‖m‖=‖m'‖ ∧ q^(-((n:ℝ)/2+c)) ≤ ‖P‖) := by
  classical
  intro F _ _ q C hq hC
  have hq' : 0 < q := by linarith
  have hC' : 0 < C := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hq
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk
    linarith
  have hc : C < q^(k:ℝ) := by rwa [Real.rpow_natCast]
  refine ⟨k,by positivity,?_⟩
  intro n L hL z p m m' A D P N hz he hp hm ha hN hd hD hA
  subst p
  have ht : ‖z + -m‖ < ‖z‖ := by
    rw [← sub_eq_add_neg]
    calc
      _ ≤ C*q^(-L) := he
      _ < q^(k:ℝ)*q^(-L) := mul_lt_mul_of_pos_right hc (by positivity)
      _ ≤ q^(-(n:ℝ)) := by
        rw [← Real.rpow_add hq']
        exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
      _ ≤ _ := hz
  have hzm := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (ht.trans_le (le_max_left _ ‖-m‖))
  rw [norm_neg] at hzm
  refine ⟨hzm,congrArg norm hm,?_⟩
  have hN' : ‖N‖ = ‖P‖*‖D⁻¹‖ := by
    rw [← hN,norm_inv,mul_assoc,mul_inv_cancel₀ hd,mul_one]
  have hup : ‖z‖ ≤ (C*‖P‖)^2 := by
    rw [hzm,hm,ha,norm_mul,norm_mul,hN',sq]
    apply mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg P)) _
      (by positivity) (by positivity)
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hD (norm_nonneg P)
  by_contra! hn
  have ht' : C*‖P‖ < q^(-(n:ℝ)/2) := by
    calc
      _ < C*q^(-((n:ℝ)/2+k)) := mul_lt_mul_of_pos_left hn hC'
      _ ≤ q^(k:ℝ)*q^(-((n:ℝ)/2+k)) := mul_le_mul_of_nonneg_right hc.le (by positivity)
      _ = _ := by rw [← Real.rpow_add hq']; congr 1; ring
  have hl := pow_lt_pow_left₀ ht' (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [← Real.rpow_mul_natCast hq'.le,show -(n:ℝ)/2*((2:ℕ):ℝ) = -(n:ℝ) by norm_num] at hl
  exact (hz.trans hup).not_gt hl
end

theorem Conjectures.EdgePublic.HcBigCellBoundsAndHalfDiscriminant : (by
  classical
  exact ((∀ (F G : Type) [Field F] [Group G] (r k : ℕ)
      (f : Fin r → G → F) (a b : Fin r → Fin k → G → F)
      (P : Subgroup G),
      (∀ i x y, f i (x*y) = ∑ j, a i j x*b i j y) →
      (∀ g, (g ∈ P ↔ ∀ i, f i g = 0)) →
      let W := Submodule.span F {h : G → F | ∃ i y, h = fun x => f i (x*y)}
      let I := {h : G → F | h ∈ W ∧ ∀ p ∈ P, h p = 0}
      Module.Finite F W ∧ (∀ h ∈ W, ∀ g, (fun x => h (x*g)) ∈ W) ∧
      ∀ (d : ℕ) (u : Fin d → G → F), LinearIndependent F u →
        (Submodule.span F (Set.range u) : Set (G → F)) = I →
        let wedge := fun x : Fin d → G =>
          Matrix.det (fun i j : Fin d => u i (x j))
        (∃ x, wedge x ≠ 0) ∧ ∀ g, (g ∈ P ↔ ∃ c : F, c ≠ 0 ∧
          ∀ x, wedge (fun i => x i*g) = c*wedge x)) ∧
    (∀ (G F : Type) [Group G] [Field F] [TopologicalSpace G]
      (P N : Subgroup G) (r : ℕ) (ρ : G →* Module.End F (Fin r → F)) (v : Fin r → F),
      Dense (Set.image2 (fun n p : G => n*p) (N:Set G) P) →
      (∀ p ∈ P, ∃ a : F, ρ p v = a • v) →
      (∀ ℓ : (Fin r → F) →ₗ[F] F, IsClosed {g : G | ℓ (ρ g v) = 0}) →
      Submodule.span F (Set.range fun g => ρ g v) =
        Submodule.span F (Set.range fun g : N => ρ g.val v)) ∧
    (∀ (F : Type) [Field F] [Infinite F] (r d : ℕ) (a : Fin d → F)
      (c : F) (T : Module.End F (Fin r → F)) (P : Fin r → MvPolynomial (Fin d) F),
      (∀ x : Fin d → F, T (fun i => MvPolynomial.eval x (P i)) =
        c • (fun i => MvPolynomial.eval (fun j => a j * x j) (P i))) →
      ∀ k : Fin d →₀ ℕ, T (fun i => (P i).coeff k) =
        (c*(∏ j, a j ^ k j)) • (fun i => (P i).coeff k)) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (m r : ℕ) (q L C : ℝ)
      (α : Fin m → F) (k : Fin r → Fin m → ℕ) (x y : Fin r → F),
      1 < q → 0 ≤ L → (∀ i, ‖α i‖ ≤ q^(-L)) →
      (∀ j, (∃ i, 0 < k j i) ∧ ‖y j‖ ≤ C ∧ x j = y j * ∏ i, α i ^ k j i) →
      ∀ j, ‖x j‖ ≤ C*q^(-L)) ∧
    (∀ (G : Type) [TopologicalSpace G] [T2Space G] (K O : Set G) (d : G → ℝ),
      IsCompact K → IsOpen O → Continuous d → (∀ g ∈ K, 0 ≤ d g) →
      (∀ g ∈ K, d g = 0 → g ∈ O) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ B : Set G, IsCompact B ∧ B ⊆ O ∧ ∀ g ∈ K, d g ≤ ε → g ∈ B) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (r : ℕ) (w : Fin r → ℤ)
      (K : Set (Matrix (Fin r) (Fin r) F)) (B : ℝ),
      let pr := fun (A : Matrix (Fin r) (Fin r) F) (l : ℤ) =>
        Matrix.det (A.submatrix (fun i : {i // w i ≤ l} => i.val) (fun j : {i // w i ≤ l} => j.val))
      let bd := fun (A : Matrix (Fin r) (Fin r) F) (C : ℝ) =>
        ∀ i j, ‖A i j‖ ≤ C ∧ ‖A⁻¹ i j‖ ≤ C
      let fac := fun (A : Matrix (Fin r) (Fin r) F) (C : ℝ) =>
        ∃ L D U : Matrix (Fin r) (Fin r) F, A=L*D*U ∧ IsUnit D.det ∧
        (∀ i j, (w i ≤ w j → L i j = (1:Matrix (Fin r) (Fin r) F) i j) ∧
          (w j ≤ w i → U i j = (1:Matrix (Fin r) (Fin r) F) i j) ∧
          (w i ≠ w j → D i j=0)) ∧ bd L C ∧ bd D C ∧ bd U C
      IsCompact K → 0 < B → ∃ C : ℝ, 0<C ∧
        ∀ A ∈ K, ∀ A' ∈ K, ∀ t : Fin r → Fˣ,
          (∀ i j, A' i j = (t i: F)⁻¹*A i j*(t j:F)) →
          (∀ l : ℤ, B ≤ ‖pr A l‖) →
          (∀ l : ℤ, pr A' l = pr A l) ∧ fac A C ∧ fac A' C) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (q C L : ℝ)
      (d : ℕ) (k : Fin d → ℕ) (u v t : Fin d → F),
      1 < q → (∀ i, ‖u i‖ ≤ C ∧ ‖v i‖ ≤ C ∧ ‖t i‖ ≤ q^(-((k i:ℝ)*L))) →
      ∀ i, ‖t i*u i‖ ≤ C*q^(-((k i:ℝ)*L)) ∧ ‖t i*v i‖ ≤ C*q^(-((k i:ℝ)*L))) ∧
    (∀ (F X : Type) [Field F] [TopologicalSpace X] (S : Set X)
      (P N D : X → F) (m : ℕ),
      Dense S → IsClosed {x | N x * D x = (-1:F)^m * P x} →
      (∀ x ∈ S, ∃ a : Fin m → Fˣ, P x = ∏ i, (1-(a i:F)) ∧
        N x = ∏ i, (1-(a i:F)⁻¹) ∧ D x = ∏ i, (a i:F)) →
      ∀ x, N x*D x = (-1:F)^m*P x) ∧
    ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (q C : ℝ), 1<q → 1≤C → ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, ∀ L : ℝ, (n:ℝ)+c ≤ L →
      ∀ z p m m' A D P N : F,
      q^(-(n:ℝ)) ≤ ‖z‖ → ‖z-p‖ ≤ C*q^(-L) → p=m → m=m' → m'=A*P*N →
      ‖N‖*‖D‖ = ‖P‖ → ‖D‖ ≠ 0 → ‖D⁻¹‖ ≤ C → ‖A‖ ≤ C →
      ‖z‖=‖m‖ ∧ ‖m‖=‖m'‖ ∧ q^(-((n:ℝ)/2+c)) ≤ ‖P‖)) := by
  exact ⟨hc12p0, hc12p1, hc12p2, hc12p3, hc12p4, hc12p5, hc12p6, hc12p7, hc12p8⟩
