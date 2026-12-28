import Mathlib

section
open MeasureTheory Set in
open scoped Classical in
private theorem hcc20p0 : ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] [MeasureTheory.SigmaFinite μ]
      (I : Subgroup G) (κ : MeasureTheory.Measure I) [κ.IsHaarMeasure]
      [MeasureTheory.IsProbabilityMeasure κ] (C : ℝ → Set G) (B : ℝ) (F : G → ℂ),
      IsCompact (I:Set G) → (∀ H, IsCompact (C H)) → Monotone C →
      (∀ H k, k ∈ I → ∀ g, (k*g ∈ C H ↔ g ∈ C H)) → Continuous F →
      (∀ g, g ∉ C B → (∫ k : I, F (k.val*g) ∂κ)=0) →
      (∀ H H', B ≤ H → H ≤ H' →
        ∀ k ∈ I, ∀ g, (k*g ∈ C H' \ C H ↔ g ∈ C H' \ C H)) ∧
      (∀ H, B ≤ H → (∫ g in C H, F g ∂μ)=(∫ g in C B, F g ∂μ)) ∧
      (∀ M : ℝ, (∀ g, ‖F g‖ ≤ M) →
        ∀ H, ‖∫ g in C H, F g ∂μ‖ ≤ max M 0*(μ (C B)).toReal) ∧
      ∀ F' : G → ℂ, Continuous F' → (∀ g ∈ C B, F g=F' g) →
      (∀ g, g ∉ C B → (∫ k : I, F' (k.val*g) ∂κ)=0) →
        ∀ H, (∫ g in C H, F g ∂μ)=(∫ g in C H, F' g ∂μ))) := by
  classical
  intro G _ _ _ _ _ _ _ μ _ _ I κ _ _ C B F hI hC hmono hmul hF hz
  have : CompactSpace I := isCompact_iff_compactSpace.mp hI
  have hint (f : ContinuousMap I ℂ) : Integrable f κ :=
    integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)
  let L : ContinuousMap I ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun f => ∫ k, f k ∂κ
      map_add' := fun f g => integral_add (hint f) (hint g)
      map_smul' := fun c f => integral_smul c f }
  have hL (f : ContinuousMap I ℂ) : ‖L f‖ ≤ 1 * ‖f‖ := by
    change ‖∫ k, f k ∂κ‖ ≤ 1 * ‖f‖
    simpa only [probReal_univ,mul_one,one_mul] using
      norm_integral_le_of_norm_le_const (μ := κ) (f := f) (ae_of_all _ (f.norm_coe_le_norm))
  let av := L.mkContinuous 1 hL
  have hav (f : G → ℂ) (hf : Continuous f) (H : ℝ) :
      (∫ g in C H, f g ∂μ) = ∫ g in C H, (∫ k : I, f (k.val*g) ∂κ) ∂μ := by
    let v : G → ContinuousMap I ℂ := fun g =>
      ⟨fun k => f (k.val*g),hf.comp (continuous_subtype_val.mul continuous_const)⟩
    have hv : Continuous v := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
    have hi : Integrable v (μ.restrict (C H)) :=
      hv.continuousOn.integrableOn_compact (hC H)
    have he (k : I) : (∫ g in C H, v g ∂μ) k = ∫ g in C H, f g ∂μ := by
      rw [ContinuousMap.integral_apply hi]
      have heq : (MeasurableEquiv.mulLeft k.val) ⁻¹' C H = C H :=
        Set.ext (hmul H k.val k.property)
      have ht := setIntegral_map_equiv (μ := μ) (MeasurableEquiv.mulLeft k.val) f (C H)
      rw [heq,show Measure.map (MeasurableEquiv.mulLeft k.val) μ = μ from
        map_mul_left_eq_self μ k.val] at ht
      exact ht.symm
    change _ = ∫ g in C H, av (v g) ∂μ
    rw [av.integral_comp_comm hi]
    change _ = ∫ k, (∫ g in C H, v g ∂μ) k ∂κ
    simp_rw [he]
    simp
  have stable (f : G → ℂ) (hf : Continuous f)
      (h0 : ∀ g, g ∉ C B → (∫ k : I, f (k.val*g) ∂κ) = 0) (H : ℝ) (hh : B ≤ H) :
      (∫ g in C H, f g ∂μ) = ∫ g in C B, f g ∂μ := by
    rw [hav f hf H,hav f hf B]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hC H).measurableSet
      (hmono hh) fun g hg => h0 g hg.2
  refine ⟨?_,stable F hF hz,?_,?_⟩
  · intro H H' _ _ k hk g
    simp only [mem_sdiff,hmul _ k hk g]
  · intro M hM H
    have hb (R : ℝ) : ‖∫ g in C R, F g ∂μ‖ ≤ max M 0 * μ.real (C R) :=
      norm_setIntegral_le_of_norm_le_const_ae (hC R).measure_lt_top
        (ae_of_all _ fun g => (hM g).trans (le_max_left _ _))
    rcases le_total H B with h | h
    · exact (hb H).trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (hmono h) (hC B).measure_lt_top.ne) (le_max_right _ _))
    rw [stable F hF hz H h]
    exact hb B
  intro F' hf he he' H
  rcases le_total H B with h | h
  · exact setIntegral_congr_fun (hC H).measurableSet fun g hg => he g (hmono h hg)
  rw [stable F hF hz H h,stable F' hf he' H h]
  exact setIntegral_congr_fun (hC B).measurableSet he
end

section
open MeasureTheory Set in
open scoped Classical in
private theorem hcc20p1 : ((∀ (G Λ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (I : Subgroup G) (κ : MeasureTheory.Measure I) [κ.IsHaarMeasure]
      [MeasureTheory.IsProbabilityMeasure κ] (h : Λ → G) (size : Λ → ℝ)
      (F : G → ℂ) (B : ℝ),
      let box := ⋃ l, ⋃ (_ : size l ≤ B), Set.image2 (fun a b : G => a*h l*b) (I:Set G) I
      (∀ g, ∃ l, ∃ a ∈ I, ∃ b ∈ I, g=a*h l*b) →
      Continuous F → IsCompact (I:Set G) →
      (∀ l, B < size l → ∀ b ∈ I, (∫ k : I, F (k.val*h l*b) ∂κ)=0) →
      (∀ l, B < size l → ∀ a ∈ I, ∀ b ∈ I,
        (∫ k : I, F (k.val*a*h l*b) ∂κ)=0) ∧
      ∀ g, g ∉ box → (∫ k : I, F (k.val*g) ∂κ)=0)) := by
  classical
  intro G Λ _ _ _ _ _ _ I κ _ _ h size F B box hcov _ hI hav
  have : CompactSpace I := isCompact_iff_compactSpace.mp hI
  have : κ.IsMulRightInvariant :=
    ⟨fun u => Measure.isHaarMeasure_eq_of_isProbabilityMeasure (κ.map (· * u)) κ⟩
  have he (l) (hl : B < size l) (a) (ha : a ∈ I) (b) (hb : b ∈ I) :
      (∫ k : I, F (k.val*a*h l*b) ∂κ) = 0 := by
    exact (integral_mul_right_eq_self (μ := κ) (fun k : I => F (k.val*h l*b))
      (⟨a,ha⟩ : I)).trans (hav l hl b hb)
  refine ⟨he,?_⟩
  intro g hg
  obtain ⟨l,a,ha,b,hb,rfl⟩ := hcov g
  have hl : B < size l := lt_of_not_ge fun hle =>
    hg (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hle,a,ha,b,hb,rfl⟩⟩)
  simpa only [mul_assoc] using he l hl a ha b hb
end

section
section
open Matrix
namespace Prec
theorem mat {F : Type} [Field F] (v : AddValuation F (WithTop ℝ))
    {a : ℕ} (X Y : Matrix (Fin a) (Fin a) F) (b c : ℝ)
    (hx : ∀ i j, (b:WithTop ℝ) ≤ v (X i j)) (hy : ∀ i j, (c:WithTop ℝ) ≤ v (Y i j)) :
    ∀ i j, ((b+c:ℝ):WithTop ℝ) ≤ v ((X*Y) i j) := by
  classical
  intro i j
  rw [Matrix.mul_apply]
  refine v.map_le_sum fun k _ => ?_
  rw [v.map_mul,WithTop.coe_add]
  exact add_le_add (hx i k) (hy k j)
end Prec
end

section
open scoped Classical in
private theorem hcc20p2 : ((∀ (F G : Type) [Field F] [Group G]
      (v : AddValuation F (WithTop ℝ)) (a : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (K : Subgroup G) (f : G → ℂ) (c depth : ℕ),
      let r := fun g : G => (↑(ρ g):Matrix (Fin a) (Fin a) F)
      let small := fun g : G => Finset.univ.inf
        (fun ij : Fin a × Fin a => v ((r g-1) ij.1 ij.2))
      (∀ g, (depth:WithTop ℝ) ≤ small g → g ∈ K) →
      (∀ k ∈ K, ∀ g, f (k*g)=f g) →
      ∀ n : ℕ, ∀ h u x : G,
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h i j)) →
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h⁻¹ i j)) →
      ((depth+2*c*(n+1):ℕ):WithTop ℝ) ≤ small u →
        h⁻¹*u*h ∈ K ∧ f (h⁻¹*(u*x)*h)=f (h⁻¹*x*h))) := by
  classical
  intro F G _ _ v a ρ K f c depth r small hK hf n h u x hh hi hu
  have hmul (g t:G) : r (g*t) = r g * r t := by simp [r]
  have he : r (h⁻¹*u*h) - 1 = r h⁻¹ * (r u-1) * r h := by
    rw [hmul,hmul,mul_sub,mul_one,sub_mul,← hmul h⁻¹ h,inv_mul_cancel]
    simp [r]
  have hmem : h⁻¹*u*h ∈ K := by
    apply hK
    unfold small
    rw [he]
    refine Finset.le_inf fun ij _ => ?_
    let b := ((c*(n+1):ℕ):ℝ)
    let d := ((depth+2*c*(n+1):ℕ):ℝ)
    have hum (i j:Fin a) : (d:WithTop ℝ) ≤ v ((r u-1) i j) :=
      hu.trans (Finset.inf_le (f:=fun ij:Fin a × Fin a => v ((r u-1) ij.1 ij.2))
        (Finset.mem_univ (i,j)))
    have hval := Prec.mat v (r h⁻¹ * (r u-1)) (r h) (-b+d) (-b)
      (Prec.mat v _ _ (-b) d hi hum) hh ij.1 ij.2
    rw [show -b+d + -b = (depth:ℝ) by unfold b d; push_cast; ring] at hval
    exact hval
  refine ⟨hmem,?_⟩
  rw [show h⁻¹*(u*x)*h = (h⁻¹*u*h)*(h⁻¹*x*h) by group]
  exact hf _ hmem _
end
end

section
section
open MvPolynomial
namespace Prec
theorem poly {F ι : Type} [Field F] (v : AddValuation F (WithTop ℝ))
    (P : MvPolynomial ι F) (c : ℕ) :
    ∃ L : ℕ, ∀ (x y : ι → F) (t : ℝ),
      (∀ i, ((-(c:ℝ)):WithTop ℝ) ≤ v (x i)) →
      (∀ i, ((-(c:ℝ)):WithTop ℝ) ≤ v (y i)) →
      (∀ i, (t:WithTop ℝ) ≤ v (y i - x i)) →
      ((t-(L:ℝ):ℝ):WithTop ℝ) ≤ v (eval y P - eval x P) := by
  classical
  have h (Q : MvPolynomial ι F) : ∃ L : ℕ, ∀ (x y : ι → F) (t : ℝ),
      (∀ i, ((-(c:ℝ)):WithTop ℝ) ≤ v (x i)) →
      (∀ i, ((-(c:ℝ)):WithTop ℝ) ≤ v (y i)) →
      (∀ i, (t:WithTop ℝ) ≤ v (y i - x i)) →
      ((-(L:ℝ):ℝ):WithTop ℝ) ≤ v (eval x Q) ∧
      ((t-(L:ℝ):ℝ):WithTop ℝ) ≤ v (eval y Q - eval x Q) := by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      have hL : ∃ L : ℕ, ((-(L:ℝ):ℝ):WithTop ℝ) ≤ v a := by
        cases v a with
        | top => exact ⟨0, le_top⟩
        | coe b =>
          obtain ⟨L,hL⟩ := exists_nat_gt (-b)
          exact ⟨L, WithTop.coe_le_coe.mpr (by linarith)⟩
      obtain ⟨L,hL⟩ := hL
      refine ⟨L, fun x y t _ _ _ => ?_⟩
      rw [eval_C,eval_C,sub_self,v.map_zero]
      exact ⟨hL, le_top⟩
    | add p q ih jh =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨M,hM⟩ := jh
      refine ⟨L+M, fun x y t hx hy hd => ?_⟩
      obtain ⟨h₁,h₂⟩ := hL x y t hx hy hd
      obtain ⟨h₃,h₄⟩ := hM x y t hx hy hd
      rw [map_add (eval x),map_add (eval y),add_sub_add_comm]
      simp only [Nat.cast_add]
      exact ⟨v.map_le_add (le_trans (WithTop.coe_le_coe.mpr (by linarith)) h₁)
        (le_trans (WithTop.coe_le_coe.mpr (by linarith)) h₃),
        v.map_le_add (le_trans (WithTop.coe_le_coe.mpr (by linarith)) h₂)
        (le_trans (WithTop.coe_le_coe.mpr (by linarith)) h₄)⟩
    | mul_X p i ih =>
      obtain ⟨L,hL⟩ := ih
      refine ⟨L+c, fun x y t hx hy hd => ?_⟩
      obtain ⟨h₁,h₂⟩ := hL x y t hx hy hd
      rw [map_mul (eval x),map_mul (eval y),eval_X,eval_X]
      constructor
      · rw [v.map_mul, Nat.cast_add,neg_add,WithTop.coe_add]
        exact add_le_add h₁ (hx i)
      rw [show eval y p * y i - eval x p * x i =
        (eval y p - eval x p) * y i + eval x p * (y i - x i) by ring]
      apply v.map_le_add
      · rw [v.map_mul,Nat.cast_add,show t-((L:ℝ)+c) = (t-L) + (- (c:ℝ)) by ring,
          WithTop.coe_add]
        exact add_le_add h₂ (hy i)
      rw [v.map_mul]
      refine le_trans ?_ (add_le_add h₁ (hd i))
      rw [← WithTop.coe_add,WithTop.coe_le_coe,Nat.cast_add]
      linarith
  obtain ⟨L,hL⟩ := h P
  exact ⟨L, fun x y t hx hy hd => (hL x y t hx hy hd).2⟩
end Prec
end

section
open Matrix
namespace Prec
theorem matInv {F : Type} [Field F] (v : AddValuation F (WithTop ℝ))
    {a : ℕ} (X Y : Matrix (Fin a) (Fin a) F) (b : ℝ)
    (hb : 0 < b) (hxy : X * Y = 1)
    (hx : ∀ i j, (b:WithTop ℝ) ≤ v ((X-1) i j)) :
    ∀ i j, (b:WithTop ℝ) ≤ v ((Y-1) i j) := by
  classical
  intro i j
  let f := fun p : Fin a × Fin a => v ((Y-1) p.1 p.2)
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ f
    ⟨(i,j),Finset.mem_univ _⟩
  refine le_trans ?_ (hp (i,j) (Finset.mem_univ _))
  by_contra! h
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hr,WithTop.coe_lt_coe] at h
  have hy : ∀ i j, (r:WithTop ℝ) ≤ v ((Y-1) i j) :=
    fun k l => hr.le.trans (hp (k,l) (Finset.mem_univ _))
  have ht := mat v (X-1) (Y-1) b r hx hy p.1 p.2
  have hm : (r:WithTop ℝ) < v ((X-1) p.1 p.2 + ((X-1)*(Y-1)) p.1 p.2) :=
    (lt_min ((WithTop.coe_lt_coe.mpr h).trans_le (hx _ _))
      ((WithTop.coe_lt_coe.mpr (show r < b+r by linarith)).trans_le ht)).trans_le (v.map_add _ _)
  have he : X-1 + (X-1)*(Y-1) = -(Y-1) := by
    rw [mul_sub,mul_one,sub_mul,one_mul,hxy]
    abel
  rw [← Matrix.add_apply,he,Matrix.neg_apply,v.map_neg] at hm
  exact (not_lt_of_ge hr.ge) hm

theorem vstable {F : Type} [Field F] (v : AddValuation F (WithTop ℝ)) {x y : F}
    (h : v x < v (y-x)) : y ≠ 0 ∧ v y = v x := by
  have hl := (le_min h.le (le_refl (v x))).trans (v.map_add (y-x) x)
  rw [sub_add_cancel] at hl
  have hle : v y ≤ v x := by
    by_contra! hh
    have hz := (lt_min hh h).trans_le (v.map_sub y (y-x))
    rw [sub_sub_cancel] at hz
    exact (lt_irrefl _ hz)
  refine ⟨?_,le_antisymm hle hl⟩
  intro he
  rw [he,v.map_zero] at hle
  exact h.not_ge (le_top.trans hle)
end Prec
end

section
set_option maxHeartbeats 800000 in

open scoped Classical in
private theorem hcc20p3 : ((∀ (F G : Type) [Field F] [Group G]
      (v : AddValuation F (WithTop ℝ)) (a c : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (P : MvPolynomial (Bool × Fin a × Fin a) F),
      let r := fun g : G => (↑(ρ g):Matrix (Fin a) (Fin a) F)
      let coords := fun g : G => fun ij : Bool × Fin a × Fin a =>
        if ij.1 then r g ij.2.1 ij.2.2 else r g⁻¹ ij.2.1 ij.2.2
      let delta := fun g : G => MvPolynomial.eval (coords g) P
      let small := fun g : G => Finset.univ.inf
        (fun ij : Fin a × Fin a => v ((r g-1) ij.1 ij.2))
      ∃ C : ℕ, ∀ n : ℕ, ∀ x u : G,
      (∀ i, (-((c:ℕ):ℝ):WithTop ℝ) ≤ v (coords x i)) →
      delta x ≠ 0 → v (delta x) ≤ (n:WithTop ℝ) →
      ((C*(n+1):ℕ):WithTop ℝ) ≤ small u →
        delta (u*x) ≠ 0 ∧ v (delta (u*x))=v (delta x))) := by
  classical
  intro F G _ _ v a c ρ P r coords delta small
  obtain ⟨L,hL⟩ := Prec.poly v P c
  let C := L+c+1
  refine ⟨C,?_⟩
  intro n x u hx _ hx' hu
  let b : ℝ := ((C*(n+1):ℕ):ℝ)
  have hb : (n:ℝ)+c+L < b := by
    unfold b C
    push_cast
    nlinarith
  have hb' : 0 < b := by exact lt_of_le_of_lt (by positivity) hb
  have hmul (g t:G) : r (g*t) = r g * r t := by simp [r]
  have hU : ∀ i j, (b:WithTop ℝ) ≤ v ((r u-1) i j) :=
    fun i j => (Finset.le_inf_iff.mp hu) (i,j) (Finset.mem_univ _)
  have hUi := Prec.matInv v (r u) (r u⁻¹) b hb'
    (by rw [←hmul,mul_inv_cancel];simp [r]) hU
  have hx1 (i j) : (-(c:ℝ):WithTop ℝ) ≤ v (r x i j) := hx (true,i,j)
  have hx2 (i j) : (-(c:ℝ):WithTop ℝ) ≤ v (r x⁻¹ i j) := hx (false,i,j)
  have hdiff (ij) : ((b-(c:ℝ):ℝ):WithTop ℝ) ≤ v (coords (u*x) ij - coords x ij) := by
    obtain ⟨z,i,j⟩ := ij
    cases z
    · change _ ≤ v (r (u*x)⁻¹ i j - r x⁻¹ i j)
      rw [mul_inv_rev,hmul,← Matrix.sub_apply,
        show r x⁻¹*r u⁻¹ - r x⁻¹ = r x⁻¹*(r u⁻¹-1) by rw [mul_sub,mul_one],
        show b-(c:ℝ) = -(c:ℝ)+b by ring]
      exact Prec.mat v _ _ _ _ hx2 hUi i j
    · change _ ≤ v (r (u*x) i j - r x i j)
      rw [hmul,← Matrix.sub_apply,
        show r u*r x - r x = (r u-1)*r x by rw [sub_mul,one_mul],
        sub_eq_add_neg b]
      exact Prec.mat v _ _ _ _ hU hx1 i j
  have hy (i) : ((-(c:ℝ)):WithTop ℝ) ≤ v (coords (u*x) i) := by
    have hd := (WithTop.coe_le_coe.mpr (show -(c:ℝ) ≤ b-c by linarith)).trans (hdiff i)
    have he := (le_min hd (hx i)).trans (v.map_add _ _)
    rwa [sub_add_cancel] at he
  apply Prec.vstable v
  have ha : (n:WithTop ℝ) < (((b-c)-(L:ℝ):ℝ):WithTop ℝ) :=
    WithTop.coe_lt_coe.mpr (by linarith)
  exact (hx'.trans_lt ha).trans_le (hL _ _ _ hx hy hdiff)
end
end

section
open scoped Classical in
private theorem hcc20p4 : ((∀ d R : ℕ,
      Set.Finite {x : Fin d → ℤ | ∀ i, |x i| ≤ (R:ℤ)} ∧
      Set.ncard {x : Fin d → ℤ | ∀ i, |x i| ≤ (R:ℤ)}=(2*R+1)^d)) := by
  classical
  intro d R
  have he : {x : Fin d → ℤ | ∀ i, |x i| ≤ (R:ℤ)} =
      (Finset.Icc (fun _ : Fin d => -(R:ℤ)) (fun _ => (R:ℤ)) : Set (Fin d → ℤ)) := by
    ext x
    simp [Pi.le_def, abs_le, forall_and]
  rw [he,Set.ncard_coe_finset,Pi.card_Icc]
  refine ⟨Finset.finite_toSet _, ?_⟩
  have hR : ((R:ℤ)+1 + (R:ℤ)).toNat = 2*R+1 := by omega
  simp [Int.card_Icc, hR]
end

section
open MeasureTheory in

open scoped Classical in
private theorem hcc20p5 : ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (I : Subgroup G) (h : G) (J : Subgroup I) [J.FiniteIndex],
      (∀ u : J, h⁻¹*u.val.val*h ∈ I) →
      μ (Set.image2 (fun a b : G => a*h*b) (I:Set G) I) ≤
        (J.index:ENNReal)*μ (I:Set G))) := by
  classical
  intro G _ _ _ _ _ _ μ _ I h J _ hJ
  let _ : Fintype (I ⧸ J) := J.fintypeQuotientOfFiniteIndex
  let S := fun z:I ⧸ J => (fun y => ((z.out:G)*h)⁻¹*y) ⁻¹' (I:Set G)
  have hs : Set.image2 (fun a b:G => a*h*b) (I:Set G) I ⊆ ⋃ z, S z := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    let z : I ⧸ J := QuotientGroup.mk (⟨a,ha⟩:I)
    have hu : z.out⁻¹*(⟨a,ha⟩:I) ∈ J := QuotientGroup.eq.mp (QuotientGroup.out_eq' z)
    have he : h⁻¹*((z.out:G)⁻¹*a)*h ∈ I := hJ ⟨_,hu⟩
    apply Set.mem_iUnion.mpr
    refine ⟨z,?_⟩
    change ((z.out:G)*h)⁻¹*(a*h*b) ∈ I
    rw [show ((z.out:G)*h)⁻¹*(a*h*b) = (h⁻¹*((z.out:G)⁻¹*a)*h)*b by group]
    exact I.mul_mem he hb
  refine (measure_mono hs).trans ((measure_iUnion_fintype_le μ S).trans_eq ?_)
  simp [S,measure_preimage_mul,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
end

section
open scoped Classical in
private theorem hcc20p6 : ((∀ (F G : Type) [Field F] [Group G]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (v : AddValuation F (WithTop ℝ)) (a c l₀ D : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (I : Subgroup G) (U : ℕ → Subgroup I) (q : ℝ),
      let r := fun g : G => (↑(ρ g):Matrix (Fin a) (Fin a) F)
      let small := fun g : G => Finset.univ.inf
        (fun ij : Fin a × Fin a => v ((r g-1) ij.1 ij.2))
      IsCompact (I:Set G) → 1 < q →
      (∀ g, (l₀:WithTop ℝ) ≤ small g → g ∈ I) →
      (∀ l, l₀ ≤ l → ∀ i : I, (i ∈ U l ↔ (l:WithTop ℝ) ≤ small i.val)) →
      (∀ l, l₀ ≤ l → (U l).FiniteIndex ∧
        ((U l).index:ℝ) ≤ q^((D*(l+1):ℕ):ℝ)) →
      ∀ n : ℕ, ∀ h : G,
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h i j)) →
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h⁻¹ i j)) →
      (μ (Set.image2 (fun a b : G => a*h*b) (I:Set G) I)).toReal ≤
        q^((D*(l₀+2*c*(n+1)+1):ℕ):ℝ)*(μ (I:Set G)).toReal)) := by
  classical
  intro F G _ _ _ _ _ _ _ μ _ v a c l₀ D ρ I U q r small hI _ hmem hu hidx n h hh hi
  let l := l₀+2*c*(n+1)
  have hl : l₀ ≤ l := Nat.le_add_right _ _
  obtain ⟨hfin,hbound⟩ := hidx l hl
  have hJ (u:U l) : h⁻¹*u.val.val*h ∈ I := by
    have hsmall := (hu l hl u.val).mp u.property
    exact (hcc20p2 F G v a ρ I (fun _ => 0) c l₀ hmem (fun _ _ _ => rfl) n
      h u.val.val 1 hh hi hsmall).1
  have hm := hcc20p5 G μ I h (U l) hJ
  have htop : ((U l).index:ENNReal)*μ (I:Set G) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) hI.measure_lt_top.ne
  refine (ENNReal.toReal_mono htop hm).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_right hbound ENNReal.toReal_nonneg
end

section
open scoped Classical in
private theorem hcc20p7 : (∀ q K M : ℝ, 1 < q → 0 ≤ K → 0 ≤ M → ∀ d k : ℕ,
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
        M*K*(1+(n:ℝ))^d*q^((k*(n+1):ℕ):ℝ) ≤ C*q^(C*(n+1))) := by
  classical
  intro q K M hq hK hM d k
  have hl := Real.log_pos hq
  have hq' : 0 < q := by linarith
  let b := (d:ℝ) / Real.log q
  have hb : 0 ≤ b := by unfold b; positivity
  let C := max (max 1 (M*K)) (b+k)
  have h₁ : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : M*K ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h₃ : b+k ≤ C := le_max_right _ _
  refine ⟨C,h₁,fun n => ?_⟩
  have hn : (1+(n:ℝ))^d ≤ q^(b*n) := by
    have he : 1+(n:ℝ) ≤ Real.exp n := by simpa only [add_comm] using Real.add_one_le_exp (n:ℝ)
    refine (pow_le_pow_left₀ (by positivity) he d).trans_eq ?_
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hq']
    congr 1
    unfold b
    field_simp
  push_cast
  rw [mul_assoc]
  refine mul_le_mul h₂ ?_ (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ q^((k:ℝ)*(n+1)))).trans ?_
  rw [← Real.rpow_add hq']
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  nlinarith [mul_le_mul_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ n+1)]
end

theorem Conjectures.EdgePublic.HcStabilityPrecisionAndAllCutoffBounds : (by
  classical
  exact ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] [MeasureTheory.SigmaFinite μ]
      (I : Subgroup G) (κ : MeasureTheory.Measure I) [κ.IsHaarMeasure]
      [MeasureTheory.IsProbabilityMeasure κ] (C : ℝ → Set G) (B : ℝ) (F : G → ℂ),
      IsCompact (I:Set G) → (∀ H, IsCompact (C H)) → Monotone C →
      (∀ H k, k ∈ I → ∀ g, (k*g ∈ C H ↔ g ∈ C H)) → Continuous F →
      (∀ g, g ∉ C B → (∫ k : I, F (k.val*g) ∂κ)=0) →
      (∀ H H', B ≤ H → H ≤ H' →
        ∀ k ∈ I, ∀ g, (k*g ∈ C H' \ C H ↔ g ∈ C H' \ C H)) ∧
      (∀ H, B ≤ H → (∫ g in C H, F g ∂μ)=(∫ g in C B, F g ∂μ)) ∧
      (∀ M : ℝ, (∀ g, ‖F g‖ ≤ M) →
        ∀ H, ‖∫ g in C H, F g ∂μ‖ ≤ max M 0*(μ (C B)).toReal) ∧
      ∀ F' : G → ℂ, Continuous F' → (∀ g ∈ C B, F g=F' g) →
      (∀ g, g ∉ C B → (∫ k : I, F' (k.val*g) ∂κ)=0) →
        ∀ H, (∫ g in C H, F g ∂μ)=(∫ g in C H, F' g ∂μ)) ∧
    (∀ (G Λ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (I : Subgroup G) (κ : MeasureTheory.Measure I) [κ.IsHaarMeasure]
      [MeasureTheory.IsProbabilityMeasure κ] (h : Λ → G) (size : Λ → ℝ)
      (F : G → ℂ) (B : ℝ),
      let box := ⋃ l, ⋃ (_ : size l ≤ B), Set.image2 (fun a b : G => a*h l*b) (I:Set G) I
      (∀ g, ∃ l, ∃ a ∈ I, ∃ b ∈ I, g=a*h l*b) →
      Continuous F → IsCompact (I:Set G) →
      (∀ l, B < size l → ∀ b ∈ I, (∫ k : I, F (k.val*h l*b) ∂κ)=0) →
      (∀ l, B < size l → ∀ a ∈ I, ∀ b ∈ I,
        (∫ k : I, F (k.val*a*h l*b) ∂κ)=0) ∧
      ∀ g, g ∉ box → (∫ k : I, F (k.val*g) ∂κ)=0) ∧
    (∀ (F G : Type) [Field F] [Group G]
      (v : AddValuation F (WithTop ℝ)) (a : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (K : Subgroup G) (f : G → ℂ) (c depth : ℕ),
      let r := fun g : G => (↑(ρ g):Matrix (Fin a) (Fin a) F)
      let small := fun g : G => Finset.univ.inf
        (fun ij : Fin a × Fin a => v ((r g-1) ij.1 ij.2))
      (∀ g, (depth:WithTop ℝ) ≤ small g → g ∈ K) →
      (∀ k ∈ K, ∀ g, f (k*g)=f g) →
      ∀ n : ℕ, ∀ h u x : G,
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h i j)) →
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h⁻¹ i j)) →
      ((depth+2*c*(n+1):ℕ):WithTop ℝ) ≤ small u →
        h⁻¹*u*h ∈ K ∧ f (h⁻¹*(u*x)*h)=f (h⁻¹*x*h)) ∧
    (∀ (F G : Type) [Field F] [Group G]
      (v : AddValuation F (WithTop ℝ)) (a c : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (P : MvPolynomial (Bool × Fin a × Fin a) F),
      let r := fun g : G => (↑(ρ g):Matrix (Fin a) (Fin a) F)
      let coords := fun g : G => fun ij : Bool × Fin a × Fin a =>
        if ij.1 then r g ij.2.1 ij.2.2 else r g⁻¹ ij.2.1 ij.2.2
      let delta := fun g : G => MvPolynomial.eval (coords g) P
      let small := fun g : G => Finset.univ.inf
        (fun ij : Fin a × Fin a => v ((r g-1) ij.1 ij.2))
      ∃ C : ℕ, ∀ n : ℕ, ∀ x u : G,
      (∀ i, (-((c:ℕ):ℝ):WithTop ℝ) ≤ v (coords x i)) →
      delta x ≠ 0 → v (delta x) ≤ (n:WithTop ℝ) →
      ((C*(n+1):ℕ):WithTop ℝ) ≤ small u →
        delta (u*x) ≠ 0 ∧ v (delta (u*x))=v (delta x)) ∧
    (∀ d R : ℕ,
      Set.Finite {x : Fin d → ℤ | ∀ i, |x i| ≤ (R:ℤ)} ∧
      Set.ncard {x : Fin d → ℤ | ∀ i, |x i| ≤ (R:ℤ)}=(2*R+1)^d) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (I : Subgroup G) (h : G) (J : Subgroup I) [J.FiniteIndex],
      (∀ u : J, h⁻¹*u.val.val*h ∈ I) →
      μ (Set.image2 (fun a b : G => a*h*b) (I:Set G) I) ≤
        (J.index:ENNReal)*μ (I:Set G)) ∧
    (∀ (F G : Type) [Field F] [Group G]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
      (v : AddValuation F (WithTop ℝ)) (a c l₀ D : ℕ)
      (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (I : Subgroup G) (U : ℕ → Subgroup I) (q : ℝ),
      let r := fun g : G => (↑(ρ g):Matrix (Fin a) (Fin a) F)
      let small := fun g : G => Finset.univ.inf
        (fun ij : Fin a × Fin a => v ((r g-1) ij.1 ij.2))
      IsCompact (I:Set G) → 1 < q →
      (∀ g, (l₀:WithTop ℝ) ≤ small g → g ∈ I) →
      (∀ l, l₀ ≤ l → ∀ i : I, (i ∈ U l ↔ (l:WithTop ℝ) ≤ small i.val)) →
      (∀ l, l₀ ≤ l → (U l).FiniteIndex ∧
        ((U l).index:ℝ) ≤ q^((D*(l+1):ℕ):ℝ)) →
      ∀ n : ℕ, ∀ h : G,
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h i j)) →
      (∀ i j, (-((c*(n+1):ℕ):ℝ):WithTop ℝ) ≤ v (r h⁻¹ i j)) →
      (μ (Set.image2 (fun a b : G => a*h*b) (I:Set G) I)).toReal ≤
        q^((D*(l₀+2*c*(n+1)+1):ℕ):ℝ)*(μ (I:Set G)).toReal) ∧
    ∀ q K M : ℝ, 1 < q → 0 ≤ K → 0 ≤ M → ∀ d k : ℕ,
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
        M*K*(1+(n:ℝ))^d*q^((k*(n+1):ℕ):ℝ) ≤ C*q^(C*(n+1)))) := by
  exact ⟨hcc20p0, hcc20p1, hcc20p2, hcc20p3, hcc20p4, hcc20p5, hcc20p6, hcc20p7⟩
