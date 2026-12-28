import Mathlib
open MeasureTheory Filter Topology
open scoped ENNReal
namespace EH56
lemma cut {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure ν]
    {L S : Set E} (hl : MeasurableSet L) (hf : μ L < ⊤) (hs : MeasurableSet S)
    {g : E × F → E} (hg : Measurable g)
    (hp : ∀ᵐ y ∂ν, MeasurePreserving (fun x => g (x,y)) (μ.restrict L) (μ.restrict L))
    {M : ℝ≥0∞} (hb : ∀ x, ν {y | g (x,y) ∈ S} ≤ M) :
    μ.restrict S L ≤ M * μ L := by
  let : IsFiniteMeasure (μ.restrict L) := ⟨by simpa using hf⟩
  have h := (Measure.prod_apply_symm (μ := μ.restrict L) (ν := ν) (hg hs)).symm.trans
    (Measure.prod_apply (hg hs))
  rw [Measure.restrict_apply hl,Set.inter_comm,← Measure.restrict_apply hs]
  calc
    _ = ∫⁻ y, μ.restrict L ((fun x => g (x,y)) ⁻¹' S) ∂ν := by
      have hc : μ.restrict L S = ∫⁻ _y, μ.restrict L S ∂ν := by simp
      refine hc.trans ?_
      apply lintegral_congr_ae
      filter_upwards [hp] with y hy
      exact (hy.measure_preimage hs.nullMeasurableSet).symm
    _ ≤ ∫⁻ _x, M ∂μ.restrict L := h.le.trans (lintegral_mono fun x => hb x)
    _ = _ := by simp

set_option maxHeartbeats 1800000 in
lemma geom {q p t : ℝ} (hq : 1 < q) (ht : t < 0) :
    Summable (fun n : ℕ => (1+(n:ℝ))^p * q^(t*n)) := by
  have h : 0 < q := by linarith
  let r := q^t
  have hr : 0 < r := by unfold r; positivity
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq ht
  obtain ⟨k,hk⟩ := exists_nat_gt p
  have H : Summable (fun n : ℕ => ((n+1 : ℕ):ℝ)^k*r^(n+1)) := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one k hr')
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (H.div_const r)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hr.ne']
  rw [Real.rpow_mul_natCast h.le,add_comm (1:ℝ)]
  exact mul_le_mul_of_nonneg_right (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) hk.le) (by positivity)

set_option maxHeartbeats 1800000 in
lemma series {p q t B : ℝ} (hp : 0 ≤ p) (hq : 1 < q) (ht : t < 0) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, (∑' j : ℕ, ENNReal.ofReal (B*(1+((n+j:ℕ):ℝ))^p*q^(t*((n+j:ℕ):ℝ)))) ≤
        ENNReal.ofReal (C*(1+(n:ℝ))^p*q^(t*n))) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal (C*(1+(n:ℝ))^p*q^(t*n))) atTop (𝓝 0) := by
  have h : 0 < q := by linarith
  let g := fun n : ℕ => (1+(n:ℝ))^p*q^(t*n)
  have sg : Summable g := geom hq ht
  have pg (n) : 0 < g n := by unfold g; positivity
  let C := B * (∑' j, g j)
  have pc : 0 < C := mul_pos hb (sg.tsum_pos (fun i => (pg i).le) 0 (pg 0))
  refine ⟨C,pc,fun n => ?_,?_⟩
  · calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((B*g n)*g j) := by
        apply tsum_le_tsum
        intro j
        apply ENNReal.ofReal_le_ofReal
        unfold g
        rw [Nat.cast_add,mul_add t,Real.rpow_add h]
        have e := Real.rpow_le_rpow (by positivity : 0 ≤ 1+((n:ℝ)+j))
          (show 1+((n:ℝ)+j) ≤ (1+n:ℝ)*(1+(j:ℝ)) by linarith [show 0 ≤ (n:ℝ)*j by positivity]) hp
        rw [Real.mul_rpow (by positivity) (by positivity)] at e
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hb.le)
          (by positivity)) (by right; ring)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (mul_pos (mul_pos hb (pg n)) (pg j)).le)
          (sg.mul_left _),tsum_mul_left]
        congr 1
        unfold C g
        ring
  · have H := (sg.mul_left C).tendsto_atTop_zero
    simpa only [g,← mul_assoc,ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal H)

lemma interp {V : Type} [MeasurableSpace V] {μ : Measure V} {s : Set V}
    (hs : MeasurableSet s) {f : V → ℂ} {M R ε w : ℝ}
    (he : 0 ≤ ε) (hw : 0 ≤ w)
    (hi : (∫⁻ x in s, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal R)
    (hu : ∀ x ∈ s, ‖f x‖ ≤ M) {weight : V → ℝ} (hw' : ∀ x ∈ s, weight x = w) :
    (∫⁻ x in s, ENNReal.ofReal (‖f x‖^(1+ε)*weight x) ∂μ) ≤
      ENNReal.ofReal ((M^ε*w)*R) := by
  by_cases em : s.Nonempty
  · obtain ⟨z,hz⟩ := em
    have hm := (norm_nonneg _).trans (hu z hz)
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hs
    intro x hx
    rw [← ENNReal.ofReal_mul (by positivity), hw' x hx,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) he,Real.rpow_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc,mul_comm ‖f x‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hu x hx) he) hw) (norm_nonneg _)
  · simp [Set.not_nonempty_iff_eq_empty.mp em]


set_option maxHeartbeats 3500000 in
lemma part2 : (∀ (F:Type) [Field F] [Infinite F] (d n:ℕ)
(D:MvPolynomial (Fin d) F) (p:(Fin d → F) → Polynomial F)
(t:(Fin d → F) → (Fin d → F)),
D≠0 → (∀ x,t x=x) → (∀ x,(p x).natDegree≤n ∧ (p x).coeff n=MvPolynomial.eval x D) →
∃ x,t x=x ∧ MvPolynomial.eval x D≠0 ∧ (p x).natDegree=n) := by
  classical
  intro F _ _ d n D p t hD ht hp
  obtain ⟨x,hx⟩ : ∃ x, MvPolynomial.eval x D ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext fun x => by rw [h,map_zero])
  exact ⟨x,ht x,hx,le_antisymm (hp x).1 (Polynomial.le_natDegree_of_ne_zero
    (by rw [(hp x).2]; exact hx))⟩

set_option maxHeartbeats 3500000 in
lemma part3 : (∀ (A H N E:Type) [Group A] [MeasurableSpace A] [MeasurableSpace H] [AddCommGroup H]
[MeasurableSpace N] [AddCommGroup N] [AddCommGroup E]
(μ:MeasureTheory.Measure A) (ν:MeasureTheory.Measure H) (η:MeasureTheory.Measure N)
[MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure η]
(p:A → H) (ι:H →+ E) (j:N →+ H) (t:E → ℂ) (v:A → E) (x Z:E) (M:AddSubgroup E)
(ad:A → (E ≃+ E)) (ρ:E ≃+ E) (pr:E →+ E),
(∀ a b y,ad (a*b) y=ad a (ad b y)) →
(∀ a, v a=ρ (ad a⁻¹ Z) ∧ ι (p a)=ρ (pr (ad a⁻¹ Z)-pr Z)) → x=ρ Z →
let f:=fun h => t (x+ι h)
MeasureTheory.MeasurePreserving p μ ν → MeasurableEmbedding p →
(∀ a,v a-(x+ι (p a))∈M) → (∀ y,∀ z∈M,t (y+z)=t y) →
(∀ n,MeasureTheory.MeasurePreserving (fun h => h+j n) ν ν) →
MeasureTheory.Integrable f ν →
MeasureTheory.Integrable (fun z:H×N => f (z.1+j z.2)) (ν.prod η) →
(∀ h, (∫ n,f (h+j n) ∂η)=0) →
(∫ h,f h ∂ν)=0 ∧ (∫ a,t (v a) ∂μ)=0) := by
  classical
  intro A H N E _ _ _ _ _ _ _ μ ν η _ _ p ι j t v x Z M ad ρ pr _ _ _ f hp he hv ht hj hi hi' hz
  have h (n : N) : (∫ h, f (h+j n) ∂ν) = ∫ h, f h ∂ν := by
    have hm : AEStronglyMeasurable f (ν.map (fun h => h+j n)) := by
      rw [(hj n).map_eq]
      exact hi.aestronglyMeasurable
    have e := integral_map (hj n).measurable.aemeasurable hm
    rw [(hj n).map_eq] at e
    exact e.symm
  have e := integral_integral_swap (f := fun h n => f (h+j n)) hi'
  simp_rw [hz,h] at e
  have z : (∫ h, f h ∂ν) = 0 := by simpa using e.symm
  refine ⟨z, ?_⟩
  rw [← z, ← hp.integral_comp he f]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by simpa [f] using ht (x+ι (p a)) _ (hv a)

set_option maxHeartbeats 3500000 in
lemma part1 : (∀ (F:Type) [NontriviallyNormedField F] [ProperSpace F]
[MeasurableSpace F] [BorelSpace F]
(n:ℕ) (w:Fin n → ℤ) (B:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
(ψ:F → ℂ) (S ball shifted:Set (Fin n → F))
(d h h₁ A:ℝ),
let E:=Fin n → F
let N:={x:E | ∀ i, w i≤0 → x i=0}
let P:={x:E | ∀ i, w i<0 → x i=0}
(∀ x,(∀ y,B x y=0) → x=0) →
(∀ i j, w i+w j≠0 → ∀ a b,B (Pi.single i a) (Pi.single j b)=0) →
IsCompact S → S⊆ball → (∀ z∈ball, z∈P → z∈shifted) →
(h₁<h → Disjoint S shifted) → h₁≤h+A-2*d → A<2*d →
IsLocallyConstant ψ → (∃ z,ψ z≠1) →
(∀ x y,ψ (x+y)=ψ x*ψ y) → ψ 0=1 →
(∀ U:Finset E,(∀ x∈U,x∈N) → ∃ H:AddSubgroup E,
(U:Set E)⊆H ∧ (H:Set E)⊆N ∧ IsCompact (H:Set E)) →
{z:E | ∀ x∈N,B z x=0}=P ∧ Disjoint S P ∧
∃ H:AddSubgroup E, IsCompact (H:Set E) ∧ (H:Set E)⊆N ∧
∀ (μ:MeasureTheory.Measure H) [μ.IsAddHaarMeasure] (X:E),
let phase:=fun x:H => S.indicator (fun z => ψ (B z (X+x.val)))
(∀ Z:E,(∫ x:H,phase x Z ∂μ)=0) ∧
∀ (T:Submodule ℂ (LocallyConstant E ℂ)) (f:H → T)
(W:T →ₗ[ℂ] ℂ) (a:T),
(∀ x Z,(f x).val Z=phase x Z) →
(∀ Z,a.val Z=∫ x,(f x).val Z ∂μ) →
(W a=∫ x,W (f x) ∂μ) → (∫ x,W (f x) ∂μ)=0) := by
  classical
  intro F _ _ _ _ n w B ψ S ball shifted d h h₁ A E N P hn hw hS hb hp hd ha ha' hψ hne hadd hzero hsub
  have decomp (x : E) : x = ∑ i, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have orth (x y : E) (hx : ∀ i, x i ≠ 0 → ∀ j, y j ≠ 0 → w i+w j ≠ 0) :
      B x y = 0 := by
    rw [decomp x,map_sum,LinearMap.sum_apply,decomp y]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : x i = 0
    · simp [hi]
    by_cases hj : y j = 0
    · simp [hj]
    exact hw i j (hx i hi j hj) _ _
  have pos (x : E) (hx : x ∈ P) (y : E) (hy : y ∈ N) : B x y = 0 := by
    apply orth
    intro i hi j hj
    have := mt (hx i) hi
    have := mt (hy j) hj
    omega
  have ann : {z:E | ∀ x∈N,B z x=0}=P := by
    ext z
    refine ⟨fun hz => ?_,pos z⟩
    let x : E := fun i => if w i < 0 then z i else 0
    have hzx : z-x ∈ P := fun i hi => by change z i - x i = 0; simp [x,hi]
    have xx : x = 0 := by
      apply hn
      intro y
      let u : E := fun i => if 0 < w i then y i else 0
      have hu : u ∈ N := fun i hi => by simp [u,not_lt.mpr hi]
      have h₁' := pos _ hzx _ hu
      rw [map_sub,LinearMap.sub_apply,hz u hu,zero_sub,neg_eq_zero] at h₁'
      have h₂ : B x (y-u) = 0 := by
        apply orth
        intro i hi j hj
        have hi' : w i < 0 := by by_contra h'; exact hi (ite_eq_right h')
        have hj' : ¬0 < w j := by intro h'; exact hj (by change y j - u j = 0; simp [u,h'])
        omega
      rwa [map_sub,h₁',sub_zero] at h₂
    simpa [xx] using hzx
  have dis : Disjoint S P := Set.disjoint_left.mpr fun z hz hz' =>
    Set.disjoint_left.mp (hd (by linarith)) hz (hp z (hb hz) hz')
  refine ⟨ann,dis,?_⟩
  let O := fun u : N => {z : E | ψ (B z u.val) ≠ 1}
  have ho (u : N) : IsOpen (O u) := by
    have hc := (B.flip u.val).continuous_of_finiteDimensional
    exact isOpen_ne_fun (hψ.continuous.comp hc) continuous_const
  have cov : S ⊆ ⋃ u, O u := by
    intro z hz
    have hz' := Set.disjoint_left.mp dis hz
    rw [← ann] at hz'
    change ¬∀ x∈N,B z x=0 at hz'
    push Not at hz'
    obtain ⟨x,hx,hx'⟩ := hz'
    obtain ⟨c,hc⟩ := hne
    let a := c / B z x
    have ha'' : a • x ∈ N := fun i hi => by change a * x i = 0; simp [hx i hi]
    refine Set.mem_iUnion.mpr ⟨⟨_,ha''⟩,?_⟩
    change ψ (B z (a • x)) ≠ 1
    rwa [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx']
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover O ho cov
  obtain ⟨H,hH,hHN,hcomp⟩ := hsub (s.image Subtype.val) (by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact u.property)
  refine ⟨H,hcomp,hHN,?_⟩
  intro μ _ X phase
  have avg (Z : E) : (∫ x:H,phase x Z ∂μ)=0 := by
    by_cases hz : Z ∈ S
    · obtain ⟨u,hu,hu'⟩ := Set.mem_iUnion₂.mp (hs hz)
      let y : H := ⟨u.val,hH (Finset.mem_image.mpr ⟨u,hu,rfl⟩)⟩
      have eq (x : H) : phase (x+y) Z = ψ (B Z u.val) * phase x Z := by
        simp only [phase,Set.indicator_of_mem hz,AddSubgroup.coe_add,map_add,hadd]
        dsimp only [y]
        ring
      have hI := integral_add_right_eq_self (μ := μ) (fun x : H => phase x Z) y
      simp_rw [eq,integral_const_mul] at hI
      exact (mul_eq_zero.mp (show (ψ (B Z u.val) - 1) * (∫ x:H,phase x Z ∂μ) = 0 by rw [sub_mul,one_mul,hI,sub_self])).resolve_left (sub_ne_zero.mpr hu')
    · simp [phase,hz]
  refine ⟨avg,?_⟩
  intro T f W a hf ha'' hW
  have za : a = 0 := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro Z
    rw [ha'']
    simp_rw [hf,avg]
    rfl
  rw [← hW,za,map_zero]

set_option maxHeartbeats 3500000 in
lemma part0 : (∀ (F E G Y J:Type) [NontriviallyNormedField F] [ProperSpace F]
[NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [Group G]
(n r:ℕ) (ρ:E →ₗ[F] Fin n → Fin n → F) (q:ℝ) (π:F) (m:ℕ)
(w:Y → Fin n → ℝ) (o:J → Y) (H:J → Y → ℝ) (P:Y → Finset Y)
(b:J → Set E) (e:E ≃L[F] (Fin r → F)) (β:J → Fin r → ℤ) (t:J → E ≃ₗ[F] E)
(B:E →ₗ[F] E →ₗ[F] F) (br:E →ₗ[F] E →ₗ[F] E) (ψ:F → ℂ)
(T:Submodule ℂ (LocallyConstant E ℂ)) (ad:G → E → E)
(τ:J → E → T) (K:Set E),
let ball:=fun y => {Z:E | ∀ i l, ‖ρ Z i l‖≤q^((m:ℝ)+w y i-w y l)}
let inv:=fun W:T →ₗ[ℂ] ℂ => ∀ (g:G) (f u:T),(∀ X,u.val X=f.val (ad g X)) → W f=W u
1<q → ‖π‖=q⁻¹ → IsCompact K → Function.Injective ρ → (Set.range o).Finite →
(∀ j, ∃ s:Finset Y, s⊆P (o j) ∧ b j=ball (o j) \ (⋃ y∈s,ball y)) →
(∀ j y,H j y<H j (o j) → Disjoint (b j) (ball y)) →
(∀ j X i,e (t j X) i=π^(β j i)*e X i) →
(∀ j X Z, (Z∈b j → (τ j X).val Z=ψ (B Z X)) ∧
(Z∉b j → (τ j X).val Z=0)) →
(∀ (a:ℕ → J) (X:ℕ → E) (c:ℕ → F) E₀ (W:ℕ → T →ₗ[ℂ] ℂ),
(∀ j,b (a j)=b (a 0)) → E₀≠0 →
Filter.Tendsto c Filter.atTop (nhds 0) →
Filter.Tendsto (fun j => c j • X j) Filter.atTop (nhds E₀) →
(∀ j,inv (W j) ∧ W j (τ (a j) (X j))≠0) →
∃ Z∈b (a 0),br Z E₀=0) →
(∀ (a:ℕ → J) E₀, (∀ j,o (a j)=o (a 0)) → E₀≠0 →
(∀ i,e E₀ i≠0 → Filter.Tendsto (fun j => β (a j) i) Filter.atTop Filter.atTop) →
∃ (y:Y) (C c:ℝ), 0<c ∧
(∀ Z,br Z E₀=0 → ∀ i l,ρ Z i l≠0 →
w (o (a 0)) i-w (o (a 0)) l≤w y i-w y l) ∧
∀ j,∃ i,e E₀ i≠0 ∧ H (a j) y≤H (a j) (o (a 0))+C-c*β (a j) i) →
(Set.range b).Finite ∧ ∃ R:ℝ, ∀ j,∀ X∈K,∀ W:T →ₗ[ℂ] ℂ, inv W →
W (τ j ((t j).symm X))≠0 → ‖(t j).symm X‖≤R) := by
  classical
  intro F E G Y J _ _ _ _ _ _ n r ρ q π m w o H P b e β t B br ψ T ad τ K ball inv
    hq hπ hk _ ho hb hdis ht _ hcent hheight
  let D := fun y (s : Finset Y) => ball y \ (⋃ z∈s,ball z)
  have fb : (Set.range b).Finite := by
    refine (ho.biUnion (t := fun y => D y '' (P y).powerset)
      (fun y _ => (P y).powerset.finite_toSet.image _)).subset ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨s,hs,he⟩ := hb j
    exact Set.mem_iUnion₂.mpr ⟨o j,⟨j,rfl⟩,s,Finset.mem_powerset.mpr hs,he.symm⟩
  refine ⟨fb,?_⟩
  by_contra! h
  choose a X hX W hW hn hl using fun k : ℕ => h (k:ℝ)
  let U := fun k => (t (a k)).symm (X k)
  obtain ⟨u,hu⟩ := NormedField.exists_one_lt_norm F
  have hu0 : 0 < ‖u‖ := by linarith
  have nz (k) : U k ≠ 0 := norm_pos_iff.mp ((Nat.cast_nonneg k).trans_lt (hl k))
  choose c _ hc hc' _ using fun k => rescale_to_shell hu zero_lt_one (nz k)
  have ct : Tendsto c atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun k => norm_nonneg (c k)) _
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_gt_atTop 0] with k hk'
    rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))]
    exact (mul_le_mul_of_nonneg_left (hl k).le (norm_nonneg _)).trans
      (by simpa [norm_smul] using (hc k).le)
  let := FiniteDimensional.proper F E
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (x := fun k => c k • U k) (fun k => by simpa [Metric.mem_closedBall] using (hc k).le)
  have zne : z ≠ 0 := norm_pos_iff.mp ((div_pos zero_lt_one hu0).trans_le
    (ge_of_tendsto hz.norm (Eventually.of_forall fun k => hc' (φ k))))
  have freq : ∃ᶠ k in atTop, ∃ p ∈ Set.range o ×ˢ Set.range b,
      (o (a (φ k)), b (a (φ k))) = p :=
    (Eventually.of_forall fun k => ⟨_,⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,rfl⟩).frequently
  obtain ⟨p,_,hf⟩ := (ho.prod fb).frequently_exists.mp freq
  obtain ⟨σ,hσ,hp⟩ := exists_seq_forall_of_frequently hf
  let k := φ ∘ σ
  let j := a ∘ k
  have oj (l) : o (j l) = o (j 0) := congrArg Prod.fst ((hp l).trans (hp 0).symm)
  have bj (l) : b (j l) = b (j 0) := congrArg Prod.snd ((hp l).trans (hp 0).symm)
  have kc := ct.comp (hφ.tendsto_atTop.comp hσ)
  have kz : Tendsto (fun l => c (k l) • U (k l)) atTop (𝓝 z) := hz.comp hσ
  obtain ⟨Z,hZ,hbr⟩ := hcent j (U ∘ k) (c ∘ k) z (W ∘ k) bj zne kc kz
    (fun l => ⟨hW _,hn _⟩)
  have grow (i) (hi : e z i ≠ 0) : Tendsto (fun l => β (j l) i) atTop atTop := by
    have h₁ : Tendsto (fun l => e (c (k l) • U (k l)) i) atTop (𝓝 (e z i)) := ((continuous_apply i).comp e.continuous).continuousAt.tendsto.comp kz
    have bd := hk.exists_bound_of_continuousOn ((continuous_apply i).comp e.continuous).continuousOn
    obtain ⟨M,hM⟩ := bd
    have h₂ : Tendsto (fun l => ‖c (k l)‖ * M) atTop (𝓝 0) := by
      simpa [k] using kc.norm.mul_const M
    have tend : Tendsto (fun l => ‖c (k l)‖ * M / ‖e (c (k l) • U (k l)) i‖)
        atTop (𝓝 0) := by
      have htend := h₂.div h₁.norm (norm_ne_zero_iff.mpr hi)
      rw [zero_div] at htend
      exact htend
    have qp : 0 < q := by linarith
    refine tendsto_atTop.2 fun m' => ?_
    filter_upwards [tend.eventually (gt_mem_nhds (by positivity : 0 < (q⁻¹)^m')),
      h₁.eventually (isOpen_ne.mem_nhds hi)] with l hl' hl''
    by_contra! hlt
    have e' := ht (j l) (U (k l)) i
    change e (t (a (k l)) ((t (a (k l))).symm (X (k l)))) i = _ at e'
    rw [LinearEquiv.apply_symm_apply] at e'
    have hm : ‖e (X (k l)) i‖ ≤ M := hM _ (hX (k l))
    rw [e',norm_mul,norm_zpow,hπ] at hm
    have hpow := zpow_le_zpow_right_of_le_one₀ (inv_pos.mpr qp)
      (inv_le_one_of_one_le₀ hq.le) hlt.le
    change e (c (k l) • U (k l)) i ≠ 0 at hl''
    apply (not_le_of_gt hl')
    rw [le_div_iff₀ (norm_pos_iff.mpr hl''),map_smul,Pi.smul_apply,smul_eq_mul,norm_mul,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hm) (norm_nonneg _)
  obtain ⟨y,C,c',hc0,hy,hy'⟩ := hheight j z oj zne grow
  have lo : ∀ᶠ l in atTop, ∀ i, e z i ≠ 0 → C < c' * β (j l) i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : e z i = 0
    · simp [hi]
    filter_upwards [((tendsto_intCast_atTop_atTop (R := ℝ)).comp
      (grow i hi)).eventually (eventually_gt_atTop (C/c'))] with l hl'
    exact fun _ => (div_lt_iff₀' hc0).mp hl'
  obtain ⟨l,hl'⟩ := lo.exists
  obtain ⟨i,hi,hle⟩ := hy' l
  have hlt : H (j l) y < H (j l) (o (j l)) := by
    rw [oj l]
    linarith [hl' i hi]
  apply Set.disjoint_left.mp (hdis _ _ hlt) (show Z ∈ b (j l) by rwa [bj])
  obtain ⟨s,_,he⟩ := hb (j 0)
  rw [he] at hZ
  intro i l
  by_cases hρ : ρ Z i l = 0
  · rw [hρ,norm_zero]; exact Real.rpow_nonneg (by linarith) _
  exact (hZ.1 i l).trans (Real.rpow_le_rpow_of_exponent_le hq.le
    (by linarith [hy Z hbr i l hρ]))

set_option maxHeartbeats 3500000 in
lemma part4 : (∀ (E V F:Type) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
[NormedAddCommGroup E] [NormedSpace F E] [SecondCountableTopology E] [SecondCountableTopology F] [MeasurableSpace E] [BorelSpace E]
[AddCommGroup V] [Module ℂ V] (μ:MeasureTheory.Measure E)
(K:Set E) (D:E → ℝ) (v:E → ℕ) (q C d s:ℝ) (a l:ℕ)
(P:ℕ → V →ₗ[ℂ] E → ℂ) (test:V →ₗ[ℂ] Fin l → ℂ)
(T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
(W:V →ₗ[ℂ] T →ₗ[ℂ] ℂ) (B:V → ℝ)
(τ:ℕ → E → T) (U:ℕ → Set E) (pair:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
(ξ:E) (t:E → E) (Δ:E → F) (m:ℕ) (ν:MeasureTheory.Measure F)
[MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.SigmaFinite μ],
(∀ h x z,(τ h x).val z=(U h).indicator (fun y => ψ (pair y x)) z) →
(∀ h w x,P h w x=W w (τ h x)) →
Continuous Δ → t ξ=ξ → Δ ξ≠0 → (∀ x,D x=‖Δ x‖) →
(∀ x,∃ p:Polynomial F,p.natDegree=m ∧ p.coeff m=Δ ξ ∧
∀ u:F,p.eval u=Δ (x+u • ξ)) →
(∀ x∈K,D x≠0 → D x=q^(-((v x):ℝ))) →
(∀ p:Polynomial F,p.natDegree=m → p.coeff m=Δ ξ → ∀ n:ℕ,
ν {u | ‖p.eval u‖≤q^(-(n:ℝ))}≤ENNReal.ofReal (C*q^(-d*n))) →
(∀ f, f∈T ↔ HasCompactSupport (f:E → ℂ)) →
let S:=fun n => {x∈K | D x≠0 ∧ v x=n}
1<q → 0<C → 0<d → 0≤ s → IsCompact K → μ {x∈K | D x=0}=0 →
(∀ n, MeasurableSet (S n) ∧ ∀ w h, ∃ (r:ℕ) (g:Fin r → E → ℂ) (u:Fin r → ℝ) (L:Fin r → Set E),
(∀ x∈S n, P h w x=∑ i,g i x) ∧ (∀ i,0≤u i ∧
MeasurableSet (L i) ∧ μ (L i)<⊤ ∧
(∀ x∈S n,‖g i x‖≤(L i).indicator (fun _ => u i) x) ∧
∀ᵐ y ∂ν,MeasureTheory.MeasurePreserving (fun x => x+y • ξ)
(μ.restrict (L i)) (μ.restrict (L i))) ∧
(∑ i,C*u i*(μ (L i)).toReal)≤B w*(1+(n:ℝ))^a) →
(∀ n w, Measurable (P n w)) →
(∀ h x,x∈K → ∃ c:Fin l → ℂ,∀ w,P h w x=∑ i,c i*test w i) →
(∀ n w h, ∀ x∈S n, ‖P h w x‖≤B w*q^(s*n)) →
(∀ n,∃ H:ℕ,∀ h≥H, ∀ w, ∀ x∈S n,∀ y∈K,
dist y x≤q^(-C*(1+n)) → D y≠0 ∧ v y=n ∧ P h w y=P H w x) →
(∀ w (f:T), tsupport (f.val:E → ℂ)⊆K →
∀ᶠ h in Filter.atTop,W w (ft f)=∫ x in K,f.val x*P h w x ∂μ) →
(∀ n w h, (∫⁻ x in S n, ENNReal.ofReal ‖P h w x‖ ∂μ)≤ENNReal.ofReal
(B w*(1+(n:ℝ))^a*q^(-d*n))) ∧
∃ (ε:ℝ) (f:V →ₗ[ℂ] E → ℂ), 0<ε ∧ FiniteDimensional ℂ (LinearMap.range f) ∧
(∀ w,MeasureTheory.IntegrableOn (fun x => ‖f w x‖^(1+ε)) K μ) ∧
(∀ w (b:T),tsupport (b.val:E → ℂ)⊆K → W w (ft b)=∫ x in K,b.val x*f w x ∂μ) ∧
∀ n w,∀ x∈S n,∀ y∈K,dist y x≤q^(-C*(1+n)) → f w y=f w x) := by
  classical
  intro E V F _ _ _ _ _ _ _ _ _ _ _ μ K D v q C d s a l P test T ft W B τ U pair ψ ξ t Δ m ν _ _
    _ _ hc _ _ hD hpol hval hsub _ S hq hC hd hs hK hnull hbox hmeas htest hpt hst hj
  have q0 : 0 < q := by linarith
  have shell (n : ℕ) (w : V) (h : ℕ) :
      (∫⁻ x in S n, ENNReal.ofReal ‖P h w x‖ ∂μ) ≤
      ENNReal.ofReal (B w*(1+(n:ℝ))^a*q^(-d*n)) := by
    obtain ⟨r,g,u,L,hg,hu,hsum⟩ := (hbox n).2 w h
    have hsn := (hbox n).1
    have cut' (i : Fin r) : μ.restrict (S n) (L i) ≤
        ENNReal.ofReal (C*q^(-d*n)) * μ (L i) := by
      obtain ⟨_,hl,hf,_,hp⟩ := hu i
      refine cut hl hf hsn (g := fun z : E × F => z.1 + z.2 • ξ)
        (by fun_prop) hp fun x => ?_
      obtain ⟨p,hp₁,hp₂,he⟩ := hpol x
      refine le_trans (measure_mono ?_) (hsub p hp₁ hp₂ n)
      intro y hy
      change x + y • ξ ∈ S n at hy
      change ‖p.eval y‖ ≤ _
      rw [he,← hD,hval _ hy.1 hy.2.1,hy.2.2]
    let A := fun i => (L i).indicator (fun _ => ENNReal.ofReal (u i))
    calc
      _ ≤ ∫⁻ x in S n, ∑ i, A i x ∂μ := by
        apply setLIntegral_mono' hsn
        intro x hx
        rw [hg x hx]
        refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
        apply Finset.sum_le_sum
        intro i _
        have b := ENNReal.ofReal_le_ofReal ((hu i).2.2.2.1 x hx)
        by_cases hi : x ∈ L i <;> simpa [A,hi] using b
      _ ≤ ∑ i, ENNReal.ofReal (C*u i*(μ (L i)).toReal*q^(-d*n)) := by
        rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hu i).2.1)]
        apply Finset.sum_le_sum
        intro i _
        rw [lintegral_indicator (hu i).2.1,setLIntegral_const]
        refine (mul_le_mul_of_nonneg_left (cut' i) (by positivity)).trans ?_
        have ui := (hu i).1
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le,
          ENNReal.ofReal_toReal (hu i).2.2.1.ne]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := (hu i).1; positivity),
          ← Finset.sum_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsum (by positivity))
  refine ⟨shell, ?_⟩
  choose H hH using hst
  let f : V →ₗ[ℂ] E → ℂ := {
    toFun := fun w x => if x ∈ K then P (H (v x)) w x else 0
    map_add' := by intro u w; ext x; by_cases hx : x ∈ K <;> simp [hx]
    map_smul' := by intro c w; ext x; by_cases hx : x ∈ K <;> simp [hx] }
  have eq (n w) (x) (hx : x ∈ S n) : f w x = P (H n) w x := by
    change (if x ∈ K then _ else _) = _
    rw [ite_eq_left hx.1,hx.2.2]
  let ε := d/(2*(s+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,f,he,?_,?_,?_,?_⟩
  · have hk : LinearMap.ker test ≤ LinearMap.ker f := by
      intro w hw
      change test w = 0 at hw
      change f w = 0
      ext x
      by_cases hx : x ∈ K
      · obtain ⟨c,hc'⟩ := htest (H (v x)) x hx
        simp [f,hx,hc',hw]
      · simp [f,hx]
    let := FiniteDimensional.of_injective test.quotKerEquivRange.toLinearMap
      test.quotKerEquivRange.injective
    let L := (LinearMap.ker test).liftQ f hk
    let := FiniteDimensional.of_surjective (L.rangeRestrict) L.surjective_rangeRestrict
    exact FiniteDimensional.of_injective
      (Submodule.inclusion (show LinearMap.range f ≤ LinearMap.range L from by
        rintro _ ⟨w,rfl⟩
        exact ⟨Submodule.Quotient.mk w,rfl⟩)) (Submodule.inclusion_injective _)
  rotate_left 2
  ·
    intro n w x hx y hy hdist
    obtain ⟨_,hv,hy'⟩ := hH n (H n) le_rfl w x hx y hy hdist
    rw [eq n w x hx]
    simpa [f,hy,hv] using hy'
  all_goals
    have ke : K =ᵐ[μ] ⋃ n, S n := by
      filter_upwards [ae_iff.mpr (show μ {x | ¬ ¬ (x ∈ K ∧ D x = 0)} = 0 by simpa using hnull)] with x hx
      exact ⟨fun h => Set.mem_iUnion.mpr ⟨v x,h,fun z => hx ⟨h,z⟩,rfl⟩,
        fun h => by obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h; exact hn.1⟩
    intro w
    let R := |B w|+1
    have hr : 0 < R := by unfold R; positivity
    have br : B w ≤ R := (le_abs_self _).trans (by unfold R; linarith)
    have bound (n h) : (∫⁻ x in S n, ENNReal.ofReal ‖P h w x‖ ∂μ) ≤
        ENNReal.ofReal (R*(1+(n:ℝ))^a*q^(-d*n)) :=
      (shell n w h).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  · rw [integrableOn_congr_set_ae ke]
    have neg : s*ε-d < 0 := by
      unfold ε
      rw [sub_neg,← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨M,_,hsum,_⟩ := series (p := (a:ℝ)) (B := R^ε*R)
      (by positivity) hq neg (by positivity)
    constructor
    · apply AEStronglyMeasurable.iUnion
      intro n
      apply (((hmeas (H n) w).norm.pow_const (1+ε)).aestronglyMeasurable).congr
      filter_upwards [ae_restrict_mem (hbox n).1] with x hx
      simp only [eq n w x hx]
    · refine (lintegral_iUnion_le _ _).trans_lt (lt_of_le_of_lt
        (le_trans ?_ (hsum 0)) ENNReal.ofReal_lt_top)
      apply tsum_le_tsum
      intro n
      have hu (x) (hx : x ∈ S n) : ‖P (H n) w x‖ ≤ R*q^(s*n) :=
        (hpt n w (H n) x hx).trans (by gcongr)
      have hh := interp (hbox n).1 he.le (w := 1) (weight := fun _ => 1)
        zero_le_one (bound n (H n)) hu (fun _ _ => rfl)
      simp only [mul_one] at hh
      simp only [Nat.zero_add]
      refine le_trans ?_ (hh.trans (le_of_eq ?_))
      · apply setLIntegral_mono' (hbox n).1
        intro x hx
        rw [← ofReal_norm,eq n w x hx,Real.norm_of_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _)]
      · rw [Real.mul_rpow hr.le (by positivity),← Real.rpow_mul q0.le,
          Real.rpow_natCast,show (s*ε-d)*(n:ℝ) = (s*n)*ε + -d*n by ring,Real.rpow_add q0]
        ring_nf
  · intro b hb
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn b.val.continuous.continuousOn
    have sg : Summable (fun n : ℕ => |A| * (R*(1+(n:ℝ))^a*q^(-d*n))) := by
      simpa only [Real.rpow_natCast,← mul_assoc] using
        ((geom (p := (a:ℝ)) hq (neg_lt_zero.mpr hd)).mul_left R).mul_left |A|
    let G := fun (g : E → ℂ) x => b.val x*g x
    have small (n h) : IntegrableOn (G (P h w)) (S n) μ ∧
        (∫ x in S n, ‖G (P h w) x‖ ∂μ) ≤ |A| * (R*(1+(n:ℝ))^a*q^(-d*n)) := by
      have mG : Measurable (G (P h w)) := b.val.continuous.measurable.mul (hmeas h w)
      have z : (∫⁻ x in S n, ENNReal.ofReal ‖G (P h w) x‖ ∂μ) ≤
          ENNReal.ofReal (|A| * (R*(1+(n:ℝ))^a*q^(-d*n))) := by
        rw [ENNReal.ofReal_mul (abs_nonneg _)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound n h) (by positivity))
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_mono' (hbox n).1
        intro x hx
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          unfold G
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hA x hx.1).trans (le_abs_self _)) (norm_nonneg _))
      constructor
      · refine ⟨mG.aestronglyMeasurable, ?_⟩
        simpa only [HasFiniteIntegral,ofReal_norm] using z.trans_lt ENNReal.ofReal_lt_top
      · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
          mG.norm.aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top z).trans (by rw [ENNReal.toReal_ofReal (by positivity)])
    have split (g : E → ℂ) (i : ℕ → ℕ) (hi : ∀ n, ∀ x ∈ S n, g x = P (i n) w x) :
        (∫ x in K, G g x ∂μ) = ∑' n, ∫ x in S n, G (P (i n) w) x ∂μ := by
      have heq (n) : G g =ᵐ[μ.restrict (S n)] G (P (i n) w) := by
        filter_upwards [ae_restrict_mem (hbox n).1] with x hx
        simp only [G,hi n x hx]
      rw [setIntegral_congr_set ke,integral_iUnion (fun n => (hbox n).1)]
      · exact tsum_congr fun n => integral_congr_ae (heq n)
      · intro i j hij
        exact Set.disjoint_left.mpr fun x hx hy => hij (hx.2.2.symm.trans hy.2.2)
      · apply integrableOn_iUnion_of_summable_integral_norm
        · exact fun n => (small n (i n)).1.congr_fun_ae (heq n).symm
        · apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) _ sg
          intro n
          refine le_trans (le_of_eq (integral_congr_ae ?_)) (small n (i n)).2
          filter_upwards [heq n] with x hx
          exact congrArg norm hx
    change _ = ∫ x in K, G (f w) x ∂μ
    rw [split _ H (fun n => eq n w)]
    let I := fun h n => ∫ x in S n, G (P h w) x ∂μ
    have hz : Tendsto (fun h => ∑' n, I h n) atTop (𝓝 (∑' n, I (H n) n)) := by
      apply tendsto_tsum_of_dominated_convergence sg
      · intro n
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (H n)] with h hh
        apply setIntegral_congr_fun (hbox n).1
        intro x hx
        simp only [G,(hH n h hh w x hx x hx.1 (by rw [dist_self]; positivity)).2.2]
      · exact Eventually.of_forall fun h n => (norm_integral_le_integral_norm _).trans (small n h).2
    apply tendsto_nhds_unique tendsto_const_nhds (hz.congr' _)
    filter_upwards [hj w b hb] with h hh
    exact ((split (P h w) (fun _ => h) (fun _ _ _ => rfl)).symm.trans hh.symm)
end EH56

theorem Conjectures.EdgePublic.HcReductiveFourierBoundsAndLocalDimension : (by
  classical
  exact ((∀ (F E G Y J:Type) [NontriviallyNormedField F] [ProperSpace F]
[NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [Group G]
(n r:ℕ) (ρ:E →ₗ[F] Fin n → Fin n → F) (q:ℝ) (π:F) (m:ℕ)
(w:Y → Fin n → ℝ) (o:J → Y) (H:J → Y → ℝ) (P:Y → Finset Y)
(b:J → Set E) (e:E ≃L[F] (Fin r → F)) (β:J → Fin r → ℤ) (t:J → E ≃ₗ[F] E)
(B:E →ₗ[F] E →ₗ[F] F) (br:E →ₗ[F] E →ₗ[F] E) (ψ:F → ℂ)
(T:Submodule ℂ (LocallyConstant E ℂ)) (ad:G → E → E)
(τ:J → E → T) (K:Set E),
let ball:=fun y => {Z:E | ∀ i l, ‖ρ Z i l‖≤q^((m:ℝ)+w y i-w y l)}
let inv:=fun W:T →ₗ[ℂ] ℂ => ∀ (g:G) (f u:T),(∀ X,u.val X=f.val (ad g X)) → W f=W u
1<q → ‖π‖=q⁻¹ → IsCompact K → Function.Injective ρ → (Set.range o).Finite →
(∀ j, ∃ s:Finset Y, s⊆P (o j) ∧ b j=ball (o j) \ (⋃ y∈s,ball y)) →
(∀ j y,H j y<H j (o j) → Disjoint (b j) (ball y)) →
(∀ j X i,e (t j X) i=π^(β j i)*e X i) →
(∀ j X Z, (Z∈b j → (τ j X).val Z=ψ (B Z X)) ∧
(Z∉b j → (τ j X).val Z=0)) →
(∀ (a:ℕ → J) (X:ℕ → E) (c:ℕ → F) E₀ (W:ℕ → T →ₗ[ℂ] ℂ),
(∀ j,b (a j)=b (a 0)) → E₀≠0 →
Filter.Tendsto c Filter.atTop (nhds 0) →
Filter.Tendsto (fun j => c j • X j) Filter.atTop (nhds E₀) →
(∀ j,inv (W j) ∧ W j (τ (a j) (X j))≠0) →
∃ Z∈b (a 0),br Z E₀=0) →
(∀ (a:ℕ → J) E₀, (∀ j,o (a j)=o (a 0)) → E₀≠0 →
(∀ i,e E₀ i≠0 → Filter.Tendsto (fun j => β (a j) i) Filter.atTop Filter.atTop) →
∃ (y:Y) (C c:ℝ), 0<c ∧
(∀ Z,br Z E₀=0 → ∀ i l,ρ Z i l≠0 →
w (o (a 0)) i-w (o (a 0)) l≤w y i-w y l) ∧
∀ j,∃ i,e E₀ i≠0 ∧ H (a j) y≤H (a j) (o (a 0))+C-c*β (a j) i) →
(Set.range b).Finite ∧ ∃ R:ℝ, ∀ j,∀ X∈K,∀ W:T →ₗ[ℂ] ℂ, inv W →
W (τ j ((t j).symm X))≠0 → ‖(t j).symm X‖≤R) ∧
(∀ (F:Type) [NontriviallyNormedField F] [ProperSpace F]
[MeasurableSpace F] [BorelSpace F]
(n:ℕ) (w:Fin n → ℤ) (B:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
(ψ:F → ℂ) (S ball shifted:Set (Fin n → F))
(d h h₁ A:ℝ),
let E:=Fin n → F
let N:={x:E | ∀ i, w i≤0 → x i=0}
let P:={x:E | ∀ i, w i<0 → x i=0}
(∀ x,(∀ y,B x y=0) → x=0) →
(∀ i j, w i+w j≠0 → ∀ a b,B (Pi.single i a) (Pi.single j b)=0) →
IsCompact S → S⊆ball → (∀ z∈ball, z∈P → z∈shifted) →
(h₁<h → Disjoint S shifted) → h₁≤h+A-2*d → A<2*d →
IsLocallyConstant ψ → (∃ z,ψ z≠1) →
(∀ x y,ψ (x+y)=ψ x*ψ y) → ψ 0=1 →
(∀ U:Finset E,(∀ x∈U,x∈N) → ∃ H:AddSubgroup E,
(U:Set E)⊆H ∧ (H:Set E)⊆N ∧ IsCompact (H:Set E)) →
{z:E | ∀ x∈N,B z x=0}=P ∧ Disjoint S P ∧
∃ H:AddSubgroup E, IsCompact (H:Set E) ∧ (H:Set E)⊆N ∧
∀ (μ:MeasureTheory.Measure H) [μ.IsAddHaarMeasure] (X:E),
let phase:=fun x:H => S.indicator (fun z => ψ (B z (X+x.val)))
(∀ Z:E,(∫ x:H,phase x Z ∂μ)=0) ∧
∀ (T:Submodule ℂ (LocallyConstant E ℂ)) (f:H → T)
(W:T →ₗ[ℂ] ℂ) (a:T),
(∀ x Z,(f x).val Z=phase x Z) →
(∀ Z,a.val Z=∫ x,(f x).val Z ∂μ) →
(W a=∫ x,W (f x) ∂μ) → (∫ x,W (f x) ∂μ)=0) ∧
(∀ (F:Type) [Field F] [Infinite F] (d n:ℕ)
(D:MvPolynomial (Fin d) F) (p:(Fin d → F) → Polynomial F)
(t:(Fin d → F) → (Fin d → F)),
D≠0 → (∀ x,t x=x) → (∀ x,(p x).natDegree≤n ∧ (p x).coeff n=MvPolynomial.eval x D) →
∃ x,t x=x ∧ MvPolynomial.eval x D≠0 ∧ (p x).natDegree=n) ∧
(∀ (A H N E:Type) [Group A] [MeasurableSpace A] [MeasurableSpace H] [AddCommGroup H]
[MeasurableSpace N] [AddCommGroup N] [AddCommGroup E]
(μ:MeasureTheory.Measure A) (ν:MeasureTheory.Measure H) (η:MeasureTheory.Measure N)
[MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure η]
(p:A → H) (ι:H →+ E) (j:N →+ H) (t:E → ℂ) (v:A → E) (x Z:E) (M:AddSubgroup E)
(ad:A → (E ≃+ E)) (ρ:E ≃+ E) (pr:E →+ E),
(∀ a b y,ad (a*b) y=ad a (ad b y)) →
(∀ a, v a=ρ (ad a⁻¹ Z) ∧ ι (p a)=ρ (pr (ad a⁻¹ Z)-pr Z)) → x=ρ Z →
let f:=fun h => t (x+ι h)
MeasureTheory.MeasurePreserving p μ ν → MeasurableEmbedding p →
(∀ a,v a-(x+ι (p a))∈M) → (∀ y,∀ z∈M,t (y+z)=t y) →
(∀ n,MeasureTheory.MeasurePreserving (fun h => h+j n) ν ν) →
MeasureTheory.Integrable f ν →
MeasureTheory.Integrable (fun z:H×N => f (z.1+j z.2)) (ν.prod η) →
(∀ h, (∫ n,f (h+j n) ∂η)=0) →
(∫ h,f h ∂ν)=0 ∧ (∫ a,t (v a) ∂μ)=0) ∧
∀ (E V F:Type) [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
[NormedAddCommGroup E] [NormedSpace F E] [SecondCountableTopology E] [SecondCountableTopology F] [MeasurableSpace E] [BorelSpace E]
[AddCommGroup V] [Module ℂ V] (μ:MeasureTheory.Measure E)
(K:Set E) (D:E → ℝ) (v:E → ℕ) (q C d s:ℝ) (a l:ℕ)
(P:ℕ → V →ₗ[ℂ] E → ℂ) (test:V →ₗ[ℂ] Fin l → ℂ)
(T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
(W:V →ₗ[ℂ] T →ₗ[ℂ] ℂ) (B:V → ℝ)
(τ:ℕ → E → T) (U:ℕ → Set E) (pair:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
(ξ:E) (t:E → E) (Δ:E → F) (m:ℕ) (ν:MeasureTheory.Measure F)
[MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.SigmaFinite μ],
(∀ h x z,(τ h x).val z=(U h).indicator (fun y => ψ (pair y x)) z) →
(∀ h w x,P h w x=W w (τ h x)) →
Continuous Δ → t ξ=ξ → Δ ξ≠0 → (∀ x,D x=‖Δ x‖) →
(∀ x,∃ p:Polynomial F,p.natDegree=m ∧ p.coeff m=Δ ξ ∧
∀ u:F,p.eval u=Δ (x+u • ξ)) →
(∀ x∈K,D x≠0 → D x=q^(-((v x):ℝ))) →
(∀ p:Polynomial F,p.natDegree=m → p.coeff m=Δ ξ → ∀ n:ℕ,
ν {u | ‖p.eval u‖≤q^(-(n:ℝ))}≤ENNReal.ofReal (C*q^(-d*n))) →
(∀ f, f∈T ↔ HasCompactSupport (f:E → ℂ)) →
let S:=fun n => {x∈K | D x≠0 ∧ v x=n}
1<q → 0<C → 0<d → 0≤ s → IsCompact K → μ {x∈K | D x=0}=0 →
(∀ n, MeasurableSet (S n) ∧ ∀ w h, ∃ (r:ℕ) (g:Fin r → E → ℂ) (u:Fin r → ℝ) (L:Fin r → Set E),
(∀ x∈S n, P h w x=∑ i,g i x) ∧ (∀ i,0≤u i ∧
MeasurableSet (L i) ∧ μ (L i)<⊤ ∧
(∀ x∈S n,‖g i x‖≤(L i).indicator (fun _ => u i) x) ∧
∀ᵐ y ∂ν,MeasureTheory.MeasurePreserving (fun x => x+y • ξ)
(μ.restrict (L i)) (μ.restrict (L i))) ∧
(∑ i,C*u i*(μ (L i)).toReal)≤B w*(1+(n:ℝ))^a) →
(∀ n w, Measurable (P n w)) →
(∀ h x,x∈K → ∃ c:Fin l → ℂ,∀ w,P h w x=∑ i,c i*test w i) →
(∀ n w h, ∀ x∈S n, ‖P h w x‖≤B w*q^(s*n)) →
(∀ n,∃ H:ℕ,∀ h≥H, ∀ w, ∀ x∈S n,∀ y∈K,
dist y x≤q^(-C*(1+n)) → D y≠0 ∧ v y=n ∧ P h w y=P H w x) →
(∀ w (f:T), tsupport (f.val:E → ℂ)⊆K →
∀ᶠ h in Filter.atTop,W w (ft f)=∫ x in K,f.val x*P h w x ∂μ) →
(∀ n w h, (∫⁻ x in S n, ENNReal.ofReal ‖P h w x‖ ∂μ)≤ENNReal.ofReal
(B w*(1+(n:ℝ))^a*q^(-d*n))) ∧
∃ (ε:ℝ) (f:V →ₗ[ℂ] E → ℂ), 0<ε ∧ FiniteDimensional ℂ (LinearMap.range f) ∧
(∀ w,MeasureTheory.IntegrableOn (fun x => ‖f w x‖^(1+ε)) K μ) ∧
(∀ w (b:T),tsupport (b.val:E → ℂ)⊆K → W w (ft b)=∫ x in K,b.val x*f w x ∂μ) ∧
∀ n w,∀ x∈S n,∀ y∈K,dist y x≤q^(-C*(1+n)) → f w y=f w x)) := by
  exact ⟨EH56.part0, EH56.part1, EH56.part2, EH56.part3, EH56.part4⟩
