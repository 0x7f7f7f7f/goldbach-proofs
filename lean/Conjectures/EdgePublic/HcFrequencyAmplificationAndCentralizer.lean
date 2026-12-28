import Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer.Orbit
import Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer.Average
import Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer.Central
import Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer.Poly
import Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer.Comm

theorem Conjectures.EdgePublic.HcFrequencyAmplificationAndCentralizer : (by
  classical
  exact ((∀ (K X E G:Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
[CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
[NormedAddCommGroup X] [LocallyCompactSpace X] [MulAction K X] [ContinuousSMul K X]
[NormedAddCommGroup E] [LocallyCompactSpace E] [Group G] [MulAction G E]
(η:MeasureTheory.Measure K) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η],
letI : MeasurableSpace X := borel X
let DX:=Submodule.span ℂ {f:X→ℂ | (∀ x,∃ S:Set X,IsOpen S∧x∈S∧∀ y∈S,f y=f x)∧IsCompact (tsupport f)}
let DE:=Submodule.span ℂ {f:E→ℂ | (∀ x,∃ S:Set E,IsOpen S∧x∈S∧∀ y∈S,f y=f x)∧IsCompact (tsupport f)}
∀ (𝓕:DX ≃ₗ[ℂ] DE) (W:ℕ→DE→ₗ[ℂ] ℂ)
(T:(ℕ→ℂ)→DE→ₗ[ℂ] ℂ) (χ:ℕ→K→*ℂˣ)
(ν:MeasureTheory.Measure X) (C:ℕ→Set X) (B:Set E),
(∀ n k,‖(χ n k:ℂ)‖=1)→
(∀ n k,∃ S:Set K,IsOpen S∧k∈S∧∀ h∈S,χ n h=χ n k)→
Function.Injective χ→
(∀ n,IsOpen (C n)∧IsCompact (C n)∧(0:X)∈C n)→
(∀ n,C (n+1)⊆C n)→
(∀ S:Set X,IsOpen S→(0:X)∈S→∃ n,C n⊆S)→
(∀ (n:ℕ) (k:K) (x:X),k • x∈C n↔x∈C n)→
(∀ (n:ℕ) (k:K) (f h:DX),(∀ x,h.val x=f.val (k⁻¹ • x))→
W n (𝓕 h)=(χ n k:ℂ)*W n (𝓕 f))→
(∀ (n:ℕ) (S:Set X),IsOpen S→(0:X)∈S→
∃ f:DX,tsupport f.val⊆S∧W n (𝓕 f)≠0)→
(∀ f:DE,Set.Finite {n:ℕ | W n f≠0})→
(∀ c f,T c f=∑' n,c n*W n f)→
IsCompact B→
(∀ (c:ℕ→ℂ) (g:G) (f h:DE),(∀ y,h.val y=f.val (g⁻¹ • y))→T c h=T c f)→
(∀ (c:ℕ→ℂ) (f:DE),(∀ g:G,∀ y∈B,f.val (g • y)=0)→T c f=0)→
(∀ (c:ℕ→ℂ) (S:Set E) (L:AddSubgroup E),IsCompact S→
IsOpen (L:Set E)→IsCompact (L:Set E)→∃ b:ℝ,0≤b∧∀ (f:DE) (r:ℝ),
0≤r→tsupport f.val⊆S→(∀ y,‖f.val y‖≤r)→
(∀ y,∀ t∈L,f.val (y+t)=f.val y)→‖T c f‖≤b*r)→
∃ (φ φ0:ℕ→DX) (c:ℕ→ℂ),
(∀ n,tsupport (φ n).val⊆C n∧(∀ x,‖(φ n).val x‖≤1)∧W n (𝓕 (φ n))≠0∧
(∀ x,(φ0 n).val x=∫ k:K,star (χ n k:ℂ)*(φ n).val (k⁻¹ • x) ∂η)∧
tsupport (φ0 n).val⊆C n∧(∀ x,‖(φ0 n).val x‖≤1)∧
W n (𝓕 (φ0 n))=W n (𝓕 (φ n))∧
(∀ m,m≠n→W m (𝓕 (φ0 n))=0)∧
c n=(n+1:ℂ)/W n (𝓕 (φ0 n))∧T c (𝓕 (φ0 n))=(n+1:ℂ))∧
(∀ (S:Set X),IsOpen S→(0:X)∈S→
¬∃ h:X→ℂ,(∀ A:Set X,IsCompact A→A⊆S→MeasureTheory.IntegrableOn h A ν)∧
∀ f:DX,tsupport f.val⊆S→T c (𝓕 f)=∫ x:X,f.val x*h x ∂ν)∧
(∀ (A:Finset ℕ) (b:ℕ→ℂ),
(∀ f:DX,tsupport f.val⊆C 0→∑ n∈A,b n*W n (𝓕 f)=0)→∀ n∈A,b n=0)∧
(∀ (g:G) (f h:DE),(∀ y,h.val y=f.val (g⁻¹ • y))→T c h=T c f)∧
(∀ f:DE,(∀ g:G,∀ y∈B,f.val (g • y)=0)→T c f=0))∧
(∀ (F:Type*) [Field F] (p a:ℕ) [Fact p.Prime] [CharP F p],3≤a→p∣a→
let M:=Matrix (Fin a) (Fin a) F
let J:M:=fun i j=>if j.val=i.val+1 then 1 else 0
let Z:M:=fun i j=>if i.val=j.val+1 then (i.val:F) else 0
J*Z-Z*J=1∧Matrix.trace J=0∧Matrix.trace Z=0∧
(∀ A:M,Matrix.trace A=0→Matrix.trace (Z*(A*J-J*A))=0)∧
(∀ c:F,∃ i j:Fin a,j.val < i.val∧(Z+c • (1:M)) i j≠0)∧
(∀ (A:Type*) [CommRing A] [Algebra F A],
let JA:Matrix (Fin a) (Fin a) A:=fun i j=>if j.val=i.val+1 then 1 else 0
∀ g:Matrix (Fin a) (Fin a) A,
(g*JA=JA*g∧Matrix.det g=1)↔
(∃! c:Fin a→A,g=∑ i,c i • JA^i.val∧∀ i,i.val=0→(c i)^a=1))∧
let I:=Ideal.span ({Polynomial.X^a-1}:Set (Polynomial F))
let R:=(Polynomial F)⧸I
let z: R:=Ideal.Quotient.mk I (Polynomial.X^(a/p)-1)
z≠0∧z^p=0∧¬Algebra.Smooth F R∧
Polynomial.derivative (Polynomial.X^a-1:Polynomial F)=0∧
∀ i j:Fin a,i≠j→∃ d:Fin a→F,(∑ k,d k)=0∧d i-d j≠0))) := by
  classical
  constructor
  · intro K X E G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η _ _ DX DE 𝓕 W T χ ν C B
      hχhl hχlc hinj hC hd hb hk hw hloc _ hT _ hinv hvan _
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have pick (n:ℕ) : ∃ φ φ0 : DX,
        tsupport φ.val⊆C n ∧ (∀ x,‖φ.val x‖≤1) ∧ W n (𝓕 φ)≠0 ∧
        (∀ x,φ0.val x=∫ k:K,star (χ n k:ℂ)*φ.val (k⁻¹ • x) ∂η) ∧
        tsupport φ0.val⊆C n ∧ (∀ x,‖φ0.val x‖≤1) ∧
        W n (𝓕 φ0)=W n (𝓕 φ) ∧
        (∀ m,m≠n→W m (𝓕 φ0)=0) := by
      obtain ⟨f,hf,hne⟩ := hloc n (C n) (hC n).1 (hC n).2.2
      obtain ⟨φ,hφ,hn,hW⟩ := (Ampl.normed (X:=X)).2 (C n)
        ((W n).comp 𝓕.toLinearMap) f hf hne
      obtain ⟨h,hl,hh⟩ := Ampl.orbit (K:=K) (C n) (hC n).2.1 (hk n) φ hφ
      have hc : IsLocallyConstant (fun k => star (χ n k:ℂ)) := by
        apply (IsLocallyConstant.iff_exists_open _).mpr
        intro k
        obtain ⟨S,ho,hk',he⟩ := hχlc n k
        exact ⟨S,ho,hk',fun k' h' => by rw [he k' h']⟩
      obtain ⟨ψ,hψ⟩ := Ampl.average η h hl _ hc
      have he (x:X) : ψ.val x=∫ k:K,star (χ n k:ℂ)*φ.val (k⁻¹ • x) ∂η := by
        have ha := hψ ((LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp DX.subtype)
        simpa only [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,hh] using ha
      have pr (m:ℕ) : W m (𝓕 ψ) = if χ m=χ n then W m (𝓕 φ) else 0 := by
        have ha := hψ ((W m).comp 𝓕.toLinearMap)
        change W m (𝓕 ψ) = ∫ k:K, star (χ n k:ℂ) * W m (𝓕 (h k)) ∂η at ha
        rw [ha]
        simp_rw [fun k => hw m k φ (h k) (hh k)]
        exact Ampl.orth η (χ n) (χ m) (hχhl n) _
      refine ⟨φ,ψ,hφ,hn,hW,he,?_,?_,by rw [pr,ite_eq_left rfl],fun m hm => ?_⟩
      · apply closure_minimal _ (hC n).2.1.isClosed
        intro x hx
        by_contra hnot
        have hzero (k:K) : φ.val (k⁻¹ • x)=0 :=
          image_eq_zero_of_notMem_tsupport (fun hn => hnot ((hk n k⁻¹ x).mp (hφ hn)))
        exact hx (by simp [he,hzero])
      · intro x
        rw [he]
        have hle : ∀ᵐ k:K ∂η, ‖star (χ n k:ℂ)*φ.val (k⁻¹ • x)‖ ≤ 1 :=
          Filter.Eventually.of_forall fun k => by rw [norm_mul,norm_star,hχhl,one_mul]; exact hn _
        simpa using MeasureTheory.norm_integral_le_of_norm_le_const hle
      · rw [pr,ite_eq_right (hinj.ne hm)]
    choose φ ψ hwit using pick
    let c := fun n : ℕ => (n+1:ℂ)/W n (𝓕 (ψ n))
    have amp (n:ℕ) : T c (𝓕 (ψ n)) = (n+1:ℂ) := by
      obtain ⟨_,_,hne,_,_,_,he,hr⟩ := hwit n
      rw [hT,tsum_eq_single n]
      · exact div_mul_cancel₀ _ (show W n (𝓕 (ψ n)) ≠ 0 by rwa [he])
      · intro m hm
        rw [hr m hm,mul_zero]
    have nested := antitone_nat_of_succ_le hd
    refine ⟨φ,ψ,c,fun n => ?_,?_,?_,hinv c,hvan c⟩
    · obtain ⟨u,v,r,t,a,b,e,h⟩ := hwit n
      exact ⟨u,v,r,t,a,b,e,h,rfl,amp n⟩
    · rintro S ho h0 ⟨u,hi,hu⟩
      obtain ⟨l,hl⟩ := hb S ho h0
      have hh := hi _ (hC l).2.1 hl
      obtain ⟨m,hm⟩ := exists_nat_gt (∫ x in C l, ‖u x‖ ∂ν)
      let n := l + m
      obtain ⟨_,_,_,_,hs,hn,_⟩ := hwit n
      have sub := hs.trans (nested (show l ≤ n by dsimp [n];omega))
      have eg := hu (ψ n) (sub.trans hl)
      rw [amp] at eg
      have eq : (fun x => (ψ n).val x * u x) =
          (C l).indicator (fun x => (ψ n).val x * u x) := by
        funext x
        by_cases h : x ∈ C l
        · simp [h]
        · rw [Set.indicator_of_notMem h,image_eq_zero_of_notMem_tsupport
              (show x ∉ tsupport (ψ n).val from fun hx => h (sub hx)),zero_mul]
      rw [eq,MeasureTheory.integral_indicator (hC l).2.1.measurableSet] at eg
      have le := MeasureTheory.norm_integral_le_of_norm_le
        (f:=fun x => (ψ n).val x * u x) hh.norm (Filter.Eventually.of_forall fun x => by
          rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hn x))
      rw [← eg, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ] at le
      dsimp only [n] at le
      push_cast at le
      linarith [Nat.cast_nonneg (α:=ℝ) l]
    · intro A b hA n hn
      obtain ⟨_,_,hne,_,hs,_,he,hr⟩ := hwit n
      have heq := hA (ψ n) (hs.trans (nested (Nat.zero_le n)))
      rw [Finset.sum_eq_single_of_mem n hn,he] at heq
      · exact (mul_eq_zero.mp heq).resolve_right hne
      · intro m _ hm
        rw [hr m hm,mul_zero]
  · intro F _ p a _ _ ha hd M J Z
    obtain ⟨r,s,t,v,w⟩ := Ampl.comm F p a ha hd
    exact ⟨r,s,t,v,w,fun A _ _ => Ampl.central a ha A, Ampl.poly F p a ha hd⟩
