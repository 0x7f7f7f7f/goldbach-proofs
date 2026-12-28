import Mathlib

section
open scoped Classical in
private theorem hcb46p0 : ((∀ (F : Type*) [Field F] (b : ℤ) (c : ℤ →₀ F),
 (∀ i j : ℤ, (if i=j then c i else 0) =
   (if j=0 then c i else 0)+(if i=b then c j else 0)) →
 ∃ a : F, ∀ i, c i=(if i=0 then a else 0)-(if i=b then a else 0))) := by
  classical
  intro F _ b c h
  refine ⟨c 0,fun i => ?_⟩
  have hi := h i 0
  rw [ite_eq_left rfl] at hi
  rw [eq_sub_iff_add_eq,← hi]
  split_ifs with he
  · rw [he]
  rfl
end

section
open scoped Classical in
private theorem hcb46p1 : ((∀ (F L : Type*) [Field F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] [Fintype (L ≃ₐ[F] L)],
 ∃ a : L, (∑ σ : L ≃ₐ[F] L, σ a)=1 ∧
 ∀ (n : ℕ) (c : (L ≃ₐ[F] L) → Fin n → L),
 (∀ σ τ j, c (σ*τ) j=c σ j+σ (c τ j)) →
 let v := fun j => ∑ σ : L ≃ₐ[F] L, σ a*c σ j
 ∀ σ j, c σ j=v j-σ (v j))) := by
  classical
  intro F L _ _ _ _ _ _
  obtain ⟨a,ha⟩ := Algebra.trace_surjective F L 1
  have hA : (∑ σ : L ≃ₐ[F] L, σ a) = 1 := by
    have h := trace_eq_sum_automorphisms (K := F) a
    rw [ha,map_one] at h
    convert! h.symm using 2
    ext σ; simp
  refine ⟨a,hA,fun n c hc => ?_⟩
  intro v σ j
  rw [eq_sub_iff_add_eq]
  change c σ j + σ (∑ τ, τ a * c τ j) = ∑ τ, τ a * c τ j
  rw [map_sum,← Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : L ≃ₐ[F] L => τ a * c τ j)]
  rw [← one_mul (c σ j),← hA,← Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : L ≃ₐ[F] L => τ a),
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  change (σ*τ) a * c σ j + σ (τ a * c τ j) = (σ*τ) a * c (σ*τ) j
  rw [hc,mul_add,map_mul]
  rfl
end

section
open scoped Classical in
private theorem hcb46p2 : ((∀ (F U : Type*) [Field F] [Infinite F] [Group U]
 (σ : Fˣ →* MulAut U) (r : ℕ) (N : ℕ → Subgroup U)
 (dim : Fin r → ℕ) (q : (j : Fin r) → U → Fin (dim j) → F)
 (b : (j : Fin r) → Fin (dim j) → ℤ),
 N 0=⊤ → N r=⊥ → Antitone N →
 (∀ j s u, u ∈ N j → σ s u ∈ N j) →
 (∀ (j : Fin r) u v, u ∈ N j.val → v ∈ N j.val → q j (u*v)=q j u+q j v) →
 (∀ (j : Fin r) u, u ∈ N j.val → (q j u=0 ↔ u ∈ N (j.val+1))) →
 (∀ (j : Fin r) v, ∃ u ∈ N j.val, q j u=v) →
 (∀ (j : Fin r) s u, u ∈ N j.val → ∀ i,
   q j (σ s u) i=(s : F)^(b j i)*q j u i) →
 ∀ c : Fˣ → U,
 (∀ s t, c (s*t)=c s*σ s (c t)) →
 (∀ (v : U) (j : Fin r),
   (∀ s, v*c s*σ s v⁻¹ ∈ N j.val) →
   ∀ i, ∃ p : ℤ →₀ F, ∀ s : Fˣ,
     q j (v*c s*σ s v⁻¹) i=p.sum (fun k a => a*(s : F)^k)) →
 ∃ v : U, (∀ s, v*c s*σ s v⁻¹=1) ∧
 ∀ (G : Type*) [Group G] (ι : U →* G) (d d0 e : Fˣ →* G),
 (∀ s, d s=ι (c s)*d0 s) →
 (∀ s u, ι (σ s u)=d0 s*ι u*(d0 s)⁻¹) →
 (∀ s t, d0 s*e t=e t*d0 s) →
 ∀ s t, d s*((ι v)⁻¹*e t*ι v)=((ι v)⁻¹*e t*ι v)*d s)) := by
  classical
  intro F U _ _ _ σ r N dim q b hN0 hNr _ hact hadd hker hsur hwt c hc hpoly
  obtain ⟨ρ,hρ⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp (linearIndependent_monoidHom Fˣ F))
  let Λ : (Fˣ → F) →ₗ[F] F := (Finsupp.lapply (1 : Fˣ →* F)).comp ρ
  have hχ (χ : Fˣ →* F) : Λ (fun t => χ t) = if χ=1 then 1 else 0 := by
    have h := LinearMap.congr_fun hρ (Finsupp.single χ 1)
    simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
      LinearMap.id_apply] at h
    simp [Λ,h,Finsupp.single_apply]
  have h1 : Λ (fun _ => 1) = 1 := by simpa using hχ 1
  have hav (f : Fˣ → F) (p : ℤ →₀ F)
      (hp : ∀ s : Fˣ, f s = p.sum (fun k a => a*(s : F)^k)) (s : Fˣ) :
      Λ (fun t => f (s*t)) = Λ f := by
    let X (k : ℤ) : Fˣ →* F :=
      { toFun := fun t => (t : F)^k
        map_one' := by simp
        map_mul' := fun t u => by rw [Units.val_mul,mul_zpow] }
    have he (u : Fˣ) : (fun t => f (u*t)) =
        ∑ k ∈ p.support, (p k * X k u) • (fun t => X k t) := by
      funext t
      rw [hp,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      change p k * X k (u*t) = (p k * X k u) * X k t
      rw [map_mul,mul_assoc]
    have h : Λ (fun t => f (s*t)) = Λ (fun t => f (1*t)) := by
      rw [he,he,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul,map_smul,hχ]
      by_cases hx : X k = 1 <;> simp [hx]
    simpa using h
  let C (v : U) (s : Fˣ) := v*c s*σ s v⁻¹
  have hC (v : U) (s t : Fˣ) : C v (s*t) = C v s * σ s (C v t) := by
    unfold C
    rw [hc,map_mul σ,MulAut.mul_apply,map_mul,map_mul,map_inv (σ s) v]
    group
  have hi (k : ℕ) (hk : k ≤ r) : ∃ v : U, ∀ s, C v s ∈ N k := by
    induction k with
    | zero =>
      refine ⟨1,fun s => ?_⟩
      rw [hN0]
      exact Subgroup.mem_top _
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      let j : Fin r := ⟨k,hk⟩
      let f (i : Fin (dim j)) := fun s => q j (C v s) i
      let a := fun i => Λ (f i)
      have hq (s : Fˣ) (i : Fin (dim j)) :
          q j (C v s) i + (s:F)^(b j i) * a i = a i := by
        obtain ⟨p,hp⟩ := hpoly v j hv i
        have he : (fun t => f i (s*t)) =
            f i s • (fun _ => (1 : F)) + (s:F)^(b j i) • f i := by
          funext t
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,f]
          rw [hC,hadd j _ _ (hv s) (hact k s _ (hv t)),Pi.add_apply,hwt j s _ (hv t)]
        have ha := hav (f i) p hp s
        rw [he,map_add,map_smul,map_smul,h1,smul_eq_mul,mul_one,smul_eq_mul] at ha
        exact ha
      obtain ⟨u,hu,hqu⟩ := hsur j a
      have hui := (N k).inv_mem hu
      have hqi : q j u⁻¹ = -a := by
        have hq1 := (hker j 1 ((N k).one_mem)).mpr ((N (k+1)).one_mem)
        have he := hadd j _ _ hui hu
        rw [inv_mul_cancel,hq1,hqu] at he
        exact eq_neg_of_add_eq_zero_left he.symm
      refine ⟨u⁻¹*v,fun s => ?_⟩
      have he : C (u⁻¹*v) s = u⁻¹*C v s*σ s u := by
        unfold C
        rw [mul_inv_rev,inv_inv,map_mul]
        group
      rw [he]
      have hm := (N k).mul_mem hui (hv s)
      have hs := hact k s u hu
      apply (hker j _ ((N k).mul_mem hm hs)).mp
      rw [hadd j _ _ hm hs,hadd j _ _ hui (hv s),hqi]
      funext i
      simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,hwt j s _ hu,hqu]
      rw [add_assoc,hq,neg_add_cancel]
  obtain ⟨v,hv⟩ := hi r le_rfl
  have hv1 (s : Fˣ) : v*c s*σ s v⁻¹=1 := by
    have he := hv s
    rw [hNr,Subgroup.mem_bot] at he
    exact he
  refine ⟨v,hv1,?_⟩
  intro G _ ι d d0 e hd hd0 he s t
  have h := congrArg ι (hv1 s)
  rw [map_mul,map_mul,hd0,map_inv,map_one] at h
  have hconj : d s = (ι v)⁻¹ * d0 s * ι v := by
    rw [hd]
    calc
      _ = (ι v)⁻¹ * (ι v * ι (c s) * (d0 s * (ι v)⁻¹ * (d0 s)⁻¹)) * d0 s * ι v := by group
      _ = _ := by rw [h,mul_one]
  rw [hconj]
  calc
    _ = (ι v)⁻¹ * (d0 s*e t) * ι v := by group
    _ = _ := by rw [he]; group
end

section
open Filter Set in
open scoped Topology in
open scoped Classical in
private theorem hcb46p3 : ((∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
 (w : Fin n → ℤ) (v : Fin n → F), v ≠ 0 →
 ∃ k : ℤ, (∃ i, v i ≠ 0 ∧ w i=k) ∧
 (∀ i, v i ≠ 0 → k ≤ w i) ∧
 let z := fun i => if w i=k then v i else 0
 z ≠ 0 ∧
 Filter.Tendsto (fun s : F => fun i => s^(w i-k)*v i)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds z) ∧
 ∀ C : Set (Fin n → F),
 IsClosed {x : {x : Fin n → F // x ≠ 0} | x.val ∈ C} →
 (∀ s : F, s ≠ 0 → (fun i => s^(w i-k)*v i) ∈ C) → z ∈ C)) := by
  classical
  intro F _ n w v hv
  let S := Finset.univ.filter fun i => v i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S w hS
  have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hw (j) (hj : v j ≠ 0) : w i ≤ w j :=
    hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨w i,⟨i,hvi,rfl⟩,hw,?_⟩
  intro z
  let f := fun s : F => fun j => s^(w j-w i)*v j
  have hz : z ≠ 0 := by
    intro h
    exact hvi (by simpa [z] using congrFun h i)
  have hf (s : F) : f s ≠ 0 := by
    intro h
    exact hvi (by simpa [f] using congrFun h i)
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : v j = 0
    · simp [f,hj,z]
    have hle := hw j hj
    have he : z j = (0:F)^(w j-w i)*v j := by
      by_cases h : w j=w i
      · simp [z,h]
      simp [z,h,zero_zpow _ (sub_ne_zero.mpr h)]
    rw [he]
    exact ((continuousAt_zpow₀ (0:F) (w j-w i) (Or.inr (sub_nonneg.mpr hle))).mul
      continuousAt_const).continuousWithinAt
  refine ⟨hz,ht,?_⟩
  intro C hclosed hC
  have ht' : Tendsto (fun s => (⟨f s,hf s⟩ : {x : Fin n → F // x ≠ 0}))
      (𝓝[≠] 0) (𝓝 ⟨z,hz⟩) := tendsto_subtype_rng.mpr ht
  apply hclosed.mem_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hC s hs
end

section
open Filter Set in
open scoped Topology in
open scoped Classical in
private theorem hcb46p4 : ((∀ (F G X : Type*) [NontriviallyNormedField F] [DecidableEq F] [Group G]
 [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X]
 [MulAction G X] [ContinuousSMul G X]
 (d : Fˣ →* G) (z y : X),
 (∀ x : X, IsOpen (Set.range (fun g : G => g • x))) →
 Filter.Tendsto (fun s : F => if h : s=0 then y else d (Units.mk0 s h) • z)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds y) →
 (∃ g : G, g • z=y) ∧ (∀ t, d t • y=y))) := by
  classical
  intro F G X _ _ _ _ _ _ _ _ _ d z y ho ht
  let f := fun s : F => if h : s=0 then y else d (Units.mk0 s h) • z
  change Tendsto f (𝓝[≠] 0) (𝓝 y) at ht
  constructor
  · have hy : y ∈ Set.range (fun g : G => g • y) := ⟨1,one_smul _ _⟩
    have hev : ∀ᶠ s : F in 𝓝[≠] 0, f s ∈ Set.range (fun g : G => g • y) ∧ s ≠ 0 :=
      (ht.eventually ((ho y).mem_nhds hy)).and self_mem_nhdsWithin
    obtain ⟨s,⟨g,hg⟩,hs⟩ := hev.exists
    rw [show f s = d (Units.mk0 s hs) • z by simp [f,hs]] at hg
    exact ⟨g⁻¹*d (Units.mk0 s hs),by rw [mul_smul,←hg,inv_smul_smul]⟩
  intro t
  have hm : Tendsto (fun s : F => (t:F)*s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto (fun s : F => (t:F)*s) (𝓝[≠] 0) (𝓝 ((t:F)*0)) :=
        ((continuous_const.mul continuous_id : Continuous (fun s : F => (t:F)*s)).tendsto
          (0:F)).mono_left nhdsWithin_le_nhds
      rwa [mul_zero] at h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_ne_zero t.ne_zero hs
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := d t)).smul ht)
  refine (ht.comp hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  have hn := mul_ne_zero t.ne_zero hs
  have hu : Units.mk0 ((t:F)*s) hn = t * Units.mk0 s hs := Units.ext rfl
  simp [Function.comp_apply,f,hs,hn,hu,map_mul,mul_smul]
end

section
open Filter Set in
open scoped Topology in
open scoped Classical in
private theorem hcb46p5 : ((∀ (F G X : Type*) [NontriviallyNormedField F] [DecidableEq F] [Group G]
 [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
 [MulAction G X] [ContinuousSMul G X]
 (d e : Fˣ →* G) (y z : X) (U : Subgroup G) (O : Set X),
 IsOpen O → y ∈ O →
 (∀ s t, d s*e t=e t*d s) → (∀ s, d s • y=y) →
 (∀ s x, x ∈ O ↔ d s • x ∈ O) →
 (∀ s u, u ∈ U → d s*u*(d s)⁻¹ ∈ U) →
 ∀ chart : U ≃ₜ O,
 (∀ u, (chart u).val=u.val • y) →
 Filter.Tendsto
   (fun s : F => if h : s=0 then y else d (Units.mk0 s h) • z)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds y) →
 ∃ u ∈ U, z=u • y ∧ (∀ v ∈ U, z=v • y → v=u) ∧
 Filter.Tendsto
   (fun s : F => if h : s=0 then (1:G) else
     d (Units.mk0 s h)*u*(d (Units.mk0 s h))⁻¹)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1:G)) ∧
 ∀ s t, (u*d s*u⁻¹)*(u*e t*u⁻¹)=(u*e t*u⁻¹)*(u*d s*u⁻¹))) := by
  classical
  intro F G X _ _ _ _ _ _ _ _ d e y z U O ho hy hcomm hfix hinv hnorm chart hchart ht
  let f := fun s : F => if h : s=0 then y else d (Units.mk0 s h) • z
  change Tendsto f (𝓝[≠] 0) (𝓝 y) at ht
  have hev : ∀ᶠ s : F in 𝓝[≠] 0, f s ∈ O ∧ s ≠ 0 :=
    (ht.eventually (ho.mem_nhds hy)).and self_mem_nhdsWithin
  obtain ⟨s,hso,hs⟩ := hev.exists
  have hz : z ∈ O := (hinv (Units.mk0 s hs) z).mpr (by simpa [f,hs] using hso)
  let u : U := chart.symm ⟨z,hz⟩
  have hu : z=u.val • y := by
    rw [←hchart,show chart u = ⟨z,hz⟩ from chart.apply_symm_apply _]
  refine ⟨u.val,u.property,hu,?_,?_,?_⟩
  · intro v hv hvz
    suffices (⟨v,hv⟩ : U) = u from congrArg Subtype.val this
    apply chart.injective
    apply Subtype.ext
    rw [hchart,hchart]
    exact hvz.symm.trans hu
  · have hmem (t) : f t ∈ O := by
      unfold f
      split
      · exact hy
      · exact (hinv _ _).mp hz
    let c := fun t => (⟨f t,hmem t⟩ : O)
    have hl : Tendsto c (𝓝[≠] 0) (𝓝 (⟨y,hy⟩ : O)) := tendsto_subtype_rng.mpr ht
    have he : chart.symm (⟨y,hy⟩ : O) = (1:U) := by
      apply chart.injective
      rw [chart.apply_symm_apply]
      apply Subtype.ext
      rw [hchart]
      simp
    have hh := (chart.symm.continuous.tendsto _).comp hl
    rw [he] at hh
    refine (tendsto_subtype_rng.mp hh).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    change t ≠ 0 at ht0
    let a := Units.mk0 t ht0
    let v : U := ⟨d a*u.val*(d a)⁻¹,hnorm a u u.property⟩
    have heq : chart.symm (c t) = v := by
      apply chart.injective
      rw [chart.apply_symm_apply]
      apply Subtype.ext
      rw [hchart]
      change f t = (d a*u.val*(d a)⁻¹) • y
      rw [mul_smul,mul_smul,show (d a)⁻¹ • y = y from by rw [← map_inv,hfix],←hu]
      simp [f,ht0,a]
    simp [Function.comp_apply,heq,v,ht0,a]
  · intro p q
    simpa only [mul_assoc,inv_mul_cancel_left] using
      congrArg (fun x : G => u.val*x*u.val⁻¹) (hcomm p q)
end

section
open Filter in
open scoped Topology in
private theorem hc46zero {F:Type*} [NontriviallyNormedField F] {n:ℕ}
    (A u:(Matrix (Fin n) (Fin n) F)ˣ) (w:Fin n → ℤ)
    (hl : Tendsto (fun s:F => A.val * Matrix.diagonal (fun i => s^(w i)) * (A⁻¹).val * u.val *
      A.val * Matrix.diagonal (fun i => s^(-w i)) * (A⁻¹).val) (𝓝[≠] 0) (𝓝 1)) :
    ∀ i j, w i < w j → ((A⁻¹).val*u.val*A.val) i j = 0 := by
  intro i j hij
  let D := (A⁻¹).val*u.val*A.val
  let P := fun s:F => Matrix.diagonal (fun i => s^(w i)) * D *
    Matrix.diagonal (fun i => s^(-w i))
  have hp : Tendsto P (𝓝[≠] 0) (𝓝 1) := by
    have hh := (hl.const_mul (A⁻¹).val).mul_const A.val
    simpa only [P,D,← Matrix.mul_assoc,A.inv_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_assoc _ (A⁻¹).val A.val] using hh
  have he : Tendsto (fun s:F => P s i j) (𝓝[≠] 0) (𝓝 ((1:Matrix (Fin n) (Fin n) F) i j)) :=
    (continuous_apply_apply i j).continuousAt.tendsto.comp hp
  have hpow : Tendsto (fun s:F => s^(w j-w i)) (𝓝[≠] 0) (𝓝 0) := by
    have hh := (continuousAt_zpow₀ (0:F) (w j-w i) (Or.inr (sub_nonneg.mpr hij.le))).tendsto
    rw [zero_zpow _ (sub_ne_zero.mpr hij.ne')] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun _ : F => D i j) (𝓝[≠] 0) (𝓝 0) := by
    have hh := hpow.mul he
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 0 at hs
    unfold P
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    calc
      _ = (s^(w j-w i)*s^(w i)*s^(-w j))*D i j := by ring
      _ = _ := by rw [← zpow_add₀ hs,← zpow_add₀ hs,sub_add_cancel,add_neg_cancel,zpow_zero,one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds hlim

open scoped Classical in
private theorem hcb46p6 : ((∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x=fun j => (A:M) j i}
 ∀ (A B C u : Mˣ) (w z v : Fin n → ℤ),
 Filter.Tendsto (fun s : F =>
   (A:M)*Matrix.diagonal (fun i => s^(w i))*(↑A⁻¹:M)*(u:M)*
   (A:M)*Matrix.diagonal (fun i => s^(-w i))*(↑A⁻¹:M))
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1:M)) →
 (∀ k, fil C v k=Submodule.map (Matrix.mulVecLin (u:M)) (fil B z k)) →
 (∀ k, fil (u*A) w k=fil A w k) ∧ (∀ k, fil (u*B) z k=fil C v k))) := by
  classical
  intro F _ n M fil A B C u w z v hlim hfil
  have hmap (Y:Mˣ) (y:Fin n → ℤ) (k:ℤ) :
      fil (u*Y) y k = Submodule.map (Matrix.mulVecLin (u:M)) (fil Y y k) := by
    unfold fil
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨fun j => (Y:M) j i,⟨i,hi,rfl⟩,rfl⟩
    · rintro ⟨p,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,rfl⟩
  refine ⟨?_,fun k => (hmap B z k).trans (hfil k).symm⟩
  intro k
  have hf : Function.Injective (Matrix.mulVecLin (u:M)) :=
    Matrix.mulVec_injective_of_isUnit u.isUnit
  apply Submodule.eq_of_le_of_finrank_eq
  · have hz := hc46zero A u w hlim
    let D : Matrix (Fin n) (Fin n) F := (A⁻¹).val*u.val*A.val
    have he : (u*A).val = A.val * D := by
      unfold D
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,A.mul_inv,Matrix.one_mul]
      rfl
    refine Submodule.span_le.mpr ?_
    rintro x ⟨j,hj,rfl⟩
    have hex : (fun i => (u*A).val i j) =
        ∑ l, D l j • (fun i => A.val i l) := by
      funext i
      rw [he,Matrix.mul_apply]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [hex]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : k ≤ w l
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,hl,rfl⟩)
    · have hzero : D l j = 0 := hz l j ((lt_of_not_ge hl).trans_le hj)
      rw [hzero,zero_smul]
      exact Submodule.zero_mem _
  · rw [hmap]
    exact (Submodule.equivMapOfInjective _ hf _).finrank_eq.symm
end

section
open scoped Classical in
private theorem hcb46p7 : ((∀ (n : ℕ) (a b : Fin n → ℤ),
 ∃ m : ℤ, ∀ i j, a i+m*b i=a j+m*b j ↔ a i=a j ∧ b i=b j)) := by
  classical
  intro n a b
  obtain ⟨l,hl⟩ := Finite.bddAbove_range (fun ij : Fin n × Fin n => |a ij.2 - a ij.1|)
  let m := |l| + 1
  have hm : 0 < m := by unfold m;positivity
  refine ⟨m,fun i j => ⟨?_,?_⟩⟩
  · intro h
    have he : a j - a i = m * (b i - b j) := by linarith
    have hb : b i = b j := by
      by_contra hn
      have hh : |a j - a i| ≤ l := hl (Set.mem_range_self (i,j))
      rw [he,abs_mul,abs_of_pos hm] at hh
      have : m ≤ m * |b i-b j| :=
        le_mul_of_one_le_right hm.le (Int.one_le_abs (sub_ne_zero.mpr hn))
      unfold m at *
      linarith [le_abs_self l]
    exact ⟨by simpa [hb] using h,hb⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
end

section
section
open Matrix
namespace FW
variable {F : Type*} [Field F] {n : ℕ}
theorem sep [Infinite F] (a b : ℤ) (h : ∀ s : Fˣ, (s:F)^a = (s:F)^b) : a = b := by
  let k : ℤ := |a| + |b| + 1
  have hA : 0 < a + k := by unfold k;linarith [neg_le_abs a,abs_nonneg b]
  have hB : 0 < b + k := by unfold k;linarith [neg_le_abs b,abs_nonneg a]
  have he : (Polynomial.X : Polynomial F)^(a+k).toNat =
      Polynomial.X^(b+k).toNat := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_X]
    by_cases hx : x=0
    · rw [hx,zero_pow (by omega),zero_pow (by omega)]
    rw [← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg hA.le,
      Int.toNat_of_nonneg hB.le,zpow_add₀ hx a k,zpow_add₀ hx b k]
    exact congrArg (fun t => t*x^k) (h (Units.mk0 x hx))
  have := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X_pow] at this
  omega

noncomputable def twist (A : (Matrix (Fin n) (Fin n) F)ˣ) (v : Fin n → F) :=
    A.val * diagonal v * A.inv
theorem twist_mul (A : (Matrix (Fin n) (Fin n) F)ˣ) (v w : Fin n → F) :
    twist A v * twist A w = twist A (fun i => v i*w i) := by
  unfold twist
  simp only [mul_assoc,← mul_assoc A.inv A.val, A.inv_val,one_mul,
    ← mul_assoc (diagonal v) (diagonal w), diagonal_mul_diagonal]

theorem twistComm [Infinite F] (A : (Matrix (Fin n) (Fin n) F)ˣ)
    (a : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) F)
    (hc : ∀ s : Fˣ, Y * twist A (fun i => (s:F)^(a i)) =
      twist A (fun i => (s:F)^(a i)) * Y)
    (w : Fin n → F) (hw : ∀ i j, a i = a j → w i = w j) :
    Y * twist A w = twist A w * Y := by
  let B := A.inv * Y * A.val
  have he (s : Fˣ) :
      B * diagonal (fun i => (s:F)^(a i)) = diagonal (fun i => (s:F)^(a i)) * B := by
    have hh := congrArg (fun X => A.inv * X * A.val) (hc s)
    simp only [twist, mul_assoc, ← mul_assoc A.inv A.val, A.inv_val, one_mul,mul_one] at hh
    simpa only [B, mul_assoc] using hh
  have hb : B * diagonal w = diagonal w * B := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases hij : B i j = 0
    · rw [hij,zero_mul,mul_zero]
    have ha : a i = a j := by
      apply sep (F:=F)
      intro s
      have hh := congrArg (fun X => X i j) (he s)
      simp only [mul_diagonal,diagonal_mul] at hh
      exact mul_left_cancel₀ hij (hh.trans (mul_comm _ _)).symm
    rw [hw i j ha,mul_comm]
  have h' := congrArg (fun X => A.val * X * A.inv) hb
  simp only [B,twist,mul_assoc,← mul_assoc A.val A.inv,A.val_inv,one_mul,mul_one] at h' ⊢
  exact h'
end FW
end

section
open Matrix
namespace FW
theorem chooseBasis {F : Type*} [Field F] {n : ℕ}
    (D E : Fˣ → Matrix (Fin n) (Fin n) F)
    (hs : Submodule.span F {v : Fin n → F | ∃ a b : ℤ, ∀ s : Fˣ,
      (D s).mulVec v = (s:F)^a • v ∧ (E s).mulVec v = (s:F)^b • v} = ⊤) :
    ∃ (C : (Matrix (Fin n) (Fin n) F)ˣ) (a b : Fin n → ℤ),
      ∀ s : Fˣ, D s = (C.val * diagonal (fun i => (s:F)^(a i))) * (C⁻¹).val ∧
        E s = (C.val * diagonal (fun i => (s:F)^(b i))) * (C⁻¹).val := by
  classical
  let S := {v : Fin n → F | ∃ a b : ℤ, ∀ s : Fˣ,
      (D s).mulVec v = (s:F)^a • v ∧ (E s).mulVec v = (s:F)^b • v}
  let f : S → Fin n → F := Subtype.val
  have hr : Set.range f = S := by ext y; exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  obtain ⟨κ,u,_,hspan,hi⟩ := exists_linearIndependent' F f
  have : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hi,hspan,hr]
    change Submodule.span F S = ⊤ at hs
    rw [hs]
    simp
  let e := (Fintype.equivFinOfCardEq hκ).symm
  let M : Matrix (Fin n) (Fin n) F := fun i j => (u (e j)).val i
  have hl : LinearIndependent F M.col := hi.comp e e.injective
  obtain ⟨C,hC⟩ := Matrix.linearIndependent_col_iff_isUnit.mp hl
  choose a b hab using fun j => (u (e j)).property
  refine ⟨C,a,b,fun s => ?_⟩
  have he (A:Matrix (Fin n) (Fin n) F) (w:Fin n→ℤ)
      (hw:∀ j, A.mulVec (u (e j)).val = (s:F)^(w j) • (u (e j)).val) :
      A = (C.val * diagonal (fun i => (s:F)^(w i))) * (C⁻¹).val := by
    have hm : A * C.val = C.val * diagonal (fun i => (s:F)^(w i)) := by
      rw [hC]
      ext i j
      rw [Matrix.mul_diagonal,mul_comm]
      exact congrFun (hw j) i
    rw [← hm,Matrix.mul_assoc,C.mul_inv,Matrix.mul_one]
  exact ⟨he _ _ fun j => (hab j s).1, he _ _ fun j => (hab j s).2⟩
end FW
end

section
open Matrix
namespace FW
variable {F : Type*} [Field F] {n : ℕ}
noncomputable def proj (A : (Matrix (Fin n) (Fin n) F)ˣ) (a : Fin n → ℤ) (k : ℤ) :=
  twist A (fun i => if a i = k then 1 else 0)
noncomputable def co (A : (Matrix (Fin n) (Fin n) F)ˣ) (a : Fin n → ℤ) (s : Fˣ) :=
  twist A (fun i => (s:F)^(a i))
theorem proj_id (A : (Matrix (Fin n) (Fin n) F)ˣ) (a : Fin n → ℤ) (y : Fin n → F) :
    (∑ k ∈ Finset.univ.image a, (proj A a k).mulVec y) = y := by
  have he : (∑ k ∈ Finset.univ.image a, diagonal (fun i => if a i = k then (1:F) else 0)) = 1 := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [← Matrix.sum_mulVec]
  unfold proj twist
  rw [← Finset.sum_mul,← Finset.mul_sum,he,mul_one,A.val_inv,one_mulVec]

theorem eigen (A : (Matrix (Fin n) (Fin n) F)ˣ) (a : Fin n → ℤ) (k : ℤ)
    (s : Fˣ) (y : Fin n → F) :
    (co A a s).mulVec ((proj A a k).mulVec y) = (s:F)^k • (proj A a k).mulVec y := by
  rw [Matrix.mulVec_mulVec,co,proj,twist_mul]
  have he : diagonal (fun i => (s:F)^a i * (if a i=k then (1:F) else 0)) =
      (s:F)^k • diagonal (fun i => if a i=k then (1:F) else 0) := by
    ext i j
    by_cases hij : i=j
    · subst j;by_cases h : a i=k <;> simp [h]
    · simp [hij]
  unfold twist
  rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mulVec]

theorem both [Infinite F] (D E : Fˣ → Matrix (Fin n) (Fin n) F)
    (A B : (Matrix (Fin n) (Fin n) F)ˣ) (a b : Fin n → ℤ)
    (hA : ∀ s, D s = co A a s) (hB : ∀ s, E s = co B b s)
    (hc : ∀ s t, D s * E t = E t * D s) :
    ∃ (C : (Matrix (Fin n) (Fin n) F)ˣ) (z w : Fin n → ℤ),
      ∀ s : Fˣ, D s = co C z s ∧ E s = co C w s := by
  apply chooseBasis
  apply top_unique
  intro x _
  rw [← proj_id B b x]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [← proj_id A a ((proj B b l).mulVec x)]
  refine Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.subset_span ?_
  refine ⟨k,l,fun s => ⟨?_,?_⟩⟩
  · rw [hA];exact eigen _ _ _ _ _
  · have hcom : E s * proj A a k = proj A a k * E s := by
      refine twistComm A a (E s) (fun t => ?_) _ (fun i j hij => ?_)
      · rw [← co,← hA,hc]
      · rw [hij]
    rw [mulVec_mulVec,hcom,← mulVec_mulVec,hB,eigen,mulVec_smul]
end FW
end

section
open FW
set_option maxHeartbeats 1100000 in

open scoped Classical in
private theorem hcb46p8 : ((∀ (F G : Type*) [Field F] [Infinite F] [Group G] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 ∀ (ρ : G →* Mˣ) (S : Subgroup G), Function.Injective ρ →
 let split := fun c : Fˣ →* G => ∃ (A : Mˣ) (w : Fin n → ℤ),
   ∀ s, (ρ (c s) : M)=(A : M)*Matrix.diagonal (fun i => (s:F)^(w i))*(↑A⁻¹:M)
 (∀ s ∈ S, ∀ t ∈ S, s*t=t*s) →
 (∀ c, split c → ∃ g : G, ∀ s, g*c s*g⁻¹ ∈ S) →
 (∀ c, split c → (∀ g ∈ S, ∀ s, g*c s=c s*g) → ∀ s, c s ∈ S) →
 ∀ (d e : Fˣ →* G), split d → split e →
 (∀ s t, d s*e t=e t*d s) →
 ∃ g : G, ∀ s, g*d s*g⁻¹ ∈ S ∧ g*e s*g⁻¹ ∈ S)) := by
  classical
  intro F G _ _ _ n M ρ S hi split hs he hm d e hd he' hde
  obtain ⟨A,u,hA⟩ := hd
  obtain ⟨B,v,hB⟩ := he'
  let D := fun t => (ρ (d t)).val
  let E := fun t => (ρ (e t)).val
  have hcomm (s t) : D s * E t = E t * D s := by
    unfold D E
    rw [← Units.val_mul,← Units.val_mul,← map_mul,← map_mul,hde]
  obtain ⟨C,a,b,hC⟩ := FW.both D E A B u v hA hB hcomm
  obtain ⟨m,hm'⟩ := hcb46p7 n a b
  let w := fun i => a i + m*b i
  let c : Fˣ →* G :=
    { toFun := fun s => d s * e (s^m)
      map_one' := by simp
      map_mul' := by
        intro s t
        rw [map_mul,mul_zpow,map_mul]
        simp only [mul_assoc,← mul_assoc (d t) (e (s^m)),hde t (s^m)] }
  have hcc (s : Fˣ) : (ρ (c s)).val = co C w s := by
    change (ρ (d s*e (s^m))).val = _
    rw [map_mul,Units.val_mul]
    change D s * E (s^m) = _
    rw [(hC s).1,(hC (s^m)).2]
    unfold co
    rw [twist_mul]
    apply congrArg (twist C)
    funext i
    unfold w; rw [Units.val_zpow_eq_zpow_val,zpow_add₀ s.ne_zero,zpow_mul]
  obtain ⟨g,hg⟩ := he c ⟨C,w,hcc⟩
  have hres (f : Fˣ →* G) (z : Fin n → ℤ)
      (hf : ∀ t, (ρ (f t)).val = co C z t)
      (hz : ∀ i j, w i = w j → z i = z j) :
      ∀ t, g*f t*g⁻¹ ∈ S := by
    let f' := (MulAut.conj g).toMonoidHom.comp f
    have sf : split f' := by
      refine ⟨ρ g*C,z,?_⟩
      intro t
      change (ρ (g*f t*g⁻¹)).val = _
      rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,hf, mul_inv_rev,
        Units.val_mul,Units.val_mul]
      simp only [co,twist,mul_assoc]
      rfl
    apply hm f' sf
    intro h hh t
    let k := g⁻¹*h*g
    have hkc (s : Fˣ) : k*c s=c s*k := by
      have h0 := hs h hh _ (hg s)
      calc
        _ = g⁻¹ * (h * (g*c s*g⁻¹)) * g := by unfold k;group
        _ = g⁻¹ * ((g*c s*g⁻¹) * h) * g := by rw [h0]
        _ = _ := by unfold k;group
    have hρ (s : Fˣ) :
        (ρ k).val * co C w s = co C w s * (ρ k).val := by
      rw [← hcc,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul,hkc]
    have hkf : k*f t=f t*k := by
      apply hi
      apply Units.ext
      rw [map_mul ρ k (f t),map_mul ρ (f t) k,Units.val_mul,Units.val_mul,hf]
      exact FW.twistComm C w (ρ k).val hρ (fun i => (t:F)^(z i))
        (fun i j hij => by rw [hz i j hij])
    change h*(g*f t*g⁻¹)=g*f t*g⁻¹*h
    calc
      _ = g * (k*f t) * g⁻¹ := by unfold k;group
      _ = g * (f t*k) * g⁻¹ := by rw [hkf]
      _ = _ := by unfold k;group
  exact ⟨g,fun t =>
    ⟨hres d a (fun s => (hC s).1) (fun i j hij => ((hm' i j).mp hij).1) t,
     hres e b (fun s => (hC s).2) (fun i j hij => ((hm' i j).mp hij).2) t⟩⟩
end
end

theorem Conjectures.EdgePublic.HcRationalWeightedFlagsSplit : (by
  classical
  exact ((∀ (F : Type*) [Field F] (b : ℤ) (c : ℤ →₀ F),
 (∀ i j : ℤ, (if i=j then c i else 0) =
   (if j=0 then c i else 0)+(if i=b then c j else 0)) →
 ∃ a : F, ∀ i, c i=(if i=0 then a else 0)-(if i=b then a else 0)) ∧
(∀ (F L : Type*) [Field F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] [Fintype (L ≃ₐ[F] L)],
 ∃ a : L, (∑ σ : L ≃ₐ[F] L, σ a)=1 ∧
 ∀ (n : ℕ) (c : (L ≃ₐ[F] L) → Fin n → L),
 (∀ σ τ j, c (σ*τ) j=c σ j+σ (c τ j)) →
 let v := fun j => ∑ σ : L ≃ₐ[F] L, σ a*c σ j
 ∀ σ j, c σ j=v j-σ (v j)) ∧
(∀ (F U : Type*) [Field F] [Infinite F] [Group U]
 (σ : Fˣ →* MulAut U) (r : ℕ) (N : ℕ → Subgroup U)
 (dim : Fin r → ℕ) (q : (j : Fin r) → U → Fin (dim j) → F)
 (b : (j : Fin r) → Fin (dim j) → ℤ),
 N 0=⊤ → N r=⊥ → Antitone N →
 (∀ j s u, u ∈ N j → σ s u ∈ N j) →
 (∀ (j : Fin r) u v, u ∈ N j.val → v ∈ N j.val → q j (u*v)=q j u+q j v) →
 (∀ (j : Fin r) u, u ∈ N j.val → (q j u=0 ↔ u ∈ N (j.val+1))) →
 (∀ (j : Fin r) v, ∃ u ∈ N j.val, q j u=v) →
 (∀ (j : Fin r) s u, u ∈ N j.val → ∀ i,
   q j (σ s u) i=(s : F)^(b j i)*q j u i) →
 ∀ c : Fˣ → U,
 (∀ s t, c (s*t)=c s*σ s (c t)) →
 (∀ (v : U) (j : Fin r),
   (∀ s, v*c s*σ s v⁻¹ ∈ N j.val) →
   ∀ i, ∃ p : ℤ →₀ F, ∀ s : Fˣ,
     q j (v*c s*σ s v⁻¹) i=p.sum (fun k a => a*(s : F)^k)) →
 ∃ v : U, (∀ s, v*c s*σ s v⁻¹=1) ∧
 ∀ (G : Type*) [Group G] (ι : U →* G) (d d0 e : Fˣ →* G),
 (∀ s, d s=ι (c s)*d0 s) →
 (∀ s u, ι (σ s u)=d0 s*ι u*(d0 s)⁻¹) →
 (∀ s t, d0 s*e t=e t*d0 s) →
 ∀ s t, d s*((ι v)⁻¹*e t*ι v)=((ι v)⁻¹*e t*ι v)*d s) ∧
(∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
 (w : Fin n → ℤ) (v : Fin n → F), v ≠ 0 →
 ∃ k : ℤ, (∃ i, v i ≠ 0 ∧ w i=k) ∧
 (∀ i, v i ≠ 0 → k ≤ w i) ∧
 let z := fun i => if w i=k then v i else 0
 z ≠ 0 ∧
 Filter.Tendsto (fun s : F => fun i => s^(w i-k)*v i)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds z) ∧
 ∀ C : Set (Fin n → F),
 IsClosed {x : {x : Fin n → F // x ≠ 0} | x.val ∈ C} →
 (∀ s : F, s ≠ 0 → (fun i => s^(w i-k)*v i) ∈ C) → z ∈ C) ∧
(∀ (F G X : Type*) [NontriviallyNormedField F] [DecidableEq F] [Group G]
 [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X]
 [MulAction G X] [ContinuousSMul G X]
 (d : Fˣ →* G) (z y : X),
 (∀ x : X, IsOpen (Set.range (fun g : G => g • x))) →
 Filter.Tendsto (fun s : F => if h : s=0 then y else d (Units.mk0 s h) • z)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds y) →
 (∃ g : G, g • z=y) ∧ (∀ t, d t • y=y)) ∧
(∀ (F G X : Type*) [NontriviallyNormedField F] [DecidableEq F] [Group G]
 [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
 [MulAction G X] [ContinuousSMul G X]
 (d e : Fˣ →* G) (y z : X) (U : Subgroup G) (O : Set X),
 IsOpen O → y ∈ O →
 (∀ s t, d s*e t=e t*d s) → (∀ s, d s • y=y) →
 (∀ s x, x ∈ O ↔ d s • x ∈ O) →
 (∀ s u, u ∈ U → d s*u*(d s)⁻¹ ∈ U) →
 ∀ chart : U ≃ₜ O,
 (∀ u, (chart u).val=u.val • y) →
 Filter.Tendsto
   (fun s : F => if h : s=0 then y else d (Units.mk0 s h) • z)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds y) →
 ∃ u ∈ U, z=u • y ∧ (∀ v ∈ U, z=v • y → v=u) ∧
 Filter.Tendsto
   (fun s : F => if h : s=0 then (1:G) else
     d (Units.mk0 s h)*u*(d (Units.mk0 s h))⁻¹)
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1:G)) ∧
 ∀ s t, (u*d s*u⁻¹)*(u*e t*u⁻¹)=(u*e t*u⁻¹)*(u*d s*u⁻¹)) ∧
(∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x=fun j => (A:M) j i}
 ∀ (A B C u : Mˣ) (w z v : Fin n → ℤ),
 Filter.Tendsto (fun s : F =>
   (A:M)*Matrix.diagonal (fun i => s^(w i))*(↑A⁻¹:M)*(u:M)*
   (A:M)*Matrix.diagonal (fun i => s^(-w i))*(↑A⁻¹:M))
   (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1:M)) →
 (∀ k, fil C v k=Submodule.map (Matrix.mulVecLin (u:M)) (fil B z k)) →
 (∀ k, fil (u*A) w k=fil A w k) ∧ (∀ k, fil (u*B) z k=fil C v k)) ∧
(∀ (n : ℕ) (a b : Fin n → ℤ),
 ∃ m : ℤ, ∀ i j, a i+m*b i=a j+m*b j ↔ a i=a j ∧ b i=b j) ∧
(∀ (F G : Type*) [Field F] [Infinite F] [Group G] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 ∀ (ρ : G →* Mˣ) (S : Subgroup G), Function.Injective ρ →
 let split := fun c : Fˣ →* G => ∃ (A : Mˣ) (w : Fin n → ℤ),
   ∀ s, (ρ (c s) : M)=(A : M)*Matrix.diagonal (fun i => (s:F)^(w i))*(↑A⁻¹:M)
 (∀ s ∈ S, ∀ t ∈ S, s*t=t*s) →
 (∀ c, split c → ∃ g : G, ∀ s, g*c s*g⁻¹ ∈ S) →
 (∀ c, split c → (∀ g ∈ S, ∀ s, g*c s=c s*g) → ∀ s, c s ∈ S) →
 ∀ (d e : Fˣ →* G), split d → split e →
 (∀ s t, d s*e t=e t*d s) →
 ∃ g : G, ∀ s, g*d s*g⁻¹ ∈ S ∧ g*e s*g⁻¹ ∈ S))) := by
  exact ⟨hcb46p0, hcb46p1, hcb46p2, hcb46p3, hcb46p4, hcb46p5, hcb46p6, hcb46p7, hcb46p8⟩
