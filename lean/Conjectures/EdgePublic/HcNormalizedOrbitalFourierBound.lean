import Mathlib

open Set Filter MeasureTheory Topology
namespace Rings
lemma cap {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (p : X → ℝ → Prop) (up : ∀ x a b, a ≤ b → p x a → p x b)
    (localp : ∀ x ∈ K, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ c : ℝ, ∀ y ∈ V ∩ K,p y c) :
    ∃ c : ℝ,∀ x ∈ K,p x c := by
  refine hk.induction_on (p:=fun V => ∃ c : ℝ,∀ x ∈ V,p x c) ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro U V s ⟨c,h⟩
    exact ⟨c,fun y hy => h y (s hy)⟩
  · rintro U V ⟨b,h⟩ ⟨c,k⟩
    exact ⟨max b c, fun y hy => hy.elim
      (fun a => up _ _ _ (le_max_left _ _) (h _ a))
      (fun a => up _ _ _ (le_max_right _ _) (k _ a))⟩
  · intro x hx
    obtain ⟨V,vo,vx,c,h⟩ := localp x hx
    exact ⟨V ∩ K,by rw [inter_comm]; exact inter_mem_nhdsWithin _ (vo.mem_nhds vx),c,h⟩
set_option maxHeartbeats 1200000 in
lemma combine {F E I J : Type} [NontriviallyNormedField F] [Fintype J]
    (D : I → E → F) (φ : I → J → E → ℂ)
    (k : ℕ) (v : Fin k → I) (c : Fin k → J → ℂ)
    (T : Fin k → Set E) (C : ℝ) (cp : 0 < C)
    (bounded : ∀ l,∃ b : ℝ,∀ x ∈ T l,∀ j,D (v l) x ≠ 0 →
      ‖φ (v l) j x‖ * Real.sqrt ‖D (v l) x‖ ≤ b) :
    ∃ b : ℝ,∀ (d : F) (z : ℂ),d ≠ 0 →
      (∃ y : Fin k → E,(∀ l,y l ∈ T l ∧ ‖d‖ ≤ C*‖D (v l) (y l)‖) ∧
        z=∑ l,∑ j,c l j*φ (v l) j (y l)) →
      ‖z‖*Real.sqrt ‖d‖ ≤ b := by
  choose b hb using bounded
  refine ⟨∑ l,∑ j, ‖c l j‖ * Real.sqrt C * b l,?_⟩
  rintro d z nd ⟨y,h,rfl⟩
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun l _ => ?_)
  have ne : D (v l) (y l) ≠ 0 := by
    intro eq
    have r := (h l).2
    rw [eq,norm_zero,mul_zero] at r
    exact (norm_pos_iff.mpr nd).not_ge r
  have s := Real.sqrt_le_sqrt (h l).2
  rw [Real.sqrt_mul cp.le] at s
  refine (mul_le_mul (norm_sum_le _ _) s (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [norm_mul,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hb l _ (h l).1 j ne) (by positivity)
variable {F E : Type} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
lemma lower (π : F) (hp : ‖π‖ < 1) (V : Set E) (vo : IsOpen V) (vz : 0 ∈ V)
    (C : Set E) (hc : IsCompact C) : ∃ N : ℕ,∀ x ∈ C, π^N • x ∈ V := by
  obtain ⟨b,hb⟩ := hc.isBounded.exists_norm_le
  obtain ⟨ε,ep,es⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds vz)
  have lim : Tendsto (fun n : ℕ => ‖π‖^n*b) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const b
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds ep)).exists
  refine ⟨n,fun x hx => es ?_⟩
  rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb x hx) (by positivity)) hn
lemma ann (π : F) (U : Set E) (x : E) (hx : x ∈ U)
    (out : x ∉ ⋂ j : ℕ,(fun z => π^(j:ℤ) • z) '' U) :
    ∃ n : ℕ,∃ y ∈ U \ (fun z => π^(1:ℤ) • z) '' U, x=π^n • y := by
  classical
  let B := fun j : ℕ => (fun z => π^j • z) '' U
  have ne : ∃ j, x ∉ B j := by
    by_contra! w
    exact out (mem_iInter.mpr (fun j => by rw [zpow_natCast]; exact w j))
  have z : x ∈ B 0 := by simp [B,hx]
  let n := Nat.find ne
  have nn : x ∉ B n := Nat.find_spec ne
  have nz : n ≠ 0 := by intro e; exact nn (e.symm ▸ z)
  have a : x ∈ B (n-1) := by
    by_contra h
    have s := Nat.find_min' ne h
    change n ≤ n-1 at s
    omega
  obtain ⟨y,hy,ey⟩ := a
  refine ⟨n-1,y,⟨hy,?_⟩,ey.symm⟩
  rintro ⟨w,hw,e⟩
  apply nn
  refine ⟨w,hw,?_⟩
  rw [← ey,← e,zpow_one]
  dsimp only
  rw [← mul_smul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]

set_option maxHeartbeats 1200000 in
lemma scales {J : Type} (π : F) (q : ℝ) (hq : 1 < q) (hv : ‖π‖=q⁻¹) (hp : π ≠ 0)
    (D : E → F) (φ : J → E → ℂ) (r : ℕ) (m : J → ℕ) (σ : Equiv.Perm J)
    (d : ∀ x,D (π • x)=π^r*D x) (t : ∀ j,2*m j ≤ r ∧ ∀ x,D x≠0 →
      φ j (π • x)=(↑(q^(m j)):ℂ)*φ (σ j) x) :
    let good := fun x (c : ℝ) => ∀ j, ‖φ j x‖ * Real.sqrt ‖D x‖ ≤ c
    (∀ x, D x ≠ 0 → ∀ n : ℕ,D (π^n • x) ≠ 0) ∧
    (∀ x n c, D (π^(n:ℕ) • x) ≠ 0 → good x c → good (π^n • x) c) ∧
    (∀ n : ℕ,∀ c,∃ b,∀ x,D x ≠ 0 → good (π^n • x) c → good x b) := by
  intro good
  have qp : 0 < q := by linarith
  let a := Real.sqrt (‖π‖^r)
  have ap : 0 < a := Real.sqrt_pos.2 (pow_pos (norm_pos_iff.mpr hp) r)
  have k (x : E) (j : J) (h : D x ≠ 0) :
      ‖φ j (π • x)‖ * Real.sqrt ‖D (π • x)‖ =
      (q^m j*a) * (‖φ (σ j) x‖*Real.sqrt ‖D x‖) := by
    rw [(t j).2 x h,d,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (pow_pos qp _),Real.sqrt_mul (by positivity),mul_mul_mul_comm]
  have e (j : J) : q^m j*a ≤ 1 := by
    have b : (q^m j*a)^2 ≤ (1:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ ‖π‖^r),hv,inv_pow,← div_eq_mul_inv,
        one_pow,div_le_iff₀ (by positivity),one_mul,← pow_mul,Nat.mul_comm]
      exact pow_le_pow_right₀ hq.le (t j).1
    nlinarith
  have z (x : E) (h : D x ≠ 0) (n : ℕ) : D (π^n • x) ≠ 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_smul,d]
      exact mul_ne_zero (pow_ne_zero _ hp) ih
  refine ⟨z,?_,?_⟩
  · intro x n c
    induction n with
    | zero => simpa using (fun (_ : D x ≠ 0) (g : good x c) => g)
    | succ n ih =>
      rw [pow_succ',mul_smul]
      intro h w j
      have ne : D (π^n • x) ≠ 0 := by rw [d] at h;exact right_ne_zero_of_mul h
      rw [k _ _ ne]
      exact le_trans (mul_le_of_le_one_left (by positivity) (e j)) (ih ne w _)
  · intro n
    induction n with
    | zero =>
      intro c
      exact ⟨c, fun x _ g => by simpa using g⟩
    | succ n ih =>
      intro c
      obtain ⟨b,hb⟩ := ih (c/a)
      refine ⟨b,?_⟩
      intro x hx g
      rw [pow_succ',mul_smul] at g
      apply hb x hx
      intro j
      have b := g (σ.symm j)
      rw [k _ _ (z x hx _),σ.apply_symm_apply] at b
      apply (le_div_iff₀ ap).mpr
      rw [mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left ap.le (one_le_pow₀ hq.le)) (by positivity)) b
end Rings
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcNormalizedOrbitalFourierBound : (by
  classical
  exact ((∀ (F E:Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
  [NormedSpace F E] [MeasurableSpace E] [BorelSpace E]
  (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
  (Z L:Submodule F E) (μ ν:MeasureTheory.Measure E)
  [ν.IsAddHaarMeasure] (D:E → F) (f:E → ℂ),
  let test:=fun a:E → ℂ => IsLocallyConstant a ∧ HasCompactSupport a
  (∀ x y,ψ (x+y)=ψ x*ψ y) → ψ 0=1 →
  (∀ z∈Z,∀ y∈L,B y z=0) → μ (Lᶜ:Set E)=0 →
  (∀ z∈Z,∀ x,D (x+z)=D x) → Continuous D →
  IsLocallyConstant (fun x:{x:E // D x≠0} => f x.val) →
  (∀ a,test a → ∀ y,MeasureTheory.Integrable (fun x => a x*ψ (B y x)) ν) →
  (∀ a,test a → (∫ x,a x*f x ∂ν)=∫ y,(∫ x,a x*ψ (B y x) ∂ν) ∂μ) →
  (∀ U:Set E,IsOpen U → ∀ x∈U,∃ V:Set E,IsOpen V ∧ IsCompact V ∧ x∈V ∧ V⊆U) →
  ∀ z∈Z,∀ x,D x≠0 → f (x+z)=f x) ∧
 ∀ (F E G I J X:Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [ProperSpace F] [Group G]
 [Fintype J] [TopologicalSpace X]
 (π:F) (q:ℝ) (r:I → ℕ) (m:I → J → ℕ) (σ:I → Equiv.Perm J)
 (ad:I → G → E ≃ₗ[F] E) (P:I → E →ₗ[F] E)
 (D:I → E → F) (φ:I → J → E → ℂ) (s:I → E → E)
 (U K:I → Set E) (Δ:X → F) (θ:X → ℂ),
 let R:=fun i => LinearMap.range (P i)
 let B:=fun i (j:ℤ) => (fun x:E => π^j • x) '' U i
 let A:=fun i => U i\B i 1
 let patch:=fun (d:F) (z:ℂ) (k:ℕ) (v:Fin k → I) (c:Fin k → J → ℂ)
    (T:Fin k → Set E) (C:ℝ) =>
   d≠0 → ∃ y:Fin k → E,(∀ l,y l∈T l ∧ ‖d‖≤C*‖D (v l) (y l)‖) ∧
     z=∑ l,∑ j,c l j*φ (v l) j (y l)
 1<q → ‖π‖=q⁻¹ →
 (∀ i x,P i (P i x)=P i x ∧ D i (P i x)=D i x ∧
   (D i x≠0 → ∀ j,φ i j (P i x)=φ i j x)) →
 (∀ i,r i=0 → ∀ C:Set E,IsCompact C →
   ∃ c:ℝ,∀ x∈C,∀ j,D i x≠0 → ‖φ i j x‖*Real.sqrt ‖D i x‖≤c) →
 (∀ i,0<r i →
   IsCompact (K i) ∧ IsClosed (U i) ∧ U i⊆R i ∧
   (∃ V:Set E,IsOpen V ∧ 0∈V ∧ V∩(R i:Set E)⊆U i) ∧
   (∀ x∈U i,∃ g,ad i g x∈K i ∩ U i) ∧
   (∀ g x,ad i g x∈U i ↔ x∈U i) ∧
   (∀ g x,D i (ad i g x)=D i x ∧ ∀ j,φ i j (ad i g x)=φ i j x) ∧
   B i 1⊆U i ∧ (∃ V:Set E,IsOpen V ∧ B i 1=V∩(R i:Set E)) ∧
   (⋂ j:ℕ,B i j)={x | x∈R i ∧ s i x=0} ∧
   (∀ x∈R i,s i x=0 → D i x=0) ∧
   (∀ x∈R i,P i (s i x)=s i x) ∧
   (∀ x,D i (π • x)=π^(r i)*D i x) ∧
   (∀ j,2*m i j≤r i ∧ ∀ x,D i x≠0 →
     φ i j (π • x)=(↑(q^(m i j)):ℂ)*φ i (σ i j) x) ∧
   ∀ x∈R i,P i (s i x)≠0 → ∀ j,
     ∃ (V:Set E) (k:ℕ) (v:Fin k → I) (c:Fin k → J → ℂ)
       (T:Fin k → Set E) (C:ℝ),
       IsOpen V ∧ x∈V ∧ 0<C ∧ (∀ l,r (v l)<r i ∧ IsCompact (T l)) ∧
       ∀ y∈V∩(R i:Set E),patch (D i y) (φ i j y) k v c T C) →
 (∀ x:X,∃ (V:Set X) (k:ℕ) (v:Fin k → I) (c:Fin k → J → ℂ)
    (T:Fin k → Set E) (C:ℝ),IsOpen V ∧ x∈V ∧ 0<C ∧
    (∀ l,IsCompact (T l)) ∧ ∀ y∈V,patch (Δ y) (θ y) k v c T C) →
 (∀ i,0<r i →
   (∀ x∈A i,s i x≠0 ∧ P i (s i x)≠0 ∧ ∃ g,ad i g x∈K i∩A i) ∧
   IsCompact (K i∩A i) ∧
   (∃ c:ℝ,∀ x∈A i,∀ j,D i x≠0 → ‖φ i j x‖*Real.sqrt ‖D i x‖≤c) ∧
   ∀ C:Set E,IsCompact C → ∃ l:ℤ,∀ x∈C∩(R i:Set E),D i x≠0 →
     ∃ k:ℤ,l≤k ∧ ∃ y∈A i,x=π^k • y) ∧
 (∀ i,∀ C:Set E,IsCompact C → ∃ c:ℝ,∀ x∈C,∀ j,
    D i x≠0 → ‖φ i j x‖*Real.sqrt ‖D i x‖≤c) ∧
 ∀ C:Set X,IsCompact C → ∃ c:ℝ,∀ x∈C,
   Δ x≠0 → ‖θ x‖≤c*‖Δ x‖^(-(1:ℝ)/2))) := by
  classical
  constructor
  · intro F E _ _ _ _ _ B ψ Z L μ ν _ D f test ch zero ortho sup hd dc lc ig form base z hz x hx
    let R := {y : E | D y ≠ 0}
    have ro : IsOpen R := (isClosed_eq dc (continuous_const (y:=(0:F)))).isOpen_compl
    have loc (b : E) (hb : D b ≠ 0) :
        ∃ S : Set E,IsOpen S ∧ b ∈ S ∧ ∀ y ∈ S,f y = f b := by
      refine ⟨_,ro.isOpenMap_subtype_val _ (lc.isOpen_fiber (f b)),?_,?_⟩
      · exact ⟨⟨b,hb⟩,rfl,rfl⟩
      · rintro y ⟨w,hw,rfl⟩; exact hw
    obtain ⟨V,vo,vx,vf⟩ := loc x hx
    obtain ⟨W,wo,wx,wf⟩ := loc (x+z) (by rwa [hd z hz x])
    have wc : IsOpen ((fun y => y+z) ⁻¹' W) := wo.preimage (by fun_prop)
    obtain ⟨A,ao,ac,ax,subA⟩ := base _ (vo.inter wc) x ⟨vx,wx⟩
    let a := A.indicator (fun _ => (1:ℂ))
    let b := fun y => a (y-z)
    have al : IsLocallyConstant a := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      by_cases m : y ∈ A
      · filter_upwards [ao.mem_nhds m] with u hu
        simp [a,m,hu]
      · filter_upwards [ac.isClosed.isOpen_compl.mem_nhds m] with u hu
        simp [a,m,show u ∉ A from hu]
    have ta : test a := by
      refine ⟨al,HasCompactSupport.intro ac ?_⟩
      intro y hy
      exact indicator_of_notMem hy _
    have tb : test b := by
      constructor
      · rw [IsLocallyConstant.iff_eventually_eq]
        intro y
        exact ((continuous_id.sub continuous_const).tendsto y).eventually (al.eventually_eq (y-z))
      · apply HasCompactSupport.intro (ac.image (show Continuous (fun y : E => y+z) by fun_prop))
        intro y hy
        apply indicator_of_notMem
        exact fun h => hy ⟨y-z,h,sub_add_cancel _ _⟩
    have h : (∫ y,b y*f y ∂ν) = (∫ y,a y*f y ∂ν) := by
      rw [form b tb,form a ta]
      refine integral_congr_ae ?_
      have ev : ∀ᵐ y ∂μ,y ∈ L := ae_iff.mpr sup
      filter_upwards [ev] with y hy
      rw [← integral_add_right_eq_self (μ:=ν) (fun w => b w * ψ (B y w)) z]
      simp [b,map_add,ortho z hz y hy]
    have ma : ν.real A ≠ 0 :=
      (ENNReal.toReal_pos (ao.measure_pos ν ⟨x,ax⟩).ne' ac.measure_lt_top.ne).ne'
    have int (g : E → ℂ) (c : ℂ) (h : ∀ y ∈ A,g y=c) :
        (∫ y,a y*g y ∂ν) = ν.real A • c := by
      rw [← integral_indicator_const c ao.measurableSet]
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro y
      by_cases r : y ∈ A
      · simp [a,r,h y r]
      · simp [a,r]
    rw [← integral_add_right_eq_self (μ:=ν) (fun y => b y*f y) z] at h
    simp only [b,add_sub_cancel_right] at h
    rw [int (fun y => f (y+z)) (f (x+z)) (fun y hy => wf _ (subA hy).2),
      int f (f x) (fun y hy => vf _ (subA hy).1)] at h
    exact smul_right_injective ℂ ma h
  intro F E G I J X _ _ _ _ _ _ _ _ π q r m σ ad P D φ s U K Δ θ R B A patch
    hq hv proj base geo endp
  have qp : 0 < q := by linarith
  have hp : π ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne (inv_pos.mpr qp).ne')
  have small : ‖π‖ < 1 := hv.trans_lt (inv_lt_one_of_one_lt₀ hq)
  have structureA (i : I) (hi : 0 < r i) :
      (∀ x ∈ A i,s i x ≠ 0 ∧ P i (s i x) ≠ 0 ∧ ∃ g,ad i g x ∈ K i ∩ A i) ∧
      IsCompact (K i ∩ A i) ∧
      ∀ C : Set E,IsCompact C → ∃ l : ℤ,∀ x ∈ C ∩ (R i:Set E),D i x ≠ 0 →
        ∃ k : ℤ,l ≤ k ∧ ∃ y ∈ A i,x=π^k • y := by
    obtain ⟨kc,uc,sub,⟨V,vo,vz,vs⟩,move,inv,res,bu,⟨W,wo,we⟩,zero,ds,ps,hd,hφ,lo⟩ := geo i hi
    refine ⟨?_,?_,?_⟩
    · intro x hx
      have xr := sub hx.1
      have sn : s i x ≠ 0 := by
        intro h
        have e : x ∈ ⋂ j:ℕ,B i j := by rw [zero];exact ⟨xr,h⟩
        exact hx.2 (mem_iInter.mp e 1)
      obtain ⟨g,hk,hu⟩ := move x hx.1
      refine ⟨sn,by rwa [ps x xr],g,hk,hu,?_⟩
      rintro ⟨y,hy,he⟩
      apply hx.2
      refine ⟨(ad i g).symm y,(inv g _).mp (by simpa),?_⟩
      apply (ad i g).injective
      rw [map_smul,(ad i g).apply_symm_apply]
      exact he
    · have e : K i ∩ A i = (K i ∩ U i) ∩ Wᶜ := by
        ext x
        change x ∈ K i ∧ x ∈ U i ∧ x ∉ B i 1 ↔ (x ∈ K i ∧ x ∈ U i) ∧ x ∉ W
        rw [we]
        exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun e => h.2.2 ⟨e,sub h.2.1⟩⟩,
          fun h => ⟨h.1.1,h.1.2,fun e => h.2 e.1⟩⟩
      rw [e]
      exact (kc.inter_right uc).inter_right wo.isClosed_compl
    · intro C hc
      obtain ⟨n,hn⟩ := Rings.lower π small V vo vz C hc
      obtain ⟨nz,_,_⟩ := Rings.scales π q hq hv hp (D i) (φ i) _ _ _ hd hφ
      refine ⟨-(n:ℤ),?_⟩
      intro x hx ne
      have u : π^n • x ∈ U i := vs ⟨hn _ hx.1,(R i).smul_mem _ hx.2⟩
      have f : π^n • x ∉ ⋂ j : ℕ,B i j := by
        rw [zero]
        exact fun h => nz x ne n (ds _ h.1 h.2)
      obtain ⟨k,y,hy,he⟩ := Rings.ann π _ _ u f
      refine ⟨(k:ℤ)-n,by omega,y,hy,?_⟩
      rw [zpow_sub₀ hp,zpow_natCast,zpow_natCast,div_eq_inv_mul,mul_smul,← he,inv_smul_smul₀ (pow_ne_zero _ hp)]
  let limit := fun (i : I) (C : Set E) =>
    ∃ b : ℝ,∀ x ∈ C,∀ j,D i x ≠ 0 → ‖φ i j x‖ * Real.sqrt ‖D i x‖ ≤ b
  have all (n : ℕ) : ∀ i,r i ≤ n →
      (∀ C : Set E,IsCompact C → limit i C) ∧ (0 < r i → limit i (A i)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i le
      rcases Nat.eq_zero_or_pos (r i) with hi|hi
      · exact ⟨base i hi,fun h => False.elim (h.ne' hi)⟩
      obtain ⟨kc,uc,sub,⟨V,vo,vz,vs⟩,move,inv,res,bu,openB,zero,ds,ps,hd,hφ,lo⟩ := geo i hi
      obtain ⟨str,cc,_⟩ := structureA i hi
      have single (j : J) :
          ∃ b : ℝ,∀ x ∈ K i ∩ A i, D i x ≠ 0 → ‖φ i j x‖*Real.sqrt ‖D i x‖ ≤ b := by
        apply Rings.cap cc (fun x b => D i x ≠ 0 → ‖φ i j x‖ * Real.sqrt ‖D i x‖ ≤ b)
        · exact fun _ _ _ w h ne => (h ne).trans w
        intro x hx
        obtain ⟨W,k,v,c,T,C,wo,wx,cp,tl,pt⟩ := lo x (sub hx.2.1) (str x hx.2).2.1 j
        obtain ⟨b,bh⟩ := Rings.combine D φ k v c T C cp fun l =>
          (ih _ (lt_of_lt_of_le (tl l).1 le) (v l) le_rfl).1 (T l) (tl l).2
        exact ⟨W,wo,wx,b,fun y hy ne => bh _ _ ne (pt y ⟨hy.1,sub hy.2.2.1⟩ ne)⟩
      choose b hb using single
      obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
      have annB (x) (hx : x ∈ A i) (j) (ne : D i x ≠ 0) :
          ‖φ i j x‖ * Real.sqrt ‖D i x‖ ≤ M := by
        obtain ⟨g,hg⟩ := (str x hx).2.2
        have z := hb j _ hg (by rwa [(res g x).1])
        rw [(res g x).1,(res g x).2] at z
        exact z.trans (hM (mem_range_self j))
      refine ⟨?_,fun _ => ⟨M,annB⟩⟩
      intro C hc
      obtain ⟨nz,shrink,undo⟩ := Rings.scales π q hq hv hp (D i) (φ i) _ _ _ hd hφ
      have upper (x : E) (h : x ∈ U i) (ne : D i x ≠ 0) :
          ∀ j, ‖φ i j x‖ * Real.sqrt ‖D i x‖ ≤ M := by
        have f : x ∉ ⋂ j : ℕ,B i j := by
          rw [zero];exact fun q => ne (ds _ q.1 q.2)
        obtain ⟨k,y,hy,rfl⟩ := Rings.ann π _ _ h f
        have rev (n : ℕ) : D i (π^n • y) ≠ 0 → D i y ≠ 0 := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ',mul_smul,hd]
            exact fun g => ih (right_ne_zero_of_mul g)
        exact shrink y k M ne (fun j => annB y hy j (rev k ne))
      obtain ⟨n,hn⟩ := Rings.lower π small V vo vz _ (hc.image (P i).continuous_of_finiteDimensional)
      obtain ⟨w,un⟩ := undo n M
      refine ⟨w,?_⟩
      intro x hx j ne
      have pn := (proj i x).2.1.trans_ne ne
      have mem : π^n • P i x ∈ U i := vs
        ⟨hn _ ⟨x,hx,rfl⟩,(R i).smul_mem _ ⟨x,rfl⟩⟩
      have g := un (P i x) pn (upper _ mem (nz _ pn n)) j
      rwa [(proj i x).2.1,(proj i x).2.2 ne] at g
  have win (i) := all (r i) i le_rfl
  refine ⟨?_,fun i => (win i).1,?_⟩
  · intro i hi
    obtain ⟨u,v,w⟩ := structureA i hi
    exact ⟨u,v,(win i).2 hi,w⟩
  · intro C hc
    apply Rings.cap hc (fun x b => Δ x ≠ 0 → ‖θ x‖ ≤ b*‖Δ x‖^(-(1:ℝ)/2))
    · exact fun x a b h e ne => (e ne).trans (mul_le_mul_of_nonneg_right h (by positivity))
    intro x hx
    obtain ⟨V,k,v,c,T,B,vo,vx,bp,tc,pt⟩ := endp x
    obtain ⟨b,bh⟩ := Rings.combine D φ k v c T B bp fun l => (win _).1 _ (tc l)
    refine ⟨V,vo,vx,b,?_⟩
    intro y hy ne
    have e := bh _ _ ne (pt y hy.1 ne)
    have pos := norm_pos_iff.mpr ne
    rw [neg_div,Real.rpow_neg pos.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr pos)).mpr e

