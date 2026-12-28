import Mathlib

namespace EH46
open MeasureTheory Filter Topology
def chord (k : ℤ) (x : ℝ) := (2*k+1)*x-k*(k+1)
lemma support (k : ℤ) (x : ℝ) : chord k x ≤ chord ⌊x⌋ x := by
  let l := ⌊x⌋
  have h : 0 ≤ ((l:ℝ)-k)*(2*x-l-k-1) := by
    rcases le_or_gt l k with h|h
    · rcases h.eq_or_lt with h|h
      · simp [h]
      have hk : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      have hx : x < (l:ℝ)+1 := Int.lt_floor_add_one x
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hk : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      have hx : (l:ℝ) ≤ x := Int.floor_le _
      exact mul_nonneg (by linarith) (by linarith)
  change chord k x ≤ chord l x
  unfold chord
  linarith
lemma descend (x y : ℝ) (h : x*(x-y)<0) : chord ⌊x⌋ x < chord ⌊y⌋ y := by
  apply lt_of_lt_of_le _ (support ⌊x⌋ y)
  unfold chord
  apply sub_lt_sub_right
  rcases mul_neg_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hn : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx.le
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  · have hn : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa)
    have hn' : (⌊x⌋:ℝ) ≤ -1 := by exact_mod_cast (show ⌊x⌋ ≤ -1 by omega)
    exact mul_lt_mul_of_neg_left (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma part1 : (by
  classical
  exact (∀ (d r D:ℕ),0<D→
let X:=Fin d→ℝ
∀ (α:Fin r→X→ₗ[ℝ] ℝ) (Y0 lam dir:X),
let Y:=Y0-lam
let φ:=fun z:ℝ=>
let k:ℤ:=Int.floor ((D:ℝ)*z)
let a:=(D:ℝ)*z-(k:ℝ)
((1-a)*(k:ℝ)^2+a*((k:ℝ)+1)^2)/(D:ℝ)^2
let h:=fun x:X=> ∑ j,φ (α j x)
(∃ j,α j dir ≠ 0)→
(∀ j,α j dir ≠ 0→
0<α j lam*α j dir∧abs (α j Y0)<abs (α j lam))→
∀ face:ℝ→Finset X,
(∀ t:ℝ,0<t→t≤1→∃ c:X→ℝ,
(∀ Z∈face t,0≤c Z)∧(face t).sum c=1∧
h (Y+t • dir)=(face t).sum (fun Z=> c Z*h Z))→
(∀ j,α j dir ≠ 0→α j Y*α j dir<0)∧
∃ e:ℝ,0<e∧e≤1∧∀ t:ℝ,0<t→t≤e→
h (Y+t • dir)<h Y∧∃ Z∈face t,h Z<h Y)) := by
  classical
  intro d r D hD X α Y0 lam dir Y φ h hex hdir face hf
  have neg (j) (hj : α j dir ≠ 0) : α j Y * α j dir < 0 := by
    obtain ⟨hp,ha⟩ := hdir j hj
    unfold Y
    rw [map_sub]
    rcases mul_pos_iff.mp hp with ⟨hl,hd⟩|⟨hl,hd⟩
    · rw [abs_of_pos hl,abs_lt] at ha
      exact mul_neg_of_neg_of_pos (by linarith) hd
    · rw [abs_of_neg hl,abs_lt] at ha
      exact mul_neg_of_pos_of_neg (by linarith) hd
  refine ⟨neg,?_⟩
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, α j dir ≠ 0 → (α j Y + t * α j dir)*α j dir < 0 := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : α j dir = 0
    · simp [hj]
    have hc : Continuous (fun t : ℝ => (α j Y + t * α j dir)*α j dir) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show
      (α j Y + 0 * α j dir)*α j dir < 0 by simpa using neg j hj))] with t ht
    exact fun _ => ht
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min 1 (δ/2),by positivity,min_le_left _ _,?_⟩
  intro t ht he
  obtain ⟨ht1,ht2⟩ := le_min_iff.mp he
  have hh := hball (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; linarith)
  have eq (x : ℝ) : φ x = chord ⌊(D:ℝ)*x⌋ (D*x) / (D:ℝ)^2 := by
    unfold φ chord
    ring
  have strict (j) (hj : α j dir ≠ 0) : φ (α j (Y+t • dir)) < φ (α j Y) := by
    rw [map_add,map_smul,smul_eq_mul,eq,eq]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply descend
    convert mul_neg_of_pos_of_neg (show 0 < (D:ℝ)^2*t by positivity) (hh j hj) using 1
    ring
  have drop : h (Y+t • dir) < h Y := by
    obtain ⟨j,hj⟩ := hex
    apply Finset.sum_lt_sum _ ⟨j,Finset.mem_univ _,strict j hj⟩
    intro i _
    by_cases hi : α i dir = 0
    · simp [hi]
    exact (strict i hi).le
  refine ⟨drop,?_⟩
  obtain ⟨c,hc,hs,heq⟩ := hf t ht ht1
  by_contra! bad
  apply drop.not_ge
  rw [heq]
  calc
    _ = (face t).sum (fun z => c z * h Y) := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (bad z hz) (hc z hz)
lemma rightHaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (m : Measure G) [m.IsHaarMeasure] [IsProbabilityMeasure m] : m.IsMulRightInvariant := by
  constructor
  intro g
  let : IsProbabilityMeasure (Measure.map (· * g) m) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]; simp⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
lemma enlarge {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (c : N ≃ₜ* N) (U : OpenSubgroup N)
    (hu : IsCompact (U : Set N)) (hs : ∀ u ∈ U, c u ∈ U)
    (he : ∀ x : N, ∃ k : ℕ, (c^[k]) x ∈ U)
    (C : Set N) (hc : IsCompact C) :
    ∃ K : OpenSubgroup N, IsCompact (K : Set N) ∧ C ⊆ (K : Set N) := by
  let S := fun k : ℕ => (c^[k]) ⁻¹' (U : Set N)
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k x hx
    change c^[k+1] x ∈ U
    rw [Function.iterate_succ_apply']
    exact hs _ hx
  obtain ⟨k,hk⟩ := hc.elim_directed_cover S
    (fun k => U.isOpen.preimage (c.continuous.iterate k))
    (fun x _ => Set.mem_iUnion.mpr (he x)) mono.directed_le
  have aux (l : ℕ) : ∃ e : N ≃ₜ* N, ⇑e = c^[l] := by
    induction l with
    | zero => exact ⟨ContinuousMulEquiv.refl N,rfl⟩
    | succ l ih =>
      obtain ⟨e,he'⟩ := ih
      exact ⟨c.trans e,by funext x; change e (c x) = _; rw [he']; rfl⟩
  obtain ⟨e,he'⟩ := aux k
  refine ⟨OpenSubgroup.comap e.toMonoidHom e.continuous U,?_,?_⟩
  · change IsCompact (e ⁻¹' (U : Set N))
    exact e.toHomeomorph.isCompact_preimage.mpr hu
  · change C ⊆ e ⁻¹' (U : Set N)
    rw [he']
    exact hk

set_option maxHeartbeats 4000000 in
lemma part2 : (by
  classical
  exact (∀ (F G : Type*) [Field F] [TopologicalSpace F]
[Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[T2Space G] [MeasurableSpace G] [BorelSpace G]
(v : AddValuation F (WithTop ℝ)) (N J0 : Subgroup G)
(c : N ≃ₜ* N) (U : OpenSubgroup N) (r s : ℕ)
(rm : Fin r → F → G) (rp : Fin s → F → N)
(a dm : Fin r → ℝ) (b dp : Fin s → ℝ) (m : ℝ)
(J : ℝ → Subgroup G),
(∀ z : ℝ, IsCompact {x : F | (z : WithTop ℝ) ≤ v x}) →
(∀ j, Continuous (rp j)) → (∀ i, dm i ≤ 0) → (∀ j, 0 < dp j) →
(∀ i x, ((m-a i : ℝ) : WithTop ℝ) ≤ v x → rm i x ∈ J0) →
IsCompact (U : Set N) → (∀ u ∈ U, c u ∈ U) →
(∀ x : N, ∃ k : ℕ, (c^[k]) x ∈ U) →
IsCompact (J0 : Set G) →
(∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsCompact (J t : Set G)) →
(∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z ∈ J t,
∃ x : Fin r → F, ∃ y : Fin s → F,
(∀ i, ((m-a i-t*dm i : ℝ) : WithTop ℝ) ≤ v (x i)) ∧
(∀ j, ((m-b j-t*dp j : ℝ) : WithTop ℝ) ≤ v (y j)) ∧
z=(List.ofFn (fun i => rm i (x i))).prod *
((List.ofFn (fun j => rp j (y j))).prod : N).val) →
let C := {z : N | ∃ y : Fin s → F,
(∀ j, ((m-b j-dp j : ℝ) : WithTop ℝ) ≤ v (y j)) ∧
z=(List.ofFn (fun j => rp j (y j))).prod}
IsCompact C ∧ ∃ K : OpenSubgroup N, IsCompact (K : Set N) ∧ C ⊆ (K : Set N) ∧
∀ t : ℝ, 0 ≤ t → t ≤ 1 →
(∀ z ∈ J t, ∃ a ∈ J0, ∃ k : K, z=a*k.val.val) ∧
∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
(A : G →* (H ≃ₗᵢ[ℂ] H)),
(∀ w : H, Continuous (fun g : G => A g w)) →
∀ (m0 : MeasureTheory.Measure J0) [m0.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure m0]
(m1 : MeasureTheory.Measure (J t)) [m1.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure m1]
(m2 : MeasureTheory.Measure K) [m2.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure m2],
let p0 := fun w : H => ∫ k : J0, A k.val w ∂m0
let p1 := fun w : H => ∫ k : J t, A k.val w ∂m1
let e := fun w : H => ∫ k : K, A k.val.val w ∂m2
(∀ w, p0 (p1 (e w)) = p0 (e w)) ∧
∀ q : H →L[ℂ] H,
(∀ w z, inner ℂ (q w) z = inner ℂ w (q z)) →
(∀ w, q (p0 w) = q w) → (∀ w, q (p1 w) = 0) →
∀ w, q (e w) = 0 ∧ e (q w) = 0) ) := by
  classical
  intro F G _ _ _ _ _ _ _ _ v N J0 c U r s rm rp a dm b dp m J hv hrp hdm hdp hrm hu hs he h0 ht hj C
  have hc : IsCompact C := by
    let B := fun j => {x : F | ((m-b j-dp j : ℝ) : WithTop ℝ) ≤ v x}
    let R := fun y : Fin s → F => (List.ofFn fun j => rp j (y j)).prod
    have hr : Continuous R := by
      simpa [List.map_ofFn,Function.comp_def,R] using
        continuous_list_prod (f := fun j (y : Fin s → F) => rp j (y j))
          (List.ofFn id) (fun j _ => (hrp j).comp (continuous_apply j))
    have eq : C = R '' Set.pi Set.univ B := by
      ext z
      simp [C,Set.mem_pi,B,R,eq_comm]
    rw [eq]
    exact (isCompact_univ_pi fun i => hv _).image hr
  obtain ⟨K,hK,hCK⟩ := enlarge c U hu hs he C hc
  refine ⟨hc,K,hK,hCK,?_⟩
  intro t ht0 ht1
  have fact (z) (hz : z ∈ J t) : ∃ a ∈ J0, ∃ k : K, z=a*k.val.val := by
    obtain ⟨x,y,hx,hy,rfl⟩ := hj t ht0 ht1 z hz
    refine ⟨_,J0.list_prod_mem ?_,⟨_,hCK ⟨y,?_,rfl⟩⟩,rfl⟩
    · intro u hu'
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu'
      exact hrm i _ (le_trans (WithTop.coe_le_coe.mpr
        (by nlinarith [hdm i])) (hx i))
    · intro j
      exact le_trans (WithTop.coe_le_coe.mpr (by nlinarith [hdp j])) (hy j)
  refine ⟨fact,?_⟩
  intro H _ _ _ A hA m0 _ _ m1 _ _ m2 _ _ p0 p1 e
  let : CompactSpace J0 := isCompact_iff_compactSpace.mp h0
  let : CompactSpace (J t) := isCompact_iff_compactSpace.mp (ht t ht0 ht1)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : m0.IsMulRightInvariant := rightHaar m0
  have mul (a b : G) (w : H) : A a (A b w) = A (a*b) w := by rw [map_mul]; rfl
  let : MeasurableMul K := by
    constructor
    · intro k
      exact ((measurable_const_mul (k : N)).comp measurable_subtype_coe).subtype_mk
    · intro k
      exact ((measurable_mul_const (k : N)).comp measurable_subtype_coe).subtype_mk
  have fixed (w) (k : K) : A k.val.val (e w) = e w := by
    unfold e
    have eq : A k.val.val (∫ j : K, A j.val.val w ∂m2) =
        ∫ j : K, A k.val.val (A j.val.val w) ∂m2 :=
      ((A k.val.val).toLinearIsometry.integral_comp_comm _).symm
    rw [eq]
    simp_rw [mul]
    exact integral_mul_left_eq_self (μ := m2) (fun j : K => A j.val.val w) k
  have absorb (w) : p0 (p1 (e w)) = p0 (e w) := by
    let f := fun (a : J0) (b : J t) => A a.val (A b.val (e w))
    have cont : Continuous f.uncurry := by
      unfold Function.uncurry f
      simp_rw [mul]
      exact (hA _).comp (by fun_prop)
    have comm (a : J0) : A a.val (p1 (e w)) = ∫ b, f a b ∂m1 :=
      ((A a.val).toLinearIsometry.integral_comp_comm (fun b : J t => A b.val (e w))).symm
    unfold p0
    simp_rw [comm]
    rw [integral_integral_swap_of_hasCompactSupport (f := f) cont (HasCompactSupport.of_compactSpace _)]
    have eq (b : J t) : (∫ a, f a b ∂m0) = p0 (e w) := by
      obtain ⟨a,ha,k,hb⟩ := fact _ b.property
      unfold f
      simp_rw [hb,← mul a, fixed,mul]
      exact integral_mul_right_eq_self (μ := m0) (fun j : J0 => A j.val (e w)) ⟨a,ha⟩
    simp_rw [eq]
    simp [p0]
  refine ⟨absorb,?_⟩
  intro q hq hq0 hq1 w
  have zero (v) : q (e v) = 0 := by rw [← hq0,← absorb,hq0,hq1]
  refine ⟨zero w,?_⟩
  let z := e (q w)
  have integ (v : H) : Integrable (fun k : K => A k.val.val v) m2 :=
    ((hA v).comp (show Continuous (fun k : K => k.val.val) by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ez : e z = z := by
    change (∫ k : K, A k.val.val (e (q w)) ∂m2) = e (q w)
    simp [fixed]
  have orth : inner ℂ z (q w) = 0 := by rw [← hq,← ez,zero,inner_zero_left]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change inner ℂ z (∫ k : K, A k.val.val (q w) ∂m2) = 0
  rw [← integral_inner (integ (q w))]
  have aux (k : K) : inner ℂ z (A k.val.val (q w)) = 0 := by
    calc
      _ = inner ℂ (A k.val.val z) (A k.val.val (q w)) := by rw [show A k.val.val z = z from fixed _ _]
      _ = _ := by rw [LinearIsometryEquiv.inner_map_map,orth]
  simp [aux]

set_option maxHeartbeats 4000000 in
lemma part3 : (by
  classical
  exact (∀ (I X H:Type*) [Group I] [MulAction I X] [DecidableEq X]
[NormedAddCommGroup H] [InnerProductSpace ℂ H]
(A:I→*(H ≃ₗᵢ[ℂ] H)) (F:Finset X) (p:X→H→ₗ[ℂ] H)
(P:H→ₗ[ℂ] H),
(∀ u:I,∀ Y,u • Y∈F↔Y∈F)→
(∀ u Y,Y∈F→∀ v,A u (p Y v)=p (u • Y) (A u v))→
P.comp P=P→
(∀ v w,inner ℂ (P v) w=inner ℂ v (P w))→
LinearMap.range P=Submodule.span ℂ {v:H | ∃ Y∈F,∃ w,v=p Y w}→
∀ u v,A u (P v)=P (A u v))) := by
  classical
  intro I X H _ _ _ _ _ A F p P hF hp hid hs hr u v
  have fix : ∀ z, P z = z ↔ z ∈ LinearMap.range P := by
    intro z
    constructor
    · exact fun h => ⟨z,h⟩
    · rintro ⟨w,rfl⟩
      exact DFunLike.congr_fun hid w
  have stable (a : I) (w : H) : P (A a (P w)) = A a (P w) := by
    rw [fix, hr]
    have hw : P w ∈ Submodule.span ℂ {z:H | ∃ Y∈F,∃ t,z=p Y t} := by
      rw [← hr]
      exact ⟨w,rfl⟩
    generalize P w = z at hw ⊢
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Y,hY,t,rfl⟩ := hx
      exact Submodule.subset_span ⟨_,(hF a Y).mpr hY,_,hp a Y hY t⟩
    | zero => simp
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  have adj (x y : H) : inner ℂ (A u x) y = inner ℂ x (A u⁻¹ y) := by
    rw [← (A u).inner_map_map x (A u⁻¹ y)]
    change inner ℂ (A u x) y = inner ℂ (A u x) ((A u * A u⁻¹) y)
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  apply ext_inner_right ℂ
  intro z
  calc
    _ = inner ℂ (A u (P v)) (P z) := by rw [← hs,stable]
    _ = _ := by rw [hs (A u v),adj,adj,hs,stable]

set_option maxHeartbeats 4000000 in
lemma part4 : (by
  classical
  exact (∀ (G V W:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[T2Space G] [MeasurableSpace G] [BorelSpace G]
[AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
[FiniteDimensional ℂ W] (A:G→*(V ≃ₗ[ℂ] V))
(inc:W→ₗ[ℂ] V) (ret:V→ₗ[ℂ] W) (k:ℕ) (q:Fin k→V→ₗ[ℂ] V),
ret.comp inc=LinearMap.id→
let P:=inc.comp ret
(∑ j,q j)=P→
(∀ j,P.comp (q j)=q j∧(q j).comp P=q j)→
∀ I:Subgroup G,IsCompact (I:Set G)→
(∀ u∈I,(A u).toLinearMap.comp P=P.comp (A u).toLinearMap)→
∀ (m:MeasureTheory.Measure I) [m.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure m],
let T:=fun (j:Fin k) (g:G)=> (LinearMap.trace ℂ W (ret.comp ((A g).toLinearMap.comp ((q j).comp inc))))
(∀ j x,Continuous (fun u:I=> T j (u.val⁻¹*x*u.val)))→
∀ x:G,
LinearMap.trace ℂ W (ret.comp ((A x).toLinearMap.comp inc))=
∑ j,∫ u:I,T j (u.val⁻¹*x*u.val) ∂m∧
∀ j i,i∈I→
(∫ u:I,T j (u.val⁻¹*x*u.val) ∂m)=
∫ u:I,T j ((u.val*i)⁻¹*x*(u.val*i)) ∂m)) := by
  classical
  intro G V W _ _ _ _ _ _ _ _ _ _ _ A inc ret k q hr P hq _ I hi hp m _ _ T ht x
  let : CompactSpace I := isCompact_iff_compactSpace.mp hi
  let : m.IsMulRightInvariant := rightHaar m
  let B := fun g => ret.comp ((A g).toLinearMap.comp inc)
  have ri (w) : ret (inc w) = w := DFunLike.congr_fun hr w
  have mul (u : I) (y : G) : B (u.val*y) = (B u.val).comp (B y) := by
    ext w
    have H : A u.val (P (A y (inc w))) = P (A u.val (A y (inc w))) :=
      DFunLike.congr_fun (hp u u.property) _
    change ret (A (u.val*y) (inc w)) = ret (A u.val (P (A y (inc w))))
    rw [H, map_mul]
    exact (ri _).symm
  have mulR (u : I) (y : G) : B (y*u.val) = (B y).comp (B u.val) := by
    ext w
    have H : A u.val (P (inc w)) = P (A u.val (inc w)) :=
      DFunLike.congr_fun (hp u u.property) _
    change ret (A (y*u.val) (inc w)) = ret (A y (P (A u.val (inc w))))
    rw [← H, map_mul, show P (inc w) = inc w by simp [P,ri]]
    rfl
  have total (y : G) : ∑ j, T j y = LinearMap.trace ℂ W (B y) := by
    unfold T
    rw [← map_sum]
    congr 1
    ext w
    have H := DFunLike.congr_fun hq (inc w)
    simp only [LinearMap.sum_apply] at H
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum,H]
    simp [P,ri,B]
  constructor
  · rw [← integral_finsetSum _ (fun j _ => (ht j x).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have eq (u : I) : ∑ j, T j (u.val⁻¹*x*u.val) = LinearMap.trace ℂ W (B x) := by
      rw [total, mulR, LinearMap.trace_comp_comm', ← mul, ← mul_assoc, mul_inv_cancel, one_mul]
    simp_rw [eq]
    simp [B]
  · intro j i hi'
    exact (integral_mul_right_eq_self (μ := m) (fun u : I => T j (u.val⁻¹*x*u.val)) ⟨i,hi'⟩).symm

set_option maxHeartbeats 4000000 in
lemma part5 : (by
  classical
  exact (∀ (F N:Type*) [Field F] [Group N]
(v:AddValuation F (WithTop ℤ)) (d M:ℕ)
(chart:(Fin d→F) ≃ N)
(R:Fin d→MvPolynomial (Fin d ⊕ Fin d) F)
(contract:N ≃*N)
(K:Subgroup N) (a:Fin d→F) (L C:ℤ),
(∀ j e,0≤v ((R j).coeff e))→
(∀ j e,(R j).coeff e ≠ 0→∃ i,0<e (Sum.inr i))→
(∀ x y j,chart.symm (chart x*chart y) j=x j+y j+
MvPolynomial.eval (Sum.elim x y) (R j))→
(∀ j,0≤v (a j))→
(M:ℤ)≤L-C→
(∀ n∈K,∀ j,((L-C:ℤ):WithTop ℤ)≤v (chart.symm (contract n) j))→
let S:={x:Fin d→F | ∀ j,(M:WithTop ℤ)≤v (x j-a j)}
let image:={g:N | ∃ x∈S,g=contract.symm (chart x)}
(∀ x∈S,∀ n∈K,chart.symm (chart x*contract n)∈S)∧
(∀ n∈K,∀ g:N,g*n∈image↔g∈image))) := by
  classical
  intro F N _ _ v d M chart R contract K a L C hc he hm ha hM hk S image
  have stable (x) (hx : x ∈ S) (n) (hn : n ∈ K) : chart.symm (chart x * contract n) ∈ S := by
    let y := chart.symm (contract n)
    have hy (i) : (M : WithTop ℤ) ≤ v (y i) :=
      le_trans (by exact_mod_cast hM) (hk n hn i)
    have h0 : (0 : WithTop ℤ) ≤ M := by exact_mod_cast Nat.zero_le M
    have hv (i) : 0 ≤ v (Sum.elim x y i) := by
      cases i with
      | inl i =>
        change 0 ≤ v (x i)
        simpa using v.map_le_add (h0.trans (hx i)) (ha i)
      | inr i => exact h0.trans (hy i)
    intro j
    have eq := hm x y j
    rw [show chart y = contract n from chart.apply_symm_apply _] at eq
    rw [eq, show ∀ u : F, x j + y j + u - a j = (x j - a j) + y j + u by intro; ring]
    apply v.map_le_add (v.map_le_add (hx j) (hy j))
    rw [MvPolynomial.as_sum (R j), map_sum]
    apply v.map_le_sum
    intro e h
    obtain ⟨i,hi⟩ := he j e (MvPolynomial.mem_support_iff.mp h)
    rw [MvPolynomial.eval_monomial, v.map_mul]
    apply le_add_of_nonneg_of_le (hc _ _)
    unfold Finsupp.prod
    rw [← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hi.ne'), v.map_mul]
    apply le_add_of_le_of_nonneg
    · rw [v.map_pow, ← Nat.succ_pred_eq_of_pos hi, succ_nsmul]
      exact le_add_of_nonneg_of_le (nsmul_nonneg (h0.trans (hy i)) _) (hy i)
    · generalize e.support.erase (Sum.inr i) = t
      induction t using Finset.induction_on with
      | empty => simp [v.map_one]
      | @insert k t hkt ih =>
        rw [Finset.prod_insert hkt, v.map_mul, v.map_pow]
        exact add_nonneg (nsmul_nonneg (hv k) _) ih
  refine ⟨stable, ?_⟩
  have step (g : N) (hg : g ∈ image) (n) (hn : n ∈ K) : g*n ∈ image := by
    obtain ⟨x,hx,rfl⟩ := hg
    exact ⟨_,stable x hx n hn,by simp⟩
  intro n hn g
  exact ⟨fun h => by simpa using step _ h _ (K.inv_mem hn), fun h => step _ h _ hn⟩

set_option maxHeartbeats 4000000 in
lemma part6 : (by
  classical
  exact (∀ (G V W:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[T2Space G] [MeasurableSpace G] [BorelSpace G]
[AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
[FiniteDimensional ℂ W] (A:G→*(V ≃ₗ[ℂ] V))
(inc:W→ₗ[ℂ] V) (ret:V→ₗ[ℂ] W),
ret.comp inc=LinearMap.id→
∀ K:Subgroup G,IsCompact (K:Set G)→
∀ (e:MeasureTheory.Measure K) [e.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure e],
(∀ (l:V→ₗ[ℂ] ℂ) v,Continuous (fun n:K=> l (A n.val v)))→
(∀ (l:V→ₗ[ℂ] ℂ) w,(∫ n:K,l (A n.val (inc w)) ∂e)=0)→
∀ g:G,
(∫ n:K,LinearMap.trace ℂ W
(ret.comp ((A (g*n.val)).toLinearMap.comp inc)) ∂e)=0)) := by
  classical
  intro G V W _ _ _ _ _ _ _ _ _ _ _ A inc ret _ K hk e _ _ hc hz g
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let B := Module.finBasis ℂ W
  let l := fun j => (B.coord j).comp (ret.comp (A g).toLinearMap)
  have eq (u : K) : LinearMap.trace ℂ W (ret.comp ((A (g*u.val)).toLinearMap.comp inc)) =
      ∑ j, l j (A u.val (inc (B j))) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
    simp [LinearMap.toMatrix_apply, l, map_mul]
  simp_rw [eq]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ => hz _ _
  · exact fun j _ => (hc (l j) _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma vanish {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [T2Space N] [MeasurableSpace N] [BorelSpace N]
    (K : Subgroup N) (hk : IsCompact (K : Set N))
    (m : Measure N) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (e : Measure K) [e.IsHaarMeasure] [IsProbabilityMeasure e]
    (O : Set N) (ho : IsCompact O) (hm : MeasurableSet O)
    (hs : ∀ k ∈ K, ∀ z, z*k ∈ O ↔ z ∈ O)
    (f : N → ℂ) (hf : Continuous f) (hz : ∀ z, (∫ k : K, f (z*k.val) ∂e) = 0) :
    (∫ z in O, f z ∂m) = 0 := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let : CompactSpace O := isCompact_iff_compactSpace.mp ho
  let μ := m.comap (Subtype.val : O → N)
  let : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' m continuous_subtype_val (MeasurableEmbedding.subtype_coe hm)
  let F := fun (k : K) (z : O) => f (z.val*k.val)
  have cont : Continuous F.uncurry := hf.comp (by fun_prop)
  have shift (k : K) : (∫ z, F k z ∂μ) = ∫ z in O, f z ∂m := by
    unfold μ F
    rw [integral_subtype_comap hm (fun z => f (z*k.val)),
      ← integral_indicator hm,← integral_indicator hm]
    have eq : O.indicator (fun z => f (z*k.val)) = fun z => O.indicator f (z*k.val) := by
      ext z
      simp [Set.indicator,hs _ k.property]
    rw [eq,integral_mul_right_eq_self]
  have swap := integral_integral_swap_of_hasCompactSupport (μ := e) (ν := μ)
    (f := F) cont (HasCompactSupport.of_compactSpace _)
  simp_rw [shift] at swap
  simpa [F,hz] using swap

set_option maxHeartbeats 4000000 in
lemma part7 : (by
  classical
  exact (∀ (F N I G:Type*) [Field F] [Group N] [Group G]
[Group I] [TopologicalSpace I] [IsTopologicalGroup I]
[MeasurableSpace I] [BorelSpace I] [T2Space I]
[TopologicalSpace N] [IsTopologicalGroup N]
[MeasurableSpace N] [BorelSpace N] [T2Space N]
(v:AddValuation F (WithTop ℤ)) (d r n A C8 C9 C19:ℕ)
(b:ℝ) (chart:(Fin d→F) ≃ N)
(R:Fin d→MvPolynomial (Fin d ⊕ Fin d) F)
(i:N→*G) (K:Subgroup N) (T:G→ℂ)
(m:MeasureTheory.Measure N) [m.IsHaarMeasure] [m.IsMulRightInvariant]
(e:MeasureTheory.Measure K) [e.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure e]
(P:MeasureTheory.Measure I) [P.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure P],
0<b→C8+1+C9+C19≤A→IsCompact (K:Set N)→
(∀ j e,0≤v ((R j).coeff e))→
(∀ j e,(R j).coeff e ≠ 0→∃ i,0<e (Sum.inr i))→
(∀ x y j,chart.symm (chart x*chart y) j=x j+y j+
MvPolynomial.eval (Sum.elim x y) (R j))→
(∀ g:G,Continuous (fun z:N=> T (g*i z)))→
(∀ g:G,(∫ k:K,T (g*i k.val) ∂e)=0)→
∀ (c:(Fin r→ℝ)→N ≃*N) (f:(Fin r→ℝ)→I→ℂ),
(∀ lam:Fin r→ℝ,b*((n:ℝ)+1)<‖lam‖→
∃ s L:ℕ,A*(n+s+1)<L∧
(∀ k∈K,∀ j,
(((L:ℤ)-(C19:ℤ)):WithTop ℤ)≤v (chart.symm (c lam k) j))∧
∃ (h:ℕ) (D:Fin h→Set I) (a:Fin h→Fin d→F)
(Q:Fin h→I→N) (g:Fin h→G) (J:Fin h→ℝ),
(∀ u:I,∃! j,u∈D j)∧
(∀ j,MeasurableSet (D j)∧Measurable (Q j)∧0<J j∧
(∀ i,0≤v (a j i))∧
let S:={x:Fin d→F | ∀ i,
((C8*(n+s+1)+n+C9:ℕ):WithTop ℤ)≤v (x i-a j i)}
let O:={z:N | ∃ x∈S,z=(c lam).symm (chart x)}
IsCompact O∧MeasurableSet O∧
MeasureTheory.Measure.map (Q j) (P.restrict (D j))=
ENNReal.ofReal (J j) • m.restrict O∧
∀ u∈D j,f lam u=T (g j*i (Q j u))))→
∀ lam:Fin r→ℝ,b*((n:ℝ)+1)<‖lam‖→
MeasureTheory.Integrable (f lam) P∧(∫ u:I,f lam u ∂P)=0)) := by
  classical
  intro F N I G _ _ _ _ _ _ _ _ _ _ _ _ _ _ v d r n A C8 C9 C19 b chart R i K T m _ _ e _ _ P _ _
    _ hA hK hc he hm ht hz c f hlocal lam hl
  obtain ⟨s,L,hL,hdepth,h,D,a,Q,g,J,cover,localData⟩ := hlocal lam hl
  let M := C8*(n+s+1)+n+C9
  have bound : (M : ℤ) ≤ (L:ℤ)-(C19:ℤ) := by
    have H := Nat.mul_le_mul_right (n+s+1) hA
    have h9 : C9 ≤ C9*(n+s+1) := Nat.le_mul_of_pos_right _ (by omega)
    have h19 : C19 ≤ C19*(n+s+1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [add_mul,one_mul] at H
    unfold M
    omega
  have pieces (j) : IntegrableOn (f lam) (D j) P ∧ (∫ u in D j, f lam u ∂P) = 0 := by
    obtain ⟨hd,hq,_,ha,ho,hme,hmap,heq⟩ := localData j
    let O : Set N := {z | ∃ x : Fin d → F, (∀ l, (M : WithTop ℤ) ≤ v (x l-a j l)) ∧
      z=(c lam).symm (chart x)}
    let H := fun z => T (g j*i z)
    have stable := (part5 F N v d M chart R (c lam) K (a j) L C19 hc he hm ha bound hdepth).2
    have zero : (∫ z in O, H z ∂m) = 0 := by
      apply vanish K hK m e O ho hme stable H (ht _)
      intro z
      simpa [H,map_mul,mul_assoc] using hz (g j*i z)
    have hi : Integrable H (Measure.map (Q j) (P.restrict (D j))) := by
      rw [hmap]
      exact (show Integrable H (m.restrict O) from (ht _).continuousOn.integrableOn_compact ho).smul_measure
        ENNReal.ofReal_ne_top
    have eq : f lam =ᵐ[P.restrict (D j)] H ∘ Q j := by
      filter_upwards [ae_restrict_mem hd] with u hu
      exact heq u hu
    refine ⟨((integrable_map_measure hi.aestronglyMeasurable hq.aemeasurable).mp hi).congr eq.symm,?_⟩
    rw [integral_congr_ae eq]
    change (∫ u in D j, H (Q j u) ∂P) = 0
    rw [← integral_map hq.aemeasurable hi.aestronglyMeasurable,hmap,integral_smul_measure]
    exact (congrArg (fun x : ℂ => (ENNReal.ofReal (J j)).toReal • x) zero).trans (smul_zero _)
  have union : (⋃ j, D j) = Set.univ :=
    Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr (cover u).exists
  have disj : Pairwise (Function.onFun Disjoint D) := by
    intro j k hjk
    exact Set.disjoint_left.mpr fun u hu hv => hjk ((cover u).unique hu hv)
  have hi := fun j => (pieces j).1
  constructor
  · simpa [union] using integrableOn_finite_iUnion.mpr hi
  · simpa [union,fun j => (pieces j).2] using
      integral_iUnion_fintype (fun j => (localData j).1) disj hi

end EH46

set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcNilradicalMeanZeroAndRemoteCancellation : (by
  classical
  exact ((∀ (d r D:ℕ),0<D→
let X:=Fin d→ℝ
∀ (α:Fin r→X→ₗ[ℝ] ℝ) (Y0 lam dir:X),
let Y:=Y0-lam
let φ:=fun z:ℝ=>
let k:ℤ:=Int.floor ((D:ℝ)*z)
let a:=(D:ℝ)*z-(k:ℝ)
((1-a)*(k:ℝ)^2+a*((k:ℝ)+1)^2)/(D:ℝ)^2
let h:=fun x:X=> ∑ j,φ (α j x)
(∃ j,α j dir ≠ 0)→
(∀ j,α j dir ≠ 0→
0<α j lam*α j dir∧abs (α j Y0)<abs (α j lam))→
∀ face:ℝ→Finset X,
(∀ t:ℝ,0<t→t≤1→∃ c:X→ℝ,
(∀ Z∈face t,0≤c Z)∧(face t).sum c=1∧
h (Y+t • dir)=(face t).sum (fun Z=> c Z*h Z))→
(∀ j,α j dir ≠ 0→α j Y*α j dir<0)∧
∃ e:ℝ,0<e∧e≤1∧∀ t:ℝ,0<t→t≤e→
h (Y+t • dir)<h Y∧∃ Z∈face t,h Z<h Y)∧
(∀ (F G : Type*) [Field F] [TopologicalSpace F]
[Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[T2Space G] [MeasurableSpace G] [BorelSpace G]
(v : AddValuation F (WithTop ℝ)) (N J0 : Subgroup G)
(c : N ≃ₜ* N) (U : OpenSubgroup N) (r s : ℕ)
(rm : Fin r → F → G) (rp : Fin s → F → N)
(a dm : Fin r → ℝ) (b dp : Fin s → ℝ) (m : ℝ)
(J : ℝ → Subgroup G),
(∀ z : ℝ, IsCompact {x : F | (z : WithTop ℝ) ≤ v x}) →
(∀ j, Continuous (rp j)) → (∀ i, dm i ≤ 0) → (∀ j, 0 < dp j) →
(∀ i x, ((m-a i : ℝ) : WithTop ℝ) ≤ v x → rm i x ∈ J0) →
IsCompact (U : Set N) → (∀ u ∈ U, c u ∈ U) →
(∀ x : N, ∃ k : ℕ, (c^[k]) x ∈ U) →
IsCompact (J0 : Set G) →
(∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsCompact (J t : Set G)) →
(∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z ∈ J t,
∃ x : Fin r → F, ∃ y : Fin s → F,
(∀ i, ((m-a i-t*dm i : ℝ) : WithTop ℝ) ≤ v (x i)) ∧
(∀ j, ((m-b j-t*dp j : ℝ) : WithTop ℝ) ≤ v (y j)) ∧
z=(List.ofFn (fun i => rm i (x i))).prod *
((List.ofFn (fun j => rp j (y j))).prod : N).val) →
let C := {z : N | ∃ y : Fin s → F,
(∀ j, ((m-b j-dp j : ℝ) : WithTop ℝ) ≤ v (y j)) ∧
z=(List.ofFn (fun j => rp j (y j))).prod}
IsCompact C ∧ ∃ K : OpenSubgroup N, IsCompact (K : Set N) ∧ C ⊆ (K : Set N) ∧
∀ t : ℝ, 0 ≤ t → t ≤ 1 →
(∀ z ∈ J t, ∃ a ∈ J0, ∃ k : K, z=a*k.val.val) ∧
∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
(A : G →* (H ≃ₗᵢ[ℂ] H)),
(∀ w : H, Continuous (fun g : G => A g w)) →
∀ (m0 : MeasureTheory.Measure J0) [m0.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure m0]
(m1 : MeasureTheory.Measure (J t)) [m1.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure m1]
(m2 : MeasureTheory.Measure K) [m2.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure m2],
let p0 := fun w : H => ∫ k : J0, A k.val w ∂m0
let p1 := fun w : H => ∫ k : J t, A k.val w ∂m1
let e := fun w : H => ∫ k : K, A k.val.val w ∂m2
(∀ w, p0 (p1 (e w)) = p0 (e w)) ∧
∀ q : H →L[ℂ] H,
(∀ w z, inner ℂ (q w) z = inner ℂ w (q z)) →
(∀ w, q (p0 w) = q w) → (∀ w, q (p1 w) = 0) →
∀ w, q (e w) = 0 ∧ e (q w) = 0) ∧
(∀ (I X H:Type*) [Group I] [MulAction I X] [DecidableEq X]
[NormedAddCommGroup H] [InnerProductSpace ℂ H]
(A:I→*(H ≃ₗᵢ[ℂ] H)) (F:Finset X) (p:X→H→ₗ[ℂ] H)
(P:H→ₗ[ℂ] H),
(∀ u:I,∀ Y,u • Y∈F↔Y∈F)→
(∀ u Y,Y∈F→∀ v,A u (p Y v)=p (u • Y) (A u v))→
P.comp P=P→
(∀ v w,inner ℂ (P v) w=inner ℂ v (P w))→
LinearMap.range P=Submodule.span ℂ {v:H | ∃ Y∈F,∃ w,v=p Y w}→
∀ u v,A u (P v)=P (A u v))∧
(∀ (G V W:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[T2Space G] [MeasurableSpace G] [BorelSpace G]
[AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
[FiniteDimensional ℂ W] (A:G→*(V ≃ₗ[ℂ] V))
(inc:W→ₗ[ℂ] V) (ret:V→ₗ[ℂ] W) (k:ℕ) (q:Fin k→V→ₗ[ℂ] V),
ret.comp inc=LinearMap.id→
let P:=inc.comp ret
(∑ j,q j)=P→
(∀ j,P.comp (q j)=q j∧(q j).comp P=q j)→
∀ I:Subgroup G,IsCompact (I:Set G)→
(∀ u∈I,(A u).toLinearMap.comp P=P.comp (A u).toLinearMap)→
∀ (m:MeasureTheory.Measure I) [m.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure m],
let T:=fun (j:Fin k) (g:G)=> (LinearMap.trace ℂ W (ret.comp ((A g).toLinearMap.comp ((q j).comp inc))))
(∀ j x,Continuous (fun u:I=> T j (u.val⁻¹*x*u.val)))→
∀ x:G,
LinearMap.trace ℂ W (ret.comp ((A x).toLinearMap.comp inc))=
∑ j,∫ u:I,T j (u.val⁻¹*x*u.val) ∂m∧
∀ j i,i∈I→
(∫ u:I,T j (u.val⁻¹*x*u.val) ∂m)=
∫ u:I,T j ((u.val*i)⁻¹*x*(u.val*i)) ∂m)∧
(∀ (F N:Type*) [Field F] [Group N]
(v:AddValuation F (WithTop ℤ)) (d M:ℕ)
(chart:(Fin d→F) ≃ N)
(R:Fin d→MvPolynomial (Fin d ⊕ Fin d) F)
(contract:N ≃*N)
(K:Subgroup N) (a:Fin d→F) (L C:ℤ),
(∀ j e,0≤v ((R j).coeff e))→
(∀ j e,(R j).coeff e ≠ 0→∃ i,0<e (Sum.inr i))→
(∀ x y j,chart.symm (chart x*chart y) j=x j+y j+
MvPolynomial.eval (Sum.elim x y) (R j))→
(∀ j,0≤v (a j))→
(M:ℤ)≤L-C→
(∀ n∈K,∀ j,((L-C:ℤ):WithTop ℤ)≤v (chart.symm (contract n) j))→
let S:={x:Fin d→F | ∀ j,(M:WithTop ℤ)≤v (x j-a j)}
let image:={g:N | ∃ x∈S,g=contract.symm (chart x)}
(∀ x∈S,∀ n∈K,chart.symm (chart x*contract n)∈S)∧
(∀ n∈K,∀ g:N,g*n∈image↔g∈image))∧
(∀ (G V W:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[T2Space G] [MeasurableSpace G] [BorelSpace G]
[AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
[FiniteDimensional ℂ W] (A:G→*(V ≃ₗ[ℂ] V))
(inc:W→ₗ[ℂ] V) (ret:V→ₗ[ℂ] W),
ret.comp inc=LinearMap.id→
∀ K:Subgroup G,IsCompact (K:Set G)→
∀ (e:MeasureTheory.Measure K) [e.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure e],
(∀ (l:V→ₗ[ℂ] ℂ) v,Continuous (fun n:K=> l (A n.val v)))→
(∀ (l:V→ₗ[ℂ] ℂ) w,(∫ n:K,l (A n.val (inc w)) ∂e)=0)→
∀ g:G,
(∫ n:K,LinearMap.trace ℂ W
(ret.comp ((A (g*n.val)).toLinearMap.comp inc)) ∂e)=0)∧
(∀ (F N I G:Type*) [Field F] [Group N] [Group G]
[Group I] [TopologicalSpace I] [IsTopologicalGroup I]
[MeasurableSpace I] [BorelSpace I] [T2Space I]
[TopologicalSpace N] [IsTopologicalGroup N]
[MeasurableSpace N] [BorelSpace N] [T2Space N]
(v:AddValuation F (WithTop ℤ)) (d r n A C8 C9 C19:ℕ)
(b:ℝ) (chart:(Fin d→F) ≃ N)
(R:Fin d→MvPolynomial (Fin d ⊕ Fin d) F)
(i:N→*G) (K:Subgroup N) (T:G→ℂ)
(m:MeasureTheory.Measure N) [m.IsHaarMeasure] [m.IsMulRightInvariant]
(e:MeasureTheory.Measure K) [e.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure e]
(P:MeasureTheory.Measure I) [P.IsHaarMeasure]
[MeasureTheory.IsProbabilityMeasure P],
0<b→C8+1+C9+C19≤A→IsCompact (K:Set N)→
(∀ j e,0≤v ((R j).coeff e))→
(∀ j e,(R j).coeff e ≠ 0→∃ i,0<e (Sum.inr i))→
(∀ x y j,chart.symm (chart x*chart y) j=x j+y j+
MvPolynomial.eval (Sum.elim x y) (R j))→
(∀ g:G,Continuous (fun z:N=> T (g*i z)))→
(∀ g:G,(∫ k:K,T (g*i k.val) ∂e)=0)→
∀ (c:(Fin r→ℝ)→N ≃*N) (f:(Fin r→ℝ)→I→ℂ),
(∀ lam:Fin r→ℝ,b*((n:ℝ)+1)<‖lam‖→
∃ s L:ℕ,A*(n+s+1)<L∧
(∀ k∈K,∀ j,
(((L:ℤ)-(C19:ℤ)):WithTop ℤ)≤v (chart.symm (c lam k) j))∧
∃ (h:ℕ) (D:Fin h→Set I) (a:Fin h→Fin d→F)
(Q:Fin h→I→N) (g:Fin h→G) (J:Fin h→ℝ),
(∀ u:I,∃! j,u∈D j)∧
(∀ j,MeasurableSet (D j)∧Measurable (Q j)∧0<J j∧
(∀ i,0≤v (a j i))∧
let S:={x:Fin d→F | ∀ i,
((C8*(n+s+1)+n+C9:ℕ):WithTop ℤ)≤v (x i-a j i)}
let O:={z:N | ∃ x∈S,z=(c lam).symm (chart x)}
IsCompact O∧MeasurableSet O∧
MeasureTheory.Measure.map (Q j) (P.restrict (D j))=
ENNReal.ofReal (J j) • m.restrict O∧
∀ u∈D j,f lam u=T (g j*i (Q j u))))→
∀ lam:Fin r→ℝ,b*((n:ℝ)+1)<‖lam‖→
MeasureTheory.Integrable (f lam) P∧(∫ u:I,f lam u ∂P)=0))) := by
  exact ⟨EH46.part1, EH46.part2, EH46.part3, EH46.part4, EH46.part5, EH46.part6, EH46.part7⟩

