import Mathlib

open MeasureTheory Filter Topology Metric
set_option maxHeartbeats 20000000 in
theorem Conjectures.EdgePublic.HcMaximalOrbitWavefrontDirections : (by
  classical
  exact (∀ (F:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
 [IsUltrametricDist F] [SecondCountableTopology F] (n N:ℕ),
 let E:=Fin n → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (B:E →L[F] E →L[F] F) (ψ:F →+ Additive ℂˣ)
 (ν:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (μ:Fin N → MeasureTheory.Measure E) (O:Fin N → Set E)
 (c:Fin N → ℂ) (m:Fin N → ℕ) (π:F) (q:ℝ) (b:ℕ)
 (U₀:Set E) (W:(E → ℂ) →ₗ[ℂ] ℂ),
 let ch:=fun t:F => ((Additive.toMul (ψ t):ℂˣ):ℂ)
 let test:=fun a:E → ℂ => IsLocallyConstant a ∧ HasCompactSupport a
 let ft:=fun (a:E → ℂ) (z:E) => ∫ x,a x*ch (B z x) ∂ν
 let osc:=fun (a:E → ℂ) (ξ:E) (r:F) =>
   W (fun x => a x*ch (-r*B ξ x))
 let good:=fun (S:Set F) (ξ:E) => ∃ U V:Set E,
   IsOpen U ∧ 0∈U ∧ U⊆U₀ ∧ IsOpen V ∧ ξ∈V ∧
   ∀ a:E → ℂ,test a → Function.support a⊆U →
     ∃ R:ℝ,∀ ξ'∈V,∀ r∈S,R<‖r‖ → osc a ξ' r=0
 let bad:=fun S:Set F => {ξ:E | ξ≠0 ∧ ¬good S ξ}
 let cone:=fun S:Set F => {z:E | ∃ i:Fin N,c i≠0 ∧
   ∃ r∈S,∃ x∈O i,z=r • x}
 let D:=fun L:AddSubgroup E => {z:E | ∀ x∈L,ψ (B z x)=0}
 (∀ z,(∀ x,B z x=0) → z=0) →
 Continuous ch → (∀ t,‖ch t‖=1) →
 (∀ a:F,(∀ x:F,‖x‖≤1 → ψ (a*x)=0) ↔ ‖a‖≤1) →
 IsOpen U₀ → (0:E)∈U₀ → 1<q → π≠0 → ‖π‖=q⁻¹ → 0<b →
 (∀ i,IsLocallyClosed (O i)) →
 (∀ i j,i≠j → Disjoint (O i) (O j)) →
 (∀ i j,∀ x∈O i,x∈closure (O j) → O i⊆closure (O j)) →
 (∀ i,MeasureTheory.IsLocallyFiniteMeasure (μ i)) →
 (∀ i,μ i (O i)ᶜ=0) →
 (∀ i U,IsOpen U → (U∩O i).Nonempty → 0<μ i U) →
 (∀ i (k:ℤ) A,MeasurableSet A →
   μ i ((fun x:E => π^((b:ℤ)*k) • x) '' A)=
   ENNReal.ofReal (q^(-((b:ℝ)*k*m i))) * μ i A) →
 (∀ a:E → ℂ,test a → test (ft a)) →
 (∀ a:E → ℂ,test a → ∀ i,MeasureTheory.Integrable (ft a) (μ i)) →
 (∀ a:E → ℂ,test a → Function.support a⊆U₀ →
   W a=∑ i,c i*(∫ z,ft a z ∂μ i)) →
 (IsClosed ({0} ∪ bad {r:F | r≠0}) ∧
   (∀ t:F,t≠0 → ∀ ξ:E,(t • ξ∈bad {r:F | r≠0} ↔
     ξ∈bad {r:F | r≠0})) ∧
   bad {r:F | r≠0} ⊆ closure (cone {r:F | r≠0})\{0}) ∧
 (∀ i:Fin N,c i≠0 →
   (∀ j:Fin N,c j≠0 → O i⊆closure (O j) → O j⊆closure (O i)) →
   ∀ e∈O i,e≠0 → ∀ L:AddSubgroup E,
   IsCompact (L:Set E) → IsOpen (L:Set E) → (L:Set E)⊆U₀ →
   (∀ j:Fin N,c j≠0 → j≠i → e∉closure (O j)) ∧
   ∃ k₀:ℕ,∀ k:ℕ,k₀≤k →
     osc ((L:Set E).indicator (fun _ => (1:ℂ))) e (π^(-((k*b:ℕ):ℤ)))=
       (ν (L:Set E)).toReal*c i*(q^(k*b*m i):ℝ)*
       (μ i ((fun z:E => e+π^(k*b) • z) '' D L)).toReal ∧
     osc ((L:Set E).indicator (fun _ => (1:ℂ))) e
       (π^(-((k*b:ℕ):ℤ)))≠0) ∧
 (bad {r:F | r≠0}=closure (cone {r:F | r≠0})\{0}) ∧
 (bad {r:F | ∃ k:ℤ,r=π^k}=
   closure (cone {r:F | ∃ k:ℤ,r=π^k})\{0}) ∧
 let posbad:= {ξ:E | ξ≠0 ∧ ¬∃ U V:Set E,
   IsOpen U ∧ 0∈U ∧ U⊆U₀ ∧ IsOpen V ∧ ξ∈V ∧
   ∀ a:E → ℂ,test a → Function.support a⊆U →
     ∃ R:ℝ,∀ ξ'∈V,∀ r:F,R<‖r‖ →
       W (fun x => a x*ch (r*B ξ' x))=0}
 posbad=(fun x:E => -x) '' (closure (cone {r:F | r≠0})\{0}))) := by
  classical
  intro F _ _ _ _ _ n N E B ψ ν _ μ O c m π q b U₀ W ch test ft osc good bad cone D
    hB hc hn cond hu hz hq hp hpn hb hl hd hi hf hs ho scale stable integ expansion
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have ch0 (t : F) : ch t = 1 ↔ ψ t = 0 := by
    constructor
    · intro h
      apply Additive.toMul.injective
      exact Units.ext h
    · intro h
      simp [ch,h]
  have cha (x y : F) : ch (x+y) = ch x * ch y := by simp [ch]
  have lc (f : E → F) (h : Continuous f) : IsLocallyConstant (fun x => ch (f x)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have a : Continuous (fun y => f y - f x) := h.sub continuous_const
    filter_upwards [((show IsOpen (ball (0:F) 1) from isOpen_ball).preimage a).mem_nhds (x := x) (by simp)] with y hy
    have l : ‖f y - f x‖ ≤ 1 := le_of_lt (by simpa [mem_ball] using hy)
    have w := (cond _).2 l 1 (by simp)
    rw [mul_one] at w
    change ch (f y) = ch (f x)
    calc
      _ = ch (f y - f x + f x) := by rw [sub_add_cancel]
      _ = _ := by rw [cha,(ch0 _).2 w,one_mul]
  have shift (a : E → ℂ) (ha : test a) (hu' : Function.support a ⊆ U₀) (x : E) (r : F) :
      osc a x r = ∑ i,c i * ∫ z, ft a (z - r • x) ∂μ i := by
    let g := fun y => ch (-r * B x y)
    have hg : IsLocallyConstant g := lc _ (continuous_const.mul (B x).continuous)
    change W (a * g) = _
    rw [expansion _ ⟨ha.1.mul hg,HasCompactSupport.mul_right (f' := g) ha.2⟩
      (fun y hy => hu' (show a y ≠ 0 from fun h => hy (by simp [h])))]
    congr 1
    funext i
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    unfold ft
    apply integral_congr_ae
    filter_upwards with y
    rw [map_sub B,map_smul B,sub_apply,smul_apply,smul_eq_mul,sub_eq_add_neg,← neg_mul,cha]
    simp only [Pi.mul_apply,g]
    ring
  let ind := fun L : AddSubgroup E => (L:Set E).indicator (fun _ => (1:ℂ))
  have supp (L : AddSubgroup E) : Function.support (ind L) ⊆ (L:Set E) := by
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  have ti (L : AddSubgroup E) (hk : IsCompact (L:Set E)) (hop : IsOpen (L:Set E)) :
      test (ind L) := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
      HasCompactSupport.of_support_subset_isCompact hk (supp L)⟩
    by_cases hx : x ∈ (L:Set E)
    · filter_upwards [hop.mem_nhds hx] with y hy
      simp only [ind,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    · filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (Set.indicator_of_notMem hy _).trans (Set.indicator_of_notMem hx _).symm
  have fourier (L : AddSubgroup E) (hop : IsOpen (L:Set E)) (z : E) :
      ft (ind L) z = (D L).indicator (fun _ => ((ν (L:Set E)).toReal:ℂ)) z := by
    by_cases h : z ∈ D L
    · rw [Set.indicator_of_mem h]
      have eq : (fun x => ind L x * ch (B z x)) = ind L := by
        funext x
        by_cases hx : x ∈ (L:Set E)
        · rw [(ch0 _).2 (h x hx),mul_one]
        · simp only [ind,Set.indicator_of_notMem hx,zero_mul]
      unfold ft
      rw [eq]
      simp [ind, integral_indicator_const _ hop.measurableSet, measureReal_def]
    rw [Set.indicator_of_notMem h]
    change ¬∀ x ∈ L, ψ (B z x) = 0 at h
    push Not at h
    obtain ⟨y,hy,hy'⟩ := h
    have eq : ch (B z y) * ft (ind L) z = 1 * ft (ind L) z := by
      unfold ft
      rw [one_mul, ← integral_const_mul]
      refine Eq.trans ?_ (integral_add_left_eq_self (μ := ν)
        (fun x => ind L x * ch (B z x)) y)
      apply integral_congr_ae
      filter_upwards with x
      have he : ind L (y+x) = ind L x := by
        simp [ind,Set.indicator, L.add_mem_cancel_left hy]
      rw [he,map_add,cha]
      ring
    exact (mul_eq_mul_right_iff.mp eq).resolve_left (mt (ch0 _).mp hy')

  have pq : 0 < q := by linarith
  have tend : Tendsto (fun k : ℕ => π^(k*b)) atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := π)
      (by rw [hpn]; exact inv_lt_one_of_one_lt₀ hq)).comp
      (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hb) tendsto_id)
  have tube (x : E) (K U : Set E) (hk : IsCompact K) (huo : IsOpen U) (hx : x ∈ U) :
      ∃ V : Set (E × F), IsOpen V ∧ (x,0) ∈ V ∧
        ∀ p ∈ V, ∀ y ∈ K, p.1 + p.2 • y ∈ U := by
    let f := fun p : (E × F) × E => p.1.1 + p.1.2 • p.2
    obtain ⟨V,T,hv,_,hvx,ht,sub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (x,(0:F)))) hk (huo.preimage (show Continuous f by unfold f; fun_prop))
      (by rintro ⟨p,y⟩ ⟨hp',_⟩; obtain rfl : p = (x,(0:F)) := hp'; simpa [f] using hx)
    exact ⟨V,hv,hvx rfl,fun p h y hy => sub (show (p,y) ∈ V ×ˢ T from ⟨h,ht hy⟩)⟩
  have main : (∀ i:Fin N,c i≠0 →
   (∀ j:Fin N,c j≠0 → O i⊆closure (O j) → O j⊆closure (O i)) →
   ∀ e∈O i,e≠0 → ∀ L:AddSubgroup E,
   IsCompact (L:Set E) → IsOpen (L:Set E) → (L:Set E)⊆U₀ →
   (∀ j:Fin N,c j≠0 → j≠i → e∉closure (O j)) ∧
   ∃ k₀:ℕ,∀ k:ℕ,k₀≤k →
     osc ((L:Set E).indicator (fun _ => (1:ℂ))) e (π^(-((k*b:ℕ):ℤ)))=
       (ν (L:Set E)).toReal*c i*(q^(k*b*m i):ℝ)*
       (μ i ((fun z:E => e+π^(k*b) • z) '' D L)).toReal ∧
     osc ((L:Set E).indicator (fun _ => (1:ℂ))) e
       (π^(-((k*b:ℕ):ℤ)))≠0) := by
    intro i ci maximal e he _ L hk hop sub
    have excl : ∀ j, c j ≠ 0 → j ≠ i → e ∉ closure (O j) := by
      intro j cj ji hj
      obtain ⟨U,Z,uo,zc,eq⟩ := hl i
      have h := maximal j cj (hi i j e he hj)
      obtain ⟨x,hx,hj'⟩ := mem_closure_iff.mp hj U uo (eq ▸ he : e ∈ U ∩ Z).1
      have hz' := closure_minimal (show O i ⊆ Z by rw [eq]; exact Set.inter_subset_right) zc (h hj')
      exact Set.disjoint_left.mp (hd j i ji) hj' (eq.symm ▸ (show x ∈ U ∩ Z from ⟨hx,hz'⟩))
    refine ⟨excl,?_⟩
    have vn : ((ν (L:Set E)).toReal:ℂ) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_pos (hop.measure_pos ν ⟨0,L.zero_mem⟩).ne'
        (hk.measure_lt_top (μ := ν)).ne).ne'
    obtain ⟨fl,fc⟩ := stable _ (ti L hk hop)
    have de : D L = {z | ft (ind L) z = 0}ᶜ := by
      ext z
      simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,fourier L hop]
      by_cases h : z ∈ D L <;> simp [h,vn]
    have do' : IsOpen (D L) := de.symm ▸ (fl.isClopen_fiber 0).1.isOpen_compl
    have dk : IsCompact (D L) := by
      have dc : IsClosed (D L) := de.symm ▸ (fl.isOpen_fiber 0).isClosed_compl
      exact IsCompact.of_isClosed_subset fc dc (by rw [de]; exact subset_closure)
    have dz : 0 ∈ D L := by intro x _; simp
    let J := {j // c j ≠ 0 ∧ j ≠ i}
    let U := ⋂ j : J, (closure (O j.val))ᶜ
    obtain ⟨V,vo,v0,vsub⟩ := tube e (D L) U dk
      (isOpen_iInter_of_finite fun j => isClosed_closure.isOpen_compl)
      (Set.mem_iInter.mpr fun j => excl j.val j.property.1 j.property.2)
    have ev : ∀ᶠ k : ℕ in atTop, (e,π^(k*b)) ∈ V :=
      (tendsto_const_nhds.prodMk_nhds tend).eventually (vo.eventually_mem v0)
    obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 ev
    refine ⟨k₀,fun k hle => ?_⟩
    let s := π^(k*b)
    let r := π^(-((k*b:ℕ):ℤ))
    have sn : s ≠ 0 := pow_ne_zero _ hp
    have ri : r = s⁻¹ := by simp only [r,s,zpow_neg,zpow_natCast]
    let A := (fun z : E => e + s • z) '' D L
    have ao : IsOpen A := (isOpenMap_add_left e).comp (isOpenMap_smul₀ sn) _ do'
    have ak : IsCompact A := dk.image (by fun_prop : Continuous fun z : E => e + s • z)
    have ae : e ∈ A := ⟨0,dz,by simp⟩
    have az : A ⊆ U := by
      rintro _ ⟨y,hy,rfl⟩
      exact vsub _ (hk₀ k hle) y hy
    let T := (fun x : E => r • x) '' A
    have to' : IsOpen T := isOpenMap_smul₀ (by rw [ri]; exact inv_ne_zero sn : r ≠ 0) _ ao
    have te (z : E) : z ∈ T ↔ z - r • e ∈ D L := by
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        simpa [smul_add,ri,inv_smul_smul₀ sn] using hy
      · intro h
        exact ⟨_,⟨_,h,rfl⟩,by simp [smul_add,ri,inv_smul_smul₀ sn]⟩
    have formula (j : Fin N) :
        (∫ z, ft (ind L) (z - r • e) ∂μ j) =
          ((μ j T).toReal:ℂ) * (ν (L:Set E)).toReal := by
      have eq : (fun z => ft (ind L) (z - r • e)) =
          T.indicator (fun _ => ((ν (L:Set E)).toReal:ℂ)) := by
        funext z
        simp only [fourier L hop,Set.indicator,te]
      rw [eq,integral_indicator_const _ to'.measurableSet,Complex.real_smul, measureReal_def]
    have scal (j : Fin N) : (μ j T).toReal = q^(k*b*m j) * (μ j A).toReal := by
      have h := scale j (-(k:ℤ)) A ao.measurableSet
      rw [show (b:ℤ) * -(k:ℤ) = -((k*b:ℕ):ℤ) by push_cast; ring,
        show -((b:ℝ) * ((-(k:ℤ):ℤ):ℝ) * m j) = ((k*b*m j:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast] at h
      exact (congrArg ENNReal.toReal h).trans (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)])
    have val : osc (ind L) e r = (ν (L:Set E)).toReal*c i*(q^(k*b*m i):ℝ)*
        (μ i A).toReal := by
      rw [shift _ (ti L hk hop) ((supp L).trans sub),Finset.sum_eq_single i]
      · rw [formula,scal]
        push_cast
        ring
      · intro j _ ji
        by_cases cj : c j = 0
        · rw [cj,zero_mul]
        have null : μ j A = 0 := measure_mono_null (show A ⊆ (O j)ᶜ from fun x hx ho' =>
          Set.mem_iInter.mp (az hx) (⟨j,cj,ji⟩ : J) (subset_closure ho')) (hs j)
        simp [formula,scal,null]
      · simp
    refine ⟨val,?_⟩
    change osc (ind L) e r ≠ 0
    rw [val]
    have mp := ENNReal.toReal_pos (ho i A ao ⟨e,ae,he⟩).ne'
      (ak.measure_lt_top (μ := μ i)).ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero vn ci) (by exact_mod_cast (pow_pos pq (k*b*m i)).ne'))
      (by exact_mod_cast mp.ne')

  have closed (S : Set F) : IsClosed ({0} ∪ bad S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    have xn : x ≠ 0 := fun h => hx (.inl h)
    have gx : good S x := by by_contra h; exact hx (.inr ⟨xn,h⟩)
    obtain ⟨U,V,u,z,sub,v,xv,w⟩ := gx
    refine ⟨V ∩ ({0}:Set E)ᶜ,?_,v.inter isClosed_singleton.isOpen_compl,xv,xn⟩
    rintro y ⟨yv,yn⟩ (h|h)
    · exact yn h
    · exact h.2 ⟨U,V,u,z,sub,v,yv,w⟩
  have eqn (S : Set F) (nz : ∀ r ∈ S,r ≠ 0) (inv : ∀ r ∈ S,r⁻¹ ∈ S)
      (mul : ∀ r ∈ S,∀ t ∈ S,r*t ∈ S) (powers : ∀ k : ℤ,π^k ∈ S) :
      bad S = closure (cone S) \ {0} := by
    apply Set.Subset.antisymm
    · rintro x ⟨xn,ng⟩
      refine ⟨?_,xn⟩
      by_contra hx
      apply ng
      obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp
        (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure (cone S))ᶜ from hx))
      have dp : 0 < δ/2 := by positivity
      refine ⟨U₀,ball x (δ/2),hu,hz,Set.Subset.rfl,isOpen_ball,mem_ball_self dp,?_⟩
      intro a ha sa
      obtain ⟨C,hC⟩ := (stable a ha).2.isBounded.exists_norm_le
      refine ⟨C/(δ/2),?_⟩
      intro y hy r hr big
      rw [shift a ha sa]
      apply Finset.sum_eq_zero
      intro j _
      by_cases cj : c j = 0
      · rw [cj,zero_mul]
      suffices h : (fun z => ft a (z - r • y)) =ᵐ[μ j] fun _ => 0 by
        rw [integral_congr_ae h,integral_zero,mul_zero]
      filter_upwards [show ∀ᵐ z ∂μ j, z ∈ O j from ae_iff.mpr (hs j)] with z zj
      by_contra ne
      have rp := norm_pos_iff.mpr (nz r hr)
      have small : dist (r⁻¹ • z) y < δ/2 := by
        rw [dist_eq_norm,show r⁻¹ • z - y = r⁻¹ • (z - r • y) by
          rw [smul_sub,inv_smul_smul₀ (nz r hr)],norm_smul,norm_inv,inv_mul_lt_iff₀ rp]
        exact (hC _ (subset_closure ne)).trans_lt ((div_lt_iff₀ dp).mp big)
      exact sub (show r⁻¹ • z ∈ ball x δ from (dist_triangle _ y _).trans_lt
        (by linarith [mem_ball.mp hy])) (subset_closure (show r⁻¹ • z ∈ cone S from
          ⟨j,cj,_,inv r hr,z,zj,rfl⟩))

    · have inc : cone S ⊆ {0} ∪ bad S := by
        rintro _ ⟨i,ci,t,ht,x,hx,rfl⟩
        by_cases tx : t • x = 0
        · exact .inl tx
        right
        refine ⟨tx,?_⟩
        rintro ⟨U,V,uo,uz,sub,vo,vx,w⟩
        let J := {j | c j ≠ 0 ∧ O i ⊆ closure (O j)}
        obtain ⟨j,⟨cj,ij⟩,hj⟩ := Set.Finite.exists_maximalFor (fun l => closure (O l)) J
          (Set.toFinite _) ⟨i,ci,subset_closure⟩
        have maxj : ∀ l,c l ≠ 0 → O j ⊆ closure (O l) → O l ⊆ closure (O j) := by
          intro l cl jl
          have le := closure_minimal jl isClosed_closure
          exact subset_closure.trans (hj (show l ∈ J from ⟨cl,ij.trans le⟩) le)
        have xn : x ≠ 0 := fun h => tx (by rw [h,smul_zero])
        obtain ⟨e,⟨ve,en⟩,ej⟩ := mem_closure_iff.mp (ij hx)
          ((fun y : E => t • y) ⁻¹' V ∩ ({0}:Set E)ᶜ)
          ((vo.preimage (show Continuous (fun y:E => t • y) by fun_prop)).inter isClosed_singleton.isOpen_compl)
          ⟨vx,xn⟩
        obtain ⟨d,dp,ds⟩ := Metric.mem_nhds_iff.mp (uo.mem_nhds uz)
        let L : AddSubgroup E :=
          ⟨⟨⟨ball 0 d, by
            intro a b ha hb'
            simp only [mem_ball,dist_zero_right] at ha hb' ⊢
            exact (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb')⟩,
            mem_ball_self dp⟩, by intro a ha; simpa [mem_ball] using ha⟩
        have lk : IsCompact (L:Set E) :=
          (isCompact_closedBall (0:E) d).of_isClosed_subset
            (IsUltrametricDist.isClosed_ball 0 d) ball_subset_closedBall
        obtain ⟨k₀,hk⟩ := (main j cj maxj e ej en L lk isOpen_ball (ds.trans sub)).2
        obtain ⟨R,hR⟩ := w _ (ti L lk isOpen_ball) ((supp L).trans ds)
        have large : Tendsto (fun k : ℕ => q^(k*b)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hq).comp
            (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hb) tendsto_id)
        obtain ⟨k,le,big⟩ := ((eventually_ge_atTop k₀).and
          (large.eventually (eventually_gt_atTop (R * ‖t‖)))).exists
        let r := π^(-((k*b:ℕ):ℤ))
        have bound : R < ‖r * t⁻¹‖ := by
          rw [norm_mul,norm_inv,← div_eq_mul_inv,lt_div_iff₀ (norm_pos_iff.mpr (nz t ht))]
          simpa only [r,zpow_neg,zpow_natCast,norm_inv,norm_pow,hpn,inv_pow,inv_inv] using big
        have zero := hR (t • e) ve _ (mul r (powers _) _ (inv t ht)) bound
        apply (hk k le).2
        change osc (ind L) e r = 0
        unfold osc at zero ⊢
        simpa only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,
          neg_mul,inv_mul_cancel_right₀ (nz t ht)] using zero
      rintro x ⟨hx,xn⟩
      exact (closure_minimal inc (closed S) hx).resolve_left xn
  let A := {r:F | r ≠ 0}
  have allEq := eqn A (fun _ h => h) (fun _ h => inv_ne_zero h)
    (fun _ h _ h' => mul_ne_zero h h') (fun _ => zpow_ne_zero _ hp)
  have disc := eqn {r:F | ∃ k:ℤ,r=π^k}
    (by rintro _ ⟨k,rfl⟩; exact zpow_ne_zero _ hp)
    (by rintro _ ⟨k,rfl⟩; exact ⟨-k,(zpow_neg _ _).symm⟩)
    (by rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩; exact ⟨k+l,(zpow_add₀ hp _ _).symm⟩)
    (fun k => ⟨k,rfl⟩)
  have sm (t:F) (ht:t ≠ 0) (x:E) (hx:x ∈ bad A) : t • x ∈ bad A := by
    rw [allEq] at hx ⊢
    refine ⟨?_,smul_ne_zero ht (show x ≠ 0 from hx.2)⟩
    have h : Continuous (fun y:E => t • y) := by fun_prop
    apply closure_minimal (t := (fun y:E => t • y) ⁻¹' closure (cone A)) _ (isClosed_closure.preimage h) hx.1
    rintro _ ⟨i,ci,r,hr,y,hy,rfl⟩
    exact subset_closure (show t • r • y ∈ cone A from ⟨i,ci,t*r,mul_ne_zero ht hr,y,hy,(mul_smul _ _ _).symm⟩)
  refine ⟨⟨closed A,?_,allEq.le⟩,main,allEq,disc,?_⟩
  · intro t ht x
    exact ⟨fun h => by simpa [inv_smul_smul₀ ht] using sm _ (inv_ne_zero ht) _ h,sm t ht x⟩
  · intro posbad
    change posbad = (fun x:E => -x) '' (closure (cone A) \ {0})
    rw [← allEq]
    ext x
    constructor
    · rintro ⟨xn,h⟩
      refine ⟨-x,⟨neg_ne_zero.mpr xn,?_⟩,neg_neg x⟩
      rintro ⟨U,V,u,z,s,v,hx,w⟩
      apply h
      refine ⟨U,(fun y:E => -y) ⁻¹' V,u,z,s,v.preimage continuous_neg,hx,?_⟩
      intro a ha sa
      obtain ⟨R,hR⟩ := w a ha sa
      refine ⟨max R 0,fun y hy r hr => ?_⟩
      have rn := norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) hr)
      simpa [osc] using hR (-y) hy r rn (lt_of_le_of_lt (le_max_left _ _) hr)
    · rintro ⟨y,⟨yn,h⟩,rfl⟩
      refine ⟨neg_ne_zero.mpr yn,?_⟩
      rintro ⟨U,V,u,z,s,v,hy,w⟩
      apply h
      refine ⟨U,(fun y:E => -y) ⁻¹' V,u,z,s,v.preimage continuous_neg,hy,?_⟩
      intro a ha sa
      obtain ⟨R,hR⟩ := w a ha sa
      refine ⟨R,fun x hx r _ hr => ?_⟩
      simpa [osc] using hR (-x) hx r hr
