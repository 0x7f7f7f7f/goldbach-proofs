import Mathlib

section
open scoped Classical in
private theorem hcb21p0 : ((∀ (F A:Type) [Field F] (r n:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:A → Fin n → (Fin r → ℚ) →ₗ[ℚ] ℚ)
 (coeffE coeffe:A → Fin n → F) (η:A → Fin r → ℚ) (M:ℚ),
 let len:=fun v:Fin r → ℚ => ∑ i,∑ j,Q i j*v i*v j
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<len v) →
 (∀ a,len (η a)=M) →
 (∀ a i,coeffE a i≠0 → 1≤α a i (η a)) →
 (∀ a i,coeffe a i=if α a i (η a)=1 then coeffE a i else 0) →
 (∀ a v,(∀ i,coeffE a i≠0 → 1≤α a i v) → M≤len v) →
 ∀ a v,(∀ i,coeffe a i≠0 → 1≤α a i v) →
 (∃ δ:ℚ,0<δ ∧ ∀ u:ℚ,0<u → u<δ →
   ∀ i,coeffE a i≠0 → 1≤α a i ((1-u) • η a+u • v)) ∧ M≤len v)) := by
  classical
  intro F A _ r n Q α coeffE coeffe η M len _ hpos hη hα he hmin a v hv
  have hnear : ∀ᶠ u : ℚ in nhds 0, 0 < u → ∀ i, coeffE a i ≠ 0 →
      1 ≤ α a i ((1-u) • η a + u • v) := by
    have h : ∀ᶠ u : ℚ in nhds 0, ∀ i, 0 < u → coeffE a i ≠ 0 →
        1 ≤ α a i ((1-u) • η a + u • v) := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : α a i (η a) = 1
      · filter_upwards with u hu hc
        have hv' := hv i (by simpa [he,hi] using hc)
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hi]
        nlinarith
      by_cases hc : coeffE a i = 0
      · simp [hc]
      have hlt : 1 < α a i (η a) := lt_of_le_of_ne (hα a i hc) (Ne.symm hi)
      have hm : Continuous (fun u : ℚ => (1-u)*α a i (η a) + u*α a i v) := by fun_prop
      filter_upwards [hm.continuousAt.eventually
        (lt_mem_nhds (show 1 < (1-(0:ℚ))*α a i (η a) + 0*α a i v by simpa using hlt))]
          with u hu
      intro _ _
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact le_of_lt hu
    exact h.mono fun _ hu ht i => hu i ht
  obtain ⟨l,δ,⟨hl,hδ⟩,hball⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  have step (u : ℚ) (hu : 0 < u) (huδ : u < δ) : ∀ i, coeffE a i ≠ 0 →
      1 ≤ α a i ((1-u) • η a + u • v) :=
    hball (show u ∈ Set.Ioo l δ from ⟨hl.trans hu,huδ⟩) hu
  refine ⟨⟨δ,hδ,step⟩,?_⟩
  let u := min (δ/2) (1/2)
  have hu : 0 < u := by unfold u; positivity
  have huδ : u < δ := (min_le_left _ _).trans_lt (by linarith)
  have hu1 : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hm := hmin a _ (step u hu huδ)
  have hlen : len ((1-u) • η a + u • v) =
      (1-u)*len (η a) + u*len v - u*(1-u)*len (η a-v) := by
    simp only [len, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hd : 0 ≤ len (η a-v) := by
    by_cases h : η a - v = 0
    · rw [h]; simp [len]
    · exact (hpos _ h).le
  rw [hlen,hη] at hm
  apply le_of_mul_le_mul_left _ hu
  linarith [mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hu1.le)) hd]
end

section
open scoped Classical in
private theorem hcGrade : ((∀ (F:Type) [Field F] (n:ℕ) (w:Fin n → ℚ)
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (B:Matrix (Fin n) (Fin n) F) (e E:Fin n → F),
 let pair:=fun x y:Fin n → F => ∑ i,∑ j,B i j*x i*y j
 (∀ x,br x x=0) →
 (∀ A X Y,pair (br A X) Y+pair X (br A Y)=0) →
 Matrix.det B≠0 → (∀ i j,B i j=B j i) →
 (∀ i j,w i+w j≠0 → B i j=0) →
 (∀ x y a b,(∀ i,w i≠a → x i=0) → (∀ i,w i≠b → y i=0) →
   ∀ i,w i≠a+b → br x y i=0) →
 (∀ i,w i≠1 → e i=0) → (∀ i,w i≤1 → E i=e i) →
 (∀ x,(∀ i,0≤w i → x i=0) → br x e=0 → x=0) →
 (∀ j:ℚ,j<0 → ∀ x,(∀ i,w i≠j → x i=0) → br x e=0 → x=0) ∧
 (∀ j:ℚ,0≤j → ∀ y,(∀ i,w i≠j+1 → y i=0) →
   ∃ x,(∀ i,w i≠j → x i=0) ∧ br x e=y))) := by
  classical
  intro F _ n w br B e E pair halt hinv hd _ hw hbr he _ hk
  refine ⟨fun j hj x hx => hk x (fun i hi => hx i (by linarith)), ?_⟩
  intro j hj y hy
  let v (i : Fin n) : Fin n → F := Pi.single i (1 : F)
  have decomp (x : Fin n → F) : x = ∑ i, x i • v i := by
    ext k
    simp [v, Finset.sum_apply, Pi.single_apply]
  let L := br.flip e
  have hL (i k : Fin n) (h : w k ≠ w i + 1) : L (v i) k = 0 := by
    apply hbr (v i) e (w i) 1 _ he k h
    intro l hl
    exact Pi.single_eq_of_ne (fun hh => hl (congrArg w hh)) _
  let proj (a : ℚ) (x : Fin n → F) (i : Fin n) := if w i = a then x i else 0
  have projL (a : ℚ) (x : Fin n → F) : L (proj a x) = proj (a+1) (L x) := by
    have expand (u : Fin n → F) (k : Fin n) : L u k = ∑ i, u i * L (v i) k := by
      conv => lhs; rw [decomp u]
      simp [map_sum, Finset.sum_apply]
    funext k
    rw [expand]
    change _ = if w k = a + 1 then L x k else 0
    rw [expand, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ht : w k = w i + 1
    · simp [proj, ht]
    · simp [hL i k ht]
  suffices hy' : y ∈ LinearMap.range L by
    obtain ⟨x,hx⟩ := hy'
    refine ⟨proj j x, fun i hi => ite_eq_right hi, ?_⟩
    change L (proj j x) = y
    rw [projL,hx]
    ext i
    by_cases hi : w i = j+1
    · simp [proj, hi]
    · simp [proj, hi, hy i hi]
  by_contra h
  obtain ⟨f,hfy,hf⟩ := Submodule.exists_le_ker_of_notMem h
  have hp (x z : Fin n → F) : pair x z = ∑ i, x i * B.mulVec z i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  let c := fun i => f (v i)
  let z := B⁻¹.mulVec c
  have bz : B.mulVec z = c := by
    unfold z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  have rep (x : Fin n → F) : pair x z = f x := by
    rw [hp, bz]
    conv => rhs; rw [decomp x]
    simp [map_sum, c]
  have anti (x : Fin n → F) : br e x = -L x := by
    have h0 := halt (e+x)
    rw [map_add br, LinearMap.add_apply, map_add, map_add, halt, halt, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hz : L z = 0 := by
    have hzero : B.mulVec (br e z) = 0 := by
      funext i
      have hh := hinv e (v i) z
      rw [rep, anti, map_neg, show f (L (v i)) = 0 from hf ⟨v i,rfl⟩, hp] at hh
      simpa [v, Pi.single_apply] using hh
    rw [anti] at hzero
    have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hd)
    have hh : -L z = 0 := Matrix.mulVec_injective_of_isUnit hunit (by simpa using hzero)
    exact neg_eq_zero.mp hh
  have hz' : proj (-(j+1)) z = 0 := by
    refine hk _ (fun i hi => ite_eq_right (by linarith)) ?_
    change L (proj _ _) = 0
    rw [projL,hz]
    simp [proj,funext_iff]
  apply hfy
  rw [← rep]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hi : w i = j+1
  · by_cases hpair : w i + w k = 0
    · have hzk : z k = 0 := by simpa [proj, show w k = -(j+1) by linarith] using congrFun hz' k
      simp [hzk]
    · simp [hw i k hpair]
  · simp [hy i hi]


open scoped Classical in
private theorem hcTri : ((∀ (F:Type) [Field F] (n:ℕ) (w:Fin n → ℚ)
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (B:Matrix (Fin n) (Fin n) F) (e E:Fin n → F),
 let pair:=fun x y:Fin n → F => ∑ i,∑ j,B i j*x i*y j
 (∀ x,br x x=0) →
 (∀ A X Y,pair (br A X) Y+pair X (br A Y)=0) →
 Matrix.det B≠0 → (∀ i j,B i j=B j i) →
 (∀ i j,w i+w j≠0 → B i j=0) →
 (∀ x y a b,(∀ i,w i≠a → x i=0) → (∀ i,w i≠b → y i=0) →
   ∀ i,w i≠a+b → br x y i=0) →
 (∀ i,w i≠1 → e i=0) → (∀ i,w i≤1 → E i=e i) →
 (∀ x,(∀ i,0≤w i → x i=0) → br x e=0 → x=0) →
 (∀ j:ℚ,0≤j → ∀ y,(∀ i,w i≠j+1 → y i=0) →
   ∃ x,(∀ i,w i≠j → x i=0) ∧ br x e=y) →
 (∀ x,(∀ i,w i<0 → x i=0) → ∀ i,w i<1 → br x E i=0) ∧
 ∀ y,(∀ i,w i<1 → y i=0) → ∃ x,(∀ i,w i<0 → x i=0) ∧ br x E=y)) := by
  classical
  intro F _ n w br B e E pair _ _ _ _ _ hgr he hE _ hsur
  have slot (x y : Fin n → F) (i : Fin n)
      (hs : ∀ j k, x j ≠ 0 → y k ≠ 0 → w i ≠ w j + w k) : br x y i = 0 := by
    rw [← Finset.univ_sum_single x, ← Finset.univ_sum_single y, map_sum br,
      LinearMap.sum_apply,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hx : x j = 0
    · simp [hx]
    by_cases hy : y k = 0
    · simp [hy]
    apply hgr _ _ (w j) (w k) _ _ i (hs j k hx hy)
    · exact fun l hl => Pi.single_eq_of_ne (fun h => hl (congrArg w h)) _
    · exact fun l hl => Pi.single_eq_of_ne (fun h => hl (congrArg w h)) _
  constructor
  · intro x hx i hi
    apply slot
    intro j k hj hk
    have hj' := le_of_not_gt (fun h => hj (hx j h))
    have hk' : 1 ≤ w k := le_of_not_gt fun h => hk ((hE k h.le).trans (he k h.ne))
    linarith
  have aux (s : Finset (Fin n)) : ∀ y : Fin n → F,
      (∀ i, y i ≠ 0 → 1 ≤ w i ∧ ∀ j, w i ≤ w j → j ∈ s) →
      ∃ x : Fin n → F, (∀ i, w i < 0 → x i = 0) ∧ br x E = y := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro y hy
      by_cases hy0 : y = 0
      · exact ⟨0,fun _ _ => rfl,by simp [hy0]⟩
      have hne : (Finset.univ.filter (fun i => y i ≠ 0)).Nonempty := by
        by_contra hem
        exact hy0 (funext fun i => by
          change y i = 0
          by_contra h
          exact hem ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image _ w hne
      have hky := hy k (Finset.mem_filter.mp hk).2
      let z := fun i => if w i = w k then y i else 0
      obtain ⟨x,hx,hxe⟩ := hsur (w k - 1) (sub_nonneg.mpr hky.1) z (by
        intro i hi
        rw [sub_add_cancel] at hi
        exact ite_eq_right hi)
      have ht (i : Fin n) (hi : w i ≤ w k) : br x (E-e) i = 0 := by
        apply slot
        intro j l hj hl
        have hj' : w j = w k - 1 := by_contra fun h => hj (hx j h)
        have hl' : 1 < w l := lt_of_not_ge fun h => hl (sub_eq_zero.mpr (hE l h))
        linarith
      let r := y - br x E
      have hr (i) (hi : r i ≠ 0) : w k < w i := by
        by_contra! h
        have h1 := ht i h
        rw [map_sub, Pi.sub_apply, hxe, sub_eq_zero] at h1
        apply hi
        change y i - br x E i = 0
        rw [h1]
        by_cases h2 : w i = w k
        · simp [z,h2]
        have hyi : y i = 0 := by
          by_contra h3
          exact h2 (le_antisymm h (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩)))
        simp [z,h2,hyi]
      obtain ⟨u,hu,hur⟩ := ih (s.erase k)
        (Finset.erase_ssubset (hky.2 k le_rfl)) r (by
          intro i hi
          have hi' := hr i hi
          refine ⟨hky.1.trans hi'.le,fun j hj => Finset.mem_erase.mpr ⟨?_,hky.2 j (hi'.le.trans hj)⟩⟩
          exact fun heq => (hi'.trans_le hj).ne (congrArg w heq.symm))
      refine ⟨u+x,fun i hi => ?_,?_⟩
      · rw [Pi.add_apply,hu i hi,hx i (by linarith [hky.1]),zero_add]
      · rw [map_add,LinearMap.add_apply,hur,sub_add_cancel]
  intro y hy
  exact aux Finset.univ y fun i hi =>
    ⟨le_of_not_gt (fun h => hi (hy i h)),fun _ _ => Finset.mem_univ _⟩


open scoped Classical in
private theorem hcb21p1 : ((∀ (F:Type) [Field F] (n:ℕ) (w:Fin n → ℚ)
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (B:Matrix (Fin n) (Fin n) F) (e E:Fin n → F),
 let pair:=fun x y:Fin n → F => ∑ i,∑ j,B i j*x i*y j
 (∀ x,br x x=0) →
 (∀ A X Y,pair (br A X) Y+pair X (br A Y)=0) →
 Matrix.det B≠0 → (∀ i j,B i j=B j i) →
 (∀ i j,w i+w j≠0 → B i j=0) →
 (∀ x y a b,(∀ i,w i≠a → x i=0) → (∀ i,w i≠b → y i=0) →
   ∀ i,w i≠a+b → br x y i=0) →
 (∀ i,w i≠1 → e i=0) → (∀ i,w i≤1 → E i=e i) →
 (∀ x,(∀ i,0≤w i → x i=0) → br x e=0 → x=0) →
 (∀ j:ℚ,j<0 → ∀ x,(∀ i,w i≠j → x i=0) → br x e=0 → x=0) ∧
 (∀ j:ℚ,0≤j → ∀ y,(∀ i,w i≠j+1 → y i=0) →
   ∃ x,(∀ i,w i≠j → x i=0) ∧ br x e=y) ∧
 (∀ x,(∀ i,w i<0 → x i=0) → ∀ i,w i<1 → br x E i=0) ∧
 ∀ y,(∀ i,w i<1 → y i=0) → ∃ x,(∀ i,w i<0 → x i=0) ∧ br x E=y)) := by
  classical
  intro F _ n w br B e E pair alt inv hd sym hw hbr he hE hk
  have h := hcGrade F n w br B e E alt inv hd sym hw hbr he hE hk
  exact ⟨h.1,h.2,hcTri F n w br B e E alt inv hd sym hw hbr he hE hk h.2⟩
end

section
open scoped Classical in
private theorem hcb21p2 : ((∀ (F V L P:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
 [NormedAddCommGroup L] [NormedSpace F L] [FiniteDimensional F L]
 [Group P] (act:P → L ≃L[F] L) (E:L) (f:V → L) (D:V →L[F] L),
 (∀ X,act 1 X=X) → (∀ g h X,act (g*h) X=act g (act h X)) →
 f 0=E → HasStrictFDerivAt f D 0 → Function.Surjective D →
 (∀ᶠ x in nhds (0:V),∃ p:P,act p E=f x) →
 IsOpen {Z:L | ∃ p:P,act p E=Z})) := by
  classical
  intro F V L P _ _ _ _ _ _ _ _ _ act E f D h1 hmul h0 hf hs hlocal
  let := FiniteDimensional.completeSpace F V
  let := FiniteDimensional.completeSpace F L
  have he : Filter.map f (nhds 0) = nhds E := by
    rw [hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs), h0]
  have hn : {Z : L | ∃ p : P,act p E=Z} ∈ nhds E := by
    rw [← he]
    exact hlocal
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,rfl⟩
  have ha : Filter.Tendsto (act p⁻¹) (nhds (act p E)) (nhds E) := by
    have heq : act p⁻¹ (act p E) = E := by rw [← hmul,inv_mul_cancel,h1]
    simpa only [ContinuousAt,heq] using (act p⁻¹).continuous.continuousAt (x := act p E)
  refine Filter.mem_of_superset (ha hn) ?_
  rintro Z ⟨q,hq⟩
  change act q E = act p⁻¹ Z at hq
  exact ⟨p*q,by rw [hmul,hq,← hmul,mul_inv_cancel,h1]⟩
end

section
open scoped Classical in
private theorem hcb21p3 : ((∀ (G E Q:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
 [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
 (P:Subgroup G) (π:G → Q) (E₀:E),
 Continuous π → Function.Surjective π →
 (∀ g h,π g=π h ↔ g⁻¹*h∈P) →
 (∀ g:G,g • E₀=E₀ → g∈P) →
 (∀ q:Q,∃ U:Set Q,IsOpen U ∧ q∈U ∧
   ∃ s:Q → G,ContinuousOn s U ∧ ∀ x∈U,π (s x)=x) →
 ∃ (r:ℕ) (C:Fin r → Set Q) (s:Fin r → Q → G),
 (⋃ i,C i)=Set.univ ∧
 (∀ i,IsCompact (C i) ∧ IsOpen (C i) ∧ ContinuousOn (s i) (C i) ∧
   ∀ q∈C i,π (s i q)=q) ∧
 (∀ i j,i≠j → Disjoint (C i) (C j)) ∧
 ∀ Y:E,(∃ g:G,g • E₀=Y) →
 ∃! z:(Σ i:Fin r,{q:Q // q∈C i}×{Z:E // ∃ p∈P,p • E₀=Z}),
   s z.1 z.2.1.val • z.2.2.val=Y)) := by
  classical
  intro G E Q _ _ _ _ _ _ _ _ _ _ P π E₀ _ _ hcos hstab hsec
  choose U hu hx hsecU using hsec
  choose t ht hπ using hsecU
  choose V hv hy hsub using fun q => exists_isClopen_mem_of_isOpen (hu q) (hx q)
  have cov : Set.univ ⊆ ⋃ q, V q := fun x _ => Set.mem_iUnion.mpr ⟨x,hy x⟩
  obtain ⟨a,ha⟩ := isCompact_univ.elim_finite_subcover V (fun q => (hv q).isOpen) cov
  let n := Fintype.card ↥a
  let e : Fin n ≃ ↥a := (Fintype.equivFin ↥a).symm
  let B := fun i : Fin n => V (e i).val
  let C := disjointed B
  let s := fun i : Fin n => t (e i).val
  have hc : (⋃ i, C i) = Set.univ := by
    unfold C
    rw [iUnion_disjointed]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp (ha (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨j,hj⟩,by simpa only [B,e.apply_symm_apply]⟩
  have sub (i : Fin n) : C i ⊆ U (e i).val := (disjointed_subset B i).trans (hsub _)
  have right (i : Fin n) (q : Q) (h : q ∈ C i) : π (s i q) = q :=
    hπ _ _ (sub i h)
  have hd (i j : Fin n) (h : i ≠ j) : Disjoint (C i) (C j) := disjoint_disjointed B h
  refine ⟨n,C,s,hc,?_,hd,?_⟩
  · intro i
    have h : IsClopen (C i) := by
      unfold C
      rw [disjointed_eq_inter_compl]
      exact (hv _).inter (isClopen_iInter_of_finite fun _ =>
        isClopen_iInter_of_finite fun _ => (hv _).compl)
    exact ⟨h.isClosed.isCompact,h.isOpen,(ht _).mono (sub i),right i⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ (π g) : π g ∈ ⋃ i, C i)
  have hp := (hcos _ g).mp (right i (π g) hi)
  refine ⟨⟨i,⟨π g,hi⟩,⟨_,_,hp,rfl⟩⟩,?_,?_⟩
  · change s i (π g) • ((s i (π g))⁻¹ * g) • E₀ = g • E₀
    rw [mul_smul,smul_inv_smul]
  rintro ⟨j,⟨q,hq⟩,⟨_,p,hp',rfl⟩⟩ he
  change s j q • p • E₀ = g • E₀ at he
  have hqg : q = π g := by
    calc
      q = π (s j q) := (right j q hq).symm
      _ = π (s j q * p) := (hcos _ _).mpr (by rwa [inv_mul_cancel_left])
      _ = π g := (hcos _ _).mpr (hstab _ (by rw [mul_smul,← he,← mul_smul (s j q) p,inv_smul_smul]))
  subst q
  have hji : j = i := by
    by_contra h
    exact Set.disjoint_left.mp (hd j i h) hq hi
  subst j
  have heq : p • E₀ = ((s i (π g))⁻¹ * g) • E₀ := by
    rw [mul_smul,← he,inv_smul_smul]
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  refine Prod.ext ?_ ?_
  · rfl
  exact Subtype.ext heq
end

section
open scoped Classical in
private theorem hcb21p4 : ((∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (br:E →ₗ[F] E →ₗ[F] E) (Z:E) (H p L:Submodule F E),
 IsCompl H p → LinearMap.ker (br.flip Z)≤p →
 (∀ A∈p,br A Z∈L) → (∀ V∈L,∃ A∈p,br A Z=V) →
 ∃ Φ:(H×L) ≃ₗ[F] LinearMap.range (br.flip Z),
   ∀ A:H,∀ V:L,(Φ (A,V)).val=br A.val Z+V.val)) := by
  classical
  intro F E _ _ _ br Z H p L hc hk hp hL
  let T := br.flip Z
  let f : (H × L) →ₗ[F] E := (T.comp H.subtype).coprod L.subtype
  have hm (u : H × L) : f u ∈ LinearMap.range T := by
    obtain ⟨x,_,hx⟩ := hL u.2 u.2.property
    refine ⟨u.1.val + x,?_⟩
    change T (u.1.val + x) = T u.1.val + u.2.val
    rw [map_add, show T x = u.2.val from hx]
  let g := f.codRestrict (LinearMap.range T) hm
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).2
    rintro ⟨a,b⟩ hab
    have he : T a.val + b.val = 0 := congrArg Subtype.val hab
    obtain ⟨x,hx,hxb⟩ := hL b b.property
    have hak : a.val + x ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker,map_add,show T x = b.val from hxb,he]
    have hap : a.val ∈ p := by simpa using p.sub_mem (hk hak) hx
    have ha : a.val = 0 := (Submodule.disjoint_def.mp hc.disjoint a.val a.property hap)
    rw [ha,map_zero,zero_add] at he
    exact Prod.ext (Subtype.ext ha) (Subtype.ext he)
  have hsur : Function.Surjective g := by
    rintro ⟨_,x,rfl⟩
    have hx : x ∈ H ⊔ p := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨(⟨a,ha⟩,⟨T b,hp b hb⟩),Subtype.ext ?_⟩
    exact (map_add T a b).symm
  exact ⟨LinearEquiv.ofBijective g ⟨hinj,hsur⟩, fun _ _ => rfl⟩
end

theorem Conjectures.EdgePublic.HcLowestWeightOrbitFiberCharts : (by
  classical
  exact ((∀ (F A:Type) [Field F] (r n:ℕ) (Q:Matrix (Fin r) (Fin r) ℚ)
 (α:A → Fin n → (Fin r → ℚ) →ₗ[ℚ] ℚ)
 (coeffE coeffe:A → Fin n → F) (η:A → Fin r → ℚ) (M:ℚ),
 let len:=fun v:Fin r → ℚ => ∑ i,∑ j,Q i j*v i*v j
 (∀ i j,Q i j=Q j i) → (∀ v,v≠0 → 0<len v) →
 (∀ a,len (η a)=M) →
 (∀ a i,coeffE a i≠0 → 1≤α a i (η a)) →
 (∀ a i,coeffe a i=if α a i (η a)=1 then coeffE a i else 0) →
 (∀ a v,(∀ i,coeffE a i≠0 → 1≤α a i v) → M≤len v) →
 ∀ a v,(∀ i,coeffe a i≠0 → 1≤α a i v) →
 (∃ δ:ℚ,0<δ ∧ ∀ u:ℚ,0<u → u<δ →
   ∀ i,coeffE a i≠0 → 1≤α a i ((1-u) • η a+u • v)) ∧ M≤len v) ∧
(∀ (F:Type) [Field F] (n:ℕ) (w:Fin n → ℚ)
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (B:Matrix (Fin n) (Fin n) F) (e E:Fin n → F),
 let pair:=fun x y:Fin n → F => ∑ i,∑ j,B i j*x i*y j
 (∀ x,br x x=0) →
 (∀ A X Y,pair (br A X) Y+pair X (br A Y)=0) →
 Matrix.det B≠0 → (∀ i j,B i j=B j i) →
 (∀ i j,w i+w j≠0 → B i j=0) →
 (∀ x y a b,(∀ i,w i≠a → x i=0) → (∀ i,w i≠b → y i=0) →
   ∀ i,w i≠a+b → br x y i=0) →
 (∀ i,w i≠1 → e i=0) → (∀ i,w i≤1 → E i=e i) →
 (∀ x,(∀ i,0≤w i → x i=0) → br x e=0 → x=0) →
 (∀ j:ℚ,j<0 → ∀ x,(∀ i,w i≠j → x i=0) → br x e=0 → x=0) ∧
 (∀ j:ℚ,0≤j → ∀ y,(∀ i,w i≠j+1 → y i=0) →
   ∃ x,(∀ i,w i≠j → x i=0) ∧ br x e=y) ∧
 (∀ x,(∀ i,w i<0 → x i=0) → ∀ i,w i<1 → br x E i=0) ∧
 ∀ y,(∀ i,w i<1 → y i=0) → ∃ x,(∀ i,w i<0 → x i=0) ∧ br x E=y) ∧
(∀ (F V L P:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
 [NormedAddCommGroup L] [NormedSpace F L] [FiniteDimensional F L]
 [Group P] (act:P → L ≃L[F] L) (E:L) (f:V → L) (D:V →L[F] L),
 (∀ X,act 1 X=X) → (∀ g h X,act (g*h) X=act g (act h X)) →
 f 0=E → HasStrictFDerivAt f D 0 → Function.Surjective D →
 (∀ᶠ x in nhds (0:V),∃ p:P,act p E=f x) →
 IsOpen {Z:L | ∃ p:P,act p E=Z}) ∧
(∀ (G E Q:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
 [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
 (P:Subgroup G) (π:G → Q) (E₀:E),
 Continuous π → Function.Surjective π →
 (∀ g h,π g=π h ↔ g⁻¹*h∈P) →
 (∀ g:G,g • E₀=E₀ → g∈P) →
 (∀ q:Q,∃ U:Set Q,IsOpen U ∧ q∈U ∧
   ∃ s:Q → G,ContinuousOn s U ∧ ∀ x∈U,π (s x)=x) →
 ∃ (r:ℕ) (C:Fin r → Set Q) (s:Fin r → Q → G),
 (⋃ i,C i)=Set.univ ∧
 (∀ i,IsCompact (C i) ∧ IsOpen (C i) ∧ ContinuousOn (s i) (C i) ∧
   ∀ q∈C i,π (s i q)=q) ∧
 (∀ i j,i≠j → Disjoint (C i) (C j)) ∧
 ∀ Y:E,(∃ g:G,g • E₀=Y) →
 ∃! z:(Σ i:Fin r,{q:Q // q∈C i}×{Z:E // ∃ p∈P,p • E₀=Z}),
   s z.1 z.2.1.val • z.2.2.val=Y) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
 (br:E →ₗ[F] E →ₗ[F] E) (Z:E) (H p L:Submodule F E),
 IsCompl H p → LinearMap.ker (br.flip Z)≤p →
 (∀ A∈p,br A Z∈L) → (∀ V∈L,∃ A∈p,br A Z=V) →
 ∃ Φ:(H×L) ≃ₗ[F] LinearMap.range (br.flip Z),
   ∀ A:H,∀ V:L,(Φ (A,V)).val=br A.val Z+V.val))) := by
  exact ⟨hcb21p0, hcb21p1, hcb21p2, hcb21p3, hcb21p4⟩
