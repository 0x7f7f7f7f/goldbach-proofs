import Mathlib

section
open Filter Topology in
open scoped Classical in
private theorem hcc35p0 : ((∀ (F:Type) [NontriviallyNormedField F] (n:ℕ)
 (G:Subgroup (Matrix (Fin n) (Fin n) F)ˣ)
 (θ:(Matrix (Fin n) (Fin n) F)ˣ) (w:Fin n → ℤ)
 (d:Fˣ →* (Matrix (Fin n) (Fin n) F)ˣ),
 let H := (Matrix (Fin n) (Fin n) F)ˣ
 let C := {z:H | ∃ g:G, z=g.val*θ}
 let P := {g:H | g∈G ∧ ∀ i j, w j<w i → (g:Matrix (Fin n) (Fin n) F) i j=0}
 let M := {g:H | g∈G ∧ ∀ i j, w i≠w j → (g:Matrix (Fin n) (Fin n) F) i j=0}
 let N := fun b:Bool => {g:H | g∈G ∧ ∀ i j,
   (if b then w i≤w j else w j≤w i) →
     (g:Matrix (Fin n) (Fin n) F) i j=if i=j then 1 else 0}
 let zero := fun z:H => ∀ i j, w j<w i → (z:Matrix (Fin n) (Fin n) F) i j=0
 (∀ g:H, g∈G ↔ θ*g*θ⁻¹∈G) →
 IsClosed {a:Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F |
   ∃ z∈C, a=((z:Matrix (Fin n) (Fin n) F),(↑z⁻¹:Matrix (Fin n) (Fin n) F))} →
 (∀ a, d a∈G) →
 (∀ a i j, (↑(d a):Matrix (Fin n) (Fin n) F) i j=
   if i=j then (a:F)^(w i) else 0) →
 ∀ z∈C, zero z → ∃ h∈C,
 (∀ i j, (h:Matrix (Fin n) (Fin n) F) i j=
   if w i=w j then (z:Matrix (Fin n) (Fin n) F) i j else 0) ∧
 Filter.Tendsto (fun a:Fˣ => (d a)⁻¹*z*d a)
   (Filter.comap (fun a:Fˣ => (a:F)) (nhds (0:F))) (nhds h) ∧
 (∀ a, h*d a=d a*h) ∧
 (fun u:H => h*u*h⁻¹) '' P=P ∧ (fun u:H => h*u*h⁻¹) '' M=M ∧
 (∀ b, (fun u:H => h*u*h⁻¹) '' N b=N b) ∧
 {u:H | u∈C ∧ zero u}={u:H | ∃ p∈P, u=p*h})) := by
  classical
  intro F _ n G θ w d H C P M N zero hθ hcl hG hd z hz ht
  let L := Filter.comap (fun a:Fˣ => (a:F)) (𝓝 (0:F))
  have hnb : L.NeBot := by
    apply Filter.comap_neBot
    intro t ht'
    have he : ∀ᶠ x in 𝓝[≠] (0:F), x∈t ∧ x≠0 :=
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds ht')).and self_mem_nhdsWithin
    obtain ⟨a,ha,hne⟩ := he.exists
    exact ⟨Units.mk0 a hne,ha⟩
  let D (u : H) : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j => if w i=w j then u.val i j else 0
  let f (a : Fˣ) (u : H) := (d a)⁻¹*u*d a
  have hdiag (a : Fˣ) : (d a).val = Matrix.diagonal (fun i => (a:F)^(w i)) := by
    ext i j
    rw [hd,Matrix.diagonal_apply]
  have hentry (a : Fˣ) (u : H) (i j : Fin n) :
      (f a u).val i j = u.val i j * (a:F)^(w j-w i) := by
    unfold f
    rw [← map_inv,Units.val_mul,Units.val_mul,hdiag,hdiag,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Units.val_inv_eq_inv_val,inv_zpow,sub_eq_add_neg,zpow_add₀ a.ne_zero,
      zpow_neg]
    ring
  have hlim (u : H) (hu : zero u) : Tendsto (fun a => (f a u).val) L (𝓝 (D u)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun a => (f a u).val i j) L
      (𝓝 (if w i=w j then u.val i j else 0))
    simp_rw [hentry]
    rcases lt_trichotomy (w i) (w j) with hij|hij|hij
    · rw [ite_eq_right hij.ne]
      have ha : Tendsto (fun a : Fˣ => (a:F)) L (𝓝 0) := tendsto_comap
      have hn : (w j - w i).toNat ≠ 0 := by omega
      have he (a : Fˣ) : (a:F)^(w j-w i) = (a:F)^((w j-w i).toNat) := by
        rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
      simp_rw [he]
      simpa only [zero_pow hn,mul_zero] using
        (ha.pow ((w j-w i).toNat)).const_mul (u.val i j)
    · simp only [hij,ite_true,sub_self,zpow_zero,mul_one]
      exact tendsto_const_nhds
    simp only [hu i j hij,zero_mul,ite_self]
    exact tendsto_const_nhds
  have hti : zero z⁻¹ := by
    let : Invertible z.val := z.isUnit.invertible
    change (z⁻¹).val.BlockTriangular w
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (show z.val.BlockTriangular w from ht)
  have hl := hlim z ht
  have hli : Tendsto (fun a => ((f a z)⁻¹).val) L (𝓝 (D z⁻¹)) := by
    simpa only [f,mul_inv_rev,inv_inv,mul_assoc] using hlim z⁻¹ hti
  have hfc (a : Fˣ) : f a z ∈ C := by
    obtain ⟨g,hg⟩ := hz
    refine ⟨⟨(d a)⁻¹*g.val*(θ*d a*θ⁻¹),
      G.mul_mem (G.mul_mem (G.inv_mem (hG a)) g.property) ((hθ _).mp (hG a))⟩,?_⟩
    change (d a)⁻¹*z*d a = (d a)⁻¹*g.val*(θ*d a*θ⁻¹)*θ
    rw [hg]
    group
  obtain ⟨h,hh,he⟩ := hcl.mem_of_tendsto (hl.prodMk_nhds hli)
    (Eventually.of_forall (fun a => ⟨f a z,hfc a,rfl⟩))
  have h0 : h.val = D z := (congrArg Prod.fst he).symm
  have h1 : (h⁻¹).val = D z⁻¹ := (congrArg Prod.snd he).symm
  have hcon : Tendsto (fun a => f a z) L (𝓝 h) := by
    apply Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
    rw [← h0] at hl
    rw [← h1] at hli
    exact hl.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp hli)
  have hd0 (i j : Fin n) (hij : w i ≠ w j) : h.val i j = 0 := by
    rw [h0]; simp [D,hij]
  have hd1 (i j : Fin n) (hij : w i ≠ w j) : (h⁻¹).val i j = 0 := by
    rw [h1]; simp [D,hij]
  have hcomm (a : Fˣ) : h*d a=d a*h := by
    apply Units.ext
    ext i j
    rw [Units.val_mul,Units.val_mul,hdiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hij : w i = w j
    · rw [hij,mul_comm]
    rw [hd0 i j hij,zero_mul,mul_zero]
  refine ⟨h,hh,fun i j => congrArg (fun A : Matrix (Fin n) (Fin n) F => A i j) h0,hcon,hcomm,?_⟩
  have hnormal (u : H) : h*u*h⁻¹ ∈ G ↔ u ∈ G := by
    obtain ⟨g,hg⟩ := hh
    rw [hg,show g.val*θ*u*(g.val*θ)⁻¹ = g.val*(θ*u*θ⁻¹)*g.val⁻¹ by group, hθ u]
    constructor
    · intro hu
      have hv := G.mul_mem (G.mul_mem (G.inv_mem g.property) hu) g.property
      simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using hv
    exact fun hu => G.mul_mem (G.mul_mem g.property hu) (G.inv_mem g.property)
  have transport (a u : H) (S : ℤ → ℤ → Prop) (A : Matrix (Fin n) (Fin n) F)
      (ha : ∀ i j, w i ≠ w j → a.val i j = 0)
      (hai : ∀ i j, w i ≠ w j → (a⁻¹).val i j = 0)
      (hA : A=0 ∨ A=1)
      (hu : ∀ i j,S (w i) (w j) → u.val i j = A i j) :
      ∀ i j,S (w i) (w j) → (a*u*a⁻¹).val i j = A i j := by
    intro i j hij
    have heq : a.val*A*(a⁻¹).val=A := by
      rcases hA with rfl|rfl
      · rw [mul_zero,zero_mul]
      rw [mul_one,Units.mul_inv]
    calc
      _ = (a.val*A*(a⁻¹).val) i j := by
        rw [Units.val_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : w k = w j
        · rw [Matrix.mul_apply,Matrix.mul_apply]
          congr 1
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : w i = w l
          · rw [hu l k (by rwa [← hl,hk])]
          rw [ha i l hl,zero_mul,zero_mul]
        rw [hai k j hk,mul_zero,mul_zero]
      _ = _ := by rw [heq]
  have himg (V : Set H) (S : ℤ → ℤ → Prop) (A : Matrix (Fin n) (Fin n) F)
      (hA : A=0 ∨ A=1)
      (hV : ∀ u : H,u∈V ↔ u∈G ∧ ∀ i j,S (w i) (w j) → u.val i j = A i j) :
      (fun u:H => h*u*h⁻¹) '' V = V := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨hvG,hv⟩ := (hV v).mp hv
      exact (hV _).mpr ⟨(hnormal v).mpr hvG,transport h v S A hd0 hd1 hA hv⟩
    intro hu
    obtain ⟨huG,hu⟩ := (hV u).mp hu
    have heq : h*(h⁻¹*u*h)*h⁻¹=u := by group
    refine ⟨h⁻¹*u*h,(hV _).mpr ⟨(hnormal _).mp (by rwa [heq]),?_⟩,heq⟩
    have he := transport h⁻¹ u S A hd1 (by rw [inv_inv];exact hd0) hA hu
    rwa [inv_inv] at he
  refine ⟨himg P (fun x y => y<x) 0 (Or.inl rfl) (fun _ => Iff.rfl),
    himg M (fun x y => x≠y) 0 (Or.inl rfl) (fun _ => Iff.rfl),?_,?_⟩
  · intro b
    apply himg (N b) (fun x y => if b then x≤y else y≤x) 1 (Or.inr rfl)
    intro u
    simp only [N,Set.mem_ofPred_eq,Matrix.one_apply]
  have mulZ (u v : H) (hu : zero u) (hv : zero v) : zero (u*v) :=
    (show u.val.BlockTriangular w from hu).mul (show v.val.BlockTriangular w from hv)
  obtain ⟨g,hg⟩ := hh
  ext u
  constructor
  · rintro ⟨⟨a,ha⟩,hu⟩
    have huv : u*h⁻¹ ∈ G := by
      rw [ha,hg,show a.val*θ*(g.val*θ)⁻¹ = a.val*g.val⁻¹ by group]
      exact G.mul_mem a.property (G.inv_mem g.property)
    exact ⟨u*h⁻¹,⟨huv,mulZ u h⁻¹ hu (fun i j hij => hd1 i j hij.ne')⟩,(inv_mul_cancel_right u h).symm⟩
  rintro ⟨p,hp,rfl⟩
  refine ⟨⟨⟨p*g.val,G.mul_mem hp.1 g.property⟩,?_⟩,mulZ p h hp.2 (fun i j hij => hd0 i j hij.ne')⟩
  rw [hg]
  exact (mul_assoc _ _ _).symm
end

section
open scoped Classical in
private theorem hcc35p1 : ((∀ (F X:Type) [NontriviallyNormedField F] [ProperSpace F] [TopologicalSpace X]
 (n m:ℕ) (r:X → Fin n → F) (s:X → Fin m → F),
 Topology.IsClosedEmbedding r → Continuous s →
 ∀ R:ℝ, ∃ S:ℝ, 0<S ∧ ∀ x, ‖r x‖≤R → ‖s x‖≤S)) := by
  classical
  intro F X _ _ _ n m r s hr hs R
  have hk := hr.isCompact_preimage (isCompact_closedBall (0 : Fin n → F) R)
  obtain ⟨S,hS⟩ := hk.bddAbove_image hs.norm.continuousOn
  refine ⟨max 1 S,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  apply le_trans _ (le_max_right _ _)
  exact hS ⟨x,show r x ∈ Metric.closedBall (0 : Fin n → F) R by
    simpa [Metric.mem_closedBall] using hx,rfl⟩
end

section
open scoped Classical in
private theorem hcc35p2 : ((∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 (n:ℕ) (w:Fin n → ℤ),
 let H := (Matrix (Fin n) (Fin n) F)ˣ
 let A := fun z:H => (z:Matrix (Fin n) (Fin n) F)
 let size := fun z:H => max ‖fun ij:Fin n × Fin n => A z ij.1 ij.2‖
   ‖fun ij:Fin n × Fin n => A z⁻¹ ij.1 ij.2‖
 let pos := fun z:H => fun ij:Fin n × Fin n =>
   if w ij.2<w ij.1 then A z ij.1 ij.2 else 0
 ∀ (B C O P N:Set H) (p u:H → H)
 (f:(Fin n × Fin n) → (Fin n × Fin n) → H → F) (q:ℝ),
 IsCompact B → B⊆C → IsOpen O → {z∈B | pos z=0}⊆O → 1<q →
 ContinuousOn p O → ContinuousOn u O →
 (∀ ij kl, ContinuousOn (f ij kl) O) →
 (∀ z∈O, z∈C → z=p z*u z ∧ p z∈P ∧ u z∈N) →
 (∀ z∈O, z∈C → ∀ i j, (A (u z)-1) i j=
   ∑ kl:Fin n × Fin n, pos z kl*f (i,j) kl z) →
 ∃ (c:ℕ) (L₀:ℝ), ∀ z∈B, ∀ L:ℝ, L₀≤L → ‖pos z‖≤q^(-L) →
 z∈O ∧ z=p z*u z ∧ p z∈P ∧ u z∈N ∧ size (p z)≤q^(c:ℝ) ∧ size (u z)≤q^(c:ℝ) ∧
 ‖fun ij:Fin n × Fin n => (A (u z)-1) ij.1 ij.2‖≤q^(-L+c))) := by
  classical
  intro F _ _ n w H A size pos B C O P N p u f q hB hC hO ho hq hp hu hf hg hA
  have hq0 := lt_trans zero_lt_one hq
  have ha : Continuous A := Units.continuous_val
  have hai : Continuous (fun z:H => A z⁻¹) := Units.continuous_coe_inv
  have hsize : Continuous size := by
    unfold size
    apply Continuous.max
    · apply Continuous.norm
      exact continuous_pi fun ij => (ha.matrix_elem ij.1 ij.2)
    · apply Continuous.norm
      exact continuous_pi fun ij => (hai.matrix_elem ij.1 ij.2)
  have hpos : Continuous pos := by
    apply continuous_pi
    intro ij
    unfold pos
    by_cases h : w ij.2 < w ij.1
    · simpa only [ite_eq_left h] using (ha.matrix_elem ij.1 ij.2)
    · simp only [ite_eq_right h]
      exact continuous_const
  have hs : ∃ ε:ℝ, 0<ε ∧ ∀ z∈B, ‖pos z‖≤ε → z∈O := by
    by_cases h : (B \ O).Nonempty
    · obtain ⟨x,hx,hmin⟩ := (hB.diff hO).exists_isMinOn h hpos.norm.continuousOn
      have hx0 : 0 < ‖pos x‖ := norm_pos_iff.mpr (fun he => hx.2 (ho ⟨hx.1,he⟩))
      refine ⟨‖pos x‖/2,half_pos hx0,?_⟩
      intro z hz he
      by_contra hzo
      exact (half_lt_self hx0).not_ge ((hmin (show z ∈ B \ O from ⟨hz,hzo⟩)).trans he)
    · exact ⟨1,zero_lt_one,fun z hz _ => by
        by_contra hzo
        exact h ⟨z,hz,hzo⟩⟩
  obtain ⟨ε,he,hε⟩ := hs
  let K := B ∩ {z | ‖pos z‖ ≤ ε}
  have hk : IsCompact K := hB.inter_right (isClosed_le hpos.norm continuous_const)
  have hko : K ⊆ O := fun z hz => hε z hz.1 hz.2
  let U := fun z:H => fun ij kl => f ij kl z
  have hur : ContinuousOn U O := continuousOn_pi.mpr (fun ij =>
    continuousOn_pi.mpr (fun kl => hf ij kl))
  let W := fun z:H => max (max (size (p z)) (size (u z))) ‖U z‖
  have hW : ContinuousOn W O := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (((continuousOn_iff_continuous_domRestrict.mp (hsize.comp_continuousOn hp)).max
      (continuousOn_iff_continuous_domRestrict.mp (hsize.comp_continuousOn hu))).max
      (continuousOn_iff_continuous_domRestrict.mp hur.norm))
  obtain ⟨D,hD⟩ := hk.bddAbove_image (hW.mono hko)
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt D hq
  obtain ⟨k,hn⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ hq)
  refine ⟨c,k,?_⟩
  intro z hz L hL hz'
  have hk' : z∈K := by
    refine ⟨hz,hz'.trans ?_⟩
    have ht := Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hL)
    rw [Real.rpow_neg hq0.le (k:ℝ),Real.rpow_natCast,← inv_pow] at ht
    exact ht.trans hn.le
  have hzo := hko hk'
  obtain ⟨hzpu,hzp,hzu⟩ := hg z hzo (hC hz)
  have hD' : W z ≤ q^(c:ℝ) := by
    rw [Real.rpow_natCast]
    exact (hD ⟨z,hk',rfl⟩).trans hc.le
  obtain ⟨hpu,hf'⟩ := max_le_iff.mp hD'
  obtain ⟨hp',hu'⟩ := max_le_iff.mp hpu
  refine ⟨hzo,hzpu,hzp,hzu,hp',hu',?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ij
  rw [hA z hzo (hC hz),Real.rpow_add hq0]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro kl _
  rw [norm_mul]
  exact mul_le_mul ((norm_le_pi_norm (pos z) kl).trans hz')
    ((norm_le_pi_norm (U z ij) kl).trans ((norm_le_pi_norm (U z) ij).trans hf'))
    (norm_nonneg _) (by positivity)
end

section
open scoped Classical in
private theorem hcc35p3 : ((∀ (G C:Type) [Group G] [CommGroup C] (ν:G →* C) (θ:G ≃* G),
 (∀ g, ν g=1 → ν (θ g)=1) → ∀ t z, ν t=1 → ν (t⁻¹*z*θ t)=ν z)) := by
  classical
  intro G C _ _ ν θ h t z ht
  rw [map_mul,map_mul,map_inv,ht,h t ht,inv_one,one_mul,mul_one]
end

section
open Polynomial in
open scoped Classical in
private theorem hcc35p4 : ((∀ (K:Type) [Field K] [Infinite K] (n:ℕ)
 (A:Matrix (Fin n) (Fin n) K) (j:Fin n → ℕ),
 (∀ i, 0<j i) →
 let B:Matrix (Fin n) (Fin n) (Polynomial K) := fun i k =>
   (if i=k then 1 else 0)-Polynomial.X^(j i)*Polynomial.C (A i k)
 B.det.coeff 0=1 ∧ ∃ c:K, c≠0 ∧ Polynomial.eval c B.det≠0)) := by
  classical
  intro K _ _ n A j hj B
  have he : (evalRingHom 0).mapMatrix B = 1 := by
    ext i k
    change eval (0:K) (B i k) = _
    unfold B
    rw [eval_sub,eval_mul,eval_pow,eval_X,zero_pow (hj i).ne',zero_mul,sub_zero]
    by_cases h : i=k <;> simp [Matrix.one_apply,h]
  have h0 : B.det.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    change evalRingHom (0:K) B.det = 1
    rw [RingHom.map_det,he,Matrix.det_one]
  refine ⟨h0,?_⟩
  by_contra! h
  have hz : X * B.det = 0 := by
    apply Polynomial.funext
    intro x
    by_cases hx : x=0
    · simp [hx]
    · simp [h x hx]
  have hd := (mul_eq_zero.mp hz).resolve_left X_ne_zero
  rw [hd,coeff_zero] at h0
  exact zero_ne_one h0
end

section
open scoped Classical in
private theorem hcc35p5 : ((∀ (K:Type) [Field K] (r s:ℕ)
 (A:Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K),
 (∀ i j, A (.inr i) (.inl j)=0) →
 (1-(A.submatrix Sum.inr Sum.inr)).det≠0 →
 Function.Surjective (fun x:(Fin r ⊕ Fin s → K) × (Fin r → K) =>
   x.1-A.mulVec x.1+fun i => Sum.elim x.2 (fun _ => 0) i))) := by
  classical
  intro K _ r s A _ hd y
  let B := A.submatrix Sum.inr Sum.inr
  have hu : IsUnit (1-B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun j => y (.inr j))
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at hz
  let x : Fin r ⊕ Fin s → K := Sum.elim (fun _ => 0) z
  refine ⟨⟨x, fun i => y (.inl i) + A.mulVec x (.inl i)⟩,?_⟩
  funext i
  cases i with
  | inl i =>
    change 0 - A.mulVec x (.inl i) + (y (.inl i) + A.mulVec x (.inl i)) = _
    abel
  | inr j =>
    have he : A.mulVec x (.inr j) = B.mulVec z j := by
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,x,B]
    change z j - A.mulVec x (.inr j) + 0 = _
    rw [add_zero,he]
    exact congrFun hz j
end

section
open scoped Classical
namespace C35J
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ}
abbrev R (K : Type) [Field K] (n:ℕ) := MvPolynomial (Fin n) K
noncomputable def sub (z : Fin n → R K n) : R K n →+* R K n := eval₂Hom C z
lemma reduce (I : Ideal (R K n)) (x:Fin n → K) (z:Fin n → R K n)
    (hz : ∀ i,z i-C (x i) ∈ I) (P : R K n) :
    sub z P-C (eval x P) ∈ I := by
  let q := Ideal.Quotient.mk I
  have he : q.comp (sub z) = q.comp (C.comp (eval x)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sub]
    · simp only [sub,RingHom.comp_apply,eval₂Hom_X',eval_X]
      exact Ideal.Quotient.eq.mpr (hz i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he P)
lemma linmul (x:Fin n → K) (v:Fin n → R K n) (P : R K n) (j:Fin n) :
    (∑ i,C (eval x (pderiv i (P*X j)))*v i)=
    (∑ i,C (eval x (pderiv i P))*v i)*C (x j)+C (eval x P)*v j := by
  simp only [pderiv_mul,pderiv_X,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp
set_option maxHeartbeats 650000 in
lemma approx (I : Ideal (R K n)) (k:ℕ) (hk:0<k) (x:Fin n → K) (z v:Fin n → R K n)
    (hz : ∀ i,z i-C (x i) ∈ I) (hv : ∀ i,v i ∈ I^k) (P:R K n) :
    sub (z+v) P-sub z P-(∑ i,C (eval x (pderiv i P))*v i) ∈ I^(k+1) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add P Q hP hQ =>
    simp only [map_add,add_mul,Finset.sum_add_distrib]
    convert (I^(k+1)).add_mem hP hQ using 1
    ring
  | mul_X P j ih =>
    rw [map_mul,map_mul,linmul]
    have h1 (y:Fin n → R K n) (i:Fin n) : sub y (X i)=y i := eval₂Hom_X' ..
    rw [h1,h1,Pi.add_apply]
    have hz' (i:Fin n) : (z+v) i-C (x i) ∈ I := by
      rw [Pi.add_apply,add_sub_right_comm]
      exact I.add_mem (hz i) (Ideal.pow_le_self hk.ne' (hv i))
    have hh : sub (z+v) P-sub z P ∈ I^k := by
      have ht : (∑ i,C (eval x (pderiv i P))*v i) ∈ I^k :=
        Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hv i))
      simpa only [sub_add_cancel] using
        (I^k).add_mem (Ideal.pow_le_pow_right (Nat.le_succ k) ih) ht
    have h2 : (sub (z+v) P-sub z P)*(z j-C (x j)) ∈ I^(k+1) := by
      rw [pow_succ];exact Ideal.mul_mem_mul hh (hz j)
    have h3 : (sub (z+v) P-C (eval x P))*v j ∈ I^(k+1) := by
      rw [pow_succ'];exact Ideal.mul_mem_mul (reduce I x _ hz' _) (hv j)
    have h4 := (I^(k+1)).add_mem ((I^(k+1)).add_mem (Ideal.mul_mem_right (C (x j)) _ ih) h2) h3
    convert h4 using 1
    ring
lemma solver (A : Matrix (Fin n) (Fin n) K) (ha:A.det≠0)
    (I:Ideal (R K n)) (v:Fin n → R K n) (hv:∀ i,v i∈I) :
    ∃ t:Fin n → R K n,(∀ i,t i∈I) ∧ ∀ i,∑ j,C (A i j)*t j=v i := by
  let c : K →+* R K n := C
  let t := ((A⁻¹).map c).mulVec v
  refine ⟨t,?_,?_⟩
  · intro i
    change (∑ j,c (A⁻¹ i j) * v j) ∈ I
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left I (c (A⁻¹ i j)) (hv j))
  · have he : (A.map c).mulVec t=v := by
      unfold t
      rw [Matrix.mulVec_mulVec,← Matrix.map_mul,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha),
          Matrix.map_one _ (map_zero c) (map_one c),Matrix.one_mulVec]
    exact congrFun he
set_option maxHeartbeats 600000 in
theorem inject (f:Fin n → R K n) (x:Fin n → K)
    (ha:(Matrix.det (fun i j => eval x (pderiv j (f i))))≠0)
    (P:R K n) (hp:P≠0) (he:eval₂Hom C f P=0) : False := by
  let I := RingHom.ker (eval (fun i => eval x (f i)))
  let A : Matrix (Fin n) (Fin n) K := fun i j => eval x (pderiv j (f i))
  have ex (k:ℕ) : ∃ z:Fin n → R K n,(∀ i,z i-C (x i) ∈ I) ∧
      ∀ i,X i-sub z (f i) ∈ I^(k+1) := by
    induction k with
    | zero =>
      let z := fun i => (C (x i):R K n)
      have hz (i) : z i-C (x i)∈I := by simp [z]
      refine ⟨z,hz,?_⟩
      intro i
      have hi : X i-C (eval x (f i))∈I := by
        rw [RingHom.mem_ker,map_sub,eval_X,eval_C,sub_self]
      rw [zero_add,pow_one]
      simpa only [sub_sub_sub_cancel_right] using I.sub_mem hi (reduce I x z hz (f i))
    | succ k ih =>
      obtain ⟨z,hz,he⟩ := ih
      obtain ⟨v,hv,hlin⟩ := solver A ha (I^(k+1)) (fun i => X i-sub z (f i)) he
      refine ⟨z+v,fun i => ?_,fun i => ?_⟩
      · rw [Pi.add_apply,add_sub_right_comm]
        exact I.add_mem (hz i) (Ideal.pow_le_self (Nat.succ_ne_zero _) (hv i))
      · have ht := approx I (k+1) (by omega) x z v hz hv (f i)
        have hsum : (∑ j,C (eval x (pderiv j (f i)))*v j)=X i-sub z (f i) := hlin i
        rw [hsum,sub_sub_sub_cancel_right] at ht
        simpa only [neg_sub] using (I^(k+1+1)).neg_mem ht
  apply hp
  suffices P ∈ ⨅ k:ℕ,I^k by
    rw [Ideal.iInf_pow_eq_bot_of_isDomain I (RingHom.ker_ne_top _),Ideal.mem_bot] at this
    exact this
  refine Ideal.mem_iInf.mpr ?_
  intro k
  obtain ⟨z,hz,hk⟩ := ex k
  let q := Ideal.Quotient.mk (I^(k+1))
  have heq : q = q.comp ((sub z).comp (eval₂Hom C f)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [sub]
    · rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_X']
      exact Ideal.Quotient.eq.mpr (hk i)
  have hm : q P=0 := by
    have ht := DFunLike.congr_fun heq P
    simpa only [RingHom.comp_apply,he,map_zero] using ht
  exact Ideal.pow_le_pow_right (Nat.le_succ k) (Ideal.Quotient.eq_zero_iff_mem.mp hm)
end C35J

open scoped Classical in
private theorem hcc35p6 : ((∀ (K:Type) [Field K] (n:ℕ) (f:Fin n → MvPolynomial (Fin n) K)
 (x:Fin n → K),
 (Matrix.det (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))))≠0 →
 ∀ P:MvPolynomial (Fin n) K, P≠0 → MvPolynomial.eval₂Hom MvPolynomial.C f P≠0)) := by
  classical
  exact fun K _ n f x ha P hp he => C35J.inject f x ha P hp he
end

section
open scoped Classical in
private theorem hcc35p7 : ((∀ (X Y I:Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace I]
 (K:Type) [TopologicalSpace K] [T2Space K] [Zero K]
 (f:I × Y → X) (Δ:X → K) (δ:Y → K),
 DenseRange f → Continuous Δ → (∃ x, Δ x≠0) →
 (∀ z:I × Y, Δ (f z)=δ z.2) → ∃ y, δ y≠0)) := by
  classical
  intro X Y I _ _ _ K _ _ _ f Δ δ hd hc hx he
  obtain ⟨x,hx⟩ := hx
  by_contra! h
  have hz : Δ = fun _ => 0 := hd.equalizer hc continuous_const
    (funext fun z => (he z).trans (h z.2))
  exact hx (congrFun hz x)
end

section
open scoped Classical in
private theorem hcc35p8 : ((∀ (K:Type) [Field K] (r s:ℕ)
 (A:Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K),
 (∀ i j, A (.inr i) (.inl j)=0) →
 A.charpoly.comp (Polynomial.X+1)=
   (A.submatrix Sum.inl Sum.inl).charpoly.comp (Polynomial.X+1)*
   (A.submatrix Sum.inr Sum.inr).charpoly.comp (Polynomial.X+1))) := by
  classical
  intro K _ r s A h
  have he : A = Matrix.fromBlocks (A.submatrix Sum.inl Sum.inl)
      (A.submatrix Sum.inl Sum.inr) 0 (A.submatrix Sum.inr Sum.inr) := by
    ext i j
    cases i <;> cases j <;> simp [h]
  conv_lhs => rw [he,Matrix.charpoly_fromBlocks_zero₂₁,Polynomial.mul_comp]
end

section
open scoped Classical in
private theorem hcc35p9 : ((∀ (K X:Type) [Field K] [TopologicalSpace K] [T2Space K]
 [TopologicalSpace X] (r:ℕ) (A B:X → Polynomial K),
 (∀ k, Continuous (fun x => (B x).coeff k)) →
 Dense {x | (A x).coeff 0≠0} →
 (∀ x, ∀ k<r, (A x*B x).coeff k=0) →
 (∀ x, ∀ k<r, (B x).coeff k=0) ∧
 ∀ x, (A x*B x).coeff r=(A x).coeff 0*(B x).coeff r)) := by
  classical
  intro K X _ _ _ _ r A B hc hd hz
  have step (x : X) (k : ℕ) (h : ∀ i < k, (B x).coeff i = 0) :
      (A x * B x).coeff k = (A x).coeff 0 * (B x).coeff k := by
    rw [Polynomial.coeff_mul,Finset.sum_eq_single_of_mem (0,k) (by simp)]
    rintro ⟨i,j⟩ hij hne
    have hsum : i+j=k := by simpa using hij
    have hj : j<k := by
      by_contra! hge
      exact hne (Prod.ext (show i=0 by omega) (show j=k by omega))
    exact mul_eq_zero_of_right _ (h j hj)
  have hB (x : X) (k : ℕ) (hk : k < r) : (B x).coeff k = 0 := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      apply (closure_minimal (s := {y | (A y).coeff 0 ≠ 0}) ?_
        (isClosed_eq (hc k) (continuous_const (y := (0:K))))) (hd x)
      intro y hy
      have he := hz y k hk
      rw [step y k (fun i hi => ih i hi y (hi.trans hk))] at he
      exact (mul_eq_zero.mp he).resolve_left hy
  exact ⟨hB,fun x => step x r (hB x)⟩
end

section
open scoped Classical in
private theorem hcc35p10 : ((∀ (F:Type) [NontriviallyNormedField F] (n:ℕ)
 (K:Set (Matrix (Fin n) (Fin n) F)), IsCompact K →
 ∃ C:ℝ, 0<C ∧ ∀ A∈K, A.det≠0 →
 ‖fun ij:Fin n × Fin n => A⁻¹ ij.1 ij.2‖≤C/‖A.det‖)) := by
  classical
  intro F _ n K hK
  let U := fun (A : Matrix (Fin n) (Fin n) F) =>
    fun ij : Fin n × Fin n => A.adjugate ij.1 ij.2
  have hu : Continuous U := by
    unfold U
    fun_prop
  obtain ⟨C,hC⟩ := hK.bddAbove_image hu.norm.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro A ha _hd
  have he : (fun ij : Fin n × Fin n => A⁻¹ ij.1 ij.2) = A.det⁻¹ • U A := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    rfl
  rw [he,norm_smul,norm_inv,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    ((hC (show ‖U A‖ ∈ (fun A => ‖U A‖) '' K from ⟨A,ha,rfl⟩)).trans (le_max_right _ _))
    (norm_nonneg _)
end

section
open scoped Classical in
private theorem hcc35p11 : ((∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 (q:ℝ) (x y:F) (n:ℕ), 1<q → ‖x-y‖<q^(-(n:ℝ)) →
 q^(-(n:ℝ))≤‖x‖ → ‖y‖=‖x‖)) := by
  classical
  intro F _ _ q x y n _hq hxy hx
  have h : ‖x+(-y)‖ < max ‖x‖ ‖-y‖ :=
    by rw [← sub_eq_add_neg]; exact hxy.trans_le (hx.trans (le_max_left _ _))
  simpa using (IsUltrametricDist.norm_eq_of_add_norm_lt_max h).symm
end

section
open scoped Classical in
private theorem hcc35p12 : ((∀ (F:Type) [NontriviallyNormedField F] (n:ℕ)
 (K:Set (Matrix (Fin n) (Fin n) F)) (q B:ℝ),
 IsCompact K → 1<q → 0<B → ∃ C:ℝ, 0<C ∧
 ∀ A∈K, ∀ (b δ:F) (k:ℕ), δ=A.det*b → ‖b‖≤B →
 q^(-(k:ℝ))≤‖δ‖ →
 ‖fun ij:Fin n × Fin n => A⁻¹ ij.1 ij.2‖≤C*q^(k:ℝ))) := by
  classical
  intro F _ n K q B hk hq hb
  obtain ⟨C,hC,h⟩ := hcc35p10 F n K hk
  have hq' : 0 < q := lt_trans zero_lt_one hq
  refine ⟨C*B,by positivity,?_⟩
  intro A ha b δ k hδ hb' hd
  rw [hδ,norm_mul,Real.rpow_neg hq'.le] at hd
  have hpos : 0 < q^(k:ℝ) := by positivity
  have hdet : A.det≠0 := by
    intro hz
    rw [hz,norm_zero,zero_mul] at hd
    exact (inv_pos.mpr hpos).not_ge hd
  apply le_trans (h A ha hdet)
  rw [div_le_iff₀ (norm_pos_iff.mpr hdet)]
  have h' : 1 ≤ q^(k:ℝ) * (‖A.det‖*B) := by
    rw [← div_le_iff₀' hpos,one_div]
    exact hd.trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
  calc
    C ≤ C*(q^(k:ℝ) * (‖A.det‖*B)) := le_mul_of_one_le_right hC.le h'
    _ = _ := by ring
end

theorem Conjectures.EdgePublic.HcTwistedParabolicSliceAndJacobian : (by
  classical
  exact ((∀ (F:Type) [NontriviallyNormedField F] (n:ℕ)
 (G:Subgroup (Matrix (Fin n) (Fin n) F)ˣ)
 (θ:(Matrix (Fin n) (Fin n) F)ˣ) (w:Fin n → ℤ)
 (d:Fˣ →* (Matrix (Fin n) (Fin n) F)ˣ),
 let H := (Matrix (Fin n) (Fin n) F)ˣ
 let C := {z:H | ∃ g:G, z=g.val*θ}
 let P := {g:H | g∈G ∧ ∀ i j, w j<w i → (g:Matrix (Fin n) (Fin n) F) i j=0}
 let M := {g:H | g∈G ∧ ∀ i j, w i≠w j → (g:Matrix (Fin n) (Fin n) F) i j=0}
 let N := fun b:Bool => {g:H | g∈G ∧ ∀ i j,
   (if b then w i≤w j else w j≤w i) →
     (g:Matrix (Fin n) (Fin n) F) i j=if i=j then 1 else 0}
 let zero := fun z:H => ∀ i j, w j<w i → (z:Matrix (Fin n) (Fin n) F) i j=0
 (∀ g:H, g∈G ↔ θ*g*θ⁻¹∈G) →
 IsClosed {a:Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F |
   ∃ z∈C, a=((z:Matrix (Fin n) (Fin n) F),(↑z⁻¹:Matrix (Fin n) (Fin n) F))} →
 (∀ a, d a∈G) →
 (∀ a i j, (↑(d a):Matrix (Fin n) (Fin n) F) i j=
   if i=j then (a:F)^(w i) else 0) →
 ∀ z∈C, zero z → ∃ h∈C,
 (∀ i j, (h:Matrix (Fin n) (Fin n) F) i j=
   if w i=w j then (z:Matrix (Fin n) (Fin n) F) i j else 0) ∧
 Filter.Tendsto (fun a:Fˣ => (d a)⁻¹*z*d a)
   (Filter.comap (fun a:Fˣ => (a:F)) (nhds (0:F))) (nhds h) ∧
 (∀ a, h*d a=d a*h) ∧
 (fun u:H => h*u*h⁻¹) '' P=P ∧ (fun u:H => h*u*h⁻¹) '' M=M ∧
 (∀ b, (fun u:H => h*u*h⁻¹) '' N b=N b) ∧
 {u:H | u∈C ∧ zero u}={u:H | ∃ p∈P, u=p*h}) ∧
(∀ (F X:Type) [NontriviallyNormedField F] [ProperSpace F] [TopologicalSpace X]
 (n m:ℕ) (r:X → Fin n → F) (s:X → Fin m → F),
 Topology.IsClosedEmbedding r → Continuous s →
 ∀ R:ℝ, ∃ S:ℝ, 0<S ∧ ∀ x, ‖r x‖≤R → ‖s x‖≤S) ∧
(∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 (n:ℕ) (w:Fin n → ℤ),
 let H := (Matrix (Fin n) (Fin n) F)ˣ
 let A := fun z:H => (z:Matrix (Fin n) (Fin n) F)
 let size := fun z:H => max ‖fun ij:Fin n × Fin n => A z ij.1 ij.2‖
   ‖fun ij:Fin n × Fin n => A z⁻¹ ij.1 ij.2‖
 let pos := fun z:H => fun ij:Fin n × Fin n =>
   if w ij.2<w ij.1 then A z ij.1 ij.2 else 0
 ∀ (B C O P N:Set H) (p u:H → H)
 (f:(Fin n × Fin n) → (Fin n × Fin n) → H → F) (q:ℝ),
 IsCompact B → B⊆C → IsOpen O → {z∈B | pos z=0}⊆O → 1<q →
 ContinuousOn p O → ContinuousOn u O →
 (∀ ij kl, ContinuousOn (f ij kl) O) →
 (∀ z∈O, z∈C → z=p z*u z ∧ p z∈P ∧ u z∈N) →
 (∀ z∈O, z∈C → ∀ i j, (A (u z)-1) i j=
   ∑ kl:Fin n × Fin n, pos z kl*f (i,j) kl z) →
 ∃ (c:ℕ) (L₀:ℝ), ∀ z∈B, ∀ L:ℝ, L₀≤L → ‖pos z‖≤q^(-L) →
 z∈O ∧ z=p z*u z ∧ p z∈P ∧ u z∈N ∧ size (p z)≤q^(c:ℝ) ∧ size (u z)≤q^(c:ℝ) ∧
 ‖fun ij:Fin n × Fin n => (A (u z)-1) ij.1 ij.2‖≤q^(-L+c)) ∧
(∀ (G C:Type) [Group G] [CommGroup C] (ν:G →* C) (θ:G ≃* G),
 (∀ g, ν g=1 → ν (θ g)=1) → ∀ t z, ν t=1 → ν (t⁻¹*z*θ t)=ν z) ∧
(∀ (K:Type) [Field K] [Infinite K] (n:ℕ)
 (A:Matrix (Fin n) (Fin n) K) (j:Fin n → ℕ),
 (∀ i, 0<j i) →
 let B:Matrix (Fin n) (Fin n) (Polynomial K) := fun i k =>
   (if i=k then 1 else 0)-Polynomial.X^(j i)*Polynomial.C (A i k)
 B.det.coeff 0=1 ∧ ∃ c:K, c≠0 ∧ Polynomial.eval c B.det≠0) ∧
(∀ (K:Type) [Field K] (r s:ℕ)
 (A:Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K),
 (∀ i j, A (.inr i) (.inl j)=0) →
 (1-(A.submatrix Sum.inr Sum.inr)).det≠0 →
 Function.Surjective (fun x:(Fin r ⊕ Fin s → K) × (Fin r → K) =>
   x.1-A.mulVec x.1+fun i => Sum.elim x.2 (fun _ => 0) i)) ∧
(∀ (K:Type) [Field K] (n:ℕ) (f:Fin n → MvPolynomial (Fin n) K)
 (x:Fin n → K),
 (Matrix.det (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))))≠0 →
 ∀ P:MvPolynomial (Fin n) K, P≠0 → MvPolynomial.eval₂Hom MvPolynomial.C f P≠0) ∧
(∀ (X Y I:Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace I]
 (K:Type) [TopologicalSpace K] [T2Space K] [Zero K]
 (f:I × Y → X) (Δ:X → K) (δ:Y → K),
 DenseRange f → Continuous Δ → (∃ x, Δ x≠0) →
 (∀ z:I × Y, Δ (f z)=δ z.2) → ∃ y, δ y≠0) ∧
(∀ (K:Type) [Field K] (r s:ℕ)
 (A:Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K),
 (∀ i j, A (.inr i) (.inl j)=0) →
 A.charpoly.comp (Polynomial.X+1)=
   (A.submatrix Sum.inl Sum.inl).charpoly.comp (Polynomial.X+1)*
   (A.submatrix Sum.inr Sum.inr).charpoly.comp (Polynomial.X+1)) ∧
(∀ (K X:Type) [Field K] [TopologicalSpace K] [T2Space K]
 [TopologicalSpace X] (r:ℕ) (A B:X → Polynomial K),
 (∀ k, Continuous (fun x => (B x).coeff k)) →
 Dense {x | (A x).coeff 0≠0} →
 (∀ x, ∀ k<r, (A x*B x).coeff k=0) →
 (∀ x, ∀ k<r, (B x).coeff k=0) ∧
 ∀ x, (A x*B x).coeff r=(A x).coeff 0*(B x).coeff r) ∧
(∀ (F:Type) [NontriviallyNormedField F] (n:ℕ)
 (K:Set (Matrix (Fin n) (Fin n) F)), IsCompact K →
 ∃ C:ℝ, 0<C ∧ ∀ A∈K, A.det≠0 →
 ‖fun ij:Fin n × Fin n => A⁻¹ ij.1 ij.2‖≤C/‖A.det‖) ∧
(∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 (q:ℝ) (x y:F) (n:ℕ), 1<q → ‖x-y‖<q^(-(n:ℝ)) →
 q^(-(n:ℝ))≤‖x‖ → ‖y‖=‖x‖) ∧
(∀ (F:Type) [NontriviallyNormedField F] (n:ℕ)
 (K:Set (Matrix (Fin n) (Fin n) F)) (q B:ℝ),
 IsCompact K → 1<q → 0<B → ∃ C:ℝ, 0<C ∧
 ∀ A∈K, ∀ (b δ:F) (k:ℕ), δ=A.det*b → ‖b‖≤B →
 q^(-(k:ℝ))≤‖δ‖ →
 ‖fun ij:Fin n × Fin n => A⁻¹ ij.1 ij.2‖≤C*q^(k:ℝ)))) := by
  exact ⟨hcc35p0, hcc35p1, hcc35p2, hcc35p3, hcc35p4, hcc35p5, hcc35p6, hcc35p7, hcc35p8, hcc35p9, hcc35p10, hcc35p11, hcc35p12⟩
