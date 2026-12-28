import Mathlib

section
open scoped Classical in
private theorem hcb6p0 : ((∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (A:ℕ → Set G) (K:Set G) (U:ℕ → Subgroup G)
      (m₀:ℕ) (τ:ℕ → G → ℂ) (e:(G → ℂ) → Subgroup G → G → ℂ),
      Monotone U → (∀ j, IsOpen (U j:Set G) ∧ IsCompact (U j:Set G)) →
      (∀ g:G, ∃ j, g∈U j) → IsCompact K → IsCompact (A m₀) →
      (∀ m≥m₀, A m⊆A m₀) →
      (∀ m≥m₀, ∀ j, A m⊆U j → ∀ g, e (τ m) (U j) g=0) →
      ∃ k l:ℕ, U k≤U l ∧ K⊆U l ∧
        ∀ m≥m₀, A m⊆U k ∧ ∀ g, e (τ m) (U k) g=0)) := by
  classical
  intro G _ _ _ A K U m₀ τ e hU ho hu hk ha hs he
  obtain ⟨k,h⟩ := (hk.union ha).elim_directed_cover (fun i => (U i:Set G))
    (fun i => (ho i).1) (fun g _ => Set.mem_iUnion.2 (hu g))
    (fun i j => ⟨max i j,hU (le_max_left _ _),hU (le_max_right _ _)⟩)
  refine ⟨k,k,le_rfl,(Set.subset_union_left.trans h),?_⟩
  intro m hm
  have hmk : A m ⊆ U k := (hs m hm).trans (Set.subset_union_right.trans h)
  exact ⟨hmk,he m hm k hmk⟩
end

section
open scoped Classical in
private theorem hcb6p1 : ((∀ (G:Type) [Group G] (P N:Subgroup G) (p:G → G)
      (F:Type) [NontriviallyNormedField F] [ProperSpace F]
      (I:Type) [TopologicalSpace I] [CompactSpace I] (m u:I → G)
      (v:I → F → G) (d:ℕ) (x:G → Fin d → F)
      (B:I × F → Fin d → F) (q:ℝ),
      1<q → P⊓N=⊥ → (∀ i, m i∈P ∧ u i∈N ∧ v i 0=1) →
      (∀ g∈P, ∀ n∈N, p (g*n)∈P ∧ (p (g*n))⁻¹*(g*n)∈N) →
      ContinuousOn B (Set.univ ×ˢ Metric.closedBall (0:F) 1) →
      (∀ i z, ‖z‖≤1 → ∀ j,
        x (p (m i*v i z*u i)) j-x (p (m i*v i 0*u i)) j=z*B (i,z) j) →
      (∀ g∈P, ∀ n∈N, p (g*n)=g) ∧
      ∃ C:ℕ, ∀ i (L R:ℕ) (z:F), R≤L → ‖z‖≤q^((R:ℝ)-L) →
        p (m i*v i 0*u i)=m i ∧ ∀ j,
        ‖x (p (m i*v i z*u i)) j-x (m i) j‖≤q^((R:ℝ)-L+C))) := by
  classical
  intro G _ P N p F _ _ I _ _ m u v d x B q hq hPN hu hp hB hx
  have proj (g : G) (hg : g ∈ P) (n : G) (hn : n ∈ N) : p (g*n) = g := by
    obtain ⟨ha,hb⟩ := hp g hg n hn
    have hm : (p (g*n))⁻¹*g ∈ P ⊓ N := by
      refine ⟨P.mul_mem (P.inv_mem ha) hg,?_⟩
      change (p (g*n))⁻¹*g ∈ N
      simpa only [← mul_assoc,mul_inv_cancel_right] using N.mul_mem hb (N.inv_mem hn)
    rw [hPN,Subgroup.mem_bot] at hm
    exact inv_mul_eq_one.mp hm
  refine ⟨proj,?_⟩
  obtain ⟨M,hM⟩ := (isCompact_univ.prod (isCompact_closedBall (0:F) 1)).exists_bound_of_continuousOn hB
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt M hq
  refine ⟨C,?_⟩
  intro i L R z hRL hz
  obtain ⟨hm,hn,hv⟩ := hu i
  have ev : p (m i*v i 0*u i) = m i := by rw [hv,mul_one,proj _ hm _ hn]
  have h1 : ‖z‖ ≤ 1 := hz.trans (Real.rpow_le_one_of_one_le_of_nonpos hq.le
    (sub_nonpos.mpr (by exact_mod_cast hRL)))
  refine ⟨ev,fun j => ?_⟩
  have bound : ‖B (i,z) j‖ ≤ q^C :=
    (norm_le_pi_norm (B (i,z)) j).trans ((hM (i,z)
      ⟨Set.mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using h1⟩).trans hC.le)
  have e := hx i z h1 j
  rw [ev] at e
  rw [e,norm_mul,Real.rpow_add (by linarith : 0 < q),Real.rpow_natCast]
  exact mul_le_mul hz bound (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
end

section
open scoped Classical in
private theorem hcb6p2 : ((∀ C D:ℕ, ∃ K:ℕ, ∀ n m L:ℕ,
      let a:=(n+1)/2
      let R:=a+C
      a+max a m+K<L → R+max R m+D≤L)) := by
  classical
  intro C D
  refine ⟨2*C+D,?_⟩
  intro n m L a R h
  unfold R at *
  omega
end

section
open scoped Classical in
private theorem hcb6p3 : ((∀ (G F:Type) [Group G] [NontriviallyNormedField F]
      (r d:ℕ) (coef:Fin d → Fin r → ℕ) (h:ℕ)
      (a:Fin r → ℝ) (w:Fin d → F) (L q:ℝ) (tor:G)
      (u:Fin d → F → G) (s:Fin d → Bool) (t:G),
      let z:=fun i => ∑ j, (coef i j:ℝ)*a j
      1<q → 0≤L → (∀ j, 0≤a j ∧ a j≤L) →
      (∀ i, (∑ j,coef i j)≤h) →
      (∀ i, ‖w i‖=q^(if s i then z i else -z i)) →
      Commute t tor → (∀ i x, t⁻¹*u i x*t=u i (w i*x)) →
      ∀ (ord:List (Fin d)) (x:Fin d → F) (l C:ℝ),
        (∀ i, ‖x i‖≤q^(C-l)) →
        t⁻¹*((ord.map (fun i => u i (x i))).prod*tor)*t=
          (ord.map (fun i => u i (w i*x i))).prod*tor ∧
        ∀ i, z i≤h*L ∧ ‖w i*x i‖≤q^(C-l+h*L))) := by
  classical
  intro G F _ _ r d coef h a w L q tor u s t z hq hL ha hcoef hw htor hu ord x l C hx
  constructor
  · induction ord with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul]
      rw [mul_assoc, ← htor.eq, inv_mul_cancel_left]
    | cons i ord ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc (u i (w i*x i)), ← hu, ← ih]
      group
  intro i
  have hz : z i ≤ (h:ℝ)*L := by
    calc
      z i ≤ ∑ j, (coef i j:ℝ)*L := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ha j).2 (by positivity)
      _ ≤ (h:ℝ)*L := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcoef i) hL
  refine ⟨hz,?_⟩
  have hz0 : 0 ≤ z i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (ha j).1
  have hb : (if s i then z i else -z i) ≤ (h:ℝ)*L := by
    split
    · exact hz
    · exact (neg_nonpos.mpr hz0).trans (mul_nonneg (Nat.cast_nonneg _) hL)
  rw [norm_mul, hw, add_comm (C-l), Real.rpow_add (by linarith : 0 < q)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq.le hb) (hx i) (norm_nonneg _)
    (by positivity)
end

section
open scoped Classical in
private theorem hcb6p4 : ((∀ (G I Y W:Type) [Group G] [MeasurableSpace Y] (μ:MeasureTheory.Measure Y)
      (U J:ℕ → Subgroup G) (t i:I → Y → G) (τ:W → ℕ → I → Y → G → ℂ)
      (h C:ℕ) (L:I → ℕ),
      let a:=fun j y => i j y*t j y
      let term:=fun w m j x => ∫ y, τ w m j y ((a j y)⁻¹*x*a j y) ∂μ
      (∀ j y m, ∀ g∈U (h*L j+m+C), (a j y)⁻¹*g*a j y∈J m) →
      (∀ w m j y x, ∀ g∈J m, τ w m j y (x*g)=τ w m j y x) →
      ∀ w m j x, ∀ g∈U (h*L j+m+C), term w m j (x*g)=term w m j x)) := by
  classical
  intro G I Y W _ _ μ U J t i τ h C L a term hU hJ w m j x g hg
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [show (a j y)⁻¹*(x*g)*a j y = ((a j y)⁻¹*x*a j y)*((a j y)⁻¹*g*a j y) by group]
  exact hJ w m j y _ _ (hU j y m g hg)
end

section
open scoped Classical in
private theorem hcb6p5 : ((∀ h m:ℕ, ∀ n:ℕ, 2*m≤n →
      let a:=(n+1)/2
      h*n+m≤h*(a+max a m)+m ∧ h*(a+max a m)+m≤h*n+h+m)) := by
  classical
  intro h m n hm a
  have ha : n ≤ a + max a m := by unfold a; omega
  have hb : a + max a m ≤ n + 1 := by unfold a; omega
  refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_left h ha) m,?_⟩
  simpa [Nat.mul_add] using Nat.add_le_add_right (Nat.mul_le_mul_left h hb) m
end

section
open scoped Classical in
private theorem hcb6p6 : ((∀ (G I:Type) [Group G] (U:ℕ → Subgroup G) (s:Finset I)
      (term:I → G → ℂ) (f:G → ℂ), Antitone U →
      (∀ i∈s, ∃ l, ∀ x, ∀ g∈U l, term i (x*g)=term i x) →
      (∀ x, f x=∑ i∈s, term i x) →
      ∃ l, ∀ x, ∀ g∈U l, f (x*g)=f x ∧
        ∀ t:Finset I, t⊆s → (∑ i∈t, term i (x*g))=(∑ i∈t, term i x))) := by
  classical
  intro G I _ U s term f hU ht hf
  choose! l hl using ht
  refine ⟨s.sup l,?_⟩
  intro x g hg
  have he (t : Finset I) (h : t ⊆ s) :
      (∑ i ∈ t, term i (x*g)) = (∑ i ∈ t, term i x) :=
    Finset.sum_congr rfl (fun i hi => hl i (h hi) x g
      (hU (Finset.le_sup (f := l) (h hi)) hg))
  exact ⟨by rw [hf,hf x,he s (Finset.Subset.refl _)],he⟩
end

section
open scoped Classical in
private theorem hcb6p7 : (∀ (G I W:Type) [Group G] (U:ℕ → Subgroup G) (v:G → WithTop ℤ)
      (ht:I → ℕ) (S:NNReal → Finset I) (h K C:ℕ)
      (term:W → ℕ → I → G → ℂ) (f:W → ℕ → G → ℂ),
      let cut:=fun n m:ℕ => (n+1)/2+max ((n+1)/2) m+K
      0<h → Antitone U →
      (∀ (n:ℕ) x, v x≤((n:ℤ):WithTop ℤ) →
        ∀ g∈U (n+C), v (x*g)=v x) →
      (∀ w m i x (n:ℕ), v x≤((n:ℤ):WithTop ℤ) → cut n m<ht i → term w m i x=0) →
      (∀ w m i x, ∀ g∈U (h*ht i+m+C), term w m i (x*g)=term w m i x) →
      (∀ w m x, v x≠⊤ → ∃ H, ∀ R≥H, f w m x=∑ i∈S R, term w m i x) →
      ∃ A:ℕ, ∀ (n m:ℕ) w x, v x≤((n:ℤ):WithTop ℤ) →
        let l:=h*((n+1)/2+max ((n+1)/2) m)+m+A
        ∀ g∈U l, v (x*g)=v x ∧
          (∀ i, cut n m<ht i → term w m i (x*g)=0) ∧
          (∀ H, (∑ i∈S H, term w m i (x*g))=(∑ i∈S H, term w m i x)) ∧
          f w m (x*g)=f w m x) := by
  classical
  intro G I W _ U v ht S h K C term f cut hh hu hv hvan hinv hlim
  refine ⟨h*K+C, ?_⟩
  intro n m w x hx l g hg
  have hs : n+C ≤ l := by
    have hm := le_max_left ((n+1)/2) m
    have hn := Nat.le_mul_of_pos_left ((n+1)/2+max ((n+1)/2) m) hh
    unfold l
    omega
  have he := hv n x hx g (hu hs hg)
  have hxg : v (x*g) ≤ ((n:ℤ):WithTop ℤ) := he.le.trans hx
  have hz (i : I) (hi : cut n m < ht i) : term w m i (x*g) = 0 :=
    hvan w m i (x*g) n hxg hi
  have hsums (H : NNReal) :
      (∑ i ∈ S H, term w m i (x*g)) = (∑ i ∈ S H, term w m i x) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_or_ge (cut n m) (ht i) with hi | hi
    · rw [hz i hi,hvan w m i x n hx hi]
    · apply hinv w m i x g
      apply hu _ hg
      have hle := Nat.mul_le_mul_left h hi
      unfold cut at hle
      rw [Nat.mul_add h _ K] at hle
      unfold l
      omega
  refine ⟨he,hz,hsums,?_⟩
  have hx' : v x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hx
  obtain ⟨a,ha⟩ := hlim w m (x*g) (by rwa [he])
  obtain ⟨b,hb⟩ := hlim w m x hx'
  rw [ha (max a b) (le_max_left _ _),hb (max a b) (le_max_right _ _),hsums]
end

theorem Conjectures.EdgePublic.HcHighestRootAndConstancyPrecision : (by
  classical
  exact ((∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (A:ℕ → Set G) (K:Set G) (U:ℕ → Subgroup G)
      (m₀:ℕ) (τ:ℕ → G → ℂ) (e:(G → ℂ) → Subgroup G → G → ℂ),
      Monotone U → (∀ j, IsOpen (U j:Set G) ∧ IsCompact (U j:Set G)) →
      (∀ g:G, ∃ j, g∈U j) → IsCompact K → IsCompact (A m₀) →
      (∀ m≥m₀, A m⊆A m₀) →
      (∀ m≥m₀, ∀ j, A m⊆U j → ∀ g, e (τ m) (U j) g=0) →
      ∃ k l:ℕ, U k≤U l ∧ K⊆U l ∧
        ∀ m≥m₀, A m⊆U k ∧ ∀ g, e (τ m) (U k) g=0) ∧
    (∀ (G:Type) [Group G] (P N:Subgroup G) (p:G → G)
      (F:Type) [NontriviallyNormedField F] [ProperSpace F]
      (I:Type) [TopologicalSpace I] [CompactSpace I] (m u:I → G)
      (v:I → F → G) (d:ℕ) (x:G → Fin d → F)
      (B:I × F → Fin d → F) (q:ℝ),
      1<q → P⊓N=⊥ → (∀ i, m i∈P ∧ u i∈N ∧ v i 0=1) →
      (∀ g∈P, ∀ n∈N, p (g*n)∈P ∧ (p (g*n))⁻¹*(g*n)∈N) →
      ContinuousOn B (Set.univ ×ˢ Metric.closedBall (0:F) 1) →
      (∀ i z, ‖z‖≤1 → ∀ j,
        x (p (m i*v i z*u i)) j-x (p (m i*v i 0*u i)) j=z*B (i,z) j) →
      (∀ g∈P, ∀ n∈N, p (g*n)=g) ∧
      ∃ C:ℕ, ∀ i (L R:ℕ) (z:F), R≤L → ‖z‖≤q^((R:ℝ)-L) →
        p (m i*v i 0*u i)=m i ∧ ∀ j,
        ‖x (p (m i*v i z*u i)) j-x (m i) j‖≤q^((R:ℝ)-L+C)) ∧
    (∀ C D:ℕ, ∃ K:ℕ, ∀ n m L:ℕ,
      let a:=(n+1)/2
      let R:=a+C
      a+max a m+K<L → R+max R m+D≤L) ∧
    (∀ (G F:Type) [Group G] [NontriviallyNormedField F]
      (r d:ℕ) (coef:Fin d → Fin r → ℕ) (h:ℕ)
      (a:Fin r → ℝ) (w:Fin d → F) (L q:ℝ) (tor:G)
      (u:Fin d → F → G) (s:Fin d → Bool) (t:G),
      let z:=fun i => ∑ j, (coef i j:ℝ)*a j
      1<q → 0≤L → (∀ j, 0≤a j ∧ a j≤L) →
      (∀ i, (∑ j,coef i j)≤h) →
      (∀ i, ‖w i‖=q^(if s i then z i else -z i)) →
      Commute t tor → (∀ i x, t⁻¹*u i x*t=u i (w i*x)) →
      ∀ (ord:List (Fin d)) (x:Fin d → F) (l C:ℝ),
        (∀ i, ‖x i‖≤q^(C-l)) →
        t⁻¹*((ord.map (fun i => u i (x i))).prod*tor)*t=
          (ord.map (fun i => u i (w i*x i))).prod*tor ∧
        ∀ i, z i≤h*L ∧ ‖w i*x i‖≤q^(C-l+h*L)) ∧
    (∀ (G I Y W:Type) [Group G] [MeasurableSpace Y] (μ:MeasureTheory.Measure Y)
      (U J:ℕ → Subgroup G) (t i:I → Y → G) (τ:W → ℕ → I → Y → G → ℂ)
      (h C:ℕ) (L:I → ℕ),
      let a:=fun j y => i j y*t j y
      let term:=fun w m j x => ∫ y, τ w m j y ((a j y)⁻¹*x*a j y) ∂μ
      (∀ j y m, ∀ g∈U (h*L j+m+C), (a j y)⁻¹*g*a j y∈J m) →
      (∀ w m j y x, ∀ g∈J m, τ w m j y (x*g)=τ w m j y x) →
      ∀ w m j x, ∀ g∈U (h*L j+m+C), term w m j (x*g)=term w m j x) ∧
    (∀ h m:ℕ, ∀ n:ℕ, 2*m≤n →
      let a:=(n+1)/2
      h*n+m≤h*(a+max a m)+m ∧ h*(a+max a m)+m≤h*n+h+m) ∧
    (∀ (G I:Type) [Group G] (U:ℕ → Subgroup G) (s:Finset I)
      (term:I → G → ℂ) (f:G → ℂ), Antitone U →
      (∀ i∈s, ∃ l, ∀ x, ∀ g∈U l, term i (x*g)=term i x) →
      (∀ x, f x=∑ i∈s, term i x) →
      ∃ l, ∀ x, ∀ g∈U l, f (x*g)=f x ∧
        ∀ t:Finset I, t⊆s → (∑ i∈t, term i (x*g))=(∑ i∈t, term i x)) ∧
    ∀ (G I W:Type) [Group G] (U:ℕ → Subgroup G) (v:G → WithTop ℤ)
      (ht:I → ℕ) (S:NNReal → Finset I) (h K C:ℕ)
      (term:W → ℕ → I → G → ℂ) (f:W → ℕ → G → ℂ),
      let cut:=fun n m:ℕ => (n+1)/2+max ((n+1)/2) m+K
      0<h → Antitone U →
      (∀ (n:ℕ) x, v x≤((n:ℤ):WithTop ℤ) →
        ∀ g∈U (n+C), v (x*g)=v x) →
      (∀ w m i x (n:ℕ), v x≤((n:ℤ):WithTop ℤ) → cut n m<ht i → term w m i x=0) →
      (∀ w m i x, ∀ g∈U (h*ht i+m+C), term w m i (x*g)=term w m i x) →
      (∀ w m x, v x≠⊤ → ∃ H, ∀ R≥H, f w m x=∑ i∈S R, term w m i x) →
      ∃ A:ℕ, ∀ (n m:ℕ) w x, v x≤((n:ℤ):WithTop ℤ) →
        let l:=h*((n+1)/2+max ((n+1)/2) m)+m+A
        ∀ g∈U l, v (x*g)=v x ∧
          (∀ i, cut n m<ht i → term w m i (x*g)=0) ∧
          (∀ H, (∑ i∈S H, term w m i (x*g))=(∑ i∈S H, term w m i x)) ∧
          f w m (x*g)=f w m x)) := by
  exact ⟨hcb6p0, hcb6p1, hcb6p2, hcb6p3, hcb6p4, hcb6p5, hcb6p6, hcb6p7⟩
