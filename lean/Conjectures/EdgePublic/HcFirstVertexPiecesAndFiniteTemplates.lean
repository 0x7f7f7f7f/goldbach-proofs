import Mathlib

theorem Conjectures.EdgePublic.HcFirstVertexPiecesAndFiniteTemplates : (by
  classical
  exact ((∀ (X : Type*) [TopologicalSpace X] (B : ℕ → Set X) (h : ℕ → ℝ),
 Monotone h → (∀ H, {n | h n≤H}.Finite) →
 (∀ n, IsOpen (B n) ∧ IsCompact (B n) ∧ IsClosed (B n)) →
 let piece := fun n => B n \ ⋃ j<n, B j
 let U := ⋃ n, B n
 let pre := fun H => ⋃ n, ⋃ (_ : h n≤H), piece n
 (∀ n m, n≠m → Disjoint (piece n) (piece m)) ∧
 (∀ n, IsOpen (piece n) ∧ IsCompact (piece n) ∧ IsClosed (piece n)) ∧
 (⋃ n, piece n)=U ∧
 (∀ x∈U, ∃ O:Set X, IsOpen O ∧ x∈O ∧ {n | (piece n ∩ O).Nonempty}.Finite) ∧
 (∀ K:Set X, IsCompact K → K⊆U → ∃ H:ℝ, ∀ H'≥H, K⊆pre H') ∧
 (∀ H, pre H=⋃ n, ⋃ (_ : h n≤H), B n) ∧
 (∀ x₀, (∀ n, x₀∈B n) → ∀ O:Set X, x₀∈O → {n | (B n ∩ O).Nonempty}.Infinite) ∧
 ∀ (I : Type*) [Group I] [MulAction I X] [MulAction I ℕ],
 (∀ (g:I) n, h (g • n)=h n) →
 (∀ (g:I) n, (fun x:X => g • x) '' B n=B (g • n)) →
 ∀ (g:I) H, (fun x:X => g • x) '' pre H=pre H) ∧
(∀ (F : Type*) [NontriviallyNormedField F] (a : ℕ) (π : F) (m : ℤ),
 0<‖π‖ → ‖π‖<1 → (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 let M := Matrix (Fin a) (Fin a) F
 let P := Fin a → ℝ
 let ball := fun (A:Mˣ) (y:P) => {Z:M | ∀ i j,
   ‖((↑A⁻¹:M)*Z*(A:M)) i j‖≤‖π‖^(-(m:ℝ)-y i+y j)}
 let face := fun y:P => {u:P | ∀ i j (k:ℤ),
   ((k:ℝ)<y i-y j ↔ (k:ℝ)<u i-u j) ∧ (y i-y j<(k:ℝ) ↔ u i-u j<(k:ℝ))}
 (∀ (A:Mˣ) (y z:P) (t:ℝ), 0≤t → t≤1 →
   ball A y ∩ ball A z ⊆ ball A (fun i => (1-t)*y i+t*z i)) ∧
 (∀ (A:Mˣ) (y z:P), z∈closure (face y) → ball A y⊆ball A z) ∧
 ∀ (B:ℕ → Set M) (nb:ℕ → Finset ℕ),
 (∀ y z:ℕ, z<y → ∃ (A:Mˣ) (pos:ℕ → P) (t:ℝ) (S:Finset ℕ),
   0<t ∧ t<1 ∧ B y=ball A (pos y) ∧ B z=ball A (pos z) ∧
   S⊆nb y ∧ (∃ u∈S, u<y) ∧ ∀ u∈S, B u=ball A (pos u) ∧
     pos u∈closure (face (fun i => (1-t)*pos y i+t*pos z i))) →
 (∀ y z:ℕ, z<y → B y ∩ B z ⊆ ⋃ u∈nb y, ⋃ (_ : u<y), B u) ∧
 (∀ y:ℕ, B y \ ⋃ z<y, B z = B y \ ⋃ z∈nb y, ⋃ (_ : z<y), B z)) ∧
(∀ (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [MulAction G ℕ]
 (B:ℕ → Set X) (nb:ℕ → Finset ℕ),
 (∀ n, IsOpen (B n) ∧ IsClosed (B n) ∧ IsCompact (B n)) →
 (∀ (g:G) n, (fun x:X => g • x) '' B n=B (g • n)) →
 (∀ (g:G) n u, u∈nb n ↔ g • u∈nb (g • n)) → (∀ n, ∃ g:G, g • n=0) →
 (∀ n, B n \ ⋃ z<n, B z = B n \ ⋃ z∈nb n, ⋃ (_ : z<n), B z) →
 let T := fun S:Finset ℕ => B 0 \ ⋃ u∈S, B u
 (∀ S, S⊆nb 0 → IsOpen (T S) ∧ IsClosed (T S) ∧ IsCompact (T S)) ∧
 (Set.range (fun S : {S:Finset ℕ // S⊆nb 0} => T S.val)).Finite ∧
 ∀ n, ∃ (g:G) (S:Finset ℕ), g • n=0 ∧ S⊆nb 0 ∧
   (fun x:X => g • x) '' (B n \ ⋃ z<n, B z)=T S))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X _ B h hm _ hB piece U pre
    have first (x : X) (n : ℕ) (hx : x ∈ B n) : ∃ j ≤ n, x ∈ piece j := by
      have ex : ∃ k, x ∈ B k := ⟨n, hx⟩
      refine ⟨Nat.find ex, Nat.find_min' ex hx, Nat.find_spec ex, ?_⟩
      intro h'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h'
      obtain ⟨hil, hix⟩ := Set.mem_iUnion.mp hi
      exact Nat.find_min ex hil hix
    have hp (H : ℝ) : pre H = ⋃ n, ⋃ (_ : h n ≤ H), B n := by
      ext x
      simp only [pre, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn, hx⟩
        exact ⟨n, hn, hx.1⟩
      · rintro ⟨n, hn, hx⟩
        obtain ⟨j, hj, h'⟩ := first x n hx
        exact ⟨j, (hm hj).trans hn, h'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hp, ?_, ?_⟩
    · intro n m hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hy.2 (Set.mem_iUnion₂.mpr ⟨n,hlt,hx.1⟩)
      · exact hx.2 (Set.mem_iUnion₂.mpr ⟨m,hgt,hy.1⟩)
    · intro n
      have ho : IsOpen (⋃ j<n, B j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => (hB j).1
      have hc : IsClosed (⋃ j<n, B j) :=
        (Set.finite_Iio n).isClosed_biUnion (f := B) fun j _ => (hB j).2.2
      exact ⟨(hB n).1.sdiff hc, (hB n).2.1.diff ho, (hB n).2.2.sdiff ho⟩
    · apply Set.Subset.antisymm
      · exact Set.iUnion_mono fun n => Set.diff_subset
      · intro x hx
        obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, _, hj⟩ := first x n hx
        exact Set.mem_iUnion.mpr ⟨j,hj⟩
    · intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      refine ⟨B n, (hB n).1, hn, (Set.finite_Iic n).subset ?_⟩
      rintro j ⟨y, hy, hyn⟩
      exact le_of_not_gt fun hlt => hy.2 (Set.mem_iUnion₂.mpr ⟨n,hlt,hyn⟩)
    · intro K hK hsub
      have hmon : Monotone pre := by
        intro a b hab x hx
        obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨n, hn.trans hab, hx⟩
      have ho (a : ℝ) : IsOpen (pre a) := by
        rw [hp]
        exact isOpen_iUnion fun j => isOpen_iUnion fun _ => (hB j).1
      have hc : K ⊆ ⋃ a, pre a := by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub hx)
        refine Set.mem_iUnion.mpr ⟨h n, ?_⟩
        rw [hp]
        exact Set.mem_iUnion₂.mpr ⟨n, le_rfl, hn⟩
      obtain ⟨a, ha⟩ := hK.elim_directed_cover pre ho hc hmon.directed_le
      exact ⟨a, fun b hb => ha.trans (hmon hb)⟩
    · intro x hx O hO
      exact Set.infinite_univ.mono fun n _ => ⟨x, hx n, hO⟩
    · intro I _ _ _ hh ha g H
      rw [hp]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨n, hn, hny⟩ := Set.mem_iUnion₂.mp hy
        refine Set.mem_iUnion₂.mpr ⟨g • n, by rwa [hh], ?_⟩
        rw [← ha]
        exact ⟨y,hny,rfl⟩
      · intro hx
        obtain ⟨n, hn, hnx⟩ := Set.mem_iUnion₂.mp hx
        have eq := ha g (g⁻¹ • n)
        rw [smul_inv_smul] at eq
        rw [← eq] at hnx
        obtain ⟨y, hy, rfl⟩ := hnx
        exact ⟨y, Set.mem_iUnion₂.mpr ⟨g⁻¹ • n, by rwa [hh], hy⟩, rfl⟩
  · intro F _ a π m hp hp1 hd M P ball face
    have seg (A:Mˣ) (y z:P) (t:ℝ) (ht : 0≤t) (ht' : t≤1) :
        ball A y ∩ ball A z ⊆ ball A (fun i => (1-t)*y i+t*z i) := by
      rintro Z ⟨hy,hz⟩ i j
      rcases le_total (y i-y j) (z i-z j) with h | h
      · refine (hy i j).trans (Real.rpow_le_rpow_of_exponent_ge hp hp1.le ?_)
        nlinarith
      · refine (hz i j).trans (Real.rpow_le_rpow_of_exponent_ge hp hp1.le ?_)
        nlinarith
    have cl (A:Mˣ) (y z:P) (hz : z∈closure (face y)) : ball A y⊆ball A z := by
      intro Z hZ i j
      have hb := hZ i j
      by_cases hzero : ((↑A⁻¹:M)*Z*(A:M)) i j = 0
      · rw [hzero, norm_zero]
        positivity
      obtain ⟨k, hk⟩ := hd _ hzero
      rw [hk, ← Real.rpow_intCast] at hb ⊢
      have hy : - (m:ℝ) - y i + y j ≤ (k:ℝ) :=
        le_of_not_gt fun h => (Real.rpow_lt_rpow_of_exponent_gt hp hp1 h).not_ge hb
      have hs : face y ⊆ {u : P | ((-m-k:ℤ):ℝ) ≤ u i-u j} := by
        intro u hu
        exact le_of_not_gt fun h => by
          have h' := (hu i j (-m-k)).2.mpr h
          push_cast at h'
          linarith
      have he : ((-m-k:ℤ):ℝ) ≤ z i-z j :=
        closure_minimal hs (isClosed_le continuous_const
          ((continuous_apply i).sub (continuous_apply j))) hz
      push_cast at he
      exact Real.rpow_le_rpow_of_exponent_ge hp hp1.le (by linarith)
    refine ⟨seg, cl, ?_⟩
    intro B nb hB
    have hcov (y z : ℕ) (hz : z < y) : B y ∩ B z ⊆ ⋃ u∈nb y, ⋃ (_ : u<y), B u := by
      obtain ⟨A, pos, t, S, ht, ht', hy, hz', hsn, ⟨u,hu,huy⟩, hface⟩ := hB y z hz
      rw [hy,hz']
      intro Z hZ
      refine Set.mem_iUnion₂.mpr ⟨u,hsn hu, Set.mem_iUnion.mpr ⟨huy,?_⟩⟩
      rw [(hface u hu).1]
      exact cl A _ _ (hface u hu).2 (seg A _ _ t ht.le ht'.le hZ)
    refine ⟨hcov, ?_⟩
    intro y
    ext Z
    constructor
    · rintro ⟨hy, hno⟩
      refine ⟨hy, fun hh => ?_⟩
      obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hh
      exact hno (Set.mem_iUnion.mpr ⟨u,hu⟩)
    · rintro ⟨hy, hno⟩
      refine ⟨hy, fun hh => ?_⟩
      obtain ⟨u, hu, hz⟩ := Set.mem_iUnion₂.mp hh
      exact hno (hcov y u hu ⟨hy,hz⟩)
  · intro G X _ _ _ _ B nb hB ha hb htr hdel T
    refine ⟨?_, ?_, ?_⟩
    · intro S _
      have ho : IsOpen (⋃ j∈S, B j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => (hB j).1
      have hc : IsClosed (⋃ j∈S, B j) := isClosed_biUnion_finset fun j _ => (hB j).2.1
      exact ⟨(hB 0).1.sdiff hc, (hB 0).2.1.sdiff ho, (hB 0).2.2.diff ho⟩
    · refine ((nb 0).powerset.finite_toSet.image T).subset ?_
      rintro _ ⟨S, rfl⟩
      exact ⟨S.val, Finset.mem_powerset.mpr S.property, rfl⟩
    · intro n
      obtain ⟨g, hg⟩ := htr n
      let S := ((nb n).filter fun i => i < n).image fun i => g • i
      refine ⟨g, S, hg, ?_, ?_⟩
      · intro u hu
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
        rw [← hg]
        exact (hb g n j).mp (Finset.mem_filter.mp hj).1
      · have hj : Function.Injective (fun x:X => g • x) := MulAction.injective g
        rw [hdel, Set.image_sdiff hj, ha, hg]
        unfold T
        congr 1
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp hy
          obtain ⟨hlt,hx⟩ := Set.mem_iUnion.mp hj'
          refine Set.mem_iUnion₂.mpr ⟨g • j, Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨hj,hlt⟩,rfl⟩,?_⟩
          rw [← ha]
          exact ⟨y,hx,rfl⟩
        · intro hx
          obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hj,hlt⟩ := Finset.mem_filter.mp hj
          rw [← ha] at hx
          obtain ⟨y,hy,rfl⟩ := hx
          exact ⟨y,Set.mem_iUnion₂.mpr ⟨j,hj,Set.mem_iUnion.mpr ⟨hlt,hy⟩⟩,rfl⟩
