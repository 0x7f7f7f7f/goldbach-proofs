import Mathlib

theorem Conjectures.Liuxiv.Oai158AdjointQuotient : (∀ (K : Type) [Field K] (n : ℕ) (d : Fin n → K) (N : Matrix (Fin n) (Fin n) K) (L : Submodule K (Matrix (Fin n) (Fin n) K)), let S := Matrix.diagonal d; IsNilpotent N → Commute S N → (∀ X ∈ L, S * X - X * S ∈ L) → (∀ X ∈ L, N * X - X * N ∈ L) → ∀ Y ∈ L, ∃! X : Matrix (Fin n) (Fin n) K, (∃ Z ∈ L, X = S * Z - Z * S) ∧ Commute S ((S + N) * X - X * (S + N) - Y)) := by
  intro K _ n d N L S hn hc hs ht Y hy
  let M := Matrix (Fin n) (Fin n) K
  let A : Module.End K M := LinearMap.mulLeft K S - LinearMap.mulRight K S
  let B : Module.End K M := LinearMap.mulLeft K N - LinearMap.mulRight K N
  have hab (x : M) : A (B x) = B (A x) := by
    change S * (N * x - x * N) - (N * x - x * N) * S =
      N * (S * x - x * S) - (S * x - x * S) * N
    rw [mul_sub, mul_sub, sub_mul, sub_mul, ← mul_assoc S N, hc.eq]
    noncomm_ring
    rw [hc.eq]
  have hb : IsNilpotent B := by
    exact (LinearMap.commute_mulLeft_right N N).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K N).mpr hn)
      ((LinearMap.isNilpotent_mulRight_iff K N).mpr hn)
  let W := L.map A
  have hw (x : M) (hx : x ∈ W) : A x ∈ W ∧ B x ∈ W := by
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
    exact ⟨Submodule.mem_map.mpr ⟨A z, hs z hz, rfl⟩, Submodule.mem_map.mpr ⟨B z, ht z hz, hab z⟩⟩
  have ha (x : M) (hx : x ∈ W) (h : A x = 0) : x = 0 := by
    have he (y : M) (i j : Fin n) : A y i j = (d i - d j) * y i j := by
      change (Matrix.diagonal d * y - y * Matrix.diagonal d) i j = _
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul, mul_comm (d j)]
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
    ext i j
    have h0 := congrArg (fun x : M => x i j) h
    change A (A z) i j = 0 at h0
    rw [he] at h0
    rcases mul_eq_zero.mp h0 with e|e
    · rw [he,e,zero_mul,Matrix.zero_apply]
    · exact e
  have hi (k : ℕ) (x : M) (hx : x ∈ W) (he : (A+B) x = 0) (hk : (B^k) x = 0) : x = 0 := by
    induction k generalizing x with
    | zero => simpa using hk
    | succ k ih =>
      have he' : (A+B) (B x) = 0 := by
        rw [LinearMap.add_apply,hab, ← map_add]
        change B ((A+B) x) = 0
        rw [he,map_zero]
      rw [pow_succ,Module.End.mul_apply] at hk
      have hbx := ih (B x) (hw x hx).2 he' hk
      rw [LinearMap.add_apply,hbx,add_zero] at he
      exact ha x hx he
  let F := A.comp (A+B)
  have hf : ∀ x ∈ W, F x ∈ W := fun x hx =>
    (hw _ (W.add_mem (hw x hx).1 (hw x hx).2)).1
  let G : W →ₗ[K] W := F.restrict hf
  have hg : Function.Injective G := by
    intro x z h
    have hz : F (x.val - z.val) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val h
    have hx := W.sub_mem x.property z.property
    obtain ⟨k,hk⟩ := hb
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact hi k _ hx (ha _ (W.add_mem (hw _ hx).1 (hw _ hx).2) hz) (by rw [hk]; rfl)
  have he (x : M) : Commute S ((S+N)*x - x*(S+N) - Y) ↔ F x = A Y := by
    have h : (S+N)*x - x*(S+N) = (A+B) x := by
      change _ = (S*x - x*S) + (N*x - x*N)
      noncomm_ring
    rw [h,Commute,SemiconjBy,← sub_eq_zero]
    change A ((A+B) x - Y) = 0 ↔ F x = A Y
    rw [map_sub,sub_eq_zero]
    rfl
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hg ⟨A Y,Submodule.mem_map.mpr ⟨Y,hy,rfl⟩⟩
  refine ⟨x.val, ⟨?_,(he _).mpr (congrArg Subtype.val hx)⟩, ?_⟩
  · obtain ⟨z,hz,ez⟩ := Submodule.mem_map.mp x.property
    exact ⟨z,hz,ez.symm⟩
  · rintro z ⟨⟨t,ht',et⟩,hz⟩
    have hwz : z ∈ W := Submodule.mem_map.mpr ⟨t,ht',et.symm⟩
    exact congrArg Subtype.val (hg (show G ⟨z,hwz⟩ = G x by
      rw [hx]; exact Subtype.ext ((he z).mp hz)))
