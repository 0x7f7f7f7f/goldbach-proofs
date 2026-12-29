import Mathlib

namespace SecondaryFlagAux

theorem layer_rank_bound {n d i r : ℕ}
    (w : Fin r → Finset (Fin n) × (Fin (n-i) → Fin (d+1))) (hw : Function.Injective w)
    (hcard : ∀ j, (w j).1.card = i) : r ≤ Nat.choose n i * (d+1)^(n-i) := by
  classical
  have key : (Finset.univ.filter
      (fun p : Finset (Fin n) × (Fin (n-i) → Fin (d+1)) => p.1.card = i)) =
      (Finset.univ.powersetCard i) ×ˢ Finset.univ := by
    ext p
    simp [Finset.mem_powersetCard]
  calc r = (Finset.univ.image w).card := by
        rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.univ.filter
        (fun p : Finset (Fin n) × (Fin (n-i) → Fin (d+1)) => p.1.card = i)).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨j, -, rfl⟩ := hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hcard j⟩
    _ = Nat.choose n i * (d+1)^(n-i) := by
        rw [key, Finset.card_product, Finset.card_powersetCard]
        simp

theorem layer_sum_bound (n d : ℕ) (constant : Bool) (r : ℕ → ℕ)
    (h : ∀ i < (if constant then 1 else n+1), r i ≤ Nat.choose n i * (d+1)^(n-i)) :
    (∑ i ∈ Finset.range (if constant then 1 else n+1), r i) ≤
      (d + (if constant then 1 else 2)) ^ n := by
  cases constant with
  | true =>
    rw [if_pos rfl] at h
    rw [if_pos rfl, if_pos rfl, Finset.sum_range_one]
    have h0 := h 0 (by omega)
    simpa using h0
  | false =>
    rw [if_neg (by decide)] at h
    rw [if_neg (by decide), if_neg (by decide)]
    calc (∑ i ∈ Finset.range (n+1), r i)
        ≤ ∑ i ∈ Finset.range (n+1), Nat.choose n i * (d+1)^(n-i) :=
          Finset.sum_le_sum fun i hi => h i (Finset.mem_range.1 hi)
      _ = (1 + (d+1)) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [one_pow, one_mul, Nat.cast_id, mul_comm]
      _ = (d + 2) ^ n := by
          rw [show 1 + (d + 1) = d + 2 by omega]

theorem projector_vanish {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (X : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] (r : ℕ → ℕ)
    (P : ∀ i, ℤ → Module.End R (X i))
    (f : ∀ i, X i →ₗ[R] X (i+1)) (g : ∀ i, X (i+1) →ₗ[R] (Fin (r i) → A))
    (hX0 : Subsingleton (X 0)) (L : ℕ) (b : ℤ)
    (hex : ∀ i < L, LinearMap.range (f i) = LinearMap.ker (g i))
    (hidem : ∀ i ≤ L, ∀ x, P i b (P i b x) = P i b x)
    (hPf : ∀ i < L, ∀ x, f i (P i b x) = P (i+1) b (f i x))
    (hPg : ∀ i < L, ∀ x, g i (P (i+1) b x) = 0) : ∀ i ≤ L, P i b = 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    ext x
    exact @Subsingleton.elim _ hX0 _ _
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    ext x
    have hmem : P (i+1) b x ∈ LinearMap.range (f i) := by
      rw [hex i (by omega), LinearMap.mem_ker]
      exact hPg i (by omega) x
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hmem
    rw [LinearMap.zero_apply, ← hidem (i+1) hi x, ← hy, ← hPf i (by omega) y, h0,
      LinearMap.zero_apply, map_zero]

theorem layer_filtration {R S : Type} [CommRing R] [Ring S] [Algebra R S]
    {A : Type} [AddCommGroup A] [Module R A]
    (X : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    (ρ : ∀ i, S →ₐ[R] Module.End R (X i)) (r : ℕ → ℕ)
    (f : ∀ i, X i →ₗ[R] X (i+1)) (g : ∀ i, X (i+1) →ₗ[R] (Fin (r i) → A))
    (hX0 : Subsingleton (X 0)) : ∀ L : ℕ,
    (∀ i < L, LinearMap.range (f i) = LinearMap.ker (g i)) →
    (∀ i < L, ∀ s x, f i (ρ i s x) = ρ (i+1) s (f i x)) →
    ∃ V : ℕ → Submodule R (X L), V 0 = ⊥ ∧ V L = ⊤ ∧
      (∀ i ≤ L, ∀ s, ∀ x ∈ V i, ρ L s x ∈ V i) ∧
      ∀ i < L, V i ≤ V (i+1) ∧
        ∃ q : X (i+1) →ₗ[R] X L, LinearMap.range q = V (i+1) ∧
          (∀ s x, q (ρ (i+1) s x) = ρ L s (q x)) ∧
          (∀ x y, g i x = g i y → q x - q y ∈ V i) := by
  intro L
  induction L with
  | zero =>
    intro _ _
    refine ⟨fun _ => ⊥, rfl, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · exact eq_top_iff.2 fun x _ => (Submodule.mem_bot R).2 (@Subsingleton.elim _ hX0 x 0)
    · intro i _ s x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  | succ L ih =>
    intro hex hρf
    obtain ⟨V, hV0, hVL, hVs, hVq⟩ := ih (fun i hi => hex i (Nat.lt_succ_of_lt hi))
      (fun i hi => hρf i (Nat.lt_succ_of_lt hi))
    let V' : ℕ → Submodule R (X (L+1)) := fun i => if i ≤ L then (V i).map (f L) else ⊤
    have hV'le : ∀ i, i ≤ L → V' i = (V i).map (f L) := fun i hi => if_pos hi
    have hV'top : V' (L+1) = ⊤ := if_neg (by omega)
    have hlast : V' L ≤ V' (L+1) ∧
        ∃ q : X (L+1) →ₗ[R] X (L+1), LinearMap.range q = V' (L+1) ∧
          (∀ s x, q (ρ (L+1) s x) = ρ (L+1) s (q x)) ∧
          (∀ x y, g L x = g L y → q x - q y ∈ V' L) := by
      refine ⟨?_, LinearMap.id, ?_, fun s x => rfl, ?_⟩
      · rw [hV'top]
        exact le_top
      · rw [LinearMap.range_id, hV'top]
      · intro x y hxy
        rw [hV'le L le_rfl, hVL, Submodule.map_top]
        have hmem : x - y ∈ LinearMap.ker (g L) := by
          rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
        rw [← hex L (Nat.lt_succ_self L)] at hmem
        simpa using hmem
    refine ⟨V', ?_, hV'top, ?_, ?_⟩
    · rw [hV'le 0 (Nat.zero_le _), hV0, Submodule.map_bot]
    · intro i hi s x hx
      by_cases h : i ≤ L
      · rw [hV'le i h] at hx ⊢
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
        rw [← hρf L (Nat.lt_succ_self L)]
        exact Submodule.mem_map_of_mem (hVs i h s y hy)
      · have hV'i : V' i = ⊤ := if_neg h
        rw [hV'i]
        exact Submodule.mem_top
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · obtain ⟨hle, q, hq, hqρ, hqg⟩ := hVq i h
        refine ⟨?_, (f L).comp q, ?_, ?_, ?_⟩
        · rw [hV'le i h.le, hV'le (i+1) h]
          exact Submodule.map_mono hle
        · rw [LinearMap.range_comp, hq, hV'le (i+1) h]
        · intro s x
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hqρ, hρf L (Nat.lt_succ_self L)]
        · intro x y hxy
          rw [hV'le i h.le, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub]
          exact Submodule.mem_map_of_mem (hqg x y hxy)
      · rw [h]
        exact hlast

theorem capelli_matrix_vanish {R : Type} [CommRing R] (r D : ℕ) (hD : r * r < D)
    (x : Fin D → Matrix (Fin r) (Fin r) R) (y : Fin (D+1) → Matrix (Fin r) (Fin r) R) :
    ∑ σ : Equiv.Perm (Fin D), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
      (y 0 * (List.ofFn (fun i : Fin D => x (σ i) * y i.succ)).prod) = 0 := by
  classical
  let m : (Fin D → Matrix (Fin r) (Fin r) R) →ₘₗ[R] Matrix (Fin r) (Fin r) R :=
    (LinearMap.mulLeft R (y 0)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin R D (Matrix (Fin r) (Fin r) R)).compLinearMap
        (fun i => LinearMap.mulRight R (y i.succ)))
  have hm : ∀ v, m v = y 0 * (List.ofFn (fun i : Fin D => v i * y i.succ)).prod := by
    intro v
    simp only [m, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have hzero : m.alternatization = 0 := by
    apply Module.Basis.ext_alternating (Matrix.stdBasis R (Fin r) (Fin r))
    intro v hv
    exfalso
    have hc := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin, Fintype.card_prod] at hc
    omega
  have hx := congrArg (fun F => F x) hzero
  simp only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    AlternatingMap.zero_apply] at hx
  rw [← hx]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hm, Units.smul_def]

end SecondaryFlagAux

open SecondaryFlagAux in
theorem Conjectures.LanglandsBridges.SecondaryFlagFilteredPermutationBound : (by
  classical
  exact
    ∀ (R S A : Type) [CommRing R] [Ring S] [Algebra R S]
      [AddCommGroup A] [Module R A]
      (n d : ℕ) (constant : Bool), 0 < n → (d = 1 ∨ d = 2) →
      let l := if constant then 1 else n+1
      let N := (d + (if constant then 1 else 2)) ^ n
      let D := N^2+1
      ∀ (X : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
        (ρ : ∀ i, S →ₐ[R] Module.End R (X i))
        (P : ∀ i, ℤ → Module.End R (X i))
        (r : ℕ → ℕ)
        (M : ∀ i, S →ₐ[R] Matrix (Fin (r i)) (Fin (r i)) R)
        (f : ∀ i, X i →ₗ[R] X (i+1))
        (g : ∀ i, X (i+1) →ₗ[R] (Fin (r i) → A)),
        Subsingleton (X 0) →
        (∀ i < l, ∃ w : Fin (r i) → Finset (Fin n) × (Fin (n-i) → Fin (d+1)),
          Function.Injective w ∧ ∀ j, (w j).1.card = i) →
        (∀ i < l, LinearMap.range (f i) = LinearMap.ker (g i)) →
        (∀ i < l, ∀ s x, f i (ρ i s x) = ρ (i+1) s (f i x)) →
        (∀ i < l, ∀ s x j, g i (ρ (i+1) s x) j =
          ∑ k, M i s j k • g i x k) →
        (∀ i ≤ l, ∀ b x, P i b (P i b x) = P i b x) →
        (∀ i < l, ∀ b x, f i (P i b x) = P (i+1) b (f i x)) →
        (∀ i < l, ∀ b : ℤ, 6*(n : ℤ) < |b| →
          ∀ x, g i (P (i+1) b x) = 0) →
        ∀ alt : (Fin D → S) → (Fin (D+1) → S) → S,
          alt = (fun x y => ∑ σ : Equiv.Perm (Fin D),
            ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
              (y 0 * (List.ofFn (fun i : Fin D => x (σ i) * y i.succ)).prod)) →
          (∀ i < l, r i ≤ Nat.choose n i * (d+1)^(n-i)) ∧
          (∑ i ∈ Finset.range l, r i) ≤ N ∧
          (∀ b : ℤ, 6*(n : ℤ) < |b| → P l b = 0) ∧
          (∃ V : ℕ → Submodule R (X l), V 0 = ⊥ ∧ V l = ⊤ ∧
            (∀ i ≤ l, ∀ s, ∀ x ∈ V i, ρ l s x ∈ V i) ∧
            ∀ i < l, V i ≤ V (i+1) ∧
              ∃ q : X (i+1) →ₗ[R] X l, LinearMap.range q = V (i+1) ∧
                (∀ s x, q (ρ (i+1) s x) = ρ l s (q x)) ∧
                (∀ x y, g i x = g i y → q x - q y ∈ V i)) ∧
          (∀ (x : Fin (n+1) → Fin D → S) (y : Fin (n+1) → Fin (D+1) → S),
            ρ l (List.ofFn (fun i : Fin (n+1) => alt (x i) (y i))).prod = 0)) := by
  intro R S A _ _ _ _ _ n d constant hn hd l N D X _ _ ρ P r M f g hX0 hw hex hρf hgM
    hPidem hPf hPg alt halt
  have hrank : ∀ i < l, r i ≤ Nat.choose n i * (d+1)^(n-i) := by
    intro i hi
    obtain ⟨w, hwi, hwc⟩ := hw i hi
    exact layer_rank_bound w hwi hwc
  have hsum : (∑ i ∈ Finset.range l, r i) ≤ N := layer_sum_bound n d constant r hrank
  have hrN : ∀ i < l, r i ≤ N := by
    intro i hi
    calc r i ≤ ∑ j ∈ Finset.range l, r j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) (Finset.mem_range.2 hi)
      _ ≤ N := hsum
  have hl : l ≤ n + 1 := by
    show (if constant then 1 else n+1) ≤ n + 1
    split <;> omega
  obtain ⟨V, hV0, hVl, hVs, hVq⟩ := layer_filtration X ρ r f g hX0 l hex hρf
  refine ⟨hrank, hsum, ?_, ⟨V, hV0, hVl, hVs, hVq⟩, ?_⟩
  · intro b hb
    exact projector_vanish X r P f g hX0 l b hex (fun i hi x => hPidem i hi b x)
      (fun i hi x => hPf i hi b x) (fun i hi x => hPg i hi b hb x) l le_rfl
  · intro x y
    have hlow : ∀ m : Fin (n+1), ∀ j < l, ∀ v ∈ V (j+1), ρ l (alt (x m) (y m)) v ∈ V j := by
      intro m j hj v hv
      obtain ⟨hle, q, hq, hqρ, hqg⟩ := hVq j hj
      rw [← hq] at hv
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hv
      rw [← hqρ]
      have hlt : r j * r j < D := by
        have h1 := hrN j hj
        show r j * r j < N ^ 2 + 1
        rw [sq]
        exact Nat.lt_succ_of_le (Nat.mul_le_mul h1 h1)
      have hM : M j (alt (x m) (y m)) = 0 := by
        rw [halt]
        simp only [map_sum, map_zsmul, map_mul, map_list_prod, List.map_ofFn, Function.comp_def]
        exact capelli_matrix_vanish (r j) D hlt (fun i => M j (x m i)) (fun i => M j (y m i))
      have hg0 : g j (ρ (j+1) (alt (x m) (y m)) u) = g j 0 := by
        funext k
        rw [hgM j hj, hM]
        simp
      have hmem := hqg _ _ hg0
      rwa [map_zero, sub_zero] at hmem
    have hprod : ∀ (Ls : List (Module.End R (X l))),
        (∀ φ ∈ Ls, ∀ j < l, ∀ v ∈ V (j+1), φ v ∈ V j) →
        ∀ j ≤ l, ∀ v ∈ V j, Ls.prod v ∈ V (j - Ls.length) := by
      intro Ls
      induction Ls with
      | nil =>
        intro _ j _ v hv
        simpa using hv
      | cons φ Ls ih =>
        intro hφ j hj v hv
        have h1 := ih (fun ψ hψ => hφ ψ (List.mem_cons_of_mem _ hψ)) j hj v hv
        rw [List.prod_cons, Module.End.mul_apply, List.length_cons]
        rcases Nat.eq_zero_or_pos (j - Ls.length) with h0 | hpos
        · rw [h0, hV0, Submodule.mem_bot] at h1
          rw [h1, map_zero]
          exact Submodule.zero_mem _
        · have e : j - Ls.length = (j - (Ls.length + 1)) + 1 := by omega
          rw [e] at h1
          exact hφ φ (by simp) _ (by omega) _ h1
    ext v
    rw [map_list_prod, LinearMap.zero_apply]
    have hv : v ∈ V l := by
      rw [hVl]
      exact Submodule.mem_top
    have hmem := hprod ((List.ofFn fun i => alt (x i) (y i)).map (ρ l)) (by
        intro φ hφ j hj w hw
        rw [List.mem_map] at hφ
        obtain ⟨s, hs, rfl⟩ := hφ
        rw [List.mem_ofFn] at hs
        obtain ⟨m, rfl⟩ := hs
        exact hlow m j hj w hw) l le_rfl v hv
    rw [List.length_map, List.length_ofFn, show l - (n+1) = 0 by omega, hV0,
      Submodule.mem_bot] at hmem
    exact hmem
