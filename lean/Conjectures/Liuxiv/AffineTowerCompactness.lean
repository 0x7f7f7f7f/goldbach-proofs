import Mathlib

namespace FiniteAffineTower

/-- A point in a family of extendable sets lifts through the entire tower.
Only the part above that point needs to stay in the sets. -/
theorem sequenceThroughPoint {A : ℕ → Type} (r : ∀ n, A (n+1) → A n)
    (S : ∀ n, Set (A n)) (hs : ∀ n x, x ∈ S n → ∃ y ∈ S (n+1), r n y = x)
    (k : ℕ) (a : A k) (ha : a ∈ S k) :
    ∃ x : ∀ n, A n, x k = a ∧ ∀ n, r n (x (n+1)) = x n := by
  have extend (n) (x : S n) : ∃ y : S (n+1), r n y = x := by
    obtain ⟨y, hy, he⟩ := hs n x x.property
    exact ⟨⟨y, hy⟩, he⟩
  choose nextStep hstep using extend
  let up (n) (h : k ≤ n) : S n :=
    Nat.leRecOn (motive := fun m => ↥(S m)) h (fun {j} => nextStep j) ⟨a, ha⟩
  let down (n) (h : n ≤ k) : A n :=
    Nat.decreasingInduction (motive := fun m _ => A m) (fun j _ => r j) a h
  let x : ∀ n, A n := fun n => if h : n < k then down n h.le else (up n (not_lt.mp h)).val
  have hu (n) (hn : k ≤ n) : x n = (up n hn).val := dite_eq_right (not_lt.mpr hn)
  have hx : x k = a := by rw [hu k le_rfl]; simp only [up, Nat.leRecOn_self]
  have hd (n) (hn : n ≤ k) : x n = down n hn := by
    rcases hn.eq_or_lt with h | h
    · subst n
      simp only [hx, down, Nat.decreasingInduction_self]
    · exact dite_eq_left h
  refine ⟨x, hx, fun n => ?_⟩
  rcases lt_or_ge n k with hn | hn
  · rw [hd n hn.le, hd (n+1) hn]
    exact (Nat.decreasingInduction_succ_left (motive := fun m _ => A m)
      (fun j _ => r j) a hn hn.le).symm
  · rw [hu n hn, hu (n+1) (by omega)]
    have he : up (n+1) (by omega) = nextStep n (up n hn) :=
      Nat.leRecOn_succ (motive := fun m => ↥(S m)) (next := fun {j} => nextStep j) hn ⟨a, ha⟩
    rw [he]
    exact hstep n _

theorem stable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : ℕ → AffineSubspace K V) (h : Antitone T) :
    ∃ m, ∀ j, T m ≤ T j := by
  classical
  by_cases e : ∀ i, ((T i) : Set V).Nonempty
  · let rank (i : ℕ) := Module.finrank K (T i).direction
    have ne : ∃ r, ∃ i, rank i = r := ⟨_, 0, rfl⟩
    obtain ⟨m, he⟩ := Nat.find_spec ne
    refine ⟨m, fun j => ?_⟩
    rcases le_total j m with hj | hj
    · exact h hj
    have hr : rank m ≤ rank j := by rw [he]; exact Nat.find_min' ne ⟨j, rfl⟩
    have hd := Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le (h hj)) hr
    exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hd (e j) (h hj)).ge
  · obtain ⟨m, hm⟩ := not_forall.mp e
    exact ⟨m, fun j x hx => (hm ⟨x, hx⟩).elim⟩

end FiniteAffineTower

theorem Conjectures.Liuxiv.AffineTowerCompactness : (∀ (K : Type) [Field K] (V : ℕ → Type) [∀ n, AddCommGroup (V n)]
  [∀ n, Module K (V n)] [∀ n, FiniteDimensional K (V n)]
  (f : ∀ n, V (n+1) →ₗ[K] V n) (b : ∀ n, V n),
  ∀ k : ℕ, ∃ m ≥ k, ∀ a : V k,
    (∃ x : ∀ n, V n, x k = a ∧ ∀ n < m, x n = f n (x (n+1)) + b n) ↔
    ∃ x : ∀ n, V n, x k = a ∧ ∀ n, x n = f n (x (n+1)) + b n) := by
  intro K hK V ag mdl fin f b k
  -- A projection of finite solutions is affine, including when it is empty.
  let T (i m : ℕ) : AffineSubspace K (V i) := {
    carrier := {u | ∃ x : ∀ n, V n, x i = u ∧ ∀ n < m, x n = f n (x (n+1)) + b n}
    smul_vsub_vadd_mem' := by
      rintro c _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩ ⟨z, rfl, hz⟩
      refine ⟨fun n => c • (x n - y n) + z n, rfl, fun n hn => ?_⟩
      dsimp only
      rw [hx n hn, hy n hn, hz n hn, map_add, map_smul,
        map_sub, add_sub_add_right_eq_sub, add_assoc]
  }
  have mono (i) : Antitone (T i) := by
    rintro m j h a ⟨x, rfl, hx⟩
    exact ⟨x, rfl, fun n hn => hx n (lt_of_lt_of_le hn h)⟩
  choose d hd using fun i => FiniteAffineTower.stable (T i) (mono i)
  let S (i) : Set (V i) := T i (d i)
  let r (i) (y : V (i+1)) := f i y + b i
  have step (i) (x : V i) (hx : x ∈ S i) : ∃ y ∈ S (i+1), r i y = x := by
    obtain ⟨z, rfl, hz⟩ := hd i (max (d (i+1)) (i+1)) hx
    exact ⟨z (i+1), ⟨z, rfl, fun n hn => hz n (lt_of_lt_of_le hn (le_max_left _ _))⟩,
      (hz i (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))).symm⟩
  refine ⟨max (d k) k, le_max_right _ _, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · have h : a ∈ S k := mono k (le_max_left _ _) ha
    obtain ⟨x, ha', h'⟩ := FiniteAffineTower.sequenceThroughPoint r S step k a h
    exact ⟨x, ha', fun n => (h' n).symm⟩
  · rintro ⟨x, h, hx⟩
    exact ⟨x, h, fun n _ => hx n⟩
