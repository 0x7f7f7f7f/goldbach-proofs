import Mathlib

theorem Conjectures.LanglandsBridges.E8MixedPairCollisionInjections : (by
  classical
  exact
    ∀ (K T : Type) [Field K] [CharZero K] [AddCommGroup T] [Module K T],
      let P := (Fin 8 → ℕ) × Bool × ℕ
      let μ : Fin 8 → ℕ := ![12,6,8,4,10,8,6,3]
      let deg := fun x : Fin 8 → ℕ => ∑ i, μ i * x i
      let good := fun p : P => ¬ (3 ∣ deg p.1)
      let cost := fun p : P =>
        deg p.1 + (if p.2.1 then 8 else 4) + 6 * (p.2.2 + 1)
      let L : P := ((fun i => if i = 3 ∨ i = 6 then 1 else 0), false, 0)
      let A : P := ((fun i => if i = 3 then 1 else 0), false, 0)
      ∀ (d : P → ℕ) (I : List P → Type) [∀ w, Fintype (I w)]
        (split : ∀ (p : P) (w : List P), (I w × Fin (d p)) ≃ I (p :: w))
        (Y : List P → ℤ → Type) [∀ w M, AddCommGroup (Y w M)]
        [∀ w M, Module K (Y w M)]
        (ev : ∀ w M, (I w → T) →ₗ[K] Y w M),
        Function.Injective (ev [] 0) →
        (∀ (p : P) (w : List P) (M : ℤ), good p →
          ∀ u : I (p :: w) → T,
            ev (p :: w) (M + (cost p : ℤ) - 1) u = 0 →
            ∀ j : Fin (d p), ev w M (fun i => u (split p w (i,j))) = 0) →
        (∀ k : ℕ, 1 ≤ k →
          Function.Injective (ev (List.replicate k L) (19 * (k : ℤ))) ∧
          Function.Injective (ev (List.replicate k A) (13 * (k : ℤ)))) ∧
        ∀ w : List P, (∀ p ∈ w, good p) →
          Function.Injective (ev w (((w.map cost).sum : ℤ) - (w.length : ℤ)))) := by
  classical
  intro K T _ _ _ _ P μ deg good cost L A d I _ split Y _ _ ev h0 h
  have main : ∀ w : List P, (∀ p ∈ w, good p) →
      Function.Injective (ev w (((w.map cost).sum : ℤ) - (w.length : ℤ))) := by
    intro w
    induction w with
    | nil => intro _; exact h0
    | cons p w ih =>
      intro hg x y e
      have hj := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))
      have he : ev (p :: w) ((((w.map cost).sum : ℤ) - (w.length : ℤ)) + cost p - 1) (x-y) = 0 := by
        rw [show (((w.map cost).sum : ℤ) - (w.length : ℤ)) + cost p - 1 =
            (((List.map cost (p :: w)).sum : ℤ) - ((p :: w).length : ℤ)) by
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              omega, map_sub, e, sub_self]
      funext a
      obtain ⟨⟨i,j⟩, rfl⟩ := (split p w).surjective a
      have hz := hj ((h p w _ (hg p (by simp)) _ he j).trans (map_zero _).symm)
      exact sub_eq_zero.mp (congrFun hz i)
  refine ⟨?_, main⟩
  intro k _
  have rep (q : P) (hq : good q) : Function.Injective (ev (List.replicate k q) ((k : ℤ) * cost q - k)) := by
    have e := main (List.replicate k q) (by intro p hp; rw [(List.mem_replicate.mp hp).2]; exact hq)
    have heq : (((List.replicate k q).map cost).sum : ℤ) - ((List.replicate k q).length : ℤ) = (k : ℤ) * cost q - k := by
      simp [List.map_replicate, List.sum_replicate, smul_eq_mul]
    rw [← heq]
    exact e
  have gl : good L := by decide
  have ga : good A := by decide
  have cl : cost L = 20 := by decide
  have ca : cost A = 14 := by decide
  constructor
  · rw [show 19 * (k : ℤ) = k * (cost L : ℤ) - k by rw [cl]; omega]
    exact rep L gl
  · rw [show 13 * (k : ℤ) = k * (cost A : ℤ) - k by rw [ca]; omega]
    exact rep A ga
