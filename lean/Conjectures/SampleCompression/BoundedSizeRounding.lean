import Conjectures.SampleCompression.BoundedSizeRounding.Estimates

theorem Conjectures.SampleCompression.BoundedSizeRounding : (by
  classical
  let Smp (X : Type) := Finset (X × Bool)
  let ClassB (X : Type) := Set (X → Bool)
  let VC {X : Type} (H : ClassB X) (d : ℕ) :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let works {X : Type} (f : X → Bool) (S : Smp X) :=
    ∀ x y, (x,y) ∈ S → f x = y
  let real {X : Type} (H : ClassB X) (S : Smp X) := ∃ h ∈ H, works h S
  let Comp {X : Type} (H : ClassB X) (k : ℕ) :=
    ∃ (e : Smp X → Smp X) (g : Smp X → X → Bool),
      ∀ S, real H S → e S ⊆ S ∧ (e S).card ≤ k ∧ works (g (e S)) S
  let Test {X : Type} (F : Finset (Smp X)) (k : ℕ) (w : Smp X → ℕ) : Prop :=
    ∃ g : Smp X → X → Bool,
      (∑ S ∈ F, w S) ≤ ∑ S ∈ F, ∑ T ∈ S.powerset,
        if T.card ≤ k ∧ works (g T) S then w S else 0
  let Weighted {X : Type} (H : ClassB X) (k : ℕ) :=
    ∀ F : Finset (Smp X), (∀ S ∈ F, real H S) → ∀ w : Smp X → ℕ, Test F k w
  exact ∀ A C : ℕ, ∃ B : ℕ, B ≤ 10 * ((3*A+C+11)/2+1) ∧
    ∀ (X : Type) [Fintype X] (H : ClassB X) (d : ℕ),
      0 < d → VC H d →
      min (Fintype.card X) (Fintype.card H) ≤ 2^(2^(C*d)) →
      (∃ k, k ≤ A*d ∧ Weighted H k) → ∃ r, r ≤ B*d ∧ Comp H r) := by
  classical
  dsimp only
  intro A C
  let q := (3*A+C+11)/2
  refine ⟨10*(q+1), le_rfl, ?_⟩
  intro X inst H d hd hv hs h
  obtain ⟨k,hk,hw⟩ := h
  have hc := Nat.mul_le_mul_right d (show 3*A+C+10 ≤ 2*q by unfold q; omega)
  rw [add_mul, add_mul, mul_assoc, mul_assoc] at hc
  have hg : ∃ g : SCBounded.Table X, ∀ S, SCBounded.Realizes H S →
      SCBounded.Hit g (10*(q*d+1)) S := by
    rcases le_total (Fintype.card X) (Fintype.card H) with hx | hh
    · rw [min_eq_left hx] at hs
      obtain ⟨g,hg⟩ := SCBounded.solve_on (k:=k) (H:=H) (r:=q*d) (b:=C*d) hw
        Finset.univ (by rw [Finset.card_univ]; exact hs) (by omega)
      refine ⟨g, fun S hr => hg S hr ?_⟩
      intro z _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
    · rw [min_eq_right hh] at hs
      exact SCBounded.class_hit (H:=H) (k:=k) (d:=d) (r:=q*d) (b:=C*d) hv hw hs
        (by omega)
  obtain ⟨g,hg⟩ := hg
  refine ⟨10*(q*d+1), ?_, ?_⟩
  · rw [mul_assoc, add_mul, one_mul]; omega
  · have he (S : SCBounded.Sample X) : ∃ T : SCBounded.Sample X,
        SCBounded.Realizes H S → T ⊆ S ∧ T.card ≤ 10*(q*d+1) ∧ SCBounded.Fits (g T) S := by
      by_cases hS : SCBounded.Realizes H S
      · obtain ⟨T,h1,h2,h3⟩ := hg S hS
        exact ⟨T, fun _ => ⟨h1,h2,h3⟩⟩
      · exact ⟨∅,fun h' => (hS h').elim⟩
    choose e he' using he
    exact ⟨e,g,he'⟩
