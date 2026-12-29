import Mathlib

theorem Conjectures.LanglandsBridges.SmoothChartCompactExtensionBound : (by
  classical
  exact
    ∀ (O : Type 1) (H : O → O → Type) [∀ x y, Zero (H x y)]
      (one : ∀ x, H x x) (mul : ∀ {x y z}, H x y → H y z → H x z)
      (nil : O) (shift : O → O) (tri : O → O → O → Prop)
      (G S₀ : Set O) (X : O),
      let closed := fun S : Set O =>
        nil ∈ S ∧ (∀ x ∈ S, shift x ∈ S) ∧
        (∀ x y z, (tri x y z → x ∈ S → z ∈ S → y ∈ S))
      let built := fun y : O =>
        ∀ S : Set O, (nil ∈ S → G ⊆ S →
          (∀ a b c, (tri a b c → a ∈ S → c ∈ S → b ∈ S)) → y ∈ S)
      (∀ x y z t, ∀ (a : H x y) (b : H y z) (c : H z t),
        mul (mul a b) c = mul a (mul b c)) →
      (∀ x y, ∀ f : H x y, mul (one x) f = f ∧ mul f (one y) = f) →
      (∀ x y z, ∀ f : H y z, mul (0 : H x y) f = 0) →
      shift nil = nil → (∀ x ∈ G, shift x ∈ G) →
      (∀ a b c, (tri a b c → tri (shift a) (shift b) (shift c))) →
      (∀ a b x, ∀ (i : H a b) (p : H b x), (mul i p = 0 →
        ∃ (c : O) (j : H b c) (q : H c x),
          tri b c (shift a) ∧ mul i j = 0 ∧ mul j q = p)) →
      (∀ c, ∀ a : H c X,
        ((∀ z ∈ G, (∀ p : H z X, ∃ b : H z c, mul b a = p) ∧
          ∀ b : H z c, (mul b a = 0 → b = 0)) →
        ∃ u : H X c, mul u a = one X ∧ mul a u = one c)) →
      closed S₀ → G ⊆ S₀ →
      (∀ S : Set O, (S ⊆ S₀ → closed S →
        ∃ (c : O) (a : H c X)
          (leg : ∀ y, y ∈ S → H y X → H y c),
          (∀ y, ∀ h : y ∈ S, ∀ p : H y X, mul (leg y h p) a = p) ∧
          (∀ y z, ∀ (hy : y ∈ S) (hz : z ∈ S),
            ∀ (j : H y z) (p : H y X) (q : H z X),
              (mul j q = p → mul j (leg z hz q) = leg y hy p)) ∧
          ∀ z, ((z ∈ G ∨ z = X) → ∀ f : H z c,
            ∃ y, ∃ h : y ∈ S, ∃ (p : H y X) (b : H z y), mul b (leg y h p) = f))) →
      ∀ (Charts T : Type 1) (bound : T → ℤ → Prop)
        (src : O → T) (back : Charts → O → T)
        (push : Charts → O → T) (view : Charts → O → T),
        (∀ i n, bound (view i nil) n) →
        (∀ y ∈ G, ∃ n, bound (src y) n) →
        (∀ i, ∀ y ∈ G, ∀ n : ℤ,
          (bound (src y) n → bound (back i y) n) ∧
          (bound (back i y) n → bound (push i y) n) ∧
          (bound (push i y) n → bound (view i y) n)) →
        (∀ i, ∀ x : O, ∀ n m : ℤ, (m ≤ n → bound (view i x) n → bound (view i x) m)) →
        (∀ a b c, (tri a b c → ∀ i n,
          (bound (view i a) n → bound (view i c) n → bound (view i b) n))) →
        (∀ a b, ∀ (i : H a b) (p : H b a),
          (mul i p = one a → ∀ v n, (bound (view v b) n → bound (view v a) n))) →
        ∃ (y : O) (i : H X y) (p : H y X) (n : ℤ),
          built y ∧ mul i p = one X ∧
          ∀ v, bound (view v y) n ∧ bound (view v X) n) := by
  intro O H _ one mul nil shift tri G S₀ X closed built assoc unit zero sn sg st cone detect hS hG col
    Charts T bound src back push view bn bg move down extn ret
  have retract : ∃ (y : O) (i : H X y) (p : H y X), built y ∧ mul i p = one X := by
    let B : Set O := {y | built y}
    have gn : G ⊆ B := by
      intro x hx S _ g _
      exact g hx
    have sub : B ⊆ S₀ := by
      intro x hx
      exact hx S₀ hS.1 hG hS.2.2
    have cl : closed B := by
      refine ⟨?_, ?_, ?_⟩
      · intro S h _ _
        exact h
      · intro x hx S n g t
        exact hx {y | shift y ∈ S} (show shift nil ∈ S by rwa [sn])
          (fun z hz => g (sg z hz)) (fun a b c ht => t _ _ _ (st a b c ht))
      · intro a b c ht ha hc S n g t
        exact t a b c ht (ha S n g t) (hc S n g t)
    obtain ⟨c,a,leg,fac,nat,factor⟩ := col B sub cl
    have iso : ∃ u : H X c, mul u a = one X ∧ mul a u = one c := by
      apply detect
      intro z hz
      refine ⟨fun p => ⟨_, fac z (gn hz) p⟩, ?_⟩
      intro b hb
      obtain ⟨y,hy,p,i,rfl⟩ := factor z (Or.inl hz) b
      rw [assoc, fac] at hb
      obtain ⟨w,j,q,ht,ij,jq⟩ := cone z y X i p hb
      have hw := cl.2.2 _ _ _ ht hy (cl.2.1 _ (gn hz))
      rw [← nat y w hy hw j p q jq, ← assoc, ij, zero]
    obtain ⟨u,hu,_⟩ := iso
    obtain ⟨y,hy,p,i,hi⟩ := factor X (Or.inr rfl) u
    rw [← hi, assoc, fac] at hu
    exact ⟨y,i,p,hy,hu⟩
  obtain ⟨y,i,p,hy,hip⟩ := retract
  let S : Set O := {z | ∃ n : ℤ, ∀ v, bound (view v z) n}
  have hnil : nil ∈ S := ⟨0, fun v => bn v 0⟩
  have hgen : G ⊆ S := by
    intro z hz
    obtain ⟨n, hn⟩ := bg z hz
    refine ⟨n, fun v => ?_⟩
    obtain ⟨hback,hpush,hview⟩ := move v z hz n
    exact hview (hpush (hback hn))
  have htri : ∀ a b c, tri a b c → a ∈ S → c ∈ S → b ∈ S := by
    rintro a b c habc ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨min n m, fun v => extn a b c habc v _ ?_ ?_⟩
    · exact down v a n _ (min_le_left _ _) (hn v)
    · exact down v c m _ (min_le_right _ _) (hm v)
  obtain ⟨n, hn⟩ := hy S hnil hgen htri
  exact ⟨y, i, p, n, hy, hip, fun v => ⟨hn v, ret X y i p hip v n (hn v)⟩⟩
