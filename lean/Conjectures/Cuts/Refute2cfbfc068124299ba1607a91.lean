import Mathlib

theorem Conjectures.Cuts.Refute2cfbfc068124299ba1607a91 : ¬ (by
  classical
  exact
    (∀ (R P Y : Type) [CommRing R] [Group P],
      let V := Fin 27 → R
      let E := Fin 3 → R
      let D := Fin 2 → R
      let L := Matrix.SpecialLinearGroup (Fin 2) R
      ∀ (x y w : V → P) (z : D → P) (s : L →* P)
        (a b : Module.End R V) (j : V →ₗ[R] R)
        (v u : E →ₗ[R] V)
        (m : V → V →ₗ[R] V) (q t h : V → V →ₗ[R] R)
        (act : P →* Equiv.Perm Y)
        (row : V × V × V × R × R → Y),
        let chart := fun p : V × V × V × D × L =>
          x p.1 * y p.2.1 * w p.2.2.1 * z p.2.2.2.1 * s p.2.2.2.2
        let atD := row 0
        let small := fun e : D => v ![0,e 0,e 1]
        let make := fun p : D × D × E × D × L =>
          chart (small p.1, small p.2.1, u p.2.2.1, p.2.2.2)
        IsUnit (2 : R) →
        x 0 = 1 → y 0 = 1 → w 0 = 1 → z 0 = 1 →
        Function.Bijective chart → Function.Injective row →
        Function.Injective v → Function.Injective u →
        LinearMap.range v = LinearMap.ker a →
        LinearMap.range u = LinearMap.ker b →
        (∀ e, j (v e) = e 0) →
        (∀ (i l r : V) (c : D) (d : L),
          act (chart (i,l,r,c,d)) atD =
            row (a i, a l, b r + m i (a l),
              j i + q i (b r) + h i (a l), j l + t l (b r))) →
        ∃ (H : Subgroup P) (e : (D × D × E × D × L) ≃ ↥H),
          (∀ g, (g ∈ H ↔ act g atD = atD)) ∧
          (∀ p, (e p).val = make p) ∧
          (∀ d, s d ∈ H) ∧
          (∀ a c, x (small a) * z ![c,0] ∈ H ∧ y (small a) * z ![0,c] ∈ H) ∧
          (∀ a, w (u a) ∈ H)) ∧
    ∀ (k W T : Type) [Field k] [CharP k 3]
      [AddCommGroup W] [Module k W] [AddCommGroup T] [Module k T]
      (d m : ℕ),
      0 < d → 30*d < m →
      let E := Fin m → k
      let L := E × E
      let jet := fun a b : L => (a.1*b.1, a.1*b.2+a.2*b.1)
      ∀ (V : ℕ → Submodule k L)
        (u x y z : E) (c dc : E) (b r : k) (ks : T →ₗ[k] W),
        let U : L := (u,u)
        let X : L := (x,x)
        let Y : L := (y,y)
        let Z : L := (z,z)
        let C : L := (b • y^3 + r • (c*x^3), r • (dc*x^3))
        b ≠ 0 → r ≠ 0 → (∀ i, dc i ≠ 0) →
        (∀ n ≤ 30, ∀ a ∈ V n, (a.1 = 0 → a = 0)) →
        (∀ a ∈ V 29, ∀ b ∈ V 1, jet a b ∈ V 30) →
        (∃ l : E, ∀ n ≤ 26, ∀ a ∈ V n,
          (∃ h ∈ V (n+4), h.1 = l * a.1) ∧ (l*a.1 = 0 → a = 0)) →
        (∀ a ∈ V 18, ∀ b ∈ V 14, ∀ e ∈ V 24,
          (a.1*x + b.1*y + e.1 = 0 → a = 0 ∧ b = 0 ∧ e = 0)) →
        (∀ J ∈ V 30, J + C ≠ 0) →
        (∀ f : Module.Dual k W, (f.comp ks = 0 →
          ∃ (F : L) (A : ↥(V 29)) (B : ↥(V 1)) (P : ↥(V 24)) (Q : ↥(V 20))
            (I : ↥(V 18)) (J : ↥(V 14)) (K : ↥(V 10)) (s : k),
            ((s ≠ 0 ∨ A.val = 0) → F ∈ V 30) ∧
            F + A.val*U + B.val*Z + P.val*X + Q.val*Y +
              I.val*X^2 + J.val*X*Y + K.val*Y^2 + s • (C - U*Z) = 0 ∧
            A.val.1 = s • z ∧ B.val.1 = s • u ∧
            (2:k) • I.val.1*x + J.val.1*y + P.val.1 = 0 ∧
            J.val.1*x + (2:k) • K.val.1*y + Q.val.1 = 0 ∧
            (F = 0 → A = 0 → B = 0 → P = 0 → Q = 0 →
              I = 0 → J = 0 → K = 0 → s = 0 → f = 0))) →
        Function.Surjective ks) := by

  classical
  intro hall
  let k := ZMod 3
  let E := Fin 31 → k
  let L := E × E
  let S : Submodule k L := LinearMap.ker (LinearMap.snd k E E)
  let V : ℕ → Submodule k L := fun n => if n % 2 = 1 ∨ n = 30 then S else ⊥
  have h2 (n : ℕ) (a : L) (ha : a ∈ V n) : a.2 = 0 := by
    unfold V at ha
    split at ha
    · exact ha
    · rw [Submodule.mem_bot] at ha
      rw [ha]; rfl
  have h1 (n : ℕ) (_ : n ≤ 30) (a : L) (ha : a ∈ V n) (he : a.1 = 0) : a = 0 :=
    Prod.ext he (h2 n a ha)
  have h := hall.2 (ZMod 3) (ZMod 3) (ZMod 3) 1 31 (by decide) (by decide)
    V 1 1 0 1 (-1) 1 1 1 0 one_ne_zero one_ne_zero (fun _ => one_ne_zero) h1
  have hs : Function.Surjective (0 : k →ₗ[k] k) := by
    apply h
    · intro a ha b hb
      change a.1 * b.2 + a.2 * b.1 = 0
      rw [h2 29 _ ha, h2 1 _ hb, mul_zero, zero_mul, zero_add]
    · refine ⟨1, ?_⟩
      intro n hn a ha
      have hV : V n ≤ V (n+4) := by
        unfold V
        split
        · rw [ite_eq_left (by omega)]
        · exact bot_le
      exact ⟨⟨a, hV ha, (one_mul _).symm⟩, fun he => h1 _ (by omega) a ha (by simpa using he)⟩
    · intro a ha b hb e he _
      simpa [V] using And.intro ha (And.intro hb he)
    · intro J hJ he
      have ht := congrArg Prod.snd he
      simp [h2 30 J hJ] at ht
    · intro f _
      have hm : ∀ n, n % 2 = 1 → ((1,0) : L) ∈ V n := by
        intro n hn
        rw [show V n = S by simp [V, hn]]
        rfl
      refine ⟨0, ⟨(1,0), hm 29 rfl⟩, ⟨(1,0), hm 1 rfl⟩, 0, 0, 0, 0, 0, 1,
        fun _ => (V 30).zero_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Prod.ext <;> simp
      · simp
      · simp
      · simp
      · simp
      · intro _ _ _ _ _ _ _ _ hne
        exact (one_ne_zero hne).elim
  obtain ⟨v, hv⟩ := hs 1
  exact zero_ne_one hv
