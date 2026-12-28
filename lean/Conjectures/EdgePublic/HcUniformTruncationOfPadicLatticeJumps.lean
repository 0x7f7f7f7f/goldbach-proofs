import Conjectures.EdgePublic.HcUniformTruncationOfPadicLatticeJumps.Saturation
import Conjectures.EdgePublic.HcUniformTruncationOfPadicLatticeJumps.Truncate
import Conjectures.EdgePublic.HcUniformTruncationOfPadicLatticeJumps.Index
import Conjectures.EdgePublic.HcUniformTruncationOfPadicLatticeJumps.Finite
import Conjectures.EdgePublic.HcUniformTruncationOfPadicLatticeJumps.Rank

theorem Conjectures.EdgePublic.HcUniformTruncationOfPadicLatticeJumps : (by
  classical
  exact (∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ) (D : ℕ),
    let v := fun i j => (a i j : ℚ_[p])
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let Q := fun (S T : Submodule ℤ_[p] E) => ↥S ⧸ (T.comap S.subtype)
    let L := fun k : Fin h → ℕ =>
      Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => ((p : ℚ_[p]) ^ k i)⁻¹ • v i)
    let M := fun k => Nat.log p (Nat.card (Q (L k) Z))
    let m := fun k => M k - M (fun i => k i - 1)
    let K := (h+1)*(D+1)+1
    (∀ i, a i ≠ 0) →
    (∀ t : ℕ, ∀ I : Fin t ↪ Fin h, LinearIndependent ℚ_[p] (v ∘ I) →
      ∃ J : Fin t ↪ Fin r,
      ¬ ((p : ℤ)^(D+1) ∣ (Matrix.of fun x y => a (I x) (J y)).det)) →
    ∀ k : Fin h → ℕ,
    let cut := fun i => min (k i) K
    let P := mul p (L k)
    let High := fun b : ℕ => {i | b+D+1 < k i}
    Finite (Q (L k) Z) ∧ M (fun i => k i - 1) ≤ M k ∧
    (Nonempty (Q (L k) (P ⊔ Z) ≃+ (Fin (m k) → ZMod p))) ∧
    (Nonempty (Q (Z ⊓ P) (mul p Z) ≃+ (Fin (m k) → ZMod p))) ∧
    (∃ b : ℕ, b + D + 1 < K ∧ (∀ i, k i ≤ b ∨ b + D + 1 < k i) ∧
      (∀ i ∈ High b, b+D+2 ≤ cut i) ∧
      (∃ B : Set (Fin h), B ⊆ High b ∧ LinearIndependent ℚ_[p] (fun i : B => v i) ∧
        Submodule.span ℚ_[p] (v '' B) = Submodule.span ℚ_[p] (v '' High b) ∧
        ∀ x ∈ Submodule.span ℚ_[p] (v '' High b),
          (p : ℚ_[p]) ^ b • x ∈ Z →
          (p : ℚ_[p]) ^ (b+D) • x ∈ Submodule.span ℤ_[p] (v '' B))) ∧
    Z ⊓ P = Z ⊓ mul p (L cut) ∧ m k = m cut)) := by
  classical
  intro p _ h r a D v E Z mul Q L M m K ha hdet k cut P High
  have facts (n : Fin h → ℕ) :
      Finite (Q (L n) Z) ∧ M (fun i => n i - 1) ≤ M n ∧
      Nonempty (Q (L n) (mul p (L n) ⊔ Z) ≃+ (Fin (m n) → ZMod p)) ∧
      Nonempty (Q (Z ⊓ mul p (L n)) (mul p Z) ≃+ (Fin (m n) → ZMod p)) ∧
      Nat.card (Q (Z ⊓ mul p (L n)) (mul p Z)) = p ^ m n := by
    obtain ⟨hf,he⟩ := Jump.finiteStep p h r a n
    obtain ⟨h1,h2⟩ := Jump.index p r (L n) Z le_sup_left hf
    refine ⟨hf,?_⟩
    have he' : L (fun i => n i - 1) = mul p (L n) ⊔ Z := he
    have heq := congrArg (fun S => Nat.log p (Nat.card (Q S Z))) he'
    obtain ⟨ht,e1,e2,hp⟩ := Jump.jump p r (L n) Z hf h1 h2
    have trans (G : Type) [AddCommGroup G] {s t : ℕ} (hh : s = t)
        (x : Nonempty (G ≃+ (Fin s → ZMod p))) :
        Nonempty (G ≃+ (Fin t → ZMod p)) := by subst t; exact x
    have hm : M n - Nat.log p (Nat.card (Q (mul p (L n) ⊔ Z) Z)) = m n :=
      congrArg (fun x => M n - x) heq.symm
    exact ⟨heq.le.trans ht,trans _ hm e1,trans _ hm e2,hp.trans (congrArg (fun x => p^x) hm)⟩
  obtain ⟨b,hb,hk⟩ := Jump.gap h D k
  have hc (i) (hi : i ∈ High b) : b+D+2 ≤ cut i := by
    show b+D+2 ≤ min (k i) K
    exact le_min hi hb
  have hs := Jump.saturation p h r a D hdet (High b) b
  have hx : Z ⊓ P = Z ⊓ mul p (L cut) :=
    Jump.truncate p h r a D ha k ⟨b,hb,hk,hc,hs⟩
  obtain ⟨hf,hmono,hA,hB,hsize⟩ := facts k
  refine ⟨hf,hmono,hA,hB,⟨b,hb,hk,hc,hs⟩,hx,?_⟩
  have ht := (facts cut).2.2.2.2
  change Nat.card (Q (Z ⊓ P) (mul p Z)) = p ^ m k at hsize
  rw [hx,ht] at hsize
  simpa only [Nat.log_pow (Fact.out : p.Prime).one_lt] using
    congrArg (Nat.log p) hsize.symm
