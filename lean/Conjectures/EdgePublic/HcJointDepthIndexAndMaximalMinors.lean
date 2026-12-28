import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Best
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Gen
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Bounded
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Minors
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Polar
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Index
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Weights
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Event

theorem Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors : (by
  classical
  exact (∀ (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ),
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
    let integral := fun x : ℚ_[p] => ∃ u : ℤ_[p], (u : ℚ_[p]) = x
    let dot := fun x y : E => ∑ j, x j * y j
    let good := fun (k : Fin h → ℕ) (x : E) => x ∈ Z ∧
      ∀ i, integral (((p : ℚ_[p]) ^ k i)⁻¹ * dot (v i) x)
    let dual := fun k => Submodule.span ℤ_[p] {x : E | good k x}
    let det := fun (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r) =>
      (Matrix.of fun x y => a (I x) (J y)).det
    let bounded := fun D : ℕ => ∀ t : ℕ, ∀ I : Fin t ↪ Fin h,
      LinearIndependent ℚ_[p] (v ∘ I) →
      ∃ J : Fin t ↪ Fin r, det t I J ≠ 0 ∧ padicValInt p (det t I J) ≤ D
    (∀ i, a i ≠ 0) →
    (∀ k : Fin h → ℕ,
      (∀ x : E, (x ∈ dual k ↔ good k x) ∧
        (x ∈ dual k ↔ ∀ y ∈ L k, integral (dot y x))) ∧
      Nat.card (Q Z (dual k)) = p ^ M k ∧ Nat.card (Q (L k) Z) = p ^ M k ∧
      (∀ t I J, det t I J ≠ 0 →
        (∑ i, k (I i)) ≤ M k + padicValInt p (det t I J)) ∧
      (∃ t I J, det t I J ≠ 0 ∧
        (∑ i, k (I i)) = M k + padicValInt p (det t I J))) ∧
    (∃ D, bounded D ∧ ∀ d, bounded d → D ≤ d) ∧
    (∀ (f N : ℕ) (n : Fin h → ℕ) (kd : ℕ → Fin h → ℕ),
      0 < f → (∀ i, 1 ≤ n i ∧ n i ≤ N) →
      (∀ d : ℕ, 0 < d → ∀ i, n i ≤ d * p ^ kd d i ∧
        ∀ u : ℕ, u < kd d i → d * p ^ u < n i) →
      let A := (Finset.Icc 1 N).filter (fun d => ¬p ∣ d)
      let Ω := ↥A → Fin f → Fin r → ZMod (p^N)
      let event := fun x : Ω => ∀ d e i, (p : ZMod (p^N)) ^ kd d.val i ∣
        (∑ j, (a i j : ZMod (p^N)) * x d e j)
      (∀ d, N < d → M (kd d) = 0) ∧
      Nat.card {x : Ω // event x} * (p^f) ^ (∑ d ∈ A, M (kd d)) = Nat.card Ω))) := by
  classical
  intro p hp h r a v E Z _ Q L M integral dot good dual det bounded _
  suffices hm :
    (∀ k : Fin h → ℕ,
      (∀ x : E, (x ∈ dual k ↔ good k x) ∧
        (x ∈ dual k ↔ ∀ y ∈ L k, integral (dot y x))) ∧
      Nat.card (Q Z (dual k)) = p ^ M k ∧ Nat.card (Q (L k) Z) = p ^ M k ∧
      (∀ t I J, det t I J ≠ 0 →
        (∑ i, k (I i)) ≤ M k + padicValInt p (det t I J)) ∧
      (∃ t I J, det t I J ≠ 0 ∧
        (∑ i, k (I i)) = M k + padicValInt p (det t I J))) by
    refine ⟨hm,JumpMax.boundedD p h r a,?_⟩
    exact JumpMax.event p h r a JumpMax.std fun k =>
      ⟨fun x => ((hm k).1 x).1,(hm k).2.1⟩
  intro k
  let B : Fin h → Fin r → ℚ_[p] := fun i => ((p : ℚ_[p]) ^ k i)⁻¹ • v i
  have hb (i) (x : E) : dotProduct (B i) x = ((p : ℚ_[p]) ^ k i)⁻¹ * dot (v i) x :=
    smul_dotProduct _ _ _
  have heq : (fun x : E => x ∈ Z ∧ ∀ i, integral (dotProduct (B i) x)) = good k := by
    funext x
    simp only [hb]
    rfl
  have pol := JumpMax.polar p h r B
  dsimp only at pol
  rw [heq] at pol
  refine ⟨fun x => ⟨(pol x).1.trans (iff_of_eq (congrFun heq x)),(pol x).2⟩,?_⟩
  let w : Fin h ⊕ Fin r → Fin r → ℚ_[p] := Sum.elim B (fun i => Pi.single i 1)
  let mat := fun f : Fin r → Fin h ⊕ Fin r => Matrix.of (w ∘ f)
  obtain ⟨f,hf,hmax,hint⟩ := JumpMax.best p r h B
  have hu (i j) : ‖(mat f)⁻¹ i j‖ ≤ 1 := by
    have hu := hint (.inr i) j
    change ‖Matrix.vecMul (Pi.single i (1 : ℚ_[p])) (mat f)⁻¹ j‖ ≤ 1 at hu
    rw [Matrix.single_vecMul,one_smul] at hu
    exact hu
  obtain ⟨hs,hs'⟩ := JumpMax.genBasis p h r B f hf hint
  obtain ⟨m,hd,hl,hy⟩ := JumpMax.index p r (mat f) hf hu (L k) (dual k) hs hs' (fun x => (pol x).2)
  have hlog : M k = m := by
    change Nat.log p (Nat.card (Q (L k) Z)) = m
    rw [show Nat.card (Q (L k) Z) = p ^ m from hl,Nat.log_pow hp.out.one_lt]
  rw [hlog]
  refine ⟨hd,hl,JumpMax.weights p h r a k m ?_ ?_⟩
  · intro t I J
    obtain ⟨g,hg⟩ := (JumpMax.minors p r h B).1 t I J
    exact hg.ge.trans ((hmax g).trans hy.le)
  · obtain ⟨t,I,J,hIJ⟩ := (JumpMax.minors p r h B).2 f hf
    exact ⟨t,I,J,hIJ.symm.trans hy⟩
