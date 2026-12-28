import Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms.Adapt
import Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms.Descend
import Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms.Lattice
import Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms.Normal
import Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms.Tensor
import Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms.Weight

theorem Conjectures.EdgePublic.HcSplitLatticesAndBuildingNorms : (by
  classical
  exact ((∀ (O L A R J : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [Field L] [Algebra O L] [IsFractionRing O L]
      [AddCommGroup A] [Module L A] [Module O A] [IsScalarTower O L A]
      [AddCommGroup R] [Module O R] [Module.Flat O R]
      (V : Submodule L A) [FiniteDimensional L V] (B : Submodule O A)
      (h : A →ₗ[L] (J → L)) (δ : A →ₗ[O] TensorProduct O A R)
      (d : ℕ) (P : Fin d → A →ₗ[O] A),
      let W := V.restrictScalars O
      let Λ := W ⊓ B
      let tens := fun U : Submodule O A =>
        Submodule.span O {y | ∃ a ∈ U, ∃ b : R, y = TensorProduct.tmul O a b}
      (∀ a : A, ∃ q : O, q ≠ 0 ∧ q • a ∈ B) →
      Set.InjOn h (V : Set A) →
      (∀ a ∈ B, ∀ j, ∃ c : O, h a j = algebraMap O L c) →
      (∀ a ∈ V, Set.Finite (Function.support (h a))) →
      (∀ U ∈ ({B,W}:Set (Submodule O A)), ∀ a ∈ U,
        δ a ∈ tens U ∧ ∀ k, P k a ∈ U) →
      (∀ a ∈ V, ∑ k, P k a = a) →
      (∀ a ∈ V, ∀ i j, P i (P j a) = if i=j then P i a else 0) →
      (∃ S : Finset J, ∀ a ∈ V, ∀ j, j ∉ S → h a j = 0) ∧
      Module.Finite O Λ ∧ Module.Free O Λ ∧ Submodule.span L (Λ:Set A) = V ∧
      tens Λ = tens W ⊓ tens B ∧ (∀ a ∈ Λ, δ a ∈ tens Λ) ∧
      (∀ k, ∀ a ∈ Λ, P k a ∈ Λ) ∧
      ∃ n : ℕ, ∃ e : Module.Basis (Fin n) O Λ, ∀ i, ∃ k, P k (e i).val = (e i).val) ∧
    ∀ (L X Y G H B C I A Ω : Type) [Field L] [AddCommGroup X] [Module ℝ X]
      [AddCommGroup Y] [Module ℝ Y] [Group G] [Group H] [MulAction G B]
      [MulAction H C] [Fintype I] [DecidableEq I] [DecidableEq Ω]
      (v : AddValuation L (WithTop ℝ)) (τ : I → Y →ₗ[ℝ] ℝ) (ω : I → Ω),
    let M := Matrix I I L
    let V := {m : M | ∀ i j, ω i ≠ ω j → m i j=0}
    let good := fun y z : Y => fun m : M => ∀ i j, ω i=ω j →
      ((τ j y-τ i z:ℝ):WithTop ℝ) ≤ v (m i j)
    let w := fun y : Y => fun m : M => Finset.univ.inf fun ij : I × I =>
      if ω ij.1=ω ij.2 then v (m ij.1 ij.2) +
        ((τ ij.1 y-τ ij.2 y:ℝ):WithTop ℝ) else ⊤
    ∀ (ρ : G →* Mˣ) (N : Subgroup G) (T W : Set G) (act : G → Y → Y)
      (a : A → Y →ₗ[ℝ] ℝ) (U : A → L → G)
      (p : Y → B) (stab : Y → Subgroup G) (f : H →* G) (j : C → B)
      (q : X → C) (l : X →ₗ[ℝ] Y) (b : Y) (J : Subgroup H) (K : Set X),
    let r := fun g => (ρ g : M)
    let tr := fun g m => r g*m*r g⁻¹
    let normal := fun g => ∀ y, ∀ m ∈ V, w (act g y) (tr g m) = w y m
    let root := fun y => {g | ∃ k u, g=U k u ∧ ((-a k y:ℝ):WithTop ℝ) ≤ v u}
    (∀ g, r g ∈ V) →
    N = Subgroup.closure (W ∪ T) →
    (∀ g ∈ N, ∀ y, p (act g y) = g • p y) → Function.Injective p →
    (∀ g ∈ W, ∀ y i j, r g i j ≠ 0 → 0 ≤ v (r g i j) ∧ τ i (act g y) = τ j y) →
    (∀ g ∈ W, g⁻¹ ∈ W) → (∀ g ∈ T, g⁻¹ ∈ T) →
    (∀ g ∈ T, (∀ i j, i ≠ j → r g i j = 0) ∧
      ∀ i y, v (r g i i) = ((τ i y-τ i (act g y):ℝ):WithTop ℝ)) →
    (∀ k u, (U k u)⁻¹ = U k (-u)) →
    (∀ k i j, ∃ d : ℕ, ∃ c : ℕ → L,
      (∀ n, n ≤ d → 0 ≤ v (c n) ∧ (c n ≠ 0 → τ i-τ j = n • a k)) ∧
      ∀ u, r (U k u) i j = ∑ n ∈ Finset.range (d+1), c n*u^n) →
    (∀ y, stab y = Subgroup.closure ({g | g ∈ N ∧ act g y=y} ∪ root y)) →
    (∀ x : B, ∃ (g : G) (y : Y), x = g • p y) →
    (∀ (g h : G) y z, g • p y = h • p z ↔
      ∃ n ∈ N, z=act n y ∧ g⁻¹*h*n ∈ stab y) →
    (∀ h x, j (h • x) = f h • j x) → (∀ x, j (q x) = p (b+l x)) →
    0 ∈ K → (∀ h ∈ J, ∀ x ∈ K, h • q x = q x) →
    (∀ g ∈ N, normal g) ∧
    (∀ y, ∀ g ∈ root y, good y y (r g) ∧ good y y (r g⁻¹) ∧
      ∀ m ∈ V, w y (tr g m) = w y m) ∧
    (∀ y, ∀ g ∈ stab y, ∀ m ∈ V, w y (tr g m) = w y m) ∧
    (∃ F : B → M → WithTop ℝ,
      (∀ y, ∀ m ∈ V, F (p y) m = w y m) ∧
      (∀ g x, ∀ m ∈ V, F (g • x) (tr g m) = F x m) ∧
      (∀ h x, ∀ m ∈ V, F (j (h • x)) (tr (f h) m) = F (j x) m) ∧
      (∀ x, ∀ m ∈ V, F (j (q x)) m = Finset.univ.inf fun ij : I × I =>
        if ω ij.1=ω ij.2 then v (m ij.1 ij.2) +
          ((τ ij.1 b + τ ij.1 (l x) - (τ ij.2 b + τ ij.2 (l x)):ℝ):WithTop ℝ)
        else ⊤) ∧
      ∀ h ∈ J, ∀ x ∈ K, ∀ m ∈ V, F (j (q x)) (tr (f h) m) = F (j (q x)) m) ∧
    (∃ c : ℝ, ∀ h ∈ J, ∀ i k u z : I, ω u=ω z →
      (c:WithTop ℝ) ≤ v (tr (f h) (Matrix.of fun a b => if a=u ∧ b=z then (1:L) else 0) i k)) ∧
    ∀ (E : Type) [AddCommGroup E] [Module L E] (D : E →ₗ[L] M)
      (Φ : Set (X →ₗ[ℝ] ℝ)), Function.Injective D →
      (∀ x, D x ∈ V) →
      (∀ α ∈ Φ, α ≠ 0 ∧ ∃ y : E, y ≠ 0 ∧ ∀ i k, D y i k ≠ 0 →
        (τ i-τ k).comp l = α) →
      Φ ⊆ {α | α ≠ 0 ∧ ∃ i k, ω i=ω k ∧ α = (τ i-τ k).comp l})) := by
  classical
  constructor
  · intro O L A R J _ _ _ _ _ _ _ _ _ _ _ _ _ V _ B h δ d P W Λ tens hq hinj hint hs hc he hi
    obtain ⟨S,hfin,hfree,hspan⟩ := SplitLat.lattice O L A R J V B h δ d P hq hinj hint hs
    have ht : tens Λ = tens W ⊓ tens B := SplitLat.tensor (R := R) W B
    have hp (k) (x) (hx : x ∈ Λ) : P k x ∈ Λ :=
      ⟨(hc W (by simp) x hx.1).2 k, (hc B (by simp) x hx.2).2 k⟩
    refine ⟨S,hfin,hfree,hspan,ht,?_,hp,
      SplitLat.adapted_sub Λ P hp (fun x hx => he x hx.1) (fun x hx => hi x hx.1)⟩
    intro x hx
    rw [ht]
    exact ⟨(hc W (by simp) x hx.1).1,(hc B (by simp) x hx.2).1⟩
  · intro L X Y G H B C I A Ω _ _ _ _ _ _ _ _ _ _ _ _ v τ ω M V good w
      ρ N T W act a U p stab f j q l b J K r tr normal root
      hr hN hact hj hw hwi hti ht hu hpoly hstab hrep hrel hfj hq hk hfix
    have h := SplitLat.weight L X Y G H B C I A Ω v τ ω ρ N T W act a U p stab f j q l b J K hr
    obtain ⟨hn,hu',hs⟩ := SplitLat.normal L X Y G H B C I A Ω v τ ω ρ N T W act a U p stab f j q l b J K hr
      hN hact hj hw hwi hti ht hu hpoly hstab h
    exact ⟨hn,hu',hs,SplitLat.descend L X Y G H B C I A Ω v τ ω ρ N T W act a U p stab f j q l b J K hr
      hrep hrel hfj hq hk hfix h.1 hn hs⟩
