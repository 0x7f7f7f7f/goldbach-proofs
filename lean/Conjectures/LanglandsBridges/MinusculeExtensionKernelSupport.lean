import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

private def meSmallWt : Fin 27 → ℕ :=
  ![1,2,3,4,4,5,5,6,6,7,7,8,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0]

private def meBigWt : Fin 27 → ℕ :=
  ![1,2,3,4,5,5,6,6,7,7,8,8,9,9,9,10,10,11,11,12,12,13,13,14,15,16,17]

private def meSmallA {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (x : Fin 27 → X) : Fin 27 → X :=
  ![x 1,x 2,x 3+x 4,x 5+x 6,x 6,x 7,x 7+x 8,x 9,
    c (x 0)+x 9+x 10,x 11+x 12,c (x 1)+x 12,x 13,x 13,x 14,
    c (x 5)+x 15,c (x 7),0,0,0,0,0,0,0,0,0,0,0]

private def meBigA {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (x : Fin 27 → X) : Fin 27 → X :=
  ![x 1,x 2,x 3,-x 4-x 5,-x 6-x 7,-x 7,-x 8,-x 8-x 9,-x 11,
    -x 10-x 11,-x 12-x 13,-x 13-x 14,-x 15,-x 15-x 16,-x 16,
    -x 17,-x 17+x 18,x 19,-x 19+x 20,-x 21+x 22,-c (x 0)-x 22,
    x 23,c (x 1)-x 23,-c (x 2)-x 24,c (x 3)+x 25,-c (x 4)+x 26,c (x 6)]

private def meSmallVec {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (a b : X) : Fin 27 → X :=
  ![a,0,0,b,-b,0,0,0,0,0,-c a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def meBigVec {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (a b z : X) : Fin 27 → X :=
  ![a,0,0,0,b,-b,0,0,0,0,0,0,z,-z,z,0,0,0,0,0,0,-c a,-c a,0,0,0,c b]

private theorem meSmallKernel {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (a b : X) : meSmallA c (meSmallVec c a b) = 0 := by
  funext i
  fin_cases i <;> simp [meSmallA, meSmallVec]

private theorem meBigKernel {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (a b z : X) : meBigA c (meBigVec c a b z) = 0 := by
  funext i
  fin_cases i <;> simp [meBigA, meBigVec]

private theorem meSmallValid {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) (a b : X)
    (ha : a ∈ L 1) (hb : b ∈ L 4) (hc : c a ∈ L 7) :
    ∀ i, meSmallVec c a b i ∈ L (meSmallWt i) := by
  have hnb := (L 4).neg_mem hb
  have hnc := (L 7).neg_mem hc
  intro i
  fin_cases i <;> simp [meSmallVec, meSmallWt, ha, hb, hnb, hnc]

private theorem meBigValid {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) (a b z : X)
    (ha : a ∈ L 1) (hb : b ∈ L 5) (hz : z ∈ L 9) (hca : c a ∈ L 13)
    (hcb : c b ∈ L 17) :
    ∀ i, meBigVec c a b z i ∈ L (meBigWt i) := by
  have hnb := (L 5).neg_mem hb
  have hnz := (L 9).neg_mem hz
  have hnc := (L 13).neg_mem hca
  intro i
  fin_cases i <;> simp [meBigVec, meBigWt, ha, hb, hz, hnb, hnz, hnc, hcb]

private theorem meSmallExtract {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) (x : Fin 27 → X)
    (hL0 : L 0 = ⊥) (hv : ∀ i, x i ∈ L (meSmallWt i)) (hk : meSmallA c x = 0) :
    x = meSmallVec c (x 0) (x 3) := by
  have h1 : x 1 = 0 := by simpa [meSmallA] using congrFun hk 0
  have h2 : x 2 = 0 := by simpa [meSmallA] using congrFun hk 1
  have he4 : x 3+x 4 = 0 := by simpa [meSmallA] using congrFun hk 2
  have h4 : x 4 = -x 3 := eq_neg_of_add_eq_zero_right he4
  have h6 : x 6 = 0 := by simpa [meSmallA] using congrFun hk 4
  have h5 : x 5 = 0 := by simpa [meSmallA,h6] using congrFun hk 3
  have h7 : x 7 = 0 := by simpa [meSmallA] using congrFun hk 5
  have h8 : x 8 = 0 := by simpa [meSmallA,h7] using congrFun hk 6
  have h9 : x 9 = 0 := by simpa [meSmallA] using congrFun hk 7
  have he10 : c (x 0)+x 10 = 0 := by simpa [meSmallA,h9] using congrFun hk 8
  have h10 : x 10 = -c (x 0) := eq_neg_of_add_eq_zero_right he10
  have h12 : x 12 = 0 := by simpa [meSmallA,h1] using congrFun hk 10
  have h11 : x 11 = 0 := by simpa [meSmallA,h12] using congrFun hk 9
  have h13 : x 13 = 0 := by simpa [meSmallA] using congrFun hk 11
  have h14 : x 14 = 0 := by simpa [meSmallA] using congrFun hk 13
  have h15 : x 15 = 0 := by simpa [meSmallA,h5] using congrFun hk 14
  have h16 : x 16 = 0 := by simpa [meSmallWt,hL0] using hv 16
  have h17 : x 17 = 0 := by simpa [meSmallWt,hL0] using hv 17
  have h18 : x 18 = 0 := by simpa [meSmallWt,hL0] using hv 18
  have h19 : x 19 = 0 := by simpa [meSmallWt,hL0] using hv 19
  have h20 : x 20 = 0 := by simpa [meSmallWt,hL0] using hv 20
  have h21 : x 21 = 0 := by simpa [meSmallWt,hL0] using hv 21
  have h22 : x 22 = 0 := by simpa [meSmallWt,hL0] using hv 22
  have h23 : x 23 = 0 := by simpa [meSmallWt,hL0] using hv 23
  have h24 : x 24 = 0 := by simpa [meSmallWt,hL0] using hv 24
  have h25 : x 25 = 0 := by simpa [meSmallWt,hL0] using hv 25
  have h26 : x 26 = 0 := by simpa [meSmallWt,hL0] using hv 26
  funext i
  fin_cases i <;> simp [meSmallVec,h1,h2,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26]

private theorem meBigExtract {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (c : X →ₗ[k] X) (x : Fin 27 → X) (hk : meBigA c x = 0) :
    x = meBigVec c (x 0) (x 4) (x 12) := by
  have h1 : x 1 = 0 := by simpa [meBigA] using congrFun hk 0
  have h2 : x 2 = 0 := by simpa [meBigA] using congrFun hk 1
  have h3 : x 3 = 0 := by simpa [meBigA] using congrFun hk 2
  have he5 : -x 4-x 5 = 0 := by simpa [meBigA] using congrFun hk 3
  have h5 : x 5 = -x 4 := (sub_eq_zero.mp he5).symm
  have h7 : x 7 = 0 := by simpa [meBigA] using congrFun hk 5
  have h6 : x 6 = 0 := by simpa [meBigA,h7] using congrFun hk 4
  have h8 : x 8 = 0 := by simpa [meBigA] using congrFun hk 6
  have h9 : x 9 = 0 := by simpa [meBigA,h8] using congrFun hk 7
  have h11 : x 11 = 0 := by simpa [meBigA] using congrFun hk 8
  have h10 : x 10 = 0 := by simpa [meBigA,h11] using congrFun hk 9
  have he13 : -x 12-x 13 = 0 := by simpa [meBigA] using congrFun hk 10
  have h13 : x 13 = -x 12 := (sub_eq_zero.mp he13).symm
  have he14 : x 12-x 14 = 0 := by simpa [meBigA,h13] using congrFun hk 11
  have h14 : x 14 = x 12 := (sub_eq_zero.mp he14).symm
  have h15 : x 15 = 0 := by simpa [meBigA] using congrFun hk 12
  have h16 : x 16 = 0 := by simpa [meBigA] using congrFun hk 14
  have h17 : x 17 = 0 := by simpa [meBigA] using congrFun hk 15
  have h18 : x 18 = 0 := by simpa [meBigA,h17] using congrFun hk 16
  have h19 : x 19 = 0 := by simpa [meBigA] using congrFun hk 17
  have h20 : x 20 = 0 := by simpa [meBigA,h19] using congrFun hk 18
  have he22 : -c (x 0)-x 22 = 0 := by simpa [meBigA] using congrFun hk 20
  have h22 : x 22 = -c (x 0) := (sub_eq_zero.mp he22).symm
  have he21 : -x 21+x 22 = 0 := by simpa [meBigA] using congrFun hk 19
  have h21 : x 21 = -c (x 0) := by
    have he : x 22 = -(-x 21) := eq_neg_of_add_eq_zero_right he21
    simpa using he.symm.trans h22
  have h23 : x 23 = 0 := by simpa [meBigA] using congrFun hk 21
  have h24 : x 24 = 0 := by simpa [meBigA,h2] using congrFun hk 23
  have h25 : x 25 = 0 := by simpa [meBigA,h3] using congrFun hk 24
  have he26 : -c (x 4)+x 26 = 0 := by simpa [meBigA] using congrFun hk 25
  have h26 : x 26 = c (x 4) := by simpa using eq_neg_of_add_eq_zero_right he26
  funext i
  fin_cases i <;> simp [meBigVec,h1,h2,h3,h5,h6,h7,h8,h9,h10,h11,h13,h14,
    h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26]

private def meSmallMap {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) : ((L 1) × (L 4)) →ₗ[k] (Fin 27 → X) where
  toFun v := meSmallVec c v.1 v.2
  map_add' := by
    intro v w
    funext i
    fin_cases i <;> simp [meSmallVec, Pi.add_apply] <;> abel
  map_smul' := by
    intro s v
    funext i
    fin_cases i <;> simp [meSmallVec, Pi.smul_apply]

private def meBigMap {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) : ((L 1) × ((L 5) × (L 9))) →ₗ[k] (Fin 27 → X) where
  toFun v := meBigVec c v.1 v.2.1 v.2.2
  map_add' := by
    intro v w
    funext i
    fin_cases i <;> simp [meBigVec, Pi.add_apply] <;> abel
  map_smul' := by
    intro s v
    funext i
    fin_cases i <;> simp [meBigVec, Pi.smul_apply]

private theorem meSmallInj {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) : Function.Injective (meSmallMap L c) := by
  intro v w he
  apply Prod.ext
  · apply Subtype.ext
    exact congrFun he 0
  · apply Subtype.ext
    exact congrFun he 3

private theorem meBigInj {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    (L : ℕ → Submodule k X) (c : X →ₗ[k] X) : Function.Injective (meBigMap L c) := by
  intro v w he
  apply Prod.ext
  · apply Subtype.ext
    exact congrFun he 0
  · apply Prod.ext
    · apply Subtype.ext
      exact congrFun he 4
    · apply Subtype.ext
      exact congrFun he 12

private theorem meRangeZero {k X T : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup T] [Module k T]
    (L : Submodule k X) (M : (L × T) →ₗ[k] (Fin 27 → X))
    (h0 : ∀ v : L × T, M v 0 = (v.1 : X)) :
    LinearMap.range (M.comp (LinearMap.inr k L T)) =
      LinearMap.range M ⊓ LinearMap.ker (LinearMap.proj 0) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨⟨(0,v),rfl⟩,?_⟩
    change M (0,v) 0 = 0
    rw [h0]
    rfl
  · rintro ⟨⟨v,rfl⟩,hv⟩
    change M v 0 = 0 at hv
    have hfst : v.1 = 0 := Subtype.ext (by rwa [h0] at hv)
    refine ⟨v.2,?_⟩
    change M (0,v.2) = M v
    exact congrArg M (Prod.ext hfst.symm rfl)

private theorem meRankRange {k X T : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup T] [Module k T] (M : T →ₗ[k] X) (hinj : Function.Injective M) :
    Module.finrank k ↥(LinearMap.range M) = Module.finrank k T :=
  (LinearEquiv.ofInjective M hinj).finrank_eq.symm

private theorem meKernelResults {k X T : Type} [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (L : Submodule k X) (M : (L × T) →ₗ[k] (Fin 27 → X))
    (Q : (Fin 27 → X) → Prop) (hM : ∀ x, x ∈ LinearMap.range M ↔ Q x)
    (hinj : Function.Injective M) (h0 : ∀ v : L × T, M v 0 = (v.1 : X)) :
    let K := Submodule.span k {x | Q x}
    let K₀ := K ⊓ LinearMap.ker (LinearMap.proj 0)
    (∀ x, x ∈ K ↔ Q x) ∧
    Module.finrank k ↥K = Module.finrank k L + Module.finrank k T ∧
    Module.finrank k ↥K₀ = Module.finrank k T := by
  dsimp only
  have hK : Submodule.span k {x | Q x} = LinearMap.range M := by
    rw [show {x | Q x} = (LinearMap.range M : Set (Fin 27 → X)) by
      ext x
      exact (hM x).symm]
    exact Submodule.span_eq _
  rw [hK]
  refine ⟨hM,?_ ,?_⟩
  · rw [meRankRange M hinj, Module.finrank_prod]
  · rw [← meRangeZero L M h0]
    apply meRankRange
    intro v w he
    exact congrArg Prod.snd (hinj he)

private theorem meSmallResults {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] (L : ℕ → Submodule k X) (c : X →ₗ[k] X)
    (hL0 : L 0 = ⊥) (hc : ∀ x ∈ L 1, c x ∈ L 7) :
    let K := Submodule.span k {x : Fin 27 → X | (∀ i, x i ∈ L (meSmallWt i)) ∧ meSmallA c x = 0}
    let K₀ := K ⊓ LinearMap.ker (LinearMap.proj 0)
    (∀ x, x ∈ K ↔ (∀ i, x i ∈ L (meSmallWt i)) ∧ meSmallA c x = 0) ∧
    Module.finrank k ↥K = Module.finrank k ↥(L 1) + Module.finrank k ↥(L 4) ∧
    Module.finrank k ↥K₀ = Module.finrank k ↥(L 4) := by
  let M := meSmallMap L c
  have hM (x : Fin 27 → X) : x ∈ LinearMap.range M ↔
      (∀ i, x i ∈ L (meSmallWt i)) ∧ meSmallA c x = 0 := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨meSmallValid L c v.1 v.2 v.1.property v.2.property (hc _ v.1.property),
        meSmallKernel c v.1 v.2⟩
    · rintro ⟨hv,hk⟩
      have ha : x 0 ∈ L 1 := hv 0
      have hb : x 3 ∈ L 4 := hv 3
      refine ⟨(⟨x 0,ha⟩,⟨x 3,hb⟩),?_⟩
      exact (meSmallExtract L c x hL0 hv hk).symm
  exact meKernelResults (L 1) M _ hM (meSmallInj L c) (fun _ => rfl)

private theorem meBigResults {k X : Type} [Field k] [AddCommGroup X] [Module k X]
    [FiniteDimensional k X] (L : ℕ → Submodule k X) (c : X →ₗ[k] X)
    (hca : ∀ x ∈ L 1, c x ∈ L 13) (hcb : ∀ x ∈ L 5, c x ∈ L 17) :
    let K := Submodule.span k {x : Fin 27 → X | (∀ i, x i ∈ L (meBigWt i)) ∧ meBigA c x = 0}
    let K₀ := K ⊓ LinearMap.ker (LinearMap.proj 0)
    (∀ x, x ∈ K ↔ (∀ i, x i ∈ L (meBigWt i)) ∧ meBigA c x = 0) ∧
    Module.finrank k ↥K = Module.finrank k ↥(L 1) + (Module.finrank k ↥(L 5) + Module.finrank k ↥(L 9)) ∧
    Module.finrank k ↥K₀ = Module.finrank k ↥(L 5) + Module.finrank k ↥(L 9) := by
  let M := meBigMap L c
  have hM (x : Fin 27 → X) : x ∈ LinearMap.range M ↔
      (∀ i, x i ∈ L (meBigWt i)) ∧ meBigA c x = 0 := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨meBigValid L c v.1 v.2.1 v.2.2 v.1.property v.2.1.property
        v.2.2.property (hca _ v.1.property) (hcb _ v.2.1.property),
        meBigKernel c v.1 v.2.1 v.2.2⟩
    · rintro ⟨hv,hk⟩
      have ha : x 0 ∈ L 1 := hv 0
      have hb : x 4 ∈ L 5 := hv 4
      have hz : x 12 ∈ L 9 := hv 12
      refine ⟨(⟨x 0,ha⟩,⟨x 4,hb⟩,⟨x 12,hz⟩),?_⟩
      exact (meBigExtract c x hk).symm
  simpa only [Module.finrank_prod] using
    (meKernelResults (L 1) M _ hM (meBigInj L c) (fun _ => rfl))

private theorem meSupport {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (A : V → V) (valid : V → Prop) (K : Submodule k V)
    (hK : ∀ x, x ∈ K ↔ valid x ∧ A x = 0)
    (S : Set V) (U : V → Type) [∀ x, AddCommGroup (U x)] [∀ x, Module k (U x)]
    (df : ∀ x, U x →ₗ[k] k)
    (hS : ∀ x ∈ S, valid x ∧ ¬ Function.Surjective (df x))
    (hdf : ∀ x, valid x → ∀ f : Module.Dual k V, ∃ t : U x, df x t = f (A x)) :
    S ⊆ (K : Set V) := by
  intro x hx
  obtain ⟨hv,hn⟩ := hS x hx
  apply (hK x).mpr
  refine ⟨hv,?_⟩
  by_contra hne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hne
  obtain ⟨t,ht⟩ := hdf x hv f
  apply hn
  intro y
  refine ⟨y • t,?_⟩
  rw [map_smul,ht,hf,smul_eq_mul,mul_one]

private theorem meMain
    (k X : Type) [Field k] [IsAlgClosed k] [AddCommGroup X]
    [Module k X] [FiniteDimensional k X] (big : Bool) (m h : ℕ) :
    let p := if big then 3 else 2
    let step := if big then 12 else 6
    let top := if big then 17 else 11
    let g := h+1
    let k₀ := (if big then 27 else 8)*h+1
    let V := Fin 27 → X
    CharP k p → 0 < h → 2*(top+1)*h < m →
    ∀ (L : ℕ → Submodule k X) (c : X →ₗ[k] X),
      L 0 = ⊥ →
      (∀ i : ℕ, 1 ≤ i → i ≤ top → Module.finrank k ↥(L i)+(2*i-1)*h = m) →
      (∀ i : ℕ, 1 ≤ i → i+step ≤ top → ∀ x ∈ L i, c x ∈ L (i+step)) →
      ∀ wt : Fin 27 → ℕ, wt = (if big then meBigWt else meSmallWt) →
      ∀ A : V → V, A = (fun x => if big then meBigA c x else meSmallA c x) →
      let valid := fun x : V => ∀ i, x i ∈ L (wt i)
      let K := Submodule.span k {x : V | valid x ∧ A x = 0}
      let proj : V →ₗ[k] X := LinearMap.proj 0
      let K₀ := K ⊓ LinearMap.ker proj
      ∀ (S : Set V) (U : V → Type) [∀ x, AddCommGroup (U x)] [∀ x, Module k (U x)]
        (df : ∀ x, U x →ₗ[k] k),
        (∀ x ∈ S, valid x ∧ ¬ Function.Surjective (df x)) →
        (∀ x : V, valid x → ∀ f : Module.Dual k V, ∃ t : U x, df x t = f (A x)) →
        S ⊆ (K : Set V) ∧
        (∀ x : V, x ∈ K ↔ valid x ∧ A x = 0) ∧
        Module.finrank k ↥K+k₀ = p*m+1 ∧
        Module.finrank k ↥K₀+k₀ = (p-1)*m+g := by
  dsimp only
  intro hchar hh hbound L c hL0 hdim hc wt hwt A hA S U _ _ df hS hdf
  subst wt
  subst A
  cases big
  · have hc' : ∀ x ∈ L 1, c x ∈ L 7 := hc 1 (by decide) (by decide)
    obtain ⟨hm,hk,hk0⟩ := meSmallResults L c hL0 hc'
    have hD1 := hdim 1 (by decide) (by decide)
    have hD4 := hdim 4 (by decide) (by decide)
    refine ⟨meSupport _ _ _ hm S U df hS hdf,hm,?_ ,?_⟩
    · change Module.finrank k ↥(Submodule.span k {x : Fin 27 → X |
          (∀ i, x i ∈ L (meSmallWt i)) ∧ meSmallA c x = 0}) + (8*h+1) = 2*m+1
      rw [hk]
      omega
    · change Module.finrank k ↥(Submodule.span k {x : Fin 27 → X |
          (∀ i, x i ∈ L (meSmallWt i)) ∧ meSmallA c x = 0} ⊓
          LinearMap.ker (LinearMap.proj 0)) + (8*h+1) = (2-1)*m+(h+1)
      rw [hk0]
      omega
  · have hc1 : ∀ x ∈ L 1, c x ∈ L 13 := hc 1 (by decide) (by decide)
    have hc5 : ∀ x ∈ L 5, c x ∈ L 17 := hc 5 (by decide) (by decide)
    obtain ⟨hm,hk,hk0⟩ := meBigResults L c hc1 hc5
    have hD1 := hdim 1 (by decide) (by decide)
    have hD5 := hdim 5 (by decide) (by decide)
    have hD9 := hdim 9 (by decide) (by decide)
    refine ⟨meSupport _ _ _ hm S U df hS hdf,hm,?_ ,?_⟩
    · change Module.finrank k ↥(Submodule.span k {x : Fin 27 → X |
          (∀ i, x i ∈ L (meBigWt i)) ∧ meBigA c x = 0}) + (27*h+1) = 3*m+1
      rw [hk]
      omega
    · change Module.finrank k ↥(Submodule.span k {x : Fin 27 → X |
          (∀ i, x i ∈ L (meBigWt i)) ∧ meBigA c x = 0} ⊓
          LinearMap.ker (LinearMap.proj 0)) + (27*h+1) = 2*m+(h+1)
      rw [hk0]
      omega


theorem Conjectures.LanglandsBridges.MinusculeExtensionKernelSupport : (by
  classical
  exact
    ∀ (k X : Type) [Field k] [IsAlgClosed k] [AddCommGroup X]
      [Module k X] [FiniteDimensional k X] (big : Bool) (m h : ℕ),
      let p := if big then 3 else 2
      let step := if big then 12 else 6
      let top := if big then 17 else 11
      let g := h + 1
      let k₀ := (if big then 27 else 8) * h + 1
      let V := Fin 27 → X
      CharP k p → 0 < h → 2 * (top + 1) * h < m →
      ∀ (L : ℕ → Submodule k X) (c : X →ₗ[k] X),
        L 0 = ⊥ →
        (∀ i : ℕ, (1 ≤ i → i ≤ top →
          Module.finrank k ↥(L i) + (2*i-1)*h = m)) →
        (∀ i : ℕ, (1 ≤ i → i + step ≤ top → ∀ x ∈ L i, c x ∈ L (i+step))) →
        ∀ wt : Fin 27 → ℕ,
          wt = (if big then
            ![1,2,3,4,5,5,6,6,7,7,8,8,9,9,9,10,10,11,11,12,12,13,13,14,15,16,17]
            else ![1,2,3,4,4,5,5,6,6,7,7,8,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0]) →
        ∀ A : V → V, A = (fun x => if big then
          ![x 1,x 2,x 3,-x 4-x 5,-x 6-x 7,-x 7,-x 8,-x 8-x 9,-x 11,
            -x 10-x 11,-x 12-x 13,-x 13-x 14,-x 15,-x 15-x 16,-x 16,
            -x 17,-x 17+x 18,x 19,-x 19+x 20,-x 21+x 22,-c (x 0)-x 22,
            x 23,c (x 1)-x 23,-c (x 2)-x 24,c (x 3)+x 25,-c (x 4)+x 26,c (x 6)]
          else ![x 1,x 2,x 3+x 4,x 5+x 6,x 6,x 7,x 7+x 8,x 9,
            c (x 0)+x 9+x 10,x 11+x 12,c (x 1)+x 12,x 13,x 13,x 14,
            c (x 5)+x 15,c (x 7),0,0,0,0,0,0,0,0,0,0,0]) →
        let valid := fun x : V => ∀ i, x i ∈ L (wt i)
        let K := Submodule.span k {x : V | valid x ∧ A x = 0}
        let proj : V →ₗ[k] X := LinearMap.proj 0
        let K₀ := K ⊓ LinearMap.ker proj
        ∀ (S : Set V) (U : V → Type)
          [∀ x, AddCommGroup (U x)] [∀ x, Module k (U x)]
          (df : ∀ x, U x →ₗ[k] k),
          (∀ x ∈ S, valid x ∧ ¬ Function.Surjective (df x)) →
          (∀ x : V, (valid x → ∀ f : Module.Dual k V, ∃ t : U x, df x t = f (A x))) →
          S ⊆ (K : Set V) ∧
          (∀ x : V, (x ∈ K ↔ valid x ∧ A x = 0)) ∧
          Module.finrank k ↥K + k₀ = p*m + 1 ∧
          Module.finrank k ↥K₀ + k₀ = (p-1)*m + g) := by
  exact meMain
