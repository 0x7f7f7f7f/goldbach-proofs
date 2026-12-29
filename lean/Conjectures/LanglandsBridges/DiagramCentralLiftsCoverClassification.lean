import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

set_option maxHeartbeats 2000000 in

theorem Conjectures.LanglandsBridges.DiagramCentralLiftsCoverClassification : (by
  classical
  exact
    ∀ (g : ℕ) (e6 : Bool), 2 ≤ g →
      let d := if e6 then 78 else 28
      let r := if e6 then 6 else 4
      let m := if e6 then 1 else 2
      let N := (g-1)*d
      let a := if e6 then 46 else 16
      let n := if e6 then 2*g-2 else 4*g-4
      (∀ (t : ℕ) (w : ℕ → ℕ) (μ : ℕ → ℚ),
        (1 ≤ t → t ≤ d → (∀ i, (i < t → 0 < w i)) →
          (∀ i, (i+1 < t → μ i ≤ μ (i+1) + (2*(g : ℚ)-2))) →
          (∑ i ∈ Finset.range t, (w i : ℚ) * μ i) = 0 →
          μ 0 ≤ ((d : ℚ)-1) * (2*(g : ℚ)-2))) ∧
      ∀ (k V C D : Type*) [Field k] [Fintype k]
        [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        [AddCommGroup C] [Module k C] [FiniteDimensional k C]
        [AddCommGroup D] [Module k D] [FiniteDimensional k D]
        (u : V →ₗ[k] C) (v : C →ₗ[k] V) (z : ↥(LinearMap.ker v) →ₗ[k] D),
        Fintype.card k = (if e6 then 3 else 2) →
        Module.finrank k V = m → Module.finrank k C = 2*g*m →
        Function.Injective u → Function.Surjective v → Function.Surjective z →
        (∀ x : ↥(LinearMap.ker v), (z x = 0 ↔ x.val ∈ LinearMap.range u)) →
        LinearMap.range u ≤ LinearMap.ker v →
        Nonempty (D ≃ₗ[k] (Fin n → k)) ∧
        ∀ (S I : Type*) (o : S) (b : I → ℤ) (h : I → ℕ)
          (p : I → ℕ) (l : I → ℕ),
          (∀ i, 2 ≤ p i ∧ l i ≤ a ∧
            (if h i = 0 then b i + (↑((g-1)*p i) : ℤ) ≤ N
             else b i + (h i : ℤ) + ((g : ℤ)-1) ≤ N ∨
               b i + (h i : ℤ) ≤ (r : ℤ) + ((g : ℤ)-1)*l i)) →
          (∀ s : S, (s ≠ o → ∃ i, (2 : ℤ)*N ≤ b i + N + h i)) →
          (∀ s : S, s = o) ∧
          ∀ (K : Type) [TopologicalSpace K] [Group K]
            (A B U H Γ : Type*) [Group B] [Group U] [Group H] [Group Γ]
            (toB : A → B) (forget : U →* B)
            (incl : U →* H) (push : H →* Γ) (mon : Γ →* Multiplicative D)
            (component : D → S),
            let cube := fun j : ℕ => Fin j → Set.Icc (0 : ℝ) 1
            let edge := fun j : ℕ => {x : cube j | ∃ i,
              (x i).val = 0 ∨ (x i).val = 1}
            let disk := fun j => ContinuousMap (cube j) K
            let sphere := fun j => ContinuousMap ↥(edge j) K
            let fills := fun j (f : sphere j) (w : disk j) =>
              ∀ x : ↥(edge j), w x.val = f x
            ∀ (P Q R : Type) (first : A → P → sphere 1)
              (second : A → (P → disk 1) → Q → sphere 2)
              (third : A → (P → disk 1) → (Q → disk 2) → R → sphere 3),
              (∀ j : ℕ, (1 ≤ j → j ≤ 3 → ∀ f : sphere j, ∃ w, fills j f w)) →
              (∀ (x : A) (y : P → disk 1) (w : Q → disk 2) (t : R → disk 3),
                ((∀ i, fills 1 (first x i) (y i)) →
                 (∀ i, fills 2 (second x y i) (w i)) →
                 (∀ i, fills 3 (third x y w i) (t i)) → toB x = 1)) →
              Function.Surjective toB → Function.Injective forget →
              Function.Surjective incl →
              push.range = mon.ker →
              (∀ d : D, (component d = component 0 ↔
                ∃ γ, mon γ = Multiplicative.ofAdd d)) →
              Subsingleton B ∧ Subsingleton U ∧ Subsingleton H ∧
              Function.Bijective mon ∧
              Nonempty (Γ ≃* Multiplicative (Fin n → k)) ∧
              (∀ (Y : Type*) [Fintype Y] (act : Γ →* Equiv.Perm Y),
                ∃! f : Multiplicative D →* Equiv.Perm Y, f.comp mon = act) ∧
              (∀ (Y : Type*) [Fintype Y] (act : H →* Equiv.Perm Y), ∀ h, act h = 1)) := by
  classical
  intro g e6 hg d r m N a n
  constructor
  · intro t w μ ht htd hw hμ hsum
    have slope (i : ℕ) (hi : i < t) :
        μ 0 ≤ μ i + i * (2 * (g : ℚ) - 2) := by
      induction i with
      | zero => simp
      | succ i ih =>
        specialize ih (by omega)
        have h := hμ i hi
        push_cast
        linarith
    by_contra! h
    have hp : 0 < ∑ i ∈ Finset.range t, (w i : ℚ) * μ i := by
      refine Finset.sum_pos ?_ ⟨0,Finset.mem_range.mpr ht⟩
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hiq : (i:ℚ) ≤ (d:ℚ)-1 := by
        have he : ((i+1 : ℕ):ℚ) ≤ d := by exact_mod_cast (show i+1 ≤ d by omega)
        push_cast at he
        linarith
      have hgq : (2:ℚ) ≤ g := by exact_mod_cast hg
      have ha := mul_le_mul_of_nonneg_right hiq (show 0 ≤ 2*(g:ℚ)-2 by linarith)
      exact mul_pos (by exact_mod_cast hw i hi') (by linarith [slope i hi'])
    exact hp.ne' hsum
  intro k V C D _ _ _ _ _ _ _ _ _ _ _ u v z _ hV hC hu hv hz hzker huv
  let u' : V →ₗ[k] ↥(LinearMap.ker v) := u.codRestrict _
    (fun x => huv (LinearMap.mem_range_self u x))
  have hu' : Function.Injective u' := fun x y e => hu (congrArg Subtype.val e)
  have hk : LinearMap.ker z = LinearMap.range u' := by
    ext x
    rw [LinearMap.mem_ker,hzker]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl⟩
  have h1 := v.finrank_range_add_finrank_ker
  have h2 := z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hv,finrank_top,hV,hC] at h1
  rw [LinearMap.range_eq_top.mpr hz,finrank_top,hk,LinearMap.finrank_range_of_inj hu',hV] at h2
  have hdim : Module.finrank k D = Module.finrank k (Fin n → k) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    cases e6 <;> simp [m,n] at h1 h2 ⊢ <;> omega
  let e := LinearEquiv.ofFinrankEq D (Fin n → k) hdim
  refine ⟨⟨e⟩,?_⟩
  intro S I o b h p l hi ho
  have single (s : S) : s = o := by
    by_contra hso
    obtain ⟨i,hi'⟩ := ho s hso
    obtain ⟨hp,hl,hb⟩ := hi i
    split at hb
    · have hpos : 0 < (g-1)*p i := Nat.mul_pos (by omega) (by omega)
      omega
    · rcases hb with hb|hb
      · omega
      · have hmul := mul_le_mul_of_nonneg_left (show (l i : ℤ) ≤ a by exact_mod_cast hl)
          (show (0:ℤ) ≤ g-1 by omega)
        cases e6 <;> simp [N,d,r,a] at hmul hb hi' <;> omega
  refine ⟨single,?_⟩
  intro K _ _ A B U H Γ _ _ _ _ toB forget incl push mon component cube edge disk sphere fills
    P Q R first second third fill kill sur inj onto hk' hc
  have bones (b : B) : b = 1 := by
    obtain ⟨x,rfl⟩ := sur b
    choose y hy using fun i => fill 1 (by decide) (by decide) (first x i)
    choose w hw using fun i => fill 2 (by decide) (by decide) (second x y i)
    choose t ht using fun i => fill 3 (by decide) (by decide) (third x y w i)
    exact kill x y w t hy hw ht
  have sb : Subsingleton B := ⟨fun x y => (bones x).trans (bones y).symm⟩
  have su : Subsingleton U := ⟨fun x y => inj (Subsingleton.elim _ _)⟩
  have sh : Subsingleton H := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    exact congrArg incl (Subsingleton.elim a b)
  have hb : Function.Bijective mon := by
    constructor
    · intro x y hxy
      have hker : x * y⁻¹ ∈ mon.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hxy,mul_inv_cancel]
      rw [← hk'] at hker
      obtain ⟨a,ha⟩ := MonoidHom.mem_range.mp hker
      rw [Subsingleton.elim a 1,map_one] at ha
      exact mul_inv_eq_one.mp ha.symm
    · intro x
      exact (hc x.toAdd).mp ((single _).trans (single _).symm)
  let φ := MulEquiv.ofBijective mon hb
  refine ⟨sb,su,sh,hb,⟨φ.trans (AddEquiv.toMultiplicative e.toAddEquiv)⟩,?_,?_⟩
  · intro Y _ act
    refine ⟨act.comp φ.symm.toMonoidHom,?_,?_⟩
    · apply MonoidHom.ext
      intro x
      exact congrArg act (φ.symm_apply_apply x)
    · intro f hf
      apply MonoidHom.ext
      intro x
      obtain ⟨y,rfl⟩ := hb.2 x
      exact (DFunLike.congr_fun hf y).trans (congrArg act (φ.symm_apply_apply y)).symm
  · intro Y _ act h
    rw [Subsingleton.elim h 1,map_one]
