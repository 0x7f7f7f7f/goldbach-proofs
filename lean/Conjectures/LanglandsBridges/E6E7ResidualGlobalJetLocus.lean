import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.SplitIfs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Lattice

theorem jetSquare (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field K]
    [Algebra k K] [CharP K 2] (T B : Submodule k K) [FiniteDimensional k T]
    (h : ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ 2 = x) :
    Module.finrank k B = Module.finrank k T := by
  let f : T →+ B := {
    toFun := fun t => ⟨(t.val)^2, (h _).mpr ⟨t.val, t.property, rfl⟩⟩
    map_zero' := Subtype.ext (map_zero (frobenius K 2))
    map_add' := fun t s => Subtype.ext (map_add (frobenius K 2) t.val s.val) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (frobenius_inj K 2 (congrArg Subtype.val hxy))
    · intro x
      obtain ⟨y, hy, hyx⟩ := (h x.val).mp x.property
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  let e := AddEquiv.ofBijective f hf
  have hr : Module.rank k T = Module.rank k B := by
    refine rank_eq_of_equiv_equiv (frobeniusEquiv k 2) e (frobeniusEquiv k 2).bijective ?_
    intro c t
    apply Subtype.ext
    change (c • t.val)^2 = c^2 • t.val^2
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
  exact congrArg Cardinal.toNat hr.symm

theorem jetTest (k K : Type) [Field k] [Field K] [Algebra k K] (P : Type)
    (ord : P → K → ℤ) (A : P → ℤ) (V : ℕ → Submodule k K)
    (ho : ∀ p : P, ∀ x : K, x ≠ 0 → ord p (x ^ 2) = 2 * ord p x)
    (hv : ∀ j : ℕ, 1 ≤ j → (∀ x : K, x ∈ V j ↔ x = 0 ∨ ∀ p : P,
      0 ≤ ord p x + (j : ℤ) * A p))
    (h : ℕ) (hh : 1 ≤ h) (R B : Submodule k K)
    (hp : ∀ x : K, x ∈ B ↔ ∃ y ∈ V h, y^2 = x)
    (hd : Disjoint R B) (hs : R ⊔ B = V (2*h)) :
    ∀ x ∈ R, (∃ y : K, y^2 = x) ↔ x = 0 := by
  intro x hx
  constructor
  · rintro ⟨y, rfl⟩
    have hy2 : y^2 ∈ V (2*h) := by
      rw [← hs]
      exact (show R ≤ R ⊔ B from le_sup_left) hx
    rcases (hv (2*h) (by omega) _).mp hy2 with hz | hval
    · exact hz
    by_cases hy : y = 0
    · simp [hy]
    have hyV : y ∈ V h := by
      apply (hv h hh y).mpr
      right
      intro p
      have hl := hval p
      rw [ho p y hy, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hl
      omega
    have hyB : y^2 ∈ B := (hp _).mpr ⟨y, hyV, rfl⟩
    exact Submodule.disjoint_def.mp hd (y^2) hx hyB
  · rintro rfl
    exact ⟨0, by simp⟩

set_option maxHeartbeats 1300000 in
theorem Conjectures.LanglandsBridges.E6E7ResidualGlobalJetLocus : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [Algebra k K] [CharP K 2]
      (P : Type) (ord : P → K → ℤ) (A : P → ℤ) (g l : ℕ)
      (V : ℕ → Submodule k K),
      0 < l →
      (∀ p : P, ∀ x : K, x ≠ 0 → ord p (x ^ 2) = 2 * ord p x) →
      (∀ j : ℕ, 1 ≤ j → (∀ x : K, x ∈ V j ↔
        x = 0 ∨ ∀ p : P, 0 ≤ ord p x + (j : ℤ) * A p)) →
      (∀ j : ℕ, 1 ≤ j → FiniteDimensional k ↥(V j)) →
      (∀ j : ℕ, 2 ≤ j → Module.finrank k ↥(V j) + g = j * l + 1) →
      let power := fun (e : ℕ) (T : Submodule k K) (B : Submodule k K) =>
        ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ e = x
      let residual := fun (h e : ℕ) (R : Submodule k K) =>
        ∃ B : Submodule k K, power e (V h) B ∧ Disjoint R B ∧ R ⊔ B = V (e * h)
      let sq := fun x : K => ∃ y : K, y ^ 2 = x
      let D : Finset ℕ := {0, 1, 2, 4}
      let S : Finset ℕ := {1, 4, 6}
      let F := D ∪ {5, 6}
      let L := F ∪ {3}
      let test := fun (x : K) (nodes : Finset ℕ) => if sq x then ∅ else nodes
      let I := fun a b c d : K => test a S ∪ test b D ∪ test c F ∪ test d L
      ∀ R₂ R₆ R₁₀ R₁₈ : Submodule k K,
        residual 3 2 R₆ →
        (Module.finrank k ↥R₆ = 3 * l ∧
          ∀ b ∈ R₆, test b D ≠ Finset.range 6 ∧ (test b D = ∅ ↔ b = 0)) ∧
        (residual 5 2 R₁₀ → residual 9 2 R₁₈ →
          (Module.finrank k (↥R₆ × ↥R₁₀) = 8 * l ∧
            ∀ b ∈ R₆, ∀ c ∈ R₁₀, ∀ d ∈ R₁₈,
              (I 0 b c d ≠ Finset.range 7 ↔ d = 0) ∧
              (I 0 b c d = ∅ ↔ b = 0 ∧ c = 0 ∧ d = 0)) ∧
          (residual 1 2 R₂ →
            Module.finrank k (↥R₂ × ↥R₆ × ↥R₁₀) = 8 * l + Module.finrank k ↥R₂ ∧
            ∀ a ∈ R₂, ∀ b ∈ R₆, ∀ c ∈ R₁₀, ∀ d ∈ R₁₈,
              (I a b c d ≠ Finset.range 7 ↔ d = 0) ∧
              (I a b c d = ∅ ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)))) := by
  classical
  intro k K _ _ _ _ _ _ P ord A g l V hl ho hv hfin hr power residual sq D S F L test I R₂ R₆ R₁₀ R₁₈ h6
  have aux (h : ℕ) (hh : 1 ≤ h) (R : Submodule k K) (hr' : residual h 2 R) :
      FiniteDimensional k R ∧ (∀ x ∈ R, sq x ↔ x = 0) ∧
      (2 ≤ h → Module.finrank k R = h*l) := by
    obtain ⟨B,hp,hd,hs⟩ := hr'
    haveI : FiniteDimensional k (V h) := hfin h hh
    haveI : FiniteDimensional k (V (2*h)) := hfin _ (by omega)
    haveI : FiniteDimensional k R := Submodule.finiteDimensional_of_le (show R ≤ V (2*h) by rw [← hs]; exact le_sup_left)
    haveI : FiniteDimensional k B := Submodule.finiteDimensional_of_le (show B ≤ V (2*h) by rw [← hs]; exact le_sup_right)
    refine ⟨inferInstance,jetTest k K P ord A V ho hv h hh R B hp hd hs,?_⟩
    intro hh'
    have ht := Submodule.finrank_sup_add_finrank_inf_eq R B
    rw [hs,hd.eq_bot,finrank_bot,jetSquare k K (V h) B hp] at ht
    have h1 := hr h hh'
    have h2 := hr (2*h) (by omega)
    rw [Nat.mul_assoc] at h2
    omega
  have hnode (a b c d : K) (ha : sq a ↔ a = 0) (hb : sq b ↔ b = 0)
      (hc : sq c ↔ c = 0) (hd : sq d ↔ d = 0) :
      (I a b c d ≠ Finset.range 7 ↔ d = 0) ∧
      (I a b c d = ∅ ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
    simp only [I,test,ha,hb,hc,hd,L,F,S,D]
    by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;> by_cases h3 : c = 0 <;> by_cases h4 : d = 0 <;>
      simp only [h1,h2,h3,h4, ite_true,ite_false,eq_self_iff_true,true_and,false_and,
        iff_true,iff_false,not_not] <;> decide
  obtain ⟨hf6,ht6,hd6⟩ := aux 3 (by decide) _ h6
  have h06 := hd6 (by decide)
  refine ⟨⟨h06,?_⟩,?_⟩
  · intro b hb
    simp only [test,ht6 b hb,D]
    split_ifs with h <;> simp only [h,eq_self_iff_true,iff_true,iff_false] <;> decide
  intro h10 h18
  obtain ⟨hf10,ht10,hd10⟩ := aux 5 (by decide) _ h10
  obtain ⟨_,ht18,_⟩ := aux 9 (by decide) _ h18
  have he : Module.finrank k (↥R₆ × ↥R₁₀) = 8*l := by
    rw [Module.finrank_prod,h06,hd10 (by decide)]
    omega
  refine ⟨⟨he,?_⟩,?_⟩
  · intro b hb c hc d hd
    have hz : sq 0 ↔ (0:K) = 0 := iff_of_true ⟨0,by simp⟩ rfl
    simpa only [eq_self_iff_true,true_and] using hnode 0 b c d hz (ht6 _ hb) (ht10 _ hc) (ht18 _ hd)
  intro h2
  obtain ⟨hf2,ht2,_⟩ := aux 1 (by decide) _ h2
  refine ⟨by rw [Module.finrank_prod, he, Nat.add_comm],?_⟩
  exact fun a ha b hb c hc d hd => hnode _ _ _ _ (ht2 a ha) (ht6 b hb) (ht10 c hc) (ht18 d hd)
