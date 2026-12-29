import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open scoped BigOperators

section Helpers

variable {k : Type} [Field k] [CharZero k]

private lemma maschke_complement {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (act : G → V →ₗ[k] V)
    (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (U : Submodule k V)
    (hU : ∀ g, ∀ x ∈ U, act g x ∈ U) :
    ∃ W : Submodule k V, (∀ g, ∀ x ∈ W, act g x ∈ W) ∧ IsCompl U W := by
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  let p : V →ₗ[k] V := U.subtype.comp (Submodule.linearProjOfIsCompl U U' hcompl)
  have hp_mem : ∀ x, p x ∈ U := fun x => (Submodule.linearProjOfIsCompl U U' hcompl x).2
  have hp_id : ∀ x ∈ U, p x = x := fun x hx => by
    change ((Submodule.linearProjOfIsCompl U U' hcompl x : U) : V) = x
    have := Submodule.linearProjOfIsCompl_apply_left hcompl ⟨x, hx⟩
    exact congrArg Subtype.val this
  let q : V →ₗ[k] V := ((Fintype.card G : k)⁻¹) •
    ∑ g : G, (act g).comp (p.comp (act g⁻¹))
  have hcard_ne : (Fintype.card G : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq_mem : ∀ x, q x ∈ U := fun x => by
    simp only [q, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact U.smul_mem _ (U.sum_mem fun g _ => hU g _ (hp_mem _))
  have hq_id : ∀ x ∈ U, q x = x := fun x hx => by
    have hsum : (∑ g : G, (act g).comp (p.comp (act g⁻¹))) x = (Fintype.card G : k) • x := by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      have : ∀ g : G, act g (p (act g⁻¹ x)) = x := fun g => by
        rw [hp_id _ (hU g⁻¹ x hx), ← hmul, mul_inv_cancel, h1]
      rw [Finset.sum_congr rfl fun g _ => this g, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul k]
    simp only [q, LinearMap.smul_apply, hsum, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hq_eq : ∀ h x, q (act h x) = act h (q x) := fun h x => by
    simp only [q, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change act g (p (act g⁻¹ (act h x))) = act h (act (h⁻¹ * g) (p (act (h⁻¹ * g)⁻¹ x)))
    rw [← hmul g⁻¹ h x, show g⁻¹ * h = (h⁻¹ * g)⁻¹ by group, ← hmul h (h⁻¹ * g),
      show h * (h⁻¹ * g) = g by group]
  refine ⟨LinearMap.ker q, ?_, ?_⟩
  · intro g x hx
    simp only [LinearMap.mem_ker] at hx ⊢
    rw [hq_eq g x, hx, map_zero]
  · rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxker
      rw [LinearMap.mem_ker] at hxker
      rwa [hq_id x hxU] at hxker
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have : x = q x + (x - q x) := by abel
      rw [this]
      refine Submodule.add_mem_sup (hq_mem x) ?_
      rw [LinearMap.mem_ker, map_sub, hq_id _ (hq_mem x), sub_self]

private lemma stable_le_span_irred {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (act : G → V →ₗ[k] V)
    (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) :
    ∀ n : ℕ, ∀ U : Submodule k V,
      Module.finrank k U = n →
      (∀ g, ∀ x ∈ U, act g x ∈ U) →
      U ≤ Submodule.span k {x : V | ∃ W : Submodule k V,
        (W ≠ ⊥ ∧ (∀ g, ∀ y ∈ W, act g y ∈ W) ∧
          ∀ Z : Submodule k V, Z ≤ W → (∀ g, ∀ y ∈ Z, act g y ∈ Z) → Z = ⊥ ∨ Z = W) ∧
        W ≤ U ∧ x ∈ W} := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hdim hU
    by_cases hbot : U = ⊥
    · simp [hbot]
    · by_cases hirr : ∀ Z : Submodule k V, Z ≤ U → (∀ g, ∀ y ∈ Z, act g y ∈ Z) → Z = ⊥ ∨ Z = U
      · intro x hx
        exact Submodule.subset_span ⟨U, ⟨hbot, hU, hirr⟩, le_rfl, hx⟩
      · push Not at hirr
        obtain ⟨Z, hZU, hZst, hZbot, hZneU⟩ := hirr
        have hZlt : Z < U := lt_of_le_of_ne hZU hZneU
        let actU : G → U →ₗ[k] U := fun g => (act g).restrict (hU g)
        have h1U : ∀ x : U, actU 1 x = x := fun x => Subtype.ext (h1 x.1)
        have hmulU : ∀ g h (x : U), actU (g * h) x = actU g (actU h x) :=
          fun g h x => Subtype.ext (hmul g h x.1)
        let ZU : Submodule k U := Z.comap U.subtype
        have hZUst : ∀ g, ∀ x ∈ ZU, actU g x ∈ ZU := fun g x hx => hZst g x.1 hx
        obtain ⟨WU, hWUst, hcompl⟩ := maschke_complement actU h1U hmulU ZU hZUst
        let W : Submodule k V := WU.map U.subtype
        have hWUle : W ≤ U := Submodule.map_subtype_le U WU
        have hWst : ∀ g, ∀ x ∈ W, act g x ∈ W := by
          intro g x hx
          rcases hx with ⟨y, hy, rfl⟩
          exact ⟨actU g y, hWUst g y hy, rfl⟩
        have hdimZ_lt : Module.finrank k Z < n := by
          rw [← hdim]
          exact Submodule.finrank_lt_finrank_of_lt hZlt
        have hWbot : W ≠ ⊥ := by
          intro h
          have hWUbot : WU = ⊥ := by
            rw [eq_bot_iff]
            intro y hy
            have : y.1 ∈ W := ⟨y, hy, rfl⟩
            rw [h, Submodule.mem_bot] at this
            exact Subtype.ext this
          have hZUtop : ZU = ⊤ := by
            have := hcompl.sup_eq_top
            rwa [hWUbot, sup_bot_eq] at this
          apply hZneU
          refine le_antisymm hZU fun x hx => ?_
          have : (⟨x, hx⟩ : U) ∈ ZU := by rw [hZUtop]; trivial
          exact this
        have hWlt : W < U := by
          refine lt_of_le_of_ne hWUle fun heq => hZbot ?_
          rw [eq_bot_iff]
          intro x hx
          have hxU : x ∈ U := hZU hx
          have hxW : x ∈ W := by rw [heq]; exact hxU
          rcases hxW with ⟨y, hy, hyx⟩
          have hyZ : y ∈ ZU := by
            show y.1 ∈ Z
            rwa [show y.1 = x from hyx]
          have : y ∈ ZU ⊓ WU := ⟨hyZ, hy⟩
          rw [hcompl.inf_eq_bot, Submodule.mem_bot] at this
          exact hyx.symm.trans (congrArg Subtype.val this)
        have hdimW_lt : Module.finrank k W < n := by
          rw [← hdim]
          exact Submodule.finrank_lt_finrank_of_lt hWlt
        have hZih := ih _ hdimZ_lt Z rfl hZst
        have hWih := ih _ hdimW_lt W rfl hWst
        have hsup : Z ⊔ W = U := by
          refine le_antisymm (sup_le hZU hWUle) fun x hx => ?_
          have : (⟨x, hx⟩ : U) ∈ ZU ⊔ WU := by rw [hcompl.sup_eq_top]; trivial
          rw [Submodule.mem_sup] at this
          obtain ⟨a, ha, b, hb, hab⟩ := this
          rw [show x = a.1 + b.1 from (congrArg Subtype.val hab).symm]
          exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
        rw [← hsup]
        refine sup_le ?_ ?_
        · refine hZih.trans (Submodule.span_mono ?_)
          rintro x ⟨X, hXirr, hXle, hxX⟩
          exact ⟨X, hXirr, le_trans hXle le_sup_left, hxX⟩
        · refine hWih.trans (Submodule.span_mono ?_)
          rintro x ⟨X, hXirr, hXle, hxX⟩
          exact ⟨X, hXirr, le_trans hXle le_sup_right, hxX⟩

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k
      ≤ n.choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    _ = n.descFactorial k :=
        (mul_comm (n.choose k) k.factorial).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

end Helpers

theorem Conjectures.LanglandsBridges.RankTwoTestRetainedClasses : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (n r b w : ℕ) (A : Type) [AddCommGroup A] [Module k A] [FiniteDimensional k A],
      2 ≤ n → 1 ≤ r → 2 * r ≤ n → 2 ≤ b →
      let I := Fin n
      let G := Equiv.Perm I
      let H := Fin w → (I → Fin b) → k
      let act := fun (g : G) (x : H) (u : Fin w) (a : I → Fin b) => x u (a ∘ g)
      let stable := fun U : Submodule k H => ∀ g : G, ∀ x ∈ U, act g x ∈ U
      let irred := fun U : Submodule k H => U ≠ ⊥ ∧ stable U ∧
        ∀ V : Submodule k H, (V ≤ U → stable V → V = ⊥ ∨ V = U)
      let s := n - r + 1
      let fixed := fun x : H => ∀ g : G, ((∀ i : I, (s ≤ i.val → g i = i)) → act g x = x)
      let test := Submodule.span k {x : H | ∃ U : Submodule k H,
        irred U ∧ x ∈ U ∧ ∀ y ∈ U, (fixed y → y = 0)}
      let lost := Nat.choose n s * Nat.choose (b + n - r) s * b ^ (r - 1)
      ∀ L : H →ₗ[k] A, Set.InjOn L (test : Set H) →
        let d := Module.finrank k ↥(Submodule.map L test)
        w * max (Nat.choose b 2 ^ r * b ^ (n - 2 * r)) (b ^ n - lost) ≤ d ∧
        d ≤ Module.finrank k A ∧
        (b = 27 → n = 2 * r → 0 < w →
          ((w : ℚ) * 27 ^ (2 * r) - (d : ℚ)) / ((w : ℚ) * 27 ^ (2 * r)) ≤
            ((r : ℚ) + 27) ^ 26 * (4 / 27 : ℚ) ^ r)) := by
  classical
  intro k _ _ n r b w A _ _ _ hn hr h2rn hb
  intro I G H act stable irred s fixed test lost L hLinj d
  let actL : G → H →ₗ[k] H := fun g =>
    { toFun := act g
      map_add' := fun x y => by ext u a; rfl
      map_smul' := fun c x => by ext u a; rfl }
  have hact1 : ∀ x : H, actL 1 x = x := fun x => by ext u a; rfl
  have hactmul : ∀ g h : G, ∀ x : H, actL (g * h) x = actL g (actL h x) :=
    fun g h x => by ext u a; rfl
  let K : Finset I → Finset G := fun S => Finset.univ.filter fun g => ∀ i : I, i ∉ S → g i = i
  have h1_mem_K : ∀ S : Finset I, (1 : G) ∈ K S := fun S => by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i _; rfl
  have hK_pos : ∀ S : Finset I, 0 < (K S).card := fun S =>
    Finset.card_pos.mpr ⟨1, h1_mem_K S⟩
  have hK_ne : ∀ S : Finset I, ((K S).card : k) ≠ 0 := fun S =>
    Nat.cast_ne_zero.mpr (hK_pos S).ne'
  let P : Finset I → H →ₗ[k] H := fun S =>
    ((K S).card : k)⁻¹ • ∑ g ∈ K S, actL g
  let S0 : Finset I := Finset.univ.filter fun i : I => i.val < s
  have hS0_card : S0.card = s := by
    have hs_le : s ≤ n := by omega
    have heq : S0.card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i _ j _ h; exact Fin.ext h
      · intro m hm
        have hms : m < s := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hms hs_le⟩, by simp [S0, hms], rfl⟩
    simpa using heq
  have hfixed_iff_KS0 : ∀ x : H, fixed x ↔ ∀ g ∈ K S0, act g x = x := by
    intro x
    constructor
    · intro hx g hg
      simp only [K, S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hg
      exact hx g hg
    · intro hx g hg
      refine hx g ?_
      simp only [K, S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact hg
  have hP_comp_act : ∀ S : Finset I, ∀ g ∈ K S, ∀ x : H, P S (act g x) = P S x := by
    intro S g hg x
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_bij (fun h _ => h * g) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hh hg ⊢
      intro i hi
      rw [Equiv.Perm.mul_apply, hg i hi, hh i hi]
    · intro h₁ _ h₂ _ heq
      exact mul_right_cancel heq
    · intro h hh
      refine ⟨h * g⁻¹, ?_, by simp⟩
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hh hg ⊢
      intro i hi
      have hgi : g⁻¹ i = i := Equiv.Perm.inv_eq_iff_eq.mpr (hg i hi).symm
      rw [Equiv.Perm.mul_apply, hgi, hh i hi]
    · intro h _
      exact (hactmul h g x).symm
  have hact_comp_P : ∀ S : Finset I, ∀ g ∈ K S, ∀ x : H, act g (P S x) = P S x := by
    intro S g hg x
    have : act g (P S x) = actL g (P S x) := rfl
    rw [this]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun h _ => g * h) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hh hg ⊢
      intro i hi
      rw [Equiv.Perm.mul_apply, hh i hi, hg i hi]
    · intro h₁ _ h₂ _ heq
      exact mul_left_cancel heq
    · intro h hh
      refine ⟨g⁻¹ * h, ?_, by simp⟩
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hh hg ⊢
      intro i hi
      have hgi : g⁻¹ i = i := Equiv.Perm.inv_eq_iff_eq.mpr (hg i hi).symm
      rw [Equiv.Perm.mul_apply, hh i hi, hgi]
    · intro h _
      exact (hactmul g h x).symm
  have hP_fixed : ∀ S : Finset I, ∀ x : H, ∀ g ∈ K S, act g (P S x) = P S x :=
    fun S x g hg => hact_comp_P S g hg x
  have hP_equiv : ∀ (S : Finset I) (g : G) (x : H),
      P (S.map g.toEmbedding) (act g x) = act g (P S x) := by
    intro S g x
    have hcard_eq : (K (S.map g.toEmbedding)).card = (K S).card := by
      refine Finset.card_bij (fun h _ => g⁻¹ * h * g) ?_ ?_ ?_
      · intro h hh
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply] at hh ⊢
        intro i hi
        have hgi : ¬ ∃ a ∈ S, g a = g i := by
          rintro ⟨a, ha, haeq⟩
          exact hi (g.injective haeq ▸ ha)
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh (g i) hgi, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      · intro h₁ _ h₂ _ heq
        exact mul_left_cancel (mul_right_cancel heq)
      · intro h hh
        refine ⟨g * h * g⁻¹, ?_, by simp [mul_assoc]⟩
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply] at hh ⊢
        intro i hi
        have hgi : g⁻¹ i ∉ S := fun hmem => hi ⟨g⁻¹ i, hmem, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh (g⁻¹ i) hgi, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have : act g (P S x) = actL g (P S x) := rfl
    rw [this]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hcard_eq]
    congr 1
    refine Finset.sum_bij (fun h _ => g⁻¹ * h * g) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply] at hh ⊢
      intro i hi
      have hgi : ¬ ∃ a ∈ S, g a = g i := by
        rintro ⟨a, ha, haeq⟩
        exact hi (g.injective haeq ▸ ha)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh (g i) hgi, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · intro h₁ _ h₂ _ heq
      exact mul_left_cancel (mul_right_cancel heq)
    · intro h hh
      refine ⟨g * h * g⁻¹, ?_, by simp [mul_assoc]⟩
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply] at hh ⊢
      intro i hi
      have hgi : g⁻¹ i ∉ S := fun hmem => hi ⟨g⁻¹ i, hmem, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh (g⁻¹ i) hgi, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · intro h _
      change actL h (actL g x) = actL g (actL (g⁻¹ * h * g) x)
      rw [← hactmul, ← hactmul]
      congr 1
      group
  let Subsets := {S : Finset I // S.card = s}
  let E : Submodule k H := ⨅ S : Subsets, LinearMap.ker (P S.1)
  have hE_stable : stable E := by
    intro g x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro S
    rw [LinearMap.mem_ker]
    have hmap : (S.1.map g⁻¹.toEmbedding).card = s := by simp [S.2]
    have hx' : P (S.1.map g⁻¹.toEmbedding) x = 0 := hx ⟨_, hmap⟩
    have heq := hP_equiv (S.1.map g⁻¹.toEmbedding) g x
    have hSS : (S.1.map g⁻¹.toEmbedding).map g.toEmbedding = S.1 := by
      ext i
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact hb
      · intro hi
        exact ⟨g⁻¹ i, ⟨i, hi, rfl⟩, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
    rw [hSS, hx'] at heq
    have hzero : act g (0 : H) = 0 := map_zero (actL g)
    exact heq.trans hzero
  have hE_le_test : E ≤ test := by
    have hred := stable_le_span_irred actL hact1 hactmul _ E rfl hE_stable
    refine hred.trans (Submodule.span_mono ?_)
    rintro x ⟨U, hUirr, hUleE, hxU⟩
    refine ⟨U, hUirr, hxU, ?_⟩
    intro y hyU hyfix
    have hyE : y ∈ E := hUleE hyU
    rw [Submodule.mem_iInf] at hyE
    have hP0y : P S0 y = 0 := hyE ⟨S0, hS0_card⟩
    have hP0id : P S0 y = y := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
      have hall : ∀ g ∈ K S0, actL g y = y := (hfixed_iff_KS0 y).mp hyfix
      rw [Finset.sum_congr rfl hall, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k,
        smul_smul, inv_mul_cancel₀ (hK_ne S0), one_smul]
    exact hP0id.symm.trans hP0y
  have hd_eq : d = Module.finrank k test := by
    have hinj : Function.Injective (L.domRestrict test) := by
      intro x y hxy
      exact Subtype.ext (hLinj x.2 y.2 hxy)
    have hmap : Submodule.map L test = LinearMap.range (L.domRestrict test) := by
      ext a
      simp [Submodule.mem_map]
    rw [show d = Module.finrank k ↥(Submodule.map L test) from rfl, hmap]
    exact LinearMap.finrank_range_of_inj hinj
  have hd_le_A : d ≤ Module.finrank k A := Submodule.finrank_le _
  let pair0 : Fin r → I := fun j => ⟨2 * j.val, by omega⟩
  let pair1 : Fin r → I := fun j => ⟨2 * j.val + 1, by omega⟩
  let tau : Fin r → G := fun j => Equiv.swap (pair0 j) (pair1 j)
  let W : Submodule k H := ⨅ j : Fin r, LinearMap.ker (actL (tau j) + LinearMap.id)
  have hW_le_E : W ≤ E := by
    intro x hx
    rw [Submodule.mem_iInf]
    intro ⟨S, hScard⟩
    rw [LinearMap.mem_ker]
    have hpair_in : ∃ j : Fin r, pair0 j ∈ S ∧ pair1 j ∈ S := by
      by_contra hno
      push Not at hno
      have hsub : Finset.univ.image (fun j : Fin r => if pair0 j ∉ S then pair0 j else pair1 j) ⊆ Sᶜ := by
        intro i hi
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨j, rfl⟩
        simp only [Finset.mem_compl]
        split_ifs with h0
        · exact hno j h0
        · exact h0
      have hinj : Function.Injective (fun j : Fin r => if pair0 j ∉ S then pair0 j else pair1 j) := by
        intro j₁ j₂ heq
        by_contra hne
        have hv1 : (if pair0 j₁ ∉ S then pair0 j₁ else pair1 j₁).val / 2 = j₁.val := by
          split_ifs <;> simp [pair0, pair1] <;> omega
        have hv2 : (if pair0 j₂ ∉ S then pair0 j₂ else pair1 j₂).val / 2 = j₂.val := by
          split_ifs <;> simp [pair0, pair1] <;> omega
        have : j₁.val = j₂.val := hv1.symm.trans ((congrArg (fun i : I => i.val / 2) heq).trans hv2)
        exact hne (Fin.ext this)
      have hcard_le : r ≤ Sᶜ.card := by
        calc r = (Finset.univ : Finset (Fin r)).card := by simp
          _ = (Finset.univ.image (fun j : Fin r => if pair0 j ∉ S then pair0 j else pair1 j)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ Sᶜ.card := Finset.card_le_card hsub
      have hcompl_card : Sᶜ.card = r - 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
        omega
      omega
    obtain ⟨j, hj0, hj1⟩ := hpair_in
    have htau_mem : tau j ∈ K S := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hj0)) (fun h => hi (h ▸ hj1))
    have h1eq : P S (act (tau j) x) = P S x := hP_comp_act S (tau j) htau_mem x
    rw [Submodule.mem_iInf] at hx
    have hxj : act (tau j) x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (hx j))
    rw [hxj, map_neg] at h1eq
    have h2zero : (2 : k) • P S x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_neg_eq.mpr h1eq
    exact (smul_eq_zero.mp h2zero).resolve_left two_ne_zero
  have hW_dim : w * (Nat.choose b 2 ^ r * b ^ (n - 2 * r)) ≤ Module.finrank k W := by
    let Idx := {a : I → Fin b // ∀ j : Fin r, a (pair0 j) < a (pair1 j)}
    let sgn : (I → Fin b) → k := fun a =>
      ∏ j : Fin r, if a (pair0 j) < a (pair1 j) then (1 : k) else -1
    let canon : (I → Fin b) → (I → Fin b) := fun a i =>
      if h : i.val < 2 * r then
        let j : Fin r := ⟨i.val / 2, by omega⟩
        if i.val % 2 = 0 then min (a (pair0 j)) (a (pair1 j))
        else max (a (pair0 j)) (a (pair1 j))
      else a i
    have hcanon_pair0 : ∀ (a : I → Fin b) (j : Fin r),
        canon a (pair0 j) = min (a (pair0 j)) (a (pair1 j)) := by
      intro a j
      have hlt : (pair0 j).val < 2 * r := by simp [pair0]
      have hm : (pair0 j).val % 2 = 0 := by simp [pair0]
      have hd : (⟨(pair0 j).val / 2, by omega⟩ : Fin r) = j := Fin.ext (by simp [pair0])
      dsimp only [canon]
      rw [dif_pos hlt, if_pos hm, hd]
    have hcanon_pair1 : ∀ (a : I → Fin b) (j : Fin r),
        canon a (pair1 j) = max (a (pair0 j)) (a (pair1 j)) := by
      intro a j
      have hlt : (pair1 j).val < 2 * r := by change 2 * j.val + 1 < 2 * r; have := j.isLt; omega
      have hm : (pair1 j).val % 2 ≠ 0 := by intro h; change (2 * j.val + 1) % 2 = 0 at h; omega
      have hdiv : (pair1 j).val / 2 < r := by change (2 * j.val + 1) / 2 < r; have := j.isLt; omega
      have hd : (⟨(pair1 j).val / 2, hdiv⟩ : Fin r) = j := Fin.ext (by change (2 * j.val + 1) / 2 = j.val; omega)
      dsimp only [canon]
      rw [dif_pos hlt, if_neg hm, hd]
    have hpair_ne : ∀ {j₁ j₂ : Fin r}, j₁ ≠ j₂ →
        pair0 j₁ ≠ pair0 j₂ ∧ pair0 j₁ ≠ pair1 j₂ ∧
        pair1 j₁ ≠ pair0 j₂ ∧ pair1 j₁ ≠ pair1 j₂ := by
      intro j₁ j₂ hne
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
        simp [pair0, pair1] at hv <;> apply hne <;> exact Fin.ext (by omega)
    have hcomp_tau_other : ∀ (a : I → Fin b) {j₁ j₂ : Fin r}, j₁ ≠ j₂ →
        (a ∘ tau j₂) (pair0 j₁) = a (pair0 j₁) ∧ (a ∘ tau j₂) (pair1 j₁) = a (pair1 j₁) := by
      intro a j₁ j₂ hne
      obtain ⟨h00, h01, h10, h11⟩ := hpair_ne hne
      exact ⟨congrArg a (Equiv.swap_apply_of_ne_of_ne h00 h01),
             congrArg a (Equiv.swap_apply_of_ne_of_ne h10 h11)⟩
    have hcomp_tau_self : ∀ (a : I → Fin b) (j : Fin r),
        (a ∘ tau j) (pair0 j) = a (pair1 j) ∧ (a ∘ tau j) (pair1 j) = a (pair0 j) := by
      intro a j
      exact ⟨congrArg a (Equiv.swap_apply_left (pair0 j) (pair1 j)),
             congrArg a (Equiv.swap_apply_right (pair0 j) (pair1 j))⟩
    have hcanon_lt : ∀ (a : I → Fin b), (∀ j : Fin r, a (pair0 j) ≠ a (pair1 j)) →
        ∀ j : Fin r, canon a (pair0 j) < canon a (pair1 j) := by
      intro a ha j
      rw [hcanon_pair0, hcanon_pair1]
      rcases lt_or_gt_of_ne (ha j) with hl | hg
      · rw [min_eq_left hl.le, max_eq_right hl.le]; exact hl
      · rw [min_eq_right hg.le, max_eq_left hg.le]; exact hg
    let phi : (Fin w × Idx → k) →ₗ[k] W :=
      { toFun := fun f =>
          ⟨fun u a =>
            if h : ∃ j : Fin r, a (pair0 j) = a (pair1 j) then 0
            else
              sgn a * f (u, ⟨canon a, hcanon_lt a (by push Not at h; exact h)⟩),
           by
            rw [Submodule.mem_iInf]
            intro j
            rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
            ext u a
            change (if h : ∃ j', (a ∘ tau j) (pair0 j') = (a ∘ tau j) (pair1 j') then (0 : k)
              else sgn (a ∘ tau j) * f (u, ⟨canon (a ∘ tau j), _⟩)) =
              -(if h : ∃ j', a (pair0 j') = a (pair1 j') then 0
              else sgn a * f (u, ⟨canon a, _⟩))
            have hex_iff : (∃ j' : Fin r, (a ∘ tau j) (pair0 j') = (a ∘ tau j) (pair1 j')) ↔
                (∃ j' : Fin r, a (pair0 j') = a (pair1 j')) := by
              constructor <;> rintro ⟨j', hj'⟩
              · by_cases he : j' = j
                · subst he
                  obtain ⟨hs0, hs1⟩ := hcomp_tau_self a j'
                  rw [hs0, hs1] at hj'
                  exact ⟨j', hj'.symm⟩
                · obtain ⟨ho0, ho1⟩ := hcomp_tau_other a he
                  rw [ho0, ho1] at hj'
                  exact ⟨j', hj'⟩
              · by_cases he : j' = j
                · subst he
                  obtain ⟨hs0, hs1⟩ := hcomp_tau_self a j'
                  exact ⟨j', by rw [hs0, hs1]; exact hj'.symm⟩
                · obtain ⟨ho0, ho1⟩ := hcomp_tau_other a he
                  exact ⟨j', by rw [ho0, ho1]; exact hj'⟩
            by_cases ha : ∃ j' : Fin r, a (pair0 j') = a (pair1 j')
            · rw [dif_pos (hex_iff.mpr ha), dif_pos ha, neg_zero]
            · rw [dif_neg (mt hex_iff.mp ha), dif_neg ha]
              have hcan : canon (a ∘ tau j) = canon a := by
                ext i
                simp only [canon]
                split_ifs with hlt hm
                · by_cases he : (⟨i.val / 2, by omega⟩ : Fin r) = j
                  · obtain ⟨hs0, hs1⟩ := hcomp_tau_self a j
                    rw [he, hs0, hs1, min_comm]
                  · obtain ⟨ho0, ho1⟩ := hcomp_tau_other a he
                    rw [ho0, ho1]
                · by_cases he : (⟨i.val / 2, by omega⟩ : Fin r) = j
                  · obtain ⟨hs0, hs1⟩ := hcomp_tau_self a j
                    rw [he, hs0, hs1, max_comm]
                  · obtain ⟨ho0, ho1⟩ := hcomp_tau_other a he
                    rw [ho0, ho1]
                · have hne0 : i ≠ pair0 j := fun h => hlt (by rw [h]; change 2 * j.val < 2 * r; have := j.isLt; omega)
                  have hne1 : i ≠ pair1 j := fun h => hlt (by rw [h]; change 2 * j.val + 1 < 2 * r; have := j.isLt; omega)
                  dsimp only [Function.comp_apply, tau]
                  rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
              have hsgn : sgn (a ∘ tau j) = -sgn a := by
                simp only [sgn]
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                have hprod_eq : ∏ x ∈ Finset.univ.erase j,
                    (if (a ∘ tau j) (pair0 x) < (a ∘ tau j) (pair1 x) then (1 : k) else -1) =
                    ∏ x ∈ Finset.univ.erase j,
                    (if a (pair0 x) < a (pair1 x) then (1 : k) else -1) := by
                  refine Finset.prod_congr rfl fun x hx => ?_
                  obtain ⟨ho0, ho1⟩ := hcomp_tau_other a (Finset.mem_erase.mp hx).1
                  rw [ho0, ho1]
                rw [hprod_eq]
                push Not at ha
                obtain ⟨hs0, hs1⟩ := hcomp_tau_self a j
                have hflip : (if (a ∘ tau j) (pair0 j) < (a ∘ tau j) (pair1 j) then (1 : k) else -1) =
                    -(if a (pair0 j) < a (pair1 j) then (1 : k) else -1) := by
                  rw [hs0, hs1]
                  rcases lt_or_gt_of_ne (ha j) with hl | hg
                  · rw [if_pos hl, if_neg (not_lt_of_gt hl)]
                  · rw [if_pos hg, if_neg (not_lt_of_gt hg)]; simp
                rw [hflip, neg_mul]
              rw [hsgn, show (⟨canon (a ∘ tau j), _⟩ : Idx) = ⟨canon a, _⟩ from Subtype.ext hcan, neg_mul]⟩
        map_add' := fun f g => by
          ext u a
          change (if h : ∃ j, a (pair0 j) = a (pair1 j) then (0 : k) else sgn a * (f _ + g _)) =
            (if h : ∃ j, a (pair0 j) = a (pair1 j) then 0 else sgn a * f _) +
            (if h : ∃ j, a (pair0 j) = a (pair1 j) then 0 else sgn a * g _)
          split_ifs <;> ring
        map_smul' := fun c f => by
          ext u a
          change (if h : ∃ j, a (pair0 j) = a (pair1 j) then (0 : k) else sgn a * (c * f _)) =
            c * (if h : ∃ j, a (pair0 j) = a (pair1 j) then 0 else sgn a * f _)
          split_ifs <;> ring }
    have hphi_inj : Function.Injective phi := by
      intro f g hfg
      ext ⟨u, ⟨a, ha⟩⟩
      have hval := congrFun (congrFun (congrArg Subtype.val hfg) u) a
      have hno : ¬ ∃ j : Fin r, a (pair0 j) = a (pair1 j) := by
        rintro ⟨j, hj⟩
        exact (ha j).ne hj
      have hcan : canon a = a := by
        ext i
        by_cases hlt : i.val < 2 * r
        · by_cases hm : i.val % 2 = 0
          · have hi : i = pair0 ⟨i.val / 2, by omega⟩ := Fin.ext (by simp [pair0]; omega)
            rw [hi, hcanon_pair0, min_eq_left (ha _).le]
          · have hi : i = pair1 ⟨i.val / 2, by omega⟩ := Fin.ext (by simp [pair1]; omega)
            rw [hi, hcanon_pair1, max_eq_right (ha _).le]
        · simp [canon, hlt]
      have hsgn : sgn a = 1 := by
        simp only [sgn]
        refine Finset.prod_eq_one fun j _ => ?_
        simp [ha j]
      change (if h : ∃ j, a (pair0 j) = a (pair1 j) then (0 : k) else sgn a * f _) =
        (if h : ∃ j, a (pair0 j) = a (pair1 j) then 0 else sgn a * g _) at hval
      rw [dif_neg hno, dif_neg hno, hsgn, one_mul, one_mul] at hval
      have heq : (⟨canon a, by simpa [hcan] using ha⟩ : Idx) = ⟨a, ha⟩ := Subtype.ext hcan
      simpa [heq] using hval
    have hcard_idx : Fintype.card Idx = Nat.choose b 2 ^ r * b ^ (n - 2 * r) := by
      let PairType := {p : Fin b × Fin b // p.1 < p.2}
      let TailType := Fin (n - 2 * r) → Fin b
      let invF : (Fin r → PairType) × TailType → (I → Fin b) := fun ⟨ps, ts⟩ i =>
        if h : i.val < 2 * r then
          let j : Fin r := ⟨i.val / 2, by omega⟩
          if i.val % 2 = 0 then (ps j).1.1 else (ps j).1.2
        else ts ⟨i.val - 2 * r, by omega⟩
      have hinv0 : ∀ (ps : Fin r → PairType) (ts : TailType) (j : Fin r),
          invF (ps, ts) (pair0 j) = (ps j).1.1 := by
        intro ps ts j
        have hlt : (pair0 j).val < 2 * r := by simp [pair0]
        have hm : (pair0 j).val % 2 = 0 := by simp [pair0]
        have hd : (⟨(pair0 j).val / 2, by omega⟩ : Fin r) = j := Fin.ext (by simp [pair0])
        dsimp only [invF]
        rw [dif_pos hlt, if_pos hm, hd]
      have hinv1 : ∀ (ps : Fin r → PairType) (ts : TailType) (j : Fin r),
          invF (ps, ts) (pair1 j) = (ps j).1.2 := by
        intro ps ts j
        have hlt : (pair1 j).val < 2 * r := by change 2 * j.val + 1 < 2 * r; have := j.isLt; omega
        have hm : (pair1 j).val % 2 ≠ 0 := by intro h; change (2 * j.val + 1) % 2 = 0 at h; omega
        have hdiv : (pair1 j).val / 2 < r := by change (2 * j.val + 1) / 2 < r; have := j.isLt; omega
        have hd : (⟨(pair1 j).val / 2, hdiv⟩ : Fin r) = j := Fin.ext (by change (2 * j.val + 1) / 2 = j.val; omega)
        dsimp only [invF]
        rw [dif_pos hlt, if_neg hm, hd]
      let e : Idx ≃ (Fin r → PairType) × TailType :=
        { toFun := fun ⟨a, ha⟩ =>
            (fun j => ⟨(a (pair0 j), a (pair1 j)), ha j⟩,
             fun t => a ⟨2 * r + t.val, by omega⟩)
          invFun := fun p => ⟨invF p, fun j => by rw [hinv0, hinv1]; exact (p.1 j).2⟩
          left_inv := fun ⟨a, ha⟩ => by
            apply Subtype.ext; ext i
            dsimp only [invF]
            split_ifs with hlt hm
            · have hi : pair0 ⟨i.val / 2, by omega⟩ = i := Fin.ext (by simp [pair0]; omega)
              rw [hi]
            · have hi : pair1 ⟨i.val / 2, by omega⟩ = i := Fin.ext (by simp [pair1]; omega)
              rw [hi]
            · have hi : (⟨2 * r + (i.val - 2 * r), by omega⟩ : I) = i := Fin.ext (by change 2 * r + (i.val - 2 * r) = i.val; omega)
              rw [hi]
          right_inv := fun ⟨ps, ts⟩ => by
            apply Prod.ext
            · funext j
              apply Subtype.ext; apply Prod.ext
              · exact hinv0 ps ts j
              · exact hinv1 ps ts j
            · funext t
              have hge : ¬ (2 * r + t.val < 2 * r) := by omega
              dsimp only [invF]
              rw [dif_neg hge]
              congr 1; exact Fin.ext (Nat.add_sub_cancel_left (2 * r) t.val) }
      have hcard_pair : Fintype.card PairType = Nat.choose b 2 := by
        have : Fintype.card PairType = (Finset.univ.powersetCard 2 : Finset (Finset (Fin b))).card := by
          refine Finset.card_bij (fun p _ => {p.1.1, p.1.2}) ?_ ?_ ?_
          · intro ⟨⟨x, y⟩, hxy⟩ _
            simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact Finset.card_pair hxy.ne
          · intro ⟨⟨x₁, y₁⟩, h1⟩ _ ⟨⟨x₂, y₂⟩, h2⟩ _ heq
            have hx1 : x₁ ∈ ({x₂, y₂} : Finset (Fin b)) := by rw [← heq]; simp
            have hy1 : y₁ ∈ ({x₂, y₂} : Finset (Fin b)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
            apply Subtype.ext; apply Prod.ext
            · rcases hx1 with rfl | rfl
              · rfl
              · rcases hy1 with rfl | rfl
                · exact absurd (h1.trans h2) (lt_irrefl _)
                · exact absurd h1 (lt_irrefl _)
            · rcases hy1 with rfl | rfl
              · rcases hx1 with rfl | rfl
                · exact absurd h1 (lt_irrefl _)
                · exact absurd (h1.trans h2) (lt_irrefl _)
              · rfl
          · intro S hS
            simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
            rcases lt_or_gt_of_ne hxy with hl | hg
            · exact ⟨⟨(x, y), hl⟩, by simp, rfl⟩
            · exact ⟨⟨(y, x), hg⟩, by simp, Finset.pair_comm y x⟩
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc Fintype.card Idx
          = Fintype.card ((Fin r → PairType) × TailType) := Fintype.card_congr e
        _ = Fintype.card PairType ^ r * b ^ (n - 2 * r) := by
            simp [Fintype.card_prod, TailType]
        _ = Nat.choose b 2 ^ r * b ^ (n - 2 * r) := by rw [hcard_pair]
    calc w * (Nat.choose b 2 ^ r * b ^ (n - 2 * r))
        = Fintype.card (Fin w × Idx) := by simp [Fintype.card_prod, hcard_idx]
      _ = Module.finrank k (Fin w × Idx → k) := (Module.finrank_fintype_fun_eq_card k).symm
      _ ≤ Module.finrank k W := LinearMap.finrank_le_finrank_of_injective hphi_inj
  have hbound1 : w * (Nat.choose b 2 ^ r * b ^ (n - 2 * r)) ≤ Module.finrank k test :=
    hW_dim.trans (Submodule.finrank_mono (hW_le_E.trans hE_le_test))
  let Psi : H →ₗ[k] (∀ S : Subsets, LinearMap.range (P S.1)) :=
    LinearMap.pi fun S => LinearMap.rangeRestrict (P S.1)
  have hker_Psi : LinearMap.ker Psi = E := by
    ext x
    simp only [Psi, E, LinearMap.mem_ker, Submodule.mem_iInf, funext_iff,
      LinearMap.pi_apply, Pi.zero_apply]
    exact forall_congr' fun S => by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
  have hrange_bound : ∀ S : Subsets,
      Module.finrank k (LinearMap.range (P S.1)) ≤ w * Nat.choose (b + n - r) s * b ^ (r - 1) := by
    intro ⟨S, hScard⟩
    let Rep := Fin w × Sym (Fin b) s × ({i : I // i ∉ S} → Fin b)
    let proj : (I → Fin b) → Sym (Fin b) s × ({i : I // i ∉ S} → Fin b) := fun a =>
      (⟨S.val.map a, by simp [hScard]⟩, fun i => a i.1)
    have hproj_surj : Function.Surjective proj := by
      intro ⟨m, tail⟩
      let eS : Fin s ≃ {i : I // i ∈ S} :=
        (Fintype.equivOfCardEq (by simp [hScard])).symm
      let L : List (Fin b) := m.1.toList
      have hLlen : L.length = s := by simp [L]
      let a : I → Fin b := fun i =>
        if hi : i ∈ S then L.get ⟨(eS.symm ⟨i, hi⟩).val, by rw [hLlen]; exact (eS.symm ⟨i, hi⟩).2⟩
        else tail ⟨i, hi⟩
      refine ⟨a, Prod.ext ?_ ?_⟩
      · apply Subtype.ext
        change S.val.map a = m.1
        have hSval : S.val = (Finset.univ : Finset (Fin s)).val.map (fun j => (eS j).1) := by
          have hset : S = Finset.univ.image (fun j : Fin s => (eS j).1) := by
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro hi; exact ⟨eS.symm ⟨i, hi⟩, by simp⟩
            · rintro ⟨j, rfl⟩; exact (eS j).2
          have := congrArg Finset.val hset
          rw [this, Finset.image_val_of_injOn]
          intro j₁ _ j₂ _ heq
          exact eS.injective (Subtype.ext heq)
        rw [hSval, Multiset.map_map]
        have hmap_eq : (a ∘ fun j : Fin s => (eS j).1) =
            fun j : Fin s => L.get ⟨j.val, by rw [hLlen]; exact j.2⟩ := by
          ext j
          simp [a, (eS j).2]
        rw [hmap_eq]
        have hfin : (Finset.univ : Finset (Fin s)).val.map
            (fun j : Fin s => L.get ⟨j.val, by rw [hLlen]; exact j.2⟩) = (L : Multiset (Fin b)) := by
          have hcast : (Finset.univ : Finset (Fin s)).val = (List.finRange s : Multiset (Fin s)) := rfl
          rw [hcast, Multiset.map_coe]
          have hl : (List.finRange s).map
              (fun j : Fin s => L.get ⟨j.val, by rw [hLlen]; exact j.2⟩) = L := by
            refine List.ext_getElem (by simp [hLlen]) fun i hi1 hi2 => ?_
            simp
          exact congrArg (fun l : List (Fin b) => (l : Multiset (Fin b))) hl
        exact hfin.trans (Multiset.coe_toList m.1)
      · ext ⟨i, hi⟩
        simp only [proj, a, dif_neg hi]
    have hconst : ∀ x ∈ LinearMap.range (P S), ∀ u a₁ a₂, proj a₁ = proj a₂ → x u a₁ = x u a₂ := by
      rintro x ⟨y, rfl⟩ u a₁ a₂ hpeq
      have hms : S.val.map a₁ = S.val.map a₂ := congrArg (fun p => p.1.1) hpeq
      have htail : ∀ i : I, i ∉ S → a₁ i = a₂ i := fun i hi =>
        congrFun (congrArg Prod.snd hpeq) ⟨i, hi⟩
      have hex_g : ∃ g ∈ K S, a₂ ∘ g = a₁ := by
        have hfib_eq : ∀ c : Fin b,
            (S.filter fun i => a₁ i = c).card = (S.filter fun i => a₂ i = c).card := by
          intro c
          have hcnt : (S.val.map a₁).count c = (S.val.map a₂).count c := by rw [hms]
          rw [Multiset.count_map, Multiset.count_map] at hcnt
          simpa [Finset.card_def, Finset.filter_val, eq_comm] using hcnt
        let ef : ∀ c : Fin b, {i : I // i ∈ S ∧ a₁ i = c} ≃ {i : I // i ∈ S ∧ a₂ i = c} := fun c =>
          Fintype.equivOfCardEq (by
            have h1 : Fintype.card {i : I // i ∈ S ∧ a₁ i = c} = (S.filter fun i => a₁ i = c).card := by
              rw [Fintype.card_subtype]
              congr 1; ext i; simp
            have h2 : Fintype.card {i : I // i ∈ S ∧ a₂ i = c} = (S.filter fun i => a₂ i = c).card := by
              rw [Fintype.card_subtype]
              congr 1; ext i; simp
            rw [h1, h2, hfib_eq c])
        let gfun : I → I := fun i =>
          if hi : i ∈ S then (ef (a₁ i) ⟨i, hi, rfl⟩).1 else i
        have hg_inj : Function.Injective gfun := by
          intro i₁ i₂ heq
          dsimp only [gfun] at heq
          by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
          · rw [dif_pos h1, dif_pos h2] at heq
            have haux : ∀ (c₁ c₂ : Fin b) (p₁ : {i : I // i ∈ S ∧ a₁ i = c₁})
                (p₂ : {i : I // i ∈ S ∧ a₁ i = c₂}),
                (ef c₁ p₁).1 = (ef c₂ p₂).1 → p₁.1 = p₂.1 := by
              intro c₁ c₂ p₁ p₂ hp
              have hc : c₁ = c₂ := by
                have h1c := (ef c₁ p₁).2.2
                have h2c := (ef c₂ p₂).2.2
                rw [hp] at h1c
                exact h1c.symm.trans h2c
              subst hc
              exact congrArg Subtype.val ((ef c₁).injective (Subtype.ext hp))
            exact haux (a₁ i₁) (a₁ i₂) ⟨i₁, h1, rfl⟩ ⟨i₂, h2, rfl⟩ heq
          · rw [dif_pos h1, dif_neg h2] at heq
            exact absurd (heq ▸ (ef (a₁ i₁) ⟨i₁, h1, rfl⟩).2.1) h2
          · rw [dif_neg h1, dif_pos h2] at heq
            exact absurd (heq.symm ▸ (ef (a₁ i₂) ⟨i₂, h2, rfl⟩).2.1) h1
          · rw [dif_neg h1, dif_neg h2] at heq
            exact heq
        let g : G := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
        refine ⟨g, ?_, ?_⟩
        · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          change gfun i = i
          simp [gfun, hi]
        · funext i
          change a₂ (gfun i) = a₁ i
          by_cases hi : i ∈ S
          · have : gfun i = (ef (a₁ i) ⟨i, hi, rfl⟩).1 := dif_pos hi
            rw [this]
            exact (ef (a₁ i) ⟨i, hi, rfl⟩).2.2
          · have : gfun i = i := dif_neg hi
            rw [this]
            exact (htail i hi).symm
      obtain ⟨g, hg, hga⟩ := hex_g
      have hfix := hP_fixed S y g hg
      have := congrFun (congrFun hfix u) a₂
      change (P S y) u (a₂ ∘ g) = (P S y) u a₂ at this
      rwa [hga] at this
    let sec : Sym (Fin b) s × ({i : I // i ∉ S} → Fin b) → (I → Fin b) :=
      fun p => Classical.choose (hproj_surj p)
    have hsec : ∀ p, proj (sec p) = p := fun p => Classical.choose_spec (hproj_surj p)
    let evalMap : LinearMap.range (P S) →ₗ[k] (Rep → k) :=
      { toFun := fun x p => x.1 p.1 (sec p.2)
        map_add' := fun x y => by ext p; rfl
        map_smul' := fun c x => by ext p; rfl }
    have heval_inj : Function.Injective evalMap := by
      intro x y hxy
      apply Subtype.ext; ext u a
      have h1 := congrFun hxy (u, proj a)
      change x.1 u (sec (proj a)) = y.1 u (sec (proj a)) at h1
      rw [hconst x.1 x.2 u a (sec (proj a)) (hsec (proj a)).symm,
          hconst y.1 y.2 u a (sec (proj a)) (hsec (proj a)).symm]
      exact h1
    have hcard_sym : Fintype.card (Sym (Fin b) s) = Nat.choose (b + n - r) s := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin]
      congr 1
      omega
    have hcard_tail : Fintype.card ({i : I // i ∉ S} → Fin b) = b ^ (r - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hcard_not : Fintype.card {i : I // i ∉ S} = Sᶜ.card := by
        rw [Fintype.card_subtype]
        congr 1; ext i; simp
      rw [hcard_not, Finset.card_compl, Fintype.card_fin, hScard]
      omega
    calc Module.finrank k (LinearMap.range (P S))
        ≤ Module.finrank k (Rep → k) := LinearMap.finrank_le_finrank_of_injective heval_inj
      _ = Fintype.card Rep := Module.finrank_fintype_fun_eq_card k
      _ = w * Nat.choose (b + n - r) s * b ^ (r - 1) := by
          simp [Rep, Fintype.card_prod, hcard_sym, hcard_tail, mul_assoc]
  have hcard_subsets : Fintype.card Subsets = Nat.choose n s := by
    have h : Fintype.card Subsets = (Finset.univ.powersetCard s : Finset (Finset I)).card := by
      simp only [Subsets, Fintype.card_subtype]
      congr 1; ext S; simp [Finset.mem_powersetCard]
    rw [h, Finset.card_powersetCard, Finset.card_univ]
    show (Fintype.card I).choose s = n.choose s
    rw [show Fintype.card I = n from Fintype.card_fin n]
  have hfinrank_H : Module.finrank k H = w * b ^ n := by
    change Module.finrank k (Fin w → (I → Fin b) → k) = w * b ^ n
    rw [Module.finrank_pi_fintype]
    simp [I, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hbound2 : w * (b ^ n - lost) ≤ Module.finrank k test := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Psi
    rw [hker_Psi, hfinrank_H] at hrn
    have hrange_le : Module.finrank k (LinearMap.range Psi) ≤ w * lost := by
      calc Module.finrank k (LinearMap.range Psi)
          ≤ Module.finrank k (∀ S : Subsets, LinearMap.range (P S.1)) := Submodule.finrank_le _
        _ = ∑ S : Subsets, Module.finrank k (LinearMap.range (P S.1)) :=
            Module.finrank_pi_fintype k
        _ ≤ ∑ _S : Subsets, (w * Nat.choose (b + n - r) s * b ^ (r - 1)) :=
            Finset.sum_le_sum fun S _ => hrange_bound S
        _ = Fintype.card Subsets * (w * Nat.choose (b + n - r) s * b ^ (r - 1)) := by
            simp
        _ = w * lost := by
            rw [hcard_subsets]
            simp only [lost]
            ring
    have hsub : w * (b ^ n - lost) ≤ Module.finrank k E := by
      rw [Nat.mul_sub]
      omega
    exact hsub.trans (Submodule.finrank_mono hE_le_test)
  refine ⟨?_, hd_le_A, ?_⟩
  · rw [hd_eq]
    rcases le_total (Nat.choose b 2 ^ r * b ^ (n - 2 * r)) (b ^ n - lost) with h | h
    · rw [max_eq_right h]; exact hbound2
    · rw [max_eq_left h]; exact hbound1
  · intro hb27 hn2r hwpos
    subst hb27 hn2r
    have hden_pos : (0 : ℚ) < (w : ℚ) * (27 : ℚ) ^ (2 * r) := by positivity
    have hdiff_le : (w : ℚ) * (27 : ℚ) ^ (2 * r) - (d : ℚ) ≤ (w : ℚ) * (lost : ℚ) := by
      have hd_lb : w * (27 ^ (2 * r) - lost) ≤ d := by rwa [hd_eq]
      by_cases hle : lost ≤ 27 ^ (2 * r)
      · have hd_q : ((w : ℚ) * ((27 : ℚ) ^ (2 * r) - (lost : ℚ))) ≤ (d : ℚ) := by
          exact_mod_cast hd_lb
        linarith
      · have hcast : (27 : ℚ) ^ (2 * r) ≤ (lost : ℚ) := by exact_mod_cast le_of_not_ge hle
        have h1 : (w : ℚ) * (27 : ℚ) ^ (2 * r) ≤ (w : ℚ) * (lost : ℚ) := by
          gcongr
        have h2 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
        linarith
    have hlost_bound : (lost : ℚ) ≤ ((r : ℚ) + 27) ^ 26 * (4 : ℚ) ^ r * (27 : ℚ) ^ r := by
      have hs_eq : s = r + 1 := by simp only [s]; omega
      have hlost_nat : lost ≤ (r + 27) ^ 26 * 4 ^ r * 27 ^ r := by
        simp only [lost, hs_eq]
        have hc1 : (2 * r).choose (r + 1) ≤ 4 ^ r := by
          calc (2 * r).choose (r + 1)
              ≤ 2 ^ (2 * r) := Nat.choose_le_two_pow _ _
            _ = (2 ^ 2) ^ r := by rw [pow_mul]
            _ = 4 ^ r := by norm_num
        have hc2 : (27 + 2 * r - r).choose (r + 1) ≤ (r + 27) ^ 26 := by
          have heq : 27 + 2 * r - r = r + 27 := by omega
          rw [heq, ← Nat.choose_symm (by omega : r + 1 ≤ r + 27)]
          have hsub26 : r + 27 - (r + 1) = 26 := by omega
          rw [hsub26]
          exact nat_choose_le_pow (r + 27) 26
        have hp : 27 ^ (r - 1) ≤ 27 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc (2 * r).choose (r + 1) * (27 + 2 * r - r).choose (r + 1) * 27 ^ (r - 1)
            ≤ 4 ^ r * (r + 27) ^ 26 * 27 ^ r := by gcongr
          _ = (r + 27) ^ 26 * 4 ^ r * 27 ^ r := by ring
      exact_mod_cast hlost_nat
    rw [div_le_iff₀ hden_pos]
    calc (w : ℚ) * (27 : ℚ) ^ (2 * r) - (d : ℚ)
        ≤ (w : ℚ) * (lost : ℚ) := hdiff_le
      _ ≤ (w : ℚ) * (((r : ℚ) + 27) ^ 26 * (4 : ℚ) ^ r * (27 : ℚ) ^ r) := by gcongr
      _ = ((r : ℚ) + 27) ^ 26 * (4 / 27 : ℚ) ^ r * ((w : ℚ) * (27 : ℚ) ^ (2 * r)) := by
          rw [div_pow, show 2 * r = r + r by omega, pow_add]
          field_simp
