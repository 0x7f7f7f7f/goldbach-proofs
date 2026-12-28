import Mathlib

open scoped Pointwise
open Module

namespace Axis90

variable {p : ℕ} [Fact p.Prime]

theorem freeCard {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    {ι : Type} [Fintype ι] (b : Basis ι ℤ_[p] M) (k : ℕ)
    (N : Submodule ℤ_[p] M) (h : ∀ x, x ∈ N ↔ ∃ y : M, (p : ℤ_[p])^k • y = x) :
    Nat.card (M ⧸ N) = p ^ (k * Fintype.card ι) := by
  let e := b.equivFun
  let r : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  let f := fun x : M => fun i => r (e x i)
  have hf : Function.Surjective f := by
    intro z
    choose w hw using fun i => ZMod.ringHom_surjective r (z i)
    exact ⟨e.symm w, by funext i; simp [f, hw]⟩
  have he : ∀ x y, f x = f y ↔ (Submodule.Quotient.mk x : M ⧸ N) =
      Submodule.Quotient.mk y := by
    intro x y
    rw [Submodule.Quotient.eq, h, funext_iff]
    have aux (i : ι) : f x i = f y i ↔ (p : ℤ_[p])^k ∣ e (x-y) i := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      simp only [map_sub, Pi.sub_apply, sub_eq_zero]
      rfl
    simp_rw [aux]
    constructor
    · intro hx
      choose w hw using hx
      refine ⟨e.symm w, e.injective ?_⟩
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact funext fun i => (hw i).symm
    · rintro ⟨w, hw⟩ i
      rw [← hw, map_smul]
      exact ⟨e w i, rfl⟩
  let g : M ⧸ N → ι → ZMod (p^k) := Quotient.lift f (fun x y hxy => (he x y).mpr (Quotient.sound hxy))
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      induction x, y using Quotient.inductionOn₂ with
      | _ x y => exact (he x y).mp
    · intro z
      obtain ⟨w, hw⟩ := hf z
      exact ⟨Submodule.Quotient.mk w, hw⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fun, Nat.card_eq_fintype_card,
    ZMod.card, Nat.card_eq_fintype_card, pow_mul]

variable {E : Type} [AddCommGroup E] [Module ℚ_[p] E] [Module ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E]

noncomputable def dil (z : ℚ_[p]) (M : Submodule ℤ_[p] E) :=
  M.map (z • (LinearMap.id : E →ₗ[ℤ_[p]] E))

theorem memDil (z : ℚ_[p]) (M : Submodule ℤ_[p] E) (x : E) :
    x ∈ dil z M ↔ ∃ y ∈ M, z • y = x := Iff.rfl

theorem basisDil {ι : Type} [Fintype ι] (M : Submodule ℤ_[p] E)
    (b : Basis ι ℤ_[p] M) (k : ℕ) :
    let D := dil (((p : ℚ_[p])^k)⁻¹) M
    Nonempty (Basis ι ℤ_[p] D) := by
  intro D
  let z := (p : ℚ_[p])^k
  have hz : z ≠ 0 := by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let f : M →ₗ[ℤ_[p]] D :=
    (z⁻¹ • M.subtype).codRestrict D (fun x => ⟨x, x.property, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he : z⁻¹ • (x : E) = z⁻¹ • (y : E) := congrArg Subtype.val h
      exact Subtype.ext (by simpa [smul_smul, hz] using congrArg (z • ·) he)
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact ⟨b.map (LinearEquiv.ofBijective f hf)⟩

theorem rankDil {ι : Type} [Fintype ι] (M : Submodule ℤ_[p] E)
    (b : Basis ι ℤ_[p] M) (k : ℕ) :
    let D := dil (((p : ℚ_[p])^k)⁻¹) M
    Nat.log p (Nat.card (↥D ⧸ M.comap D.subtype)) = k * Fintype.card ι := by
  intro D
  let z := (p : ℚ_[p])^k
  have hz : z ≠ 0 := by exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let f : M →ₗ[ℤ_[p]] D :=
    (z⁻¹ • M.subtype).codRestrict D (fun x => ⟨x, x.property, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he : z⁻¹ • (x : E) = z⁻¹ • (y : E) := congrArg Subtype.val h
      exact Subtype.ext (by simpa [smul_smul, hz] using congrArg (z • ·) he)
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hs (y : E) : (p : ℤ_[p])^k • y = z • y := by
    rw [← IsScalarTower.algebraMap_smul ℚ_[p], map_pow, map_natCast]
  rw [freeCard (b.map (LinearEquiv.ofBijective f hf)) k, Nat.log_pow (Fact.out : p.Prime).one_lt]
  intro x
  change (x : E) ∈ M ↔ _
  constructor
  · intro hx
    exact ⟨f ⟨x, hx⟩, Subtype.ext (show (p : ℤ_[p])^k • (z⁻¹ • (x : E)) = x by
      rw [hs, smul_smul, mul_inv_cancel₀ hz, one_smul])⟩
  · rintro ⟨⟨_, y, hy, rfl⟩, rfl⟩
    change (p : ℤ_[p])^k • (z⁻¹ • y) ∈ M
    rwa [hs, smul_smul, mul_inv_cancel₀ hz, one_smul]

theorem reflections :
      let X := Fin 2 → ℚ
      let u := (Pi.single (0 : Fin 2) (1 : ℚ) : X)
      let v := (Pi.single (1 : Fin 2) (1 : ℚ) : X)
      let a := (2:ℚ)⁻¹ • (u+v)
      let b := (2:ℚ)⁻¹ • (u-v)
      a+b = u ∧ a-b = v ∧ (2:ℚ) • a = u+v ∧ (2:ℚ) • b = u-v ∧
      ∃ g h : X ≃ₗ[ℚ] X, g u = v ∧ g v = u ∧ g a = a ∧ g b = -b ∧
        h a = b ∧ h b = a ∧ h u = u ∧ h v = -v := by
  intro X u v a b
  let G : X →ₗ[ℚ] X := LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 0]
  let H : X →ₗ[ℚ] X := LinearMap.pi ![LinearMap.proj 0, -LinearMap.proj 1]
  have g0 (x : X) : G x 0 = x 1 := rfl
  have g1 (x : X) : G x 1 = x 0 := rfl
  have h0 (x : X) : H x 0 = x 0 := rfl
  have h1 (x : X) : H x 1 = -x 1 := rfl
  have gg : Function.Involutive G := by
    intro x
    ext i
    fin_cases i <;> simp [g0,g1]
  have hh : Function.Involutive H := by
    intro x
    ext i
    fin_cases i <;> simp [h0,h1]
  refine ⟨?_, ?_, ?_, ?_, LinearEquiv.ofBijective G gg.bijective, LinearEquiv.ofBijective H hh.bijective,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> norm_num [X, -map_add, -map_sub, -map_smul, g0,g1,h0,h1, a, b, u, v, Pi.single_apply, LinearEquiv.ofBijective]

theorem blocks {n : ℕ} (hn : 2 ≤ n) (p : ℕ) [Fact p.Prime] :
    ∀ (I : Type) [DecidableEq I] (f : Fin n → I) (B₀ : Fin n → Finset I)
        (other : Finset I) (T : Finset I → Prop),
      let O := Finset.univ.image f
      let J := Finset.univ.image B₀
      let D := J.biUnion (fun a => (J.erase a).biUnion (fun b => a ∩ b))
      Function.Injective f → Disjoint O other → 1 < J.card →
      (∀ i, f i ∈ B₀ i) → (∀ i j, f j ∈ B₀ i → B₀ i = B₀ j) →
      (∀ σ : Equiv.Perm (Fin n), ∃ g : Equiv.Perm I,
        (∀ j, g (f j) = f (σ j)) ∧ other.image g = other ∧
        (∀ z, z ∉ O → z ∉ other → g z = z) ∧
        (n = 2 → ∀ z ∈ other, g z = z) ∧
        (∀ i, (B₀ i).image g = B₀ (σ i))) →
      (3 ≤ n → ∀ i, (∃ z ∈ other, z ∈ B₀ i) → other ⊆ B₀ i) →
      T D → (∀ i, T (D ∪ B₀ i)) → (∀ a b, T a → T b → T (a ∪ b)) →
      (n = 2 → ∀ z ∈ other, ∀ i j, (z ∈ B₀ i ↔ z ∈ B₀ j)) ∧
      (∀ z, z ∉ O → ∀ i, z ∈ B₀ i → z ∈ D) ∧
      (∀ i, B₀ i \ D = {f i}) ∧ T (D ∪ O) ∧
      ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] (z : I → V),
      (∀ i j, z (f i) = 0 ↔ z (f j) = 0) →
      (∀ u : Finset I → V, (∀ a ∈ J, u a ∈ Submodule.span (ZMod p) (z '' (a : Set I))) →
        (∑ a ∈ J, u a) = 0 → ∀ a ∈ J, u a = 0) →
      (∀ i, z (f i) = 0) ∨ LinearIndependent (ZMod p) (z ∘ f) := by
  classical
  intro I _ f B other T O J D hf hd hj hm he hp ho ht hu hc
  have move (i j : Fin n) (z : I) (hz : z ∉ O) (hi : z ∈ B i) : z ∈ B j := by
    obtain ⟨g, _, _, fixed, two, perm⟩ := hp (Equiv.swap i j)
    have aux : g z ∈ B j := by
      simpa [perm] using (Finset.mem_image_of_mem g hi)
    by_cases h : z ∈ other
    · by_cases h2 : n = 2
      · rwa [two h2 z h] at aux
      obtain ⟨g', _, stable, _, _, pe⟩ := hp (Equiv.swap i j)
      have hm' : g' z ∈ other := stable ▸ Finset.mem_image_of_mem g' h
      exact ho (by omega) j ⟨g' z, hm', by simpa [pe] using Finset.mem_image_of_mem g' hi⟩ h
    · rwa [fixed z hz h] at aux
  have inj : Function.Injective B := by
    intro i j hij
    by_contra ne
    have all (k : Fin n) : B k = B i := by
      by_cases eq : k = i
      · rw [eq]
      obtain ⟨g, _, _, _, _, perm⟩ := hp (Equiv.swap j k)
      have h := congrArg (fun s : Finset I => s.image g) hij
      simpa [perm, Equiv.swap_apply_of_ne_of_ne ne (Ne.symm eq)] using h.symm
    have sub : J ⊆ {B i} := by
      intro s hs
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_singleton.mpr (all k)
    exact (not_le.mpr hj) (by simpa using Finset.card_le_card sub)
  have bj (i) : B i ∈ J := Finset.mem_image_of_mem B (Finset.mem_univ i)
  have outside (z) (hz : z ∉ O) (i) (hi : z ∈ B i) : z ∈ D := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hji⟩ := exists_ne i
    exact Finset.mem_biUnion.mpr ⟨_, bj i, Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_erase.mpr ⟨inj.ne hji, bj j⟩, Finset.mem_inter.mpr ⟨hi, move i j z hz hi⟩⟩⟩
  have diff (i) : B i \ D = {f i} := by
    ext z
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h⟩
      have hz : z ∈ O := by_contra fun hz => h (outside z hz i hi)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact congrArg f (inj (he i j hi)).symm
    · rintro rfl
      refine ⟨hm i, fun h => ?_⟩
      obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ne, hmem⟩ := Finset.mem_erase.mp ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ne ((he k i (Finset.mem_inter.mp h).2).trans (he j i (Finset.mem_inter.mp h).1).symm)
  refine ⟨fun _ z hz i j => ?_, outside, diff, ?_, ?_⟩
  · have h : z ∉ O := fun h => Finset.disjoint_left.mp hd h hz
    exact ⟨move i j z h, move j i z h⟩
  · suffices ∀ s : Finset (Fin n), T (D ∪ s.image f) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ht
    | @insert i s _ ih =>
      have eq : D ∪ (insert i s).image f = D ∪ B i ∪ (D ∪ s.image f) := by
        rw [Finset.image_insert, ← Finset.singleton_union, ← diff]
        grind
      rw [eq]
      exact hc _ _ (hu i) ih
  · intro V _ _ z hz hi
    by_cases h : ∀ i, z (f i) = 0
    · exact Or.inl h
    right
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    let u : Finset I → V := Function.extend B (fun j => c j • z (f j)) 0
    have ub (j) : u (B j) = c j • z (f j) := inj.extend_apply _ _ _
    have us : ∑ a ∈ J, u a = 0 := by
      unfold J
      rw [Finset.sum_image inj.injOn]
      simpa only [ub, Function.comp_apply] using hsum
    have mem : ∀ a ∈ J, u a ∈ Submodule.span (ZMod p) (z '' (a : Set I)) := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      rw [ub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hm j, rfl⟩)
    have zero := hi u mem us _ (bj i)
    rw [ub, smul_eq_zero] at zero
    exact zero.resolve_right fun hi => h fun j => (hz i j).mp hi

open MeasureTheory

noncomputable def count (p : ℕ) (s t : ℝ) := Nat.card {j : ℕ // (p : ℝ)^j*t < s}

theorem threshold {s t : ℝ} (ht : 0 < t) (j : ℕ) :
    j < count p s t ↔ (p : ℝ)^j*t < s := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ex : ∃ m : ℕ, s ≤ (p : ℝ)^m*t := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (s/t) hp
    exact ⟨m, ((div_lt_iff₀ ht).mp hm).le⟩
  have h (i : ℕ) : i < Nat.find ex ↔ (p : ℝ)^i*t < s := by
    constructor
    · exact fun h => lt_of_not_ge (Nat.find_min ex h)
    · intro hi
      by_contra! hn
      exact hi.not_ge ((Nat.find_spec ex).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp.le hn) ht.le))
  have eq : {i : ℕ | (p : ℝ)^i*t < s} = Set.Iio (Nat.find ex) :=
    Set.ext fun i => (h i).symm
  change j < Nat.card (↥{i : ℕ | (p : ℝ)^i*t < s}) ↔ _
  rw [eq, Nat.card_eq_fintype_card, Fintype.card_Iio, Nat.card_Iio]
  exact h j

theorem integralCount (p : ℕ) [Fact p.Prime] :
    (1 - 1/(p : ℝ)) * (∫ t in Set.Ioi (0 : ℝ), (count p 1 t : ℝ)) = 1 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let r := 1 / (p : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_self zero_lt_one hp)
  let F := fun j : ℕ => (Set.Ioo 0 (r^j)).indicator (fun _ => (1 : ℝ))
  have int (j : ℕ) : Integrable (F j) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const measure_Ioo_lt_top.ne
  have val (j : ℕ) : (∫ t, F j t) = r^j := by
    simp [F, Real.volume_real_Ioo, (pow_pos hr j).le]
  have geom := hasSum_geometric_of_lt_one hr.le hr1
  have sn : Summable (fun j => ∫ t, ‖F j t‖) := by
    have pos (j : ℕ) (t : ℝ) : 0 ≤ F j t :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pos _ _), val] using
      (show Summable (fun j => r^j) from geom.summable)
  have eq : (Set.Ioi (0 : ℝ)).indicator (fun t => (count p 1 t : ℝ)) =
      fun t => ∑' j, F j t := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      have iff (j : ℕ) : t ∈ Set.Ioo 0 (r^j) ↔ j < count p 1 t := by
        rw [threshold ht, Set.mem_Ioo, and_iff_right ht]
        unfold r
        rw [div_pow, one_pow, lt_div_iff₀ (by positivity), mul_comm]
      rw [tsum_eq_sum (s := Finset.range (count p 1 t)) (fun j hj =>
        Set.indicator_of_notMem (mt (iff j).mp (mt Finset.mem_range.mpr hj)) _)]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j hj =>
        Set.indicator_of_mem ((iff j).mpr (Finset.mem_range.mp hj)) _)]
      simp
    · simp [F, Set.indicator, ht]
  rw [← integral_indicator measurableSet_Ioi, eq, ← integral_tsum_of_summable_integral_norm int sn]
  simp_rw [val]
  rw [geom.tsum_eq]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hr1.ne')

theorem fullBasis {n : ℕ} (M : Submodule ℤ_[p] (Fin n → ℚ_[p]))
    (fg : M.FG) (h : ∀ i, (2 : ℚ_[p]) • (Pi.single i 1 : Fin n → ℚ_[p]) ∈ M) :
    Nonempty (Basis (Fin n) ℤ_[p] M) := by
  have lat := Submodule.IsLattice.of_fg ℚ_[p] fg
  have top : Submodule.span ℚ_[p] (M : Set (Fin n → ℚ_[p])) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ_[p] (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := Submodule.smul_mem (Submodule.span ℚ_[p] (M : Set (Fin n → ℚ_[p])))
      (2 : ℚ_[p])⁻¹ (Submodule.subset_span (h i))
    simpa [smul_smul, Pi.basisFun_apply] using hi
  have dim := Submodule.IsLattice.finrank_span_eq_finrank ℚ_[p] M
  rw [top, finrank_top, finrank_pi, Fintype.card_fin] at dim
  obtain ⟨b, _⟩ := Submodule.IsLattice.exists_basis_linearIndependent ℚ_[p] M
  exact ⟨b.reindex (finCongr dim.symm)⟩

theorem hqOne {n : ℕ} (M : Submodule ℤ_[p] E) (b : Basis (Fin n) ℤ_[p] M) :
    (1 - 1/(p : ℝ)) * (∫ t in Set.Ioi (0 : ℝ),
      ((Nat.log p (Nat.card (↥(dil (((p : ℚ_[p])^count p 1 t)⁻¹) M) ⧸
        M.comap (dil (((p : ℚ_[p])^count p 1 t)⁻¹) M).subtype))) : ℝ)) = n := by
  have eq (j : ℕ) : Nat.log p (Nat.card (↥(dil (((p : ℚ_[p])^j)⁻¹) M) ⧸
        M.comap (dil (((p : ℚ_[p])^j)⁻¹) M).subtype)) = j * n := by
    simpa only [Fintype.card_fin] using rankDil M b j
  simp_rw [eq, Nat.cast_mul]
  rw [integral_mul_const, ← mul_assoc, integralCount, one_mul]

noncomputable def step (j : ℕ) (M : Submodule ℤ_[p] E) := dil (((p : ℚ_[p])^j)⁻¹) M

theorem stepMem (j : ℕ) (M : Submodule ℤ_[p] E) (x : E) :
    x ∈ step j M ↔ (p : ℚ_[p])^j • x ∈ M := by
  have hz : (p : ℚ_[p])^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (p : ℚ_[p])^j • (((p : ℚ_[p])^j)⁻¹ • y) ∈ M
    simpa [smul_smul, hz] using hy
  · intro h
    exact ⟨_, h, inv_smul_smul₀ hz x⟩

theorem pMem {M : Submodule ℤ_[p] E} {x : E} (hx : x ∈ M) : (p : ℚ_[p]) • x ∈ M := by
  simpa only [← IsScalarTower.algebraMap_smul ℚ_[p] (p : ℤ_[p]), map_natCast] using
    M.smul_mem (p : ℤ_[p]) hx

theorem steps {i j : ℕ} {M N : Submodule ℤ_[p] E} (h : i ≤ j) (le : M ≤ N) :
    step i M ≤ step j N := by
  intro x hx
  rw [stepMem] at hx ⊢
  induction j, h using Nat.le_induction with
  | base => exact le hx
  | succ j _ ih => rw [pow_succ', mul_smul]; exact pMem ih

theorem stepSup (i : ℕ) (M N : Submodule ℤ_[p] E) :
    step i M ⊔ step i N = step i (M ⊔ N) := (Submodule.map_sup _ _ _).symm

theorem stepZero (M : Submodule ℤ_[p] E) : step 0 M = M := by
  ext x
  simp [stepMem]
theorem countMono {x y t : ℝ} (ht : 0 < t) (h : x ≤ y) : count p x t ≤ count p y t := by
  by_contra! hn
  exact (lt_irrefl (count p y t)) ((threshold ht _).mpr (((threshold ht _).mp hn).trans_le h))

theorem absorb {M N : Submodule ℤ_[p] E} (mn : N ≤ M)
    (rev : M ≤ step 1 N) (odd : p ≠ 2 → M = N)
    {x y t : ℝ} (ht : 0 < t) :
    let d : ℝ := if p = 2 then 2 else 1
    step (count p (max x (y/d)) t) M ⊔ step (count p (max x y) t) N =
      step (count p x t) M ⊔ step (count p y t) N := by
  intro d
  refine le_antisymm (sup_le ?_ ?_) (sup_le_sup (steps (countMono ht (le_max_left _ _)) le_rfl)
    (steps (countMono ht (le_max_right _ _)) le_rfl))
  · rcases le_total (y/d) x with h|h
    · rw [max_eq_left h]; exact le_sup_left
    rw [max_eq_right h]
    by_cases hp : p = 2
    · by_cases h0 : count p (y/d) t = 0
      · rw [h0]; exact (steps (Nat.zero_le _) le_rfl).trans le_sup_left
      apply le_sup_of_le_right
      have hlt : count p (y/d) t < count p y t := by
        apply (threshold ht _).mpr
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have h' := (threshold (p := p) (s := y/d) ht k).mp (by omega)
        rw [hk, pow_succ']
        simp only [d, hp, ite_true, Nat.cast_ofNat] at h' ⊢
        linarith
      refine le_trans ?_ (steps (Nat.succ_le_of_lt hlt) le_rfl)
      intro z hz
      rw [stepMem, pow_succ', mul_smul]
      have h' := rev ((stepMem _ _ _).mp hz)
      simpa only [stepMem, pow_one] using h'
    · simp only [d, hp, ite_false, div_one, odd hp]
      exact le_sup_right
  · rcases le_total x y with h|h
    · rw [max_eq_right h]; exact le_sup_right
    rw [max_eq_left h]
    exact (steps le_rfl mn).trans le_sup_left

theorem optimum {M N : Submodule ℤ_[p] E} (mn : N ≤ M)
    (rev : M ≤ step 1 N) (odd : p ≠ 2 → M = N)
    {x y r s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y)
    (hr : 0 < r) (hs : 0 < s)
    (opt : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (∀ t, 0 < t → step (count p u t) M ⊔ step (count p v t) N =
        step (count p x t) M ⊔ step (count p y t) N) → r*u+s*v ≤ r*x+s*y) :
    0 < x ∧ x ≤ y ∧ y ≤ (if p = 2 then 2 else 1 : ℝ)*x := by
  let d : ℝ := if p = 2 then 2 else 1
  have hd : 0 < d := by unfold d; split <;> norm_num
  have h := opt (max x (y/d)) (max x y) (hx.trans (le_max_left _ _))
    (hy.trans (le_max_right _ _)) (fun _ ht => absorb mn rev odd ht)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left x (y/d)) hr.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right x y) hs.le
  have xy : x ≤ y := (le_max_left x y).trans (le_of_mul_le_mul_left (by linarith) hs)
  have yx : y ≤ d*x := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (le_max_right x (y/d)).trans (le_of_mul_le_mul_left (by linarith) hr)
  exact ⟨lt_of_le_of_ne hx (fun he => by rw [← he, mul_zero] at yx; linarith), xy, yx⟩

omit [Module ℚ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] in
theorem productSplit {M P : Submodule ℤ_[p] E} (h : P ≤ M)
    (V : Type) [AddCommGroup V] [Module ℤ_[p] V] (X : Submodule ℤ_[p] (E × V))
    (hx : ∀ z ∈ X, z.1 ∈ P) :
    X ⊔ M.prod ⊥ = M.prod (X.map (LinearMap.snd ℤ_[p] E V)) := by
  apply le_antisymm
  · refine sup_le (fun z hz => ⟨h (hx z hz), z, hz, rfl⟩) ?_
    exact Submodule.prod_mono le_rfl bot_le
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨⟨c,d⟩, hcd, he⟩ := hb
    change d = b at he
    subst d
    exact Submodule.mem_sup.mpr ⟨(c,b), hcd, (a-c,0),
      ⟨M.sub_mem ha (h (hx _ hcd)), Submodule.zero_mem _⟩, by ext <;> simp⟩

theorem timesTwo {M N : Submodule ℤ_[p] E} (h : M ≤ N)
    (h2 : ∀ x ∈ N, (2 : ℚ_[p]) • x ∈ M) :
    N ≤ step 1 M ∧ (p ≠ 2 → M = N) := by
  have odd (hp : p ≠ 2) : M = N := by
    refine le_antisymm h (fun x hx => ?_)
    have hu : IsUnit (2 : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff]
      change ‖((2 : ℤ_[p]) : ℚ_[p])‖ = 1
      have cp := (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp
      change ‖algebraMap ℤ_[p] ℚ_[p] 2‖ = 1
      rw [map_ofNat]
      simpa using (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr cp
    obtain ⟨u, hu⟩ := hu
    have hm : (u : ℤ_[p]) • x ∈ M := by
      rw [hu, ← IsScalarTower.algebraMap_smul ℚ_[p], map_ofNat]
      exact h2 x hx
    simpa [smul_smul] using M.smul_mem (↑u⁻¹ : ℤ_[p]) hm
  refine ⟨fun x hx => ?_, odd⟩
  rw [stepMem, pow_one]
  by_cases hp : p = 2
  · simpa only [hp, Nat.cast_ofNat] using h2 x hx
  · rw [odd hp]; exact pMem hx

theorem small {M N P : Submodule ℤ_[p] E} (h : P ≤ step 2 (M ⊔ N))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      P ≤ step (count p x t) M ⊔ step (count p y t) N := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨min x y / ((p : ℝ)+1), by positivity, fun t ht hle => ?_⟩
  have lt := (le_div_iff₀ (by positivity : (0 : ℝ) < p+1)).mp hle
  rw [le_min_iff] at lt
  rw [← stepSup] at h
  exact h.trans (sup_le_sup (steps ((threshold ht 1).mpr (by rw [pow_one]; nlinarith)) le_rfl)
    (steps ((threshold ht 1).mpr (by rw [pow_one]; nlinarith)) le_rfl))
theorem tick {a : ℝ} (ha : 0 < a) (j : ℕ) :
    count p a (a/(p : ℝ)^j) = j := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have eq (i : ℕ) : i < count p a (a/(p : ℝ)^j) ↔ i < j := by
    rw [threshold (by positivity), ← mul_div_assoc, div_lt_iff₀ (by positivity),
      mul_comm _ a, mul_lt_mul_iff_right₀ ha, pow_lt_pow_iff_right₀ hp]
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl j) ((eq j).mp h))
    (le_of_not_gt fun h => (lt_irrefl _) ((eq _).mpr h))

noncomputable def rk (M N : Submodule ℤ_[p] E) :=
  Nat.log p (Nat.card (↥M ⧸ N.comap M.subtype))

theorem scoreOne {n : ℕ} (M : Submodule ℤ_[p] E) (b : Basis (Fin n) ℤ_[p] M)
    (other : Bool) (K : Submodule ℤ_[p] E)
    (hK : K = dil (p : ℚ_[p]) M ⊔ (if other then M else ⊥)) :
    rk (M ⊔ K) K = if other then 0 else n := by
  have le : dil (p : ℚ_[p]) M ≤ M := by
    rintro _ ⟨y, hy, rfl⟩
    exact pMem hy
  subst K
  cases other
  · simp only [Bool.false_eq_true, ite_false, sup_bot_eq, sup_eq_left.mpr le]
    unfold rk
    rw [freeCard b 1, Nat.log_pow (Fact.out : p.Prime).one_lt, one_mul, Fintype.card_fin]
    intro x
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨⟨y,hy⟩, Subtype.ext ?_⟩
      change (p : ℤ_[p])^1 • y = (x : E)
      rw [pow_one, ← IsScalarTower.algebraMap_smul ℚ_[p], map_natCast]
      exact he
    · rintro ⟨y, rfl⟩
      refine ⟨y, y.property, ?_⟩
      change (p : ℚ_[p]) • (y : E) = (p : ℤ_[p])^1 • (y : E)
      rw [pow_one, ← IsScalarTower.algebraMap_smul ℚ_[p] (p : ℤ_[p]), map_natCast]
  · simp only [ite_true, sup_eq_right.mpr le, sup_idem]
    unfold rk
    rw [freeCard b 0, Nat.log_pow (Fact.out : p.Prime).one_lt, zero_mul]
    intro x
    exact iff_of_true x.property ⟨x, by simp⟩

theorem noSeries {n : ℕ} (hn : 2 ≤ n) {c a : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1/(n : ℝ)) (ha : 0 < a) (other : Bool)
    (p : ℕ) [Fact p.Prime] :
    ¬ HasSum (fun j : ℕ => (1 - 1/(p:ℝ)) * (a / (p:ℝ)^j) *
      ((if other then 0 else n : ℕ) : ℝ)) (c*n*a) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlt : 1/(p : ℝ) < 1 := div_lt_self zero_lt_one hp
  have hs := (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left
    ((1-1/(p:ℝ))*a*((if other then 0 else n : ℕ) : ℝ))
  intro h
  have eq : c*n*a = a * ((if other then 0 else n : ℕ) : ℝ) := by
    refine (h.unique (hs.congr_fun (fun j => ?_))).trans ?_
    · rw [div_pow, one_pow]; ring
    · have hne := sub_ne_zero.mpr hlt.ne'
      field_simp
  cases other
  · have clt := hc'.trans_lt (div_lt_self zero_lt_one hn')
    simp only [Bool.false_eq_true, ite_false] at eq
    nlinarith [mul_lt_mul_of_pos_right clt (show 0 < (n:ℝ)*a by positivity)]
  · simp only [ite_true, Nat.cast_zero, mul_zero] at eq
    exact (by positivity : 0 < c*n*a).ne' eq

end Axis90

open Axis90

set_option maxHeartbeats 1600000 in
theorem Conjectures.EdgePublic.HcAxisBlocksAndOddResidueCharacteristic : (by
  classical
  exact (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (C : Bool), 2 ≤ n →
    let E := Fin n → ℚ_[p]
    let e := fun i : Fin n => (Pi.single i (1 : ℚ_[p]) : E)
    let Z := Submodule.span ℤ_[p] (Set.range e)
    let ax := fun i => if C then (2 : ℚ_[p]) • e i else e i
    let A := Submodule.span ℤ_[p] (Set.range ax)
    let B := Submodule.span ℤ_[p]
      {v : E | ∃ i j, i ≠ j ∧ (v = e i - e j ∨ v = e i + e j)}
    let Q := A ⊔ B
    let P := if C then Z else Z ⊔ Submodule.span ℤ_[p]
      ({(2 : ℚ_[p])⁻¹ • ∑ i, e i} : Set E)
    let k := fun (s t : ℝ) => Nat.card {b : ℕ // (p : ℝ)^b*t < s}
    let dil := fun (z : ℚ_[p]) (M : Submodule ℤ_[p] E) =>
      M.map (z • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let L := fun (x y t : ℝ) =>
      dil (((p : ℚ_[p])^k (if C then y else x) t)⁻¹) A ⊔
      dil (((p : ℚ_[p])^k (if C then x else y) t)⁻¹) B
    let rank := fun (M N : Submodule ℤ_[p] E) =>
      Nat.log p (Nat.card (↥M ⧸ (N.comap M.subtype)))
    let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi 0)
    let HQ := fun (x y : ℝ) => (1-1/(p:ℝ)) *
      MeasureTheory.integral μ (fun t => (rank (L x y t) Q : ℝ))
    let mass := fun (x y : ℝ) =>
      n*(if C then y else x) + (n:ℝ)*(n-1 : ℕ)*(if C then x else y)
    let d : ℝ := if p = 2 then 2 else 1
    (n = 2 →
      let X := Fin 2 → ℚ
      let u := (Pi.single (0 : Fin 2) (1 : ℚ) : X)
      let v := (Pi.single (1 : Fin 2) (1 : ℚ) : X)
      let a := (2:ℚ)⁻¹ • (u+v)
      let b := (2:ℚ)⁻¹ • (u-v)
      a+b = u ∧ a-b = v ∧ (2:ℚ) • a = u+v ∧ (2:ℚ) • b = u-v ∧
      ∃ g h : X ≃ₗ[ℚ] X, g u = v ∧ g v = u ∧ g a = a ∧ g b = -b ∧
        h a = b ∧ h b = a ∧ h u = u ∧ h v = -v) ∧
    (∀ (I : Type) [DecidableEq I] (f : Fin n → I) (B₀ : Fin n → Finset I)
        (other : Finset I) (T : Finset I → Prop),
      let O := Finset.univ.image f
      let J := Finset.univ.image B₀
      let D := J.biUnion (fun a => (J.erase a).biUnion (fun b => a ∩ b))
      Function.Injective f → Disjoint O other → 1 < J.card →
      (∀ i, f i ∈ B₀ i) → (∀ i j, f j ∈ B₀ i → B₀ i = B₀ j) →
      (∀ σ : Equiv.Perm (Fin n), ∃ g : Equiv.Perm I,
        (∀ j, g (f j) = f (σ j)) ∧ other.image g = other ∧
        (∀ z, z ∉ O → z ∉ other → g z = z) ∧
        (n = 2 → ∀ z ∈ other, g z = z) ∧
        (∀ i, (B₀ i).image g = B₀ (σ i))) →
      (3 ≤ n → ∀ i, (∃ z ∈ other, z ∈ B₀ i) → other ⊆ B₀ i) →
      T D → (∀ i, T (D ∪ B₀ i)) → (∀ a b, T a → T b → T (a ∪ b)) →
      (n = 2 → ∀ z ∈ other, ∀ i j, (z ∈ B₀ i ↔ z ∈ B₀ j)) ∧
      (∀ z, z ∉ O → ∀ i, z ∈ B₀ i → z ∈ D) ∧
      (∀ i, B₀ i \ D = {f i}) ∧ T (D ∪ O) ∧
      ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] (z : I → V),
      (∀ i j, z (f i) = 0 ↔ z (f j) = 0) →
      (∀ u : Finset I → V, (∀ a ∈ J, u a ∈ Submodule.span (ZMod p) (z '' (a : Set I))) →
        (∑ a ∈ J, u a) = 0 → ∀ a ∈ J, u a = 0) →
      (∀ i, z (f i) = 0) ∨ LinearIndependent (ZMod p) (z ∘ f)) ∧
    ∀ (x y c : ℝ) (H : ℝ → ℝ → ℝ),
      0 ≤ x → 0 ≤ y → 0 < x+y → 0 < c →
      (∀ u v, 0 ≤ u → 0 ≤ v → c*mass u v ≤ HQ u v) →
      (∀ u v, 0 ≤ u → 0 ≤ v →
        c*(mass u v - mass x y) ≤ H u v - H x y) →
      (∀ u v, 0 ≤ u → 0 ≤ v →
        (∀ t, 0 < t → L u v t = L x y t) → H u v = H x y) →
      let a := if C then y else x
      let b := if C then x else y
      let τ := fun j : ℕ => a / (p:ℝ)^j
      let col := fun j : ℕ => dil (((p : ℚ_[p])^j)⁻¹) A
      let base := fun (other : Bool) (j : ℕ) =>
        if other && decide (b = (p:ℝ)^k b (τ j) * τ j) then
          dil (((p : ℚ_[p])^k b (τ j))⁻¹) B else ⊥
      let lo := fun other j => dil (p : ℚ_[p]) (L x y (τ j)) ⊔ base other j
      let hi := fun other j => dil (p : ℚ_[p]) (L x y (τ j) ⊔ P) ⊔ base other j
      let score := fun (K : ℕ → Submodule ℤ_[p] E) j => rank (col j ⊔ K j) (K j)
      0 < x ∧ x ≤ y ∧ y ≤ d*x ∧ HQ 1 1 = (n:ℝ) ∧ c ≤ 1/(n:ℝ) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → P ≤ L x y t ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℤ_[p] V] (X : Submodule ℤ_[p] (E × V)),
        (∀ z ∈ X, z.1 ∈ P) →
        X ⊔ (L x y t).prod ⊥ = (L x y t).prod (X.map (LinearMap.snd ℤ_[p] E V))) ∧
      (p ≠ 2 → ∀ (other : Bool) (K : ℕ → Submodule ℤ_[p] E),
       (∀ j, lo other j ≤ K j ∧ K j ≤ hi other j) →
       (∀ j, score K j = if other then 0 else n) ∧
       ¬ HasSum (fun j => (1 - 1/(p:ℝ)) * τ j * (score K j:ℝ)) (c*n*a)))) := by
  classical
  intro p hp n C hn E e Z ax A B Q P k dil L rank μ HQ mass d
  refine ⟨fun _ => reflections, blocks hn p, ?_⟩
  intro x y c H hx hy hxy hc upper lower stable a b τ col base lo hi score
  have ez (i) : e i ∈ Z := Submodule.subset_span ⟨i,rfl⟩
  have ea (i) : ax i ∈ A := Submodule.subset_span ⟨i,rfl⟩
  have bz : B ≤ Z := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,j,_,rfl|rfl⟩
    · exact Z.sub_mem (ez i) (ez j)
    · exact Z.add_mem (ez i) (ez j)
  have eb (i) : (2 : ℚ_[p]) • e i ∈ B := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    have h₁ : e i - e j ∈ B := Submodule.subset_span ⟨i,j,hj.symm,Or.inl rfl⟩
    have h₂ : e i + e j ∈ B := Submodule.subset_span ⟨i,j,hj.symm,Or.inr rfl⟩
    rw [two_smul, show e i + e i = e i - e j + (e i + e j) by abel]
    exact B.add_mem h₁ h₂
  have twice (M : Submodule ℤ_[p] E) (h : ∀ i, (2 : ℚ_[p]) • e i ∈ M) :
      ∀ z ∈ Z, (2 : ℚ_[p]) • z ∈ M := by
    change Z ≤ M.comap ((2 : ℚ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have az : A ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold ax
    split
    · exact bz (eb i)
    · exact ez i
  have ac (h : C = true) : A ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ax i ∈ B
    simpa only [ax,h,ite_true] using eb i
  have af (h : C = false) : A = Z := by simp [A,ax,h,Z]
  have ea2 (i) : (2 : ℚ_[p]) • e i ∈ A := by
    rcases (show C = false ∨ C = true by cases C <;> simp) with h|h
    · rw [af h]; exact bz (eb i)
    · simpa only [ax,h,ite_true] using ea i
  obtain ⟨b1,bo⟩ := timesTwo bz (twice B eb)
  obtain ⟨a1,ao⟩ := timesTwo az (twice A ea2)
  have qz : Q ≤ Z := sup_le az bz
  have bq : B ≤ Q := le_sup_right
  have fg : Z.FG := Submodule.fg_span (Set.finite_range e)
  obtain ⟨basis⟩ := fullBasis Q (fg.of_le qz) (fun i => bq (eb i))
  have hq : HQ 1 1 = (n : ℝ) := by
    have eq (t : ℝ) : L 1 1 t = step (count p 1 t) Q := by
      simp only [L, ite_self]
      exact stepSup _ A B
    unfold HQ
    simp_rw [eq]
    exact hqOne Q basis
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (↑(n-1) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have bound : c ≤ 1/(n:ℝ) := by
    have h := upper 1 1 zero_le_one zero_le_one
    rw [hq, show mass 1 1 = (n:ℝ)*n by
      simp only [mass, ite_self, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring] at h
    rw [le_div_iff₀ (by linarith : 0 < (n:ℝ))]
    apply le_of_mul_le_mul_right _ (by linarith : 0 < (n:ℝ))
    linarith
  have opt (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hl : ∀ t, 0 < t → L u v t = L x y t) : mass u v ≤ mass x y := by
    have h := lower u v hu hv
    rw [stable u v hu hv hl, sub_self] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hc)
  have res : 0 < x ∧ x ≤ y ∧ y ≤ d*x := by
    rcases (show C = false ∨ C = true by cases C <;> simp) with h|h
    · apply optimum (M := Z) (N := B) (r := n) (s := (n:ℝ)*(n-1:ℕ)) bz b1 (fun ho => (bo ho).symm)
        hx hy hxy (by positivity) (by positivity)
      intro u v hu hv hl
      have hl' : ∀ t, 0 < t → L u v t = L x y t := by
        intro t ht
        simp only [L,h,Bool.false_eq_true,ite_false,af h]
        exact hl t ht
      simpa only [mass,h,Bool.false_eq_true,ite_false] using opt u v hu hv hl'
    · apply optimum (M := B) (N := A) (r := (n:ℝ)*(n-1:ℕ)) (s := n) (ac h)
        (bz.trans a1) (fun ho => (bo ho).trans (ao ho).symm) hx hy hxy
        (by positivity) (by positivity)
      intro u v hu hv hl
      have hl' : ∀ t, 0 < t → L u v t = L x y t := by
        intro t ht
        simp only [L,h,ite_true]
        rw [sup_comm, sup_comm (dil _ A) (dil _ B)]
        exact hl t ht
      simpa only [mass,h,ite_true, add_comm] using opt u v hu hv hl'
  obtain ⟨xp,xy,yx⟩ := res
  have yp := xp.trans_le xy
  have ha : 0 < a := by unfold a; split <;> assumption
  have hb : 0 < b := by unfold b; split <;> assumption
  have p2 : ∀ z ∈ P, (2 : ℚ_[p]) • z ∈ Z := by
    change P ≤ Z.comap ((2 : ℚ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    have hZ : Z ≤ Z.comap ((2 : ℚ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E)) :=
      twice Z (fun i => bz (eb i))
    unfold P
    split
    · exact hZ
    refine sup_le hZ (Submodule.span_le.mpr ?_)
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change (2 : ℚ_[p]) • ((2 : ℚ_[p])⁻¹ • ∑ i, e i) ∈ Z
    rw [smul_inv_smul₀ (by norm_num : (2 : ℚ_[p]) ≠ 0)]
    exact Z.sum_mem (fun i _ => ez i)
  have zp : Z ≤ P := by unfold P; split; exact le_rfl; exact le_sup_left
  obtain ⟨p1,po⟩ := timesTwo zp p2
  have pq : P ≤ step 2 Q := by
    intro z hz
    have hz' := b1 ((stepMem _ _ _).mp (p1 hz))
    rw [stepMem] at hz' ⊢
    rw [pow_two, mul_smul]
    simp only [pow_one] at hz'
    exact bq hz'
  refine ⟨xp,xy,yx,hq,bound,?_,?_⟩
  · obtain ⟨δ,hd,hδ⟩ := small (M := A) (N := B) pq ha hb
    exact ⟨δ,hd,fun t ht le => ⟨hδ t ht le, productSplit (hδ t ht le)⟩⟩
  · intro odd other K hK
    have eq : y = x := le_antisymm (by simpa [d,odd] using yx) xy
    have ab : b = a := by simp [a,b,eq]
    have ba : B = A := (bo odd).trans (ao odd).symm
    have pa : P = A := (po odd).symm.trans (ao odd).symm
    have ll (j) : L x y (τ j) = col j := by
      change step (count p a (τ j)) A ⊔ step (count p b (τ j)) B = step j A
      rw [ab, ba, sup_idem]
      unfold τ
      rw [tick ha]
    have bb (j) : base other j = if other then col j else ⊥ := by
      have hkj : k b (τ j) = j := by rw [ab]; exact tick ha j
      have hbj : b = (p:ℝ)^j * τ j := by
        rw [ab]
        unfold τ
        exact (mul_div_cancel₀ a (pow_ne_zero j (Nat.cast_ne_zero.mpr hp.out.ne_zero))).symm
      simp only [base,hkj,hbj.symm,decide_true,Bool.and_true,ba,col]
    have sc (j) : score K j = if other then 0 else n := by
      have le : P ≤ col j := by
        rw [pa]
        exact (stepZero A).symm.le.trans (steps (Nat.zero_le j) le_rfl)
      have hk := hK j
      simp only [lo,hi,ll,bb,sup_eq_left.mpr le] at hk
      obtain ⟨bA⟩ := fullBasis A (fg.of_le az) ea2
      obtain ⟨bj⟩ := basisDil A bA j
      exact scoreOne (col j) bj other (K j) (le_antisymm hk.2 hk.1)
    refine ⟨sc, ?_⟩
    simp_rw [sc]
    exact noSeries hn hc bound ha other p
