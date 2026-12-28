import Mathlib

namespace EH32
noncomputable section
open PowerSeries
variable {k : Type} [Field k]

def ld (u : (PowerSeries k)ˣ) : (PowerSeries k) := derivative (u : (PowerSeries k)) * (↑u⁻¹ : (PowerSeries k))

lemma ld_mul (u v : (PowerSeries k)ˣ) : ld (u*v) = ld u + ld v := by
  simp only [ld, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  calc
    _ = derivative (u : (PowerSeries k)) * (↑u⁻¹ : (PowerSeries k)) * ((v : (PowerSeries k)) * ↑v⁻¹) +
        derivative (v : (PowerSeries k)) * (↑v⁻¹ : (PowerSeries k)) * ((u : (PowerSeries k)) * ↑u⁻¹) := by ring
    _ = _ := by simp

def freq (d : ℕ) : (PowerSeries k)ˣ →* Multiplicative k where
  toFun u := Multiplicative.ofAdd (coeff d (ld u))
  map_one' := by simp [ld]
  map_mul' u v := by simp [ld_mul]

lemma layer (u v : (PowerSeries k)ˣ) (d : ℕ)
    (h : ∀ i, i < d+2 → coeff i (u : (PowerSeries k)) = coeff i (v : (PowerSeries k))) :
    freq d u = freq d v := by
  have h₁ : (X : (PowerSeries k))^(d+1) ∣ (u : (PowerSeries k)) - v := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, h i (by omega), sub_self]
  have h₂ : (X : (PowerSeries k))^(d+1) ∣ derivative (u : (PowerSeries k)) - derivative (v : (PowerSeries k)) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, coeff_derivative, coeff_derivative, h (i+1) (by omega), sub_self]
  have h₃ : (X : (PowerSeries k))^(d+1) ∣ (↑v⁻¹ : (PowerSeries k)) - ↑u⁻¹ := by
    convert dvd_mul_of_dvd_left h₁ ((↑v⁻¹ : (PowerSeries k)) * ↑u⁻¹) using 1
    rw [sub_mul, mul_left_comm (u : (PowerSeries k)), ← mul_assoc (v : (PowerSeries k))]
    simp
  have h₄ : (X : (PowerSeries k))^(d+1) ∣ ld u - ld v := by
    convert dvd_sub (dvd_mul_of_dvd_left h₂ (↑u⁻¹ : (PowerSeries k)))
      (dvd_mul_of_dvd_right h₃ (derivative (v : (PowerSeries k)))) using 1
    unfold ld
    ring
  have he := X_pow_dvd_iff.mp h₄ d (by omega)
  rw [map_sub, sub_eq_zero] at he
  exact congrArg Multiplicative.ofAdd he

lemma test (p : ℕ) [CharP k p] (n : ℕ) :
    ∃ u : (PowerSeries k)ˣ, (u : (PowerSeries k)) = 1 + X^(p*n+1) ∧ freq (p*n) u = Multiplicative.ofAdd 1 ∧
      ∀ i < p*n, freq i u = 1 := by
  obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (1 + (X : (PowerSeries k))^(p*n+1))) by simp)
  have hd : ld u = X^(p*n) * (↑u⁻¹ : (PowerSeries k)) := by
    unfold ld
    rw [hu, map_add, Derivation.leibniz_pow, derivative_X]
    have hp : (p : PowerSeries k) = 0 := by rw [← map_natCast (C (R := k)), CharP.cast_eq_zero k p, map_zero]
    simp [smul_eq_mul, nsmul_eq_mul, hp]
  have hc := congrArg (constantCoeff (R := k)) u.val_inv
  rw [map_mul, hu] at hc
  simp at hc
  refine ⟨u, hu, ?_, ?_⟩
  · simp [freq, hd, coeff_X_pow_mul', hc]
  · intro i hi
    simp [freq, hd, coeff_X_pow_mul', hi.not_ge]

lemma phase [Fintype k] :
    ∃ c : Multiplicative k →* ℂˣ, c (Multiplicative.ofAdd 1) ≠ 1 ∧
      ∀ x, ‖(c x : ℂ)‖ = 1 := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have hn : ψ.mulShift 1 ≠ 1 :=
    AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k one_ne_zero
  rw [AddChar.mulShift_one] at hn
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hn
  refine ⟨(ψ.mulShift x).toMonoidHom.toHomUnits, ?_, ?_⟩
  · intro he
    apply hx
    change ψ x = 1
    have hh : ψ (x * 1) = 1 := congrArg Units.val he
    simpa using hh
  · intro y
    exact AddChar.norm_apply (ψ.mulShift x) y.toAdd

variable {G : Type} [CommGroup G]

def descend (p a : ℕ) [CharP k p] (ha : p ∣ a) (f : G →* Multiplicative k) :
    G ⧸ (powMonoidHom (α := G) a).range →* Multiplicative k :=
  QuotientGroup.lift _ f (by
    rintro _ ⟨x, rfl⟩
    change f (x ^ a) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, (CharP.cast_eq_zero_iff k p a).mpr ha, zero_mul]
    rfl)


open scoped PowerSeries.WithPiTopology

lemma freq_open [TopologicalSpace k] [DiscreteTopology k] (d : ℕ)
    (S : Set (Multiplicative k)) : IsOpen (freq d ⁻¹' S) := by
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  let B := fun i : ℕ => {v : (PowerSeries k)ˣ |
    coeff i (v : PowerSeries k) = coeff i (u : PowerSeries k)}
  refine ⟨⋂ i ∈ Finset.range (d+2), B i, ?_, isOpen_biInter_finset ?_, ?_⟩
  · intro v hv
    rw [Set.mem_preimage, layer v u d (fun i hi =>
      Set.mem_iInter₂.mp hv i (Finset.mem_range.mpr hi))]
    exact hu
  · intro i _
    exact (isOpen_discrete ({coeff i (u : PowerSeries k)} : Set k)).preimage
      ((WithPiTopology.continuous_coeff k i).comp Units.continuous_val)
  · exact Set.mem_iInter₂.mpr fun _ _ => rfl

theorem characters (F : Type) [NontriviallyNormedField F] (κ : Type) [Field κ] [Fintype κ]
    (p a : ℕ) [Fact p.Prime] [CharP κ p] (ha : p ∣ a) :
    letI : TopologicalSpace κ := ⊥
    letI : TopologicalSpace (PowerSeries κ) :=
      PowerSeries.WithPiTopology.instTopologicalSpace κ
    let U := (PowerSeries κ)ˣ
    ∀ θ : (Multiplicative ℤ × U) ≃ₜ* Fˣ,
    let τ := θ (Multiplicative.ofAdd 1, 1)
    let Q := Fˣ ⧸ (powMonoidHom (α := Fˣ) a).range
    let Ch := {χ : Q →* ℂˣ |
      (∀ q, ∃ S : Set Q, IsOpen S ∧ q ∈ S ∧ ∀ r ∈ S, χ r = χ q) ∧
        ∀ q, ‖(χ q : ℂ)‖ = 1}
    ∃ χ : ℕ → Ch,
      (∀ n, (χ n).val (QuotientGroup.mk τ) = 1) ∧
      (∀ n, Set.Finite (Set.range
        (fun u : U => (χ n).val (QuotientGroup.mk (θ (1,u)))))) ∧
      (∀ n m, n ≠ m → ∃ u : U,
        (χ n).val (QuotientGroup.mk (θ (1,u))) ≠
          (χ m).val (QuotientGroup.mk (θ (1,u)))) ∧
      (∀ n, ∃ u : U,
        (u : PowerSeries κ) = 1 + (PowerSeries.X : PowerSeries κ)^(p*n+1) ∧
        (χ n).val (QuotientGroup.mk (θ (1,u))) ≠ 1) ∧
      (∀ (n : ℕ) (u v : U),
        (∀ k : ℕ, k < p*n+2 → PowerSeries.coeff k (u : PowerSeries κ) =
          PowerSeries.coeff k (v : PowerSeries κ)) →
        (χ n).val (QuotientGroup.mk (θ (1,u))) =
          (χ n).val (QuotientGroup.mk (θ (1,v)))) := by

  classical
  let : TopologicalSpace κ := ⊥
  let : DiscreteTopology κ := ⟨rfl⟩
  intro U θ τ Q Ch
  obtain ⟨c, hc, hn⟩ := phase (k := κ)
  let proj : Fˣ →* U := (MonoidHom.snd _ _).comp θ.symm.toMulEquiv.toMonoidHom
  let D := fun n : ℕ => descend p a ha ((freq (p*n)).comp proj)
  let χ : ℕ → Ch := fun n => ⟨c.comp (D n), by
    constructor
    · intro q
      refine ⟨{r | c (D n r) = c (D n q)}, ?_, rfl, fun _ h => h⟩
      apply (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.mp
      exact (freq_open (p*n) (c ⁻¹' {c (D n q)})).preimage
        (continuous_snd.comp θ.symm.continuous)
    · exact fun q => hn _⟩
  have ev (n : ℕ) (i : Multiplicative ℤ) (u : U) :
      (χ n).val (QuotientGroup.mk (θ (i,u))) = c (freq (p*n) u) := by
    change c (freq (p*n) (θ.symm (θ (i,u))).2) = _
    rw [θ.symm_apply_apply]
  have sep (n m : ℕ) (h : n < m) : ∃ u : U,
      (χ n).val (QuotientGroup.mk (θ (1,u))) ≠
      (χ m).val (QuotientGroup.mk (θ (1,u))) := by
    obtain ⟨u, _, hm, hl⟩ := test (k := κ) p m
    refine ⟨u, ?_⟩
    rw [ev, ev, hm, hl _ (Nat.mul_lt_mul_of_pos_left h (Fact.out : p.Prime).pos), map_one]
    exact hc.symm
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold τ
    rw [ev, map_one, map_one]
  · intro n
    apply (Set.finite_range c).subset
    rintro _ ⟨u, rfl⟩
    exact ⟨_, (ev n 1 u).symm⟩
  · intro n m h
    rcases h.lt_or_gt with h | h
    · exact sep _ _ h
    · obtain ⟨u, hu⟩ := sep _ _ h
      exact ⟨u, hu.symm⟩
  · intro n
    obtain ⟨u, hu, hv, _⟩ := test (k := κ) p n
    refine ⟨u, hu, ?_⟩
    rw [ev, hv]
    exact hc
  · intro n u v h
    rw [ev, ev, layer u v _ h]


theorem combine {D : Type} [AddCommGroup D] [Module ℂ D]
    (w : ℕ → D →ₗ[ℂ] ℂ) (hf : ∀ f : D, Set.Finite {n | w n f ≠ 0})
    (c : ℕ → ℂ) :
    ∃ S : D →ₗ[ℂ] ℂ, ∀ f, Summable (fun n => c n * w n f) ∧
      S f = ∑' n, c n * w n f := by
  have hs (f : D) : Summable (fun n => c n * w n f) := by
    apply summable_of_ne_finset_zero (s := (hf f).toFinset)
    intro n hn
    have hz : w n f = 0 := by simpa using hn
    exact mul_eq_zero_of_right _ hz
  refine ⟨{ toFun := fun f => ∑' n, c n * w n f
            map_add' := ?_
            map_smul' := ?_ }, fun f => ⟨hs f, rfl⟩⟩
  · intro x y
    simp only [map_add, mul_add]
    exact (hs x).tsum_add (hs y)
  · intro z x
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm (c _) z]
    rw [tsum_mul_left]


lemma norm_factor {V W : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (e : V →ₗ[ℂ] W) (he : e.ker = ⊥) (l : V →ₗ[ℂ] ℂ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ v : V, ‖l v‖ ≤ b * ‖e v‖ := by
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective he
  let L := (l.comp g).toContinuousLinearMap
  refine ⟨‖L‖, norm_nonneg _, fun v => ?_⟩
  have hv : g (e v) = v := LinearMap.congr_fun hg v
  have hh := L.le_opNorm (e v)
  change ‖l (g (e v))‖ ≤ _ at hh
  rwa [hv] at hh

theorem bound {E : Type} [NormedAddCommGroup E] {D : Submodule ℂ (E → ℂ)}
    (S : D →ₗ[ℂ] ℂ) (K : Set E) (T : AddSubgroup E) (hK : IsCompact K)
    (ho : IsOpen (T : Set E)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (f : D) (r : ℝ), 0 ≤ r →
      tsupport f.val ⊆ K → (∀ y, ‖f.val y‖ ≤ r) →
      (∀ y, ∀ t ∈ T, f.val (y+t) = f.val y) → ‖S f‖ ≤ b*r := by
  classical
  let U := fun x : E => {y : E | y - x ∈ T}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun x => ho.preimage (continuous_id.sub continuous_const))
    (fun y _ => Set.mem_iUnion.mpr ⟨y, by simp [U]⟩)
  let B : Submodule ℂ D :=
    { add_mem' := by
        intro f g hf hg
        exact ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx],
          fun y t ht => by simp [hf.2 y t ht, hg.2 y t ht]⟩
      carrier := {f | (∀ x ∉ K, f.val x = 0) ∧ ∀ y, ∀ t ∈ T, f.val (y+t) = f.val y}
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
      smul_mem' := by
        intro c f hf
        exact ⟨fun x hx => by simp [hf.1 x hx],
          fun y t ht => by simp [hf.2 y t ht]⟩ }
  let ev : B →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f x => f.val.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : ev.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f h
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change f.val.val y = 0
    by_cases hy : y ∈ K
    · obtain ⟨x, hx, ht⟩ := Set.mem_iUnion₂.mp (hs hy)
      have hh := f.property.2 x (y-x) ht
      rw [add_sub_cancel] at hh
      exact hh.trans (congrFun h ⟨x,hx⟩)
    · exact f.property.1 y hy
  obtain ⟨b,hb,hbound⟩ := norm_factor (V := B) (W := ↥s → ℂ) ev he (S.comp B.subtype)
  refine ⟨b, hb, ?_⟩
  intro f r hr hk hn hi
  let v : B := ⟨f, fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hk h)), hi⟩
  exact (hbound v).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hr).mpr fun x => hn x.val) hb)

open Filter Topology

lemma tends [TopologicalSpace k] [DiscreteTopology k] [Fintype k]
    (p : ℕ) [Fact p.Prime] (u : ℕ → (PowerSeries k)ˣ)
    (hu : ∀ n, (u n : PowerSeries k) = 1 + X^(p*n+1)) :
    Tendsto u atTop (𝓝 1) := by
  let : CompactSpace (PowerSeries k) :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → k))
  have he := (Units.continuous_val (M := PowerSeries k)).isClosedEmbedding Units.val_injective
  rw [he.tendsto_nhds_iff]
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  apply tendsto_atTop_of_eventually_const (i₀ := d)
  intro n hn
  have hle : n ≤ p*n := Nat.le_mul_of_pos_left n (Fact.out : p.Prime).pos
  change coeff d (u n : PowerSeries k) = coeff d (1 : PowerSeries k)
  rw [hu, map_add, coeff_X_pow, ite_eq_right (by omega), add_zero]

lemma finite_weights {D : Type} {G : Type} [TopologicalSpace G] [One G]
    (w : ℕ → D → ℂ) (f : D) (g : ℕ → G) (hg : Tendsto g atTop (𝓝 1))
    (c : ℕ → ℂˣ) (hc : ∀ n, c n ≠ 1)
    (h : ∀ᶠ x in 𝓝 (1 : G), ∀ n, g n = x → w n f = (c n : ℂ) * w n f) :
    Set.Finite {n | w n f ≠ 0} := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.eventually h)
  apply (Set.finite_Iio N).subset
  intro n hn
  exact lt_of_not_ge fun hle => hc n (Units.ext (mul_right_cancel₀ hn
    ((hN n hle n rfl).symm.trans (one_mul _).symm)))


section
open Matrix Metric
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [ProperSpace F] {a : ℕ}
def ballM (a : ℕ) (F : Type*) [NontriviallyNormedField F] :
    Set (Matrix (Fin a) (Fin a) F) := {w | ∀ i j, ‖w i j‖ ≤ 1}
lemma ballprop : IsOpen (ballM a F) ∧ IsCompact (ballM a F) := by
  let V := Fin a → Fin a → F
  have e : ballM a F = (closedBall (0:V) 1 : Set V) := by
    change {w : Fin a → Fin a → F | ∀ i j, ‖w i j‖ ≤ 1} = closedBall (0:Fin a → Fin a → F) 1
    ext w
    simp only [Set.mem_ofPred_eq,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  rw [e]
  exact ⟨IsUltrametricDist.isOpen_closedBall (0:V) one_ne_zero,isCompact_closedBall (0:V) _⟩
open scoped Matrix.Norms.Operator
omit [ProperSpace F] in
lemma bmul {x y : (Matrix (Fin a) (Fin a) F)} (hx : x ∈ ballM a F) (hy : y ∈ ballM a F) :
    x*y ∈ ballM a F := by
  intro i j
  rw [Matrix.mul_apply]
  suffices ∀ s : Finset (Fin a), ‖∑ k ∈ s, x i k * y k j‖ ≤ 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s h ih =>
    rw [Finset.sum_insert h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy k j)).trans (hx i k)

lemma compact_open :
    ∃ K : Subgroup (Matrix (Fin a) (Fin a) F)ˣ,
      (K : Set (Matrix (Fin a) (Fin a) F)ˣ) = {g : (Matrix (Fin a) (Fin a) F)ˣ | ∀ i j,
        ‖(g : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1 ∧
        ‖(↑g⁻¹ : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1} ∧
      IsCompact (K : Set (Matrix (Fin a) (Fin a) F)ˣ) ∧
      IsOpen (K : Set (Matrix (Fin a) (Fin a) F)ˣ) := by
  let B : Submonoid (Matrix (Fin a) (Fin a) F) :=
    { carrier := ballM a F
      one_mem' := by
        intro i j
        by_cases e : i = j <;> simp [Matrix.one_apply, e]
      mul_mem' := fun hx hy => bmul hx hy }
  obtain ⟨ho,hc⟩ := ballprop (F := F) (a := a)
  refine ⟨B.units, ?_, Submonoid.units_isCompact (S := B) hc, ?_⟩
  · ext g
    exact ⟨fun h i j => ⟨h.1 i j,h.2 i j⟩,
      fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩⟩
  · exact (ho.preimage Units.continuous_val).inter (ho.preimage Units.continuous_coe_inv)
end

lemma stable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] (A : G → E → E) (hA : Continuous (fun z : G × E => A z.1 z.2))
    (h1 : ∀ y, A 1 y = y) (hm : ∀ g h y, A (g*h) y = A g (A h y))
    (K : Subgroup G) (hk : IsOpen (K : Set G)) (f : E → ℂ)
    (hf : ∀ x, ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, f y = f x)
    (hc : IsCompact (tsupport f)) :
    ∃ T : Subgroup G, IsOpen (T : Set G) ∧ (T : Set G) ⊆ K ∧
      ∀ g ∈ T, ∀ y, f (A g y) = f y := by
  have hl (x : E) : ∀ᶠ y in 𝓝 x, f y = f x := by
    obtain ⟨S,ho,hx,he⟩ := hf x
    exact Filter.mem_of_superset (ho.mem_nhds hx) he
  let U := {z : G × E | f (A z.1 z.2) = f z.2}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [hA.continuousAt.eventually (hl (A z.1 z.2)),
      continuous_snd.continuousAt.eventually (hl z.2)] with q hq eq
    exact hq.trans ((show f (A z.1 z.2) = f z.2 from hz).trans eq.symm)
  obtain ⟨S,R,hS,_,hs,hr,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:G))) hc ho
    (by rintro ⟨g,z⟩ ⟨hg,_⟩; change g=1 at hg; change f (A g z) = f z; rw [hg,h1])
  let T : Subgroup G :=
    { carrier := {g | ∀ y, f (A g y) = f y}
      one_mem' := fun y => by rw [h1]
      mul_mem' := fun {g k} hg hh y => by rw [hm, hg _, hh _]
      inv_mem' := fun {g} hg y => by
        have e := hg (A g⁻¹ y)
        rw [← hm, mul_inv_cancel, h1] at e
        exact e.symm }
  refine ⟨T ⊓ K, ?_, fun _ hg => hg.2, fun _ hg => hg.1⟩
  apply Subgroup.isOpen_of_mem_nhds (g := (1:G))
  have ev : ∀ᶠ g : G in 𝓝 1, g ∈ S := hS.mem_nhds (hs (Set.mem_singleton _))
  filter_upwards [ev, (continuous_inv.tendsto (1:G)).eventually
    (by simpa using ev : ∀ᶠ g in 𝓝 ((1:G)⁻¹), g ∈ S), hk.mem_nhds K.one_mem] with g hg hi kg
  refine ⟨?_, kg⟩
  intro z
  by_cases hz : z ∈ tsupport f
  · exact h (show (g,z) ∈ _ from ⟨hg,hr hz⟩)
  by_cases hu : A g z ∈ tsupport f
  · have e : f (A g⁻¹ (A g z)) = f (A g z) := h (show (g⁻¹,A g z) ∈ _ from ⟨hi,hr hu⟩)
    simpa [← hm,h1] using e.symm
  exact (image_eq_zero_of_notMem_tsupport hu).trans (image_eq_zero_of_notMem_tsupport hz).symm


lemma roots {G : Type} [Monoid G] {p a : ℕ} (ha : p ∣ a) (x : G) :
    ∃ y : G, x ^ a = y ^ p := by
  obtain ⟨b,rfl⟩ := ha
  exact ⟨x^b, by rw [mul_comm, pow_mul]⟩

lemma closed_powers {G U : Type} [CommGroup G] [TopologicalSpace G]
    [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [T2Space U]
    (θ : (Multiplicative ℤ × U) ≃ₜ* G) (a : ℕ) :
    IsClosed {u : U | ∃ v : U, v ^ a = u} ∧
    IsClosed {u : G | ∃ v : G, v ^ a = u} := by
  have hu : IsClosed (Set.range (fun v : U => v ^ a)) :=
    (isCompact_range (continuous_id.pow a)).isClosed
  refine ⟨hu, ?_⟩
  have hz := isClosed_discrete (Set.range (fun v : Multiplicative ℤ => v ^ a))
  have h := (hz.prod hu).preimage θ.symm.continuous
  convert h using 1
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    change θ.symm (v ^ a) ∈ _ ×ˢ _
    rw [map_pow]
    exact ⟨⟨(θ.symm v).1, rfl⟩, ⟨(θ.symm v).2, rfl⟩⟩
  · rintro ⟨⟨z,hz'⟩,⟨u,hu'⟩⟩
    refine ⟨θ (z,u), ?_⟩
    apply θ.symm.injective
    rw [map_pow,θ.symm_apply_apply]
    exact Prod.ext hz' hu'

section
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]

lemma det_swap (A : V →ₗ[F] W) (B : W →ₗ[F] V) :
    LinearMap.det (LinearMap.id + A.comp B) = LinearMap.det (LinearMap.id + B.comp A) := by
  let b := Module.finBasis F V
  let c := Module.finBasis F W
  rw [← LinearMap.det_toMatrix c, ← LinearMap.det_toMatrix b, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp _ b,
    LinearMap.toMatrix_comp b c, Matrix.det_one_add_mul_comm]

lemma det_quot (j : V →ₗ[F] W) (hj : Function.Surjective j)
    (L : V →ₗ[F] V) (A : W →ₗ[F] W) (ha : ∀ x, A (j x) = j (L x))
    (hk : ∀ x, j x = 0 → L x = x) : A.det = L.det := by
  obtain ⟨s,hs⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
  have h (x : W) : j (s x) = x := LinearMap.congr_fun hs x
  let D := (L - LinearMap.id).comp s
  have h1 : LinearMap.id + j.comp D = A := by
    ext x
    change x + j (L (s x) - s x) = A x
    rw [map_sub, ← ha, h, add_sub_cancel]
  have h2 : LinearMap.id + D.comp j = L := by
    ext x
    have e := hk (s (j x) - x) (by rw [map_sub, h, sub_self])
    rw [map_sub] at e
    change x + (L (s (j x)) - s (j x)) = L x
    rw [sub_eq_iff_eq_add.mp e]
    abel
  exact h1 ▸ h2 ▸ det_swap j D
end

open Matrix Kronecker

lemma det_ad {F : Type} [Field F] {a : ℕ} (g : (Matrix (Fin a) (Fin a) F)ˣ)
    (L : Matrix (Fin a) (Fin a) F →ₗ[F] Matrix (Fin a) (Fin a) F)
    (h : ∀ x, L x = (g : Matrix (Fin a) (Fin a) F) * x * (↑g⁻¹ : Matrix (Fin a) (Fin a) F)) : L.det = 1 := by
  classical
  let b := Matrix.stdBasis F (Fin a) (Fin a)
  have hr (x : Matrix (Fin a) (Fin a) F) (i j : Fin a) : b.repr x (i,j) = x i j := by
    have e := congrArg (fun y : Matrix (Fin a) (Fin a) F => y i j) (b.sum_repr x)
    simpa [Matrix.sum_apply, Fintype.sum_prod_type, b, Matrix.stdBasis_eq_single,
      Matrix.smul_apply, Matrix.single_apply, ite_and] using e
  have he : LinearMap.toMatrix b b L =
      (g : Matrix (Fin a) (Fin a) F) ⊗ₖ (↑g⁻¹ : Matrix (Fin a) (Fin a) F)ᵀ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [LinearMap.toMatrix_apply, hr, h, kronecker_apply, transpose_apply]
    simp [b, Matrix.stdBasis_eq_single, Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [← LinearMap.det_toMatrix b, he, det_kronecker, det_transpose,
    ← mul_pow, ← Matrix.det_mul, Units.mul_inv, det_one, one_pow]

lemma det_sub {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (j : V →ₗ[F] W) (hj : Function.Injective j)
    (L : W →ₗ[F] W) (A : V →ₗ[F] V) (ha : ∀ x, L (j x) = j (A x))
    (hk : ∀ x, L x - x ∈ j.range) : A.det = L.det := by
  obtain ⟨s,hs⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have h (x : V) : s (j x) = x := LinearMap.congr_fun hs x
  let D := s.comp (L - LinearMap.id)
  have h1 : LinearMap.id + D.comp j = A := by
    ext x
    change x + s (L (j x) - j x) = A x
    rw [map_sub, ha, h, h, add_sub_cancel]
  have h2 : LinearMap.id + j.comp D = L := by
    ext x
    obtain ⟨v,hv⟩ := hk x
    change x + j (s (L x - x)) = L x
    rw [← hv, h, hv, add_sub_cancel]
  rw [← h1, ← h2, det_swap]


open MeasureTheory MeasureTheory.Measure

lemma invol_measure {V : Type} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [IsAddHaarMeasure ν]
    (f : V → V) (ha : ∀ x y, f (x+y) = f x + f y) (hc : Continuous f)
    (hi : ∀ x, f (f x) = x) : ν.map f = ν := by
  let e : V ≃ₜ+ V :=
    { toFun := f
      invFun := f
      left_inv := hi
      right_inv := hi
      map_add' := ha
      continuous_toFun := hc
      continuous_invFun := hc }
  change ν.map e = ν
  have hh : (ν.map e).map e = ν := by
    change (ν.map f).map f = ν; rw [Measure.map_map hc.measurable hc.measurable, show f ∘ f = id from funext hi,
      Measure.map_id]
  have he := addHaarScalarFactor_map (ν.map e) ν e
  have aux (μ : Measure V) [IsAddHaarMeasure μ] (h : μ = ν) :
      addHaarScalarFactor μ (ν.map e) = addHaarScalarFactor ν (ν.map e) := by subst μ; rfl
  have he := (aux _ hh).symm.trans he
  have hm := addHaarScalarFactor_eq_mul ν (ν.map e) ν
  rw [addHaarScalarFactor_self, he, ← sq] at hm
  have h1 : addHaarScalarFactor (ν.map e) ν = 1 := by
    apply NNReal.eq
    have heq : (1 : ℝ) = (addHaarScalarFactor (ν.map e) ν : ℝ)^2 := by exact_mod_cast hm
    change (addHaarScalarFactor (ν.map e) ν : ℝ) = 1
    nlinarith [(addHaarScalarFactor (ν.map e) ν).property]
  rw [isAddLeftInvariant_eq_smul (ν.map e) ν, h1, one_smul]

section
variable {F : Type} [Field F] {a : ℕ}
abbrev Mat (F : Type) (a : ℕ) := Matrix (Fin a) (Fin a) F

lemma generators (P : (Mat F a)ˣ → Prop)
    (mul : ∀ g h, P g → P h → P (g*h))
    (sym : ∀ g : (Mat F a)ˣ, (g : Mat F a)ᵀ = g → P g)
    (invol : ∀ g : (Mat F a)ˣ, g*g = 1 → P g) (g : (Mat F a)ˣ) : P g := by
  let R := fun x : Mat F a => ∀ u : (Mat F a)ˣ, (u : Mat F a) = x → P u
  suffices R g from this g rfl
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero R _
    (Matrix.GeneralLinearGroup.det g).ne_zero
  · intro d _ u hu
    exact sym u (by simp [hu])
  · rintro ⟨i,j,hij,c⟩ u hu
    let d := fun l : Fin a => if l = i then (-1:F) else 1
    have hd : diagonal d * diagonal d = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext l
      by_cases h : l = i <;> simp [d,h]
    let v : (Mat F a)ˣ := ⟨diagonal d,diagonal d,hd,hd⟩
    have hv : v*v = 1 := Units.ext hd
    have htu : (↑u⁻¹ : Mat F a) = transvection i j (-c) := by
      apply u.isUnit.mul_right_inj.mp
      rw [Units.mul_inv, hu]
      exact (TransvectionStruct.mul_inv (⟨i,j,hij,c⟩ : TransvectionStruct (Fin a) F)).symm
    have hconj : v*u*v = u⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hu, htu]
      change diagonal d * (1 + single i j c) * diagonal d = 1 + single i j (-c)
      rw [mul_add, mul_one, add_mul, hd]
      congr 1
      ext k l
      rw [mul_diagonal, diagonal_mul]
      by_cases hk : i = k
      · subst k
        by_cases hl : j = l
        · subst l
          simp [d,hij.symm]
        · simp [hl]
      · simp [hk]
    have htu' : (v*u)*(v*u) = 1 := by rw [← mul_assoc, hconj, inv_mul_cancel]
    simpa [← mul_assoc,hv] using mul v (v*u) (invol v hv) (invol _ htu')
  · intro x y hx hy h1 h2 u hu
    let v := Matrix.GeneralLinearGroup.mkOfDetNeZero x hx
    let w := Matrix.GeneralLinearGroup.mkOfDetNeZero y hy
    rw [show u = v*w from Units.ext hu]
    exact mul v w (h1 v rfl) (h2 w rfl)
end


section
variable {F : Type} [NontriviallyNormedField F] {a : ℕ}
abbrev Tr (F : Type) [Field F] (a : ℕ) := LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)

lemma adhaar [MeasurableSpace (Tr F a)] [BorelSpace (Tr F a)]
    [LocallyCompactSpace (Tr F a)] [SecondCountableTopology (Tr F a)]
    (ν : Measure (Tr F a)) [IsAddHaarMeasure ν]
    (H : (Mat F a)ˣ → Tr F a ≃L[F] Tr F a)
    (hh : ∀ g y, (H g y).val = (g : Mat F a) * y.val * (↑g⁻¹ : Mat F a))
    (g : (Mat F a)ˣ) : ν.map (H g) = ν := by
  have hm (u v : (Mat F a)ˣ) (y : Tr F a) : H (u*v) y = H u (H v y) := by
    apply Subtype.ext
    simp only [hh, Units.val_mul, show (u*v)⁻¹ = v⁻¹*u⁻¹ from by simp, mul_assoc]
  refine generators (fun u => ν.map (H u) = ν) ?_ ?_ ?_ g
  · intro u v hu hv
    rw [show ⇑(H (u*v)) = H u ∘ H v from funext (hm u v),
      ← Measure.map_map (H u).continuous.measurable (H v).continuous.measurable, hv, hu]
  · intro u hu
    let t : Tr F a → Tr F a := fun y => ⟨y.valᵀ, by
      change trace y.valᵀ = 0
      rw [trace_transpose]
      exact y.property⟩
    have ta (x y) : t (x+y) = t x + t y := by
      apply Subtype.ext
      exact transpose_add _ _
    have tc : Continuous t := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.matrix_transpose
    have ti (y) : t (t y) = y := Subtype.ext (transpose_transpose _)
    have hi : (↑u⁻¹ : Mat F a)ᵀ = (↑u⁻¹ : Mat F a) := by
      apply u.mul_right_inj.mp
      conv_lhs => lhs; rw [← hu]
      rw [← transpose_mul, Units.inv_mul, transpose_one, Units.mul_inv]
    have h2 : ν.map (H u ∘ t) = ν := by
      apply invol_measure ν _ (fun x y => by simp [ta]) ((H u).continuous.comp tc)
      intro y
      apply Subtype.ext
      change (H u (t (H u (t y)))).val = y.val
      simp only [hh,t,transpose_mul,transpose_transpose,hu,hi]
      simp [← mul_assoc]
    rw [← Measure.map_map (H u).continuous.measurable tc.measurable,
      invol_measure ν t ta tc ti] at h2
    exact h2
  · intro u hu
    apply invol_measure ν (H u) (map_add _) (H u).continuous
    intro y
    rw [← hm,hu]
    apply Subtype.ext
    simp [hh]
end


lemma regular {E : Type} [TopologicalSpace E] [T2Space E]
    (f : Submodule.span ℂ {g : E → ℂ |
      (∀ x, ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, g y = g x) ∧ IsCompact (tsupport g)}) :
    (∀ x, ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, f.val y = f.val x) ∧
    HasCompactSupport f.val := by
  refine Submodule.span_induction (p := fun g _ =>
    (∀ x, ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, g y = g x) ∧ HasCompactSupport g)
    ?_ ?_ ?_ ?_ f.property
  · exact fun _ hg => hg
  · exact ⟨fun _ => ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ => rfl⟩,HasCompactSupport.zero⟩
  · intro f g _ _ hf hg
    refine ⟨fun x => ?_, hf.2.add hg.2⟩
    obtain ⟨S,hS,hx,hs⟩ := hf.1 x
    obtain ⟨T,hT,hy,ht⟩ := hg.1 x
    exact ⟨S ∩ T,hS.inter hT,⟨hx,hy⟩,fun y h => congrArg₂ (· + ·) (hs y h.1) (ht y h.2)⟩
  · intro c f _ hf
    refine ⟨fun x => ?_,HasCompactSupport.smul_left (f := fun _ => c) hf.2⟩
    obtain ⟨S,hS,hx,hs⟩ := hf.1 x
    exact ⟨S,hS,hx,fun y h => congrArg (c • ·) (hs y h)⟩

lemma scaling {F : Type} [Field F] (a : ℕ) (b : Fˣ) :
    let J : Mat F a := fun i j => if j.val = i.val + 1 then 1 else 0
    ∃ d : (Mat F a)ˣ, (d : Mat F a) * J * (↑d⁻¹ : Mat F a) = (b : F)^2 • J ∧
      Matrix.GeneralLinearGroup.det d ∈ (powMonoidHom (α := Fˣ) a).range := by
  intro J
  let v := fun i : Fin a => (b⁻¹)^(i.val * 2)
  let d : (Mat F a)ˣ :=
    ⟨diagonal (fun i => (v i : F)),diagonal (fun i => (↑(v i)⁻¹ : F)),
      by rw [diagonal_mul_diagonal, ← diagonal_one]; simp,
      by rw [diagonal_mul_diagonal, ← diagonal_one]; simp⟩
  refine ⟨d, ?_, (b⁻¹)^(a-1), ?_⟩
  · ext i j
    change (diagonal (fun i => (v i : F)) * J * diagonal (fun i => (↑(v i)⁻¹ : F))) i j = _
    rw [mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h : j.val = i.val + 1
    · simp [J,v,h,add_mul,pow_add]
    · simp [J,h]
  · apply Units.ext
    change (↑(((b⁻¹)^(a-1))^a) : F) = Matrix.det (diagonal (fun i => (v i : F)))
    rw [det_diagonal, ← Units.coe_prod]
    apply congrArg Units.val
    unfold v
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => n),
      Finset.sum_range_id_mul_two, ← pow_mul, mul_comm]

lemma integral_scale {F X : Type} [NontriviallyNormedField F] [AddCommGroup X]
    [TopologicalSpace X] [Module F X] [ContinuousSMul F X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (c : F) (hc : c ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) (hm : μ.map (fun x => c • x) = ENNReal.ofReal r • μ)
    (f : X → ℂ) :
    (∫ x, f (c • x) ∂μ) = (r : ℂ) * ∫ x, f x ∂μ := by
  let e : X ≃ₜ X := Homeomorph.smulOfNeZero c hc
  have eq := integral_map_equiv (μ := μ) e.toMeasurableEquiv f
  change (∫ x, f x ∂μ.map (fun y => c • y)) = ∫ x, f (c • x) ∂μ at eq
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal hr,Complex.real_smul] at eq
  exact eq.symm

def diagUnit {K : Type} [Field K] {a : ℕ} (i : Fin a) (r : Kˣ) : (Mat K a)ˣ := by
  refine ⟨Matrix.diagonal fun j => if j = i then r.val else 1,
    Matrix.diagonal fun j => if j = i then r⁻¹.val else 1, ?_, ?_⟩
  <;> rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  <;> congr 1 <;> funext j <;> split_ifs <;> simp

def act {K : Type} [Field K] {a : ℕ} (g : (Mat K a)ˣ) (x : Mat K a) :=
  (g : Mat K a) * x * ↑g⁻¹
theorem nilJ (K : Type) [Field K] (a : ℕ) :
    IsNilpotent (show Mat K a from fun i j => if j.val = i.val + 1 then 1 else 0) := by
  let J : Mat K a := fun i j => if j.val = i.val + 1 then 1 else 0
  have ht : J.IsUpperTriangular := by
    intro i j h
    exact ite_eq_right (by change j < i at h; omega)
  have h := Matrix.aeval_self_charpoly J
  rw [Matrix.charpoly_of_isUpperTriangular J ht] at h
  have hd (i) : J i i = 0 := ite_eq_right (by omega)
  exact ⟨a, by simpa [hd] using h⟩

theorem nilAct {K : Type} [Field K] {a : ℕ} (g : (Mat K a)ˣ) (y : Mat K a)
    (h : IsNilpotent y) : IsNilpotent (act g y) := by
  obtain ⟨n,hn⟩ := h
  have hp (m : ℕ) : (act g y)^m = act g (y^m) := by
    induction m with
    | zero => simp [act]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp [act, mul_assoc]
  exact ⟨n, by rw [hp, hn]; simp [act]⟩

lemma diagCont {K : Type} [NontriviallyNormedField K] {a : ℕ} (i : Fin a) :
    Continuous (diagUnit (K := K) i) := by
  have hd : Continuous (fun r : Kˣ => (diagUnit i r).val) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro k
    by_cases h : k = i
    · simpa [h] using (Units.continuous_val : Continuous (fun r : Kˣ => r.val))
    · simp [h, continuous_const]
  exact Units.continuous_iff.mpr ⟨hd,hd.comp continuous_inv⟩

end
end EH32
open EH32 MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 12000000 in
theorem Conjectures.EdgePublic.HcFourierWeightsAndLocallyFiniteFrequencies : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (κ : Type) [Field κ] [Fintype κ]
      (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP κ p], 3 ≤ a → p ∣ a →
    letI : TopologicalSpace κ := ⊥
    letI : TopologicalSpace (PowerSeries κ) :=
      PowerSeries.WithPiTopology.instTopologicalSpace κ
    let U := (PowerSeries κ)ˣ
    ∀ θ : (Multiplicative ℤ × U) ≃ₜ* Fˣ,
    (Set.range (fun u : U => θ (1, u)) = {x : Fˣ | ‖(x : F)‖ = 1}) →
    let τ := θ (Multiplicative.ofAdd 1, 1)
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let V := LinearMap.ker (Matrix.traceLinearMap (Fin a) F F)
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    let Ad := fun (g : Mˣ) (X : M) => (g : M) * X * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g : Mˣ => Ad g J)
    let Q := Fˣ ⧸ (powMonoidHom (α := Fˣ) a).range
    let N := a * (a - 1) / 2
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace F E]
      (j : M →L[F] E) (A : Mˣ → E ≃L[F] E)
      (L : Mˣ → M ≃L[F] M) (H : Mˣ → V ≃L[F] V)
      (B : E →ₗ[F] V →ₗ[F] F) (ψ : F → ℂ)
      (δ : M → Q) (μ : MeasureTheory.Measure M) (ν : MeasureTheory.Measure V),
      Function.Surjective j → j.ker = Submodule.span F ({(1 : M)} : Set M) →
      (∀ (g : Mˣ) (X : M), A g (j X) = j (Ad g X)) →
      (∀ (g : Mˣ) (X : M), L g X = Ad g X) →
      (∀ (g : Mˣ) (Y : V), (H g Y).val = Ad g Y.val) →
      (∀ (X : M) (Y : V), B (j X) Y = Matrix.trace (X * Y.val)) →
      ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) →
      (∀ x, ∃ S : Set F, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, ψ y = ψ x) →
      (∃ x, ψ x ≠ 1) →
      (∀ g : Mˣ, δ (Ad g J) = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) →
      μ Oᶜ = 0 → (∀ g : Mˣ, MeasureTheory.Measure.map (Ad g) μ = μ) →
      (∀ b : Fˣ, MeasureTheory.Measure.map (fun X : M => (b : F)^2 • X) μ =
        ENNReal.ofReal (‖(b : F)^2‖ ^ (-(N : ℤ))) • μ) →
      ν ≠ 0 → (∀ t : V, MeasureTheory.Measure.map (fun Y : V => t + Y) ν = ν) →
      (∀ C : Set V, IsCompact C → ν C < ⊤) →
      (∀ b : Fˣ, MeasureTheory.Measure.map (fun Y : V => (b : F) • Y) ν =
        ENNReal.ofReal (‖(b : F)‖ ^ (-((a*a-1 : ℕ) : ℤ))) • ν) →
    let DE := Submodule.span ℂ
      {f : E → ℂ | (∀ x, ∃ S : Set E, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, f y = f x) ∧
        IsCompact (tsupport f)}
    let DV := Submodule.span ℂ
      {f : V → ℂ | (∀ x, ∃ S : Set V, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, f y = f x) ∧
        IsCompact (tsupport f)}
    let Ch := {χ : Q →* ℂˣ |
      (∀ q, ∃ S : Set Q, IsOpen S ∧ q ∈ S ∧ ∀ r ∈ S, χ r = χ q) ∧
        ∀ q, ‖(χ q : ℂ)‖ = 1}
    ∀ (𝓕 : DV ≃ₗ[ℂ] DE) (W : Ch → DE →ₗ[ℂ] ℂ) (C : Set E),
      (∀ (f : DV) (ξ : E), (𝓕 f).val ξ =
        MeasureTheory.integral ν (fun Y : V => ψ (B ξ Y) * f.val Y)) →
      (∀ (χ : Ch) (f : DE), W χ f =
        MeasureTheory.integral μ (fun X : M => f.val (j X) * (χ.val (δ X) : ℂ))) →
      (∀ χ : Ch, ∃ f : DE, W χ f ≠ 0) →
      IsCompact C →
      (∀ X : M, IsNilpotent X → ∃ Y ∈ C, ∃ g : Mˣ,
        Matrix.GeneralLinearGroup.det g = 1 ∧ j X = A g Y) →
    (∀ g : Mˣ,
      LinearEquiv.det (L g).toLinearEquiv = 1 ∧
      LinearEquiv.det (A g).toLinearEquiv = 1 ∧
      LinearEquiv.det (H g).toLinearEquiv = 1) ∧
    (Module.finrank F V = a*a-1) ∧
    (∀ (g : Mˣ) (f h : DV),
      (∀ Y, h.val Y = f.val (H (g⁻¹) Y)) →
      ∀ ξ, (𝓕 h).val ξ = (𝓕 f).val (A (g⁻¹) ξ)) ∧
    (∀ (χ : Ch) (g : Mˣ) (f h : DE),
      (∀ Y, h.val Y = f.val (A (g⁻¹) Y)) →
      W χ h = (χ.val (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * W χ f) ∧
    (∀ (χ : Ch) (g : Mˣ) (f h : DV),
      (∀ Y, h.val Y = f.val (H (g⁻¹) Y)) →
      W χ (𝓕 h) = (χ.val (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * W χ (𝓕 f)) ∧
    (∀ (χ : Ch) (b : Fˣ) (f : DV), ∃ h : DV,
      (∀ Y, h.val Y = f.val ((b : F)^2 • Y)) ∧
      W χ (𝓕 h) =
        ((‖(b : F)^2‖ ^ ((N : ℤ) - ((a*a-1 : ℕ) : ℤ)) : ℝ) : ℂ) * W χ (𝓕 f)) ∧
    (∀ (χ : Ch) (S : Set V), IsOpen S → (0 : V) ∈ S →
      ∃ f : DV, tsupport f.val ⊆ S ∧ W χ (𝓕 f) ≠ 0) ∧
    (∀ x : Fˣ, ∃ y : Fˣ, x ^ a = y ^ p) ∧
    (∀ u : U, ∃ v : U, u ^ a = v ^ p) ∧
    IsClosed {u : U | ∃ v : U, v ^ a = u} ∧
    IsClosed {u : Fˣ | ∃ v : Fˣ, v ^ a = u} ∧
    ∃ χ : ℕ → Ch,
      (∀ n, (χ n).val (QuotientGroup.mk τ) = 1) ∧
      (∀ n, Set.Finite (Set.range
        (fun u : U => (χ n).val (QuotientGroup.mk (θ (1,u)))))) ∧
      (∀ n m, n ≠ m → ∃ u : U,
        (χ n).val (QuotientGroup.mk (θ (1,u))) ≠
          (χ m).val (QuotientGroup.mk (θ (1,u)))) ∧
      (∀ n, ∃ u : U,
        (u : PowerSeries κ) = 1 + (PowerSeries.X : PowerSeries κ)^(p*n+1) ∧
        (χ n).val (QuotientGroup.mk (θ (1,u))) ≠ 1) ∧
      (∀ (n : ℕ) (u v : U),
        (∀ k : ℕ, k < p*n+2 → PowerSeries.coeff k (u : PowerSeries κ) =
          PowerSeries.coeff k (v : PowerSeries κ)) →
        (χ n).val (QuotientGroup.mk (θ (1,u))) =
          (χ n).val (QuotientGroup.mk (θ (1,v)))) ∧
      (∀ (n : ℕ) (S : Set V), IsOpen S → (0 : V) ∈ S →
        ∃ f : DV, tsupport f.val ⊆ S ∧ W (χ n) (𝓕 f) ≠ 0) ∧
      (let K := {g : Mˣ | ∀ i j,
          ‖(g : M) i j‖ ≤ 1 ∧ ‖((g⁻¹ : Mˣ) : M) i j‖ ≤ 1};
        IsCompact K ∧ IsOpen K ∧
        (∀ f : DE, ∃ T : Subgroup Mˣ, IsOpen (T : Set Mˣ) ∧
          (T : Set Mˣ) ⊆ K ∧ ∀ g ∈ T, ∀ y, f.val (A g y) = f.val y) ∧
        (∀ f : DE, Set.Finite {n : ℕ | W (χ n) f ≠ 0}) ∧
        (∀ f : DV, Set.Finite {n : ℕ | W (χ n) (𝓕 f) ≠ 0}) ∧
        ∀ coeff : ℕ → ℂ, ∃ S : DE →ₗ[ℂ] ℂ,
          (∀ f : DE, Summable (fun n => coeff n * W (χ n) f) ∧
            S f = ∑' n, coeff n * W (χ n) f) ∧
          (∀ (g : Mˣ) (f h : DE), Matrix.GeneralLinearGroup.det g = 1 →
            (∀ y, h.val y = f.val (A (g⁻¹) y)) → S h = S f) ∧
          (∀ f : DE,
            (∀ Y ∈ C, ∀ g : Mˣ, Matrix.GeneralLinearGroup.det g = 1 → f.val (A g Y) = 0) → S f = 0) ∧
          (∀ (K' : Set E) (T : AddSubgroup E), IsCompact K' →
            IsOpen (T : Set E) → IsCompact (T : Set E) →
            ∃ b : ℝ, 0 ≤ b ∧ ∀ (f : DE) (r : ℝ), 0 ≤ r →
              tsupport f.val ⊆ K' → (∀ y, ‖f.val y‖ ≤ r) →
              (∀ y, ∀ t ∈ T, f.val (y+t) = f.val y) → ‖S f‖ ≤ b*r) ∧
          (∀ f : DV, Summable (fun n => coeff n * W (χ n) (𝓕 f)) ∧
            S (𝓕 f) = ∑' n, coeff n * W (χ n) (𝓕 f)) ∧
          (∀ (K' : Set V) (T : AddSubgroup V), IsCompact K' →
            IsOpen (T : Set V) → IsCompact (T : Set V) →
            ∃ b : ℝ, 0 ≤ b ∧ ∀ (f : DV) (r : ℝ), 0 ≤ r →
              tsupport f.val ⊆ K' → (∀ y, ‖f.val y‖ ≤ r) →
              (∀ y, ∀ t ∈ T, f.val (y+t) = f.val y) → ‖S (𝓕 f)‖ ≤ b*r)))) := by
  classical
  intro F _ _ _ κ _ _ p a _ _ _ ha hp U θ hθ τ M V J Ad O Q N
    E _ _ j A L H B ψ δ μ ν hj hker hA hL hH hB _ _ _ _ _ hd hμ hmi hms hn ht hf hns
    DE DV Ch 𝓕 W C hF hW hnz hC hsat
  let : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
  let : LocallyCompactSpace (Matrix (Fin a) (Fin a) F) := inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → F))
  let : SecondCountableTopology (Matrix (Fin a) (Fin a) F) := inferInstanceAs (SecondCountableTopology (Fin a → Fin a → F))
  let : LocallyCompactSpace (Tr F a) := V.isClosed_of_finiteDimensional.locallyCompactSpace
  let : LocallyCompactSpace V := inferInstanceAs (LocallyCompactSpace (Tr F a))
  let : SecondCountableTopology (Tr F a) := TopologicalSpace.Subtype.secondCountableTopology (V : Set M)
  let : SecondCountableTopology V := TopologicalSpace.Subtype.secondCountableTopology (V : Set M)
  let : FiniteDimensional F E := Module.Finite.of_surjective j.toLinearMap hj
  have hdet (g : Mˣ) : LinearEquiv.det (L g).toLinearEquiv = 1 ∧
      LinearEquiv.det (A g).toLinearEquiv = 1 ∧ LinearEquiv.det (H g).toLinearEquiv = 1 := by
    have hl := det_ad g (L g).toLinearEquiv.toLinearMap (hL g)
    simp only [← Units.val_inj, LinearEquiv.coe_det, Units.val_one]
    refine ⟨hl, ?_, ?_⟩
    · refine (det_quot j.toLinearMap hj (L g).toLinearEquiv.toLinearMap
        (A g).toLinearEquiv.toLinearMap (fun x => (hA g x).trans (congrArg j (hL g x).symm)) ?_).trans hl
      intro x hx
      have hm : x ∈ j.ker := hx
      rw [hker,Submodule.mem_span_singleton] at hm
      obtain ⟨r,rfl⟩ := hm
      change L g _ = _
      rw [map_smul,hL]
      simp [Ad]
    · refine (det_sub V.subtype V.subtype_injective (L g).toLinearEquiv.toLinearMap
        (H g).toLinearEquiv.toLinearMap (fun x => (hL g x.val).trans (hH g x).symm) ?_).trans hl
      intro x
      refine ⟨⟨L g x - x, ?_⟩, rfl⟩
      change Matrix.trace (L g x - x) = 0
      rw [hL, Matrix.trace_sub]
      unfold Ad
      rw [Matrix.trace_mul_comm]
      simp [← mul_assoc]
  have hdim : Module.finrank F V = a*a-1 := by
    let t := Matrix.traceLinearMap (Fin a) F F
    have hs : Function.Surjective t := Matrix.trace_surjective
    have h := t.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
    change Module.finrank F t.ker = _
    omega

  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : Measure.IsAddLeftInvariant ν := ⟨ht⟩
  let : IsFiniteMeasureOnCompacts ν := ⟨hf⟩
  let : NeZero ν := ⟨hn⟩
  let : Measure.Regular ν := inferInstance
  let : Measure.IsAddHaarMeasure ν := Measure.IsAddHaarMeasure.mk
  have hh (g : Mˣ) : ν.map (H g) = ν := adhaar ν H hH g
  have hmul (g k : Mˣ) (x : M) : Ad (g*k) x = Ad g (Ad k x) := by
    simp [Ad,mul_assoc]
  have hac (g k : Mˣ) (x : E) : A (g*k) x = A g (A k x) := by
    obtain ⟨x,rfl⟩ := hj x
    rw [hA, hA, hA, hmul]
  have hae (x : E) : A 1 x = x := by
    obtain ⟨x,rfl⟩ := hj x
    simp [hA,Ad]
  have heqF (g : Mˣ) (f h : DV) (he : ∀ Y, h.val Y = f.val (H g⁻¹ Y)) (ξ : E) :
      (𝓕 h).val ξ = (𝓕 f).val (A g⁻¹ ξ) := by
    rw [hF,hF]
    let I := fun Y : V => ψ (B ξ Y) * h.val Y
    have eq := integral_map_equiv (μ := ν) (H g).toHomeomorph.toMeasurableEquiv I
    change (∫ y, I y ∂ν.map (H g)) = ∫ y, I (H g y) ∂ν at eq
    rw [hh] at eq
    refine eq.trans (integral_congr_ae (Eventually.of_forall ?_))
    intro Y
    have hy : H g⁻¹ (H g Y) = Y := by
      apply Subtype.ext
      rw [hH,hH,← hmul,inv_mul_cancel]
      simp [Ad]
    have hx : B ξ (H g Y) = B (A g⁻¹ ξ) Y := by
      obtain ⟨x,rfl⟩ := hj ξ
      rw [hA,hB,hB,hH]
      unfold Ad
      simp only [inv_inv, mul_assoc]
      rw [Matrix.trace_mul_comm (↑g⁻¹ : M)]
      simp [mul_assoc]
    simp only [I,he,hy,hx]
  have heqW (χ : Ch) (g : Mˣ) (f h : DE) (he : ∀ y, h.val y = f.val (A g⁻¹ y)) :
      W χ h = (χ.val (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * W χ f := by
    rw [hW,hW,← integral_const_mul]
    let I := fun X : M => h.val (j X) * (χ.val (δ X) : ℂ)
    have eq := integral_map_equiv (μ := μ) (L g).toHomeomorph.toMeasurableEquiv I
    change (∫ x, I x ∂μ.map (L g)) = ∫ x, I (L g x) ∂μ at eq
    simp only [show ⇑(L g) = Ad g from funext (hL g)] at eq
    rw [hmi] at eq
    refine eq.trans (integral_congr_ae ?_)
    have ho : ∀ᵐ x ∂μ, x ∈ O := ae_iff.mpr hμ
    filter_upwards [ho] with x hx
    obtain ⟨k,rfl⟩ := hx
    unfold I
    rw [he,← hA,← hac,inv_mul_cancel,hae,← hmul,hd,hd,map_mul Matrix.GeneralLinearGroup.det,QuotientGroup.mk_mul,map_mul χ.val,Units.val_mul]
    ring
  have hscale (χ : Ch) (b : Fˣ) (f : DV) : ∃ h : DV,
      (∀ Y, h.val Y = f.val ((b : F)^2 • Y)) ∧
      W χ (𝓕 h) = ((‖(b : F)^2‖ ^ ((N : ℤ) - ((a*a-1 : ℕ) : ℤ)) : ℝ) : ℂ) *
        W χ (𝓕 f) := by
    let c := (b : F)^2
    have hc : c ≠ 0 := pow_ne_zero _ b.ne_zero
    let e : V ≃ₜ V := Homeomorph.smulOfNeZero c hc
    have hr := regular f
    have hm : f.val ∘ e ∈ DV := by
      apply Submodule.subset_span
      refine ⟨fun y => ?_,hr.2.comp_homeomorph e⟩
      obtain ⟨S,hS,hx,hs⟩ := hr.1 (e y)
      exact ⟨e ⁻¹' S,hS.preimage e.continuous,hx,fun z hz => hs _ hz⟩
    let h : DV := ⟨_,hm⟩
    refine ⟨h,fun _ => rfl,?_⟩
    let D := ((a*a-1 : ℕ) : ℤ)
    have hv : ν.map (fun y => c • y) = ENNReal.ofReal (‖c‖ ^ (-D)) • ν := by
      exact hns (b^2)
    have hfc (x : E) : (𝓕 h).val (c • x) =
        ((‖c‖ ^ (-D) : ℝ) : ℂ) * (𝓕 f).val x := by
      rw [hF,hF,← integral_scale ν c hc _ (by positivity) hv]
      apply integral_congr_ae
      filter_upwards with y
      change ψ (B (c • x) y) * f.val (c • y) = _
      rw [map_smul,LinearMap.smul_apply,map_smul]
    obtain ⟨d,hdj,hdd⟩ := scaling a b
    have hd' (x : M) (hx : x ∈ O) : δ (c • x) = δ x := by
      obtain ⟨k,rfl⟩ := hx
      have he : c • Ad k J = Ad (k*d) J := by
        rw [hmul,show Ad d J = c • J from hdj]
        simp [Ad]
      rw [he,hd,hd,map_mul,QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr hdd]
      exact mul_one (QuotientGroup.mk (Matrix.GeneralLinearGroup.det k) : Q)
    have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have he : ((‖c‖ ^ (-(N : ℤ)) : ℝ) : ℂ) * W χ (𝓕 h) =
        ((‖c‖ ^ (-D) : ℝ) : ℂ) * W χ (𝓕 f) := by
      rw [hW,hW,← integral_scale μ c hc _ (by positivity) (hms b),← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ x ∂μ, x ∈ O from ae_iff.mpr hμ] with x hx
      rw [hd' x hx,map_smul,hfc,mul_assoc]
    apply mul_left_cancel₀ (show ((‖c‖ ^ (-(N : ℤ)) : ℝ) : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (zpow_ne_zero _ hc'.ne'))
    rw [he,← mul_assoc,← Complex.ofReal_mul,← zpow_add₀ hc'.ne',show -(N : ℤ) + ((N : ℤ) - D) = -D by omega]
  have near (χ : Ch) (S : Set V) (hs : IsOpen S) (hz : (0 : V) ∈ S) :
      ∃ f : DV, tsupport f.val ⊆ S ∧ W χ (𝓕 f) ≠ 0 := by
    obtain ⟨f,hf⟩ := hnz χ
    obtain ⟨f,rfl⟩ := 𝓕.surjective f
    have hc : Continuous (fun z : F × V => z.1^2 • z.2) :=
      (continuous_fst.pow 2).smul continuous_snd
    obtain ⟨U,T,ho,_,hu,ht,he⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0:F))) (show IsCompact (tsupport f.val) from (regular f).2)
      (hs.preimage hc) (by
        rintro ⟨x,y⟩ ⟨hx,_⟩
        change x = 0 at hx
        change x^2 • y ∈ S
        simpa [hx] using hz)
    obtain ⟨x,hx,hne⟩ := (Filter.nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hu (Set.mem_singleton _))))
      (self_mem_nhdsWithin : ({0} : Set F)ᶜ ∈ 𝓝[≠] (0:F))))
    let b := (Units.mk0 x (show x ≠ 0 from hne))⁻¹
    obtain ⟨h,hh,hw⟩ := hscale χ b f
    refine ⟨h,?_,by rw [hw]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (zpow_ne_zero _ (norm_ne_zero_iff.mpr (pow_ne_zero _ b.ne_zero)))) hf⟩
    intro y hy
    have eq : h.val = f.val ∘ (fun z => (b:F)^2 • z) := funext hh
    rw [eq] at hy
    have hmem := tsupport_comp_subset_preimage f.val
      ((continuous_const (y := (b:F)^2)).smul (continuous_id (X := V)) : Continuous fun z : V => (b:F)^2 • z) hy
    have e : x^2 • ((b:F)^2 • y) ∈ S := he (show (x,(b:F)^2 • y) ∈ _ from ⟨hx,ht hmem⟩)
    have h0 : x ≠ 0 := hne
    change x^2 • ((x⁻¹)^2 • y) ∈ S at e
    simpa [smul_smul,← mul_pow,h0] using e
  let : TopologicalSpace κ := ⊥
  let : DiscreteTopology κ := ⟨rfl⟩
  let : TopologicalSpace (PowerSeries κ) := PowerSeries.WithPiTopology.instTopologicalSpace κ
  let : CompactSpace (PowerSeries κ) := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → κ))
  let : IsTopologicalRing (PowerSeries κ) := PowerSeries.WithPiTopology.instIsTopologicalRing κ
  let : T2Space (PowerSeries κ) := inferInstanceAs (T2Space ((Unit →₀ ℕ) → κ))
  let : CompactSpace U := inferInstanceAs (CompactSpace (PowerSeries κ)ˣ)
  obtain ⟨hu,hf'⟩ := closed_powers θ a
  obtain ⟨χ,hτ,hr,hsep,htest,hlayer⟩ := characters F κ p a hp θ
  refine ⟨hdet,hdim,heqF,heqW,fun χ g f h he => heqW χ g _ _ (heqF g f h he),
    hscale,near,roots hp,roots hp,hu,hf',χ,hτ,hr,hsep,htest,hlayer,fun n => near (χ n),?_⟩
  intro K
  obtain ⟨G,hG,hGc,hGo⟩ := compact_open (F := F) (a := a)
  have hk : (G : Set Mˣ) = K := hG
  obtain ⟨s,hs⟩ := j.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hj)
  have hacont : Continuous (fun z : Mˣ × E => A z.1 z.2) := by
    have e : (fun z : Mˣ × E => A z.1 z.2) =
        fun z => j (Ad z.1 (s z.2)) := by
      funext z
      rw [← hA,show j (s z.2) = z.2 from LinearMap.congr_fun hs _]
    rw [e]
    exact j.continuous.comp (((Units.continuous_val.comp continuous_fst).mul
      (s.continuous_of_finiteDimensional.comp continuous_snd)).mul
        (Units.continuous_coe_inv.comp continuous_fst))
  have stab (f : DE) := stable (fun g x => A g x) hacont hae hac G hGo f.val
    (regular f).1 (regular f).2
  choose u hu hne using htest
  let i : Fin a := ⟨0,by omega⟩
  let g := fun n => diagUnit i (θ (1,u n))
  have hg : Tendsto g atTop (𝓝 1) := by
    have he : Tendsto (fun n => θ (1,u n)) atTop (𝓝 1) := by
      have lim := (θ.continuous.tendsto (1,1)).comp
        (tendsto_const_nhds.prodMk_nhds (tends p u hu))
      change Tendsto (fun n => θ (1,u n)) atTop (𝓝 (θ (1,1))) at lim
      rw [show θ (1,1) = 1 from map_one θ] at lim
      exact lim
    have h1 : diagUnit i (1:Fˣ) = 1 := by
      apply Units.ext
      simp [diagUnit]
    rw [← h1]
    exact (diagCont i).continuousAt.tendsto.comp he
  have fin (f : DE) : Set.Finite {n : ℕ | W (χ n) f ≠ 0} := by
    obtain ⟨T,ho,_,ht⟩ := stab f
    apply finite_weights (fun n x => W (χ n) x) f g hg _ hne
    filter_upwards [ho.mem_nhds T.one_mem] with v hv n hn
    subst v
    have eq := heqW (χ n) (g n) f f (fun y => (ht _ (T.inv_mem hv) y).symm)
    have d : Matrix.GeneralLinearGroup.det (g n) = θ (1,u n) := by
      simp [g,diagUnit,Matrix.GeneralLinearGroup.det]
    rw [d] at eq
    exact eq
  refine ⟨hk ▸ hGc,hk ▸ hGo,?_,fin,fun f => fin (𝓕 f),?_⟩
  · intro f
    rw [← hk]
    exact stab f
  intro coeff
  obtain ⟨S,hS⟩ := combine (fun n => W (χ n)) fin coeff
  refine ⟨S,hS,?_,?_,fun K T hk ho _ => bound S K T hk ho, fun f => hS (𝓕 f),
    fun K T hk ho _ => bound (S.comp 𝓕.toLinearMap) K T hk ho⟩
  · intro g f h hd he
    rw [(hS h).2,(hS f).2]
    apply tsum_congr
    intro n
    simp [heqW (χ n) g f h he,hd]
  · intro f hz
    rw [(hS f).2]
    trans ∑' _ : ℕ, (0 : ℂ)
    swap
    · simp
    apply tsum_congr
    intro n
    rw [hW]
    apply mul_eq_zero_of_right
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ O from ae_iff.mpr hμ] with x hx
    obtain ⟨k,rfl⟩ := hx
    obtain ⟨y,hy,g,hg,he⟩ := hsat _ (nilAct k J (nilJ F a))
    rw [show j (Ad k J) = A g y from he,hz y hy g hg,zero_mul]
    rfl
