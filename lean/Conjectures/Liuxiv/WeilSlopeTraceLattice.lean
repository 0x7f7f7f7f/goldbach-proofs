import Mathlib

noncomputable section
namespace WeilX
open Filter Topology Matrix Polynomial
def Pure (p : ℕ) (P : Polynomial ℤ) : Prop :=
  (∃ r : ℕ, P.leadingCoeff = (p : ℤ)^r) ∧
  ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = 1
variable {p ℓ : ℕ} [Fact ℓ.Prime] {H : Type} [Group H] {n : ℕ}
abbrev Mat (ℓ n : ℕ) [Fact ℓ.Prime] := Matrix (Fin n) (Fin n) (Padic ℓ)
def UnitP (A : Mat ℓ n) : Prop :=
  ‖A.det‖ = 1 ∧ ∀ j : ℕ, ‖A.charpoly.coeff j‖ ≤ 1
def Lat (ρ : H →* Mat ℓ n) : Prop :=
  ∃ (B : Matrix.GeneralLinearGroup (Fin n) (Padic ℓ))
    (τ : H →* Matrix.GeneralLinearGroup (Fin n) (PadicInt ℓ)),
    ∀ g, ρ g * B.val = B.val * (τ g).val.map (fun t : PadicInt ℓ => (t : Padic ℓ))


theorem trCompact (ρ : H →* Mat ℓ n)
    (nd : ∀ X ∈ Submodule.span (Padic ℓ) (Set.range ρ),
      (∀ Y ∈ Submodule.span (Padic ℓ) (Set.range ρ), Matrix.trace (X * Y) = 0) → X = 0)
    (ht : ∀ g, ‖(ρ g).trace‖ ≤ 1) : IsCompact (closure (Set.range ρ)) := by
  let A := Submodule.span (Padic ℓ) (Set.range ρ)
  let T : A →ₗ[Padic ℓ] (H → Padic ℓ) :=
    { toFun := fun X g => Matrix.trace (X.val * ρ g)
      map_add' := by intro X Y; ext g; simp [add_mul]
      map_smul' := by intro a X; ext g; simp }
  have hk : T.ker = ⊥ := by
    rw [eq_bot_iff]
    intro X hx
    rw [LinearMap.mem_ker] at hx
    apply (Submodule.mem_bot _).mpr
    apply Subtype.ext
    apply nd _ X.property
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact congrFun hx g
    | zero => simp
    | add x y _ _ h1 h2 => simp [mul_add, h1, h2]
    | smul a x _ h1 => simp [h1]
  have hb : IsCompact {x : H → Padic ℓ | ∀ g, x g ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hA := ((LinearMap.isClosedEmbedding_of_injective hk).isCompact_preimage hb).image
    (continuous_subtype_val : Continuous (fun x : A => x.val))
  apply hA.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hA.isClosed
  rintro _ ⟨g,rfl⟩
  refine ⟨⟨ρ g,Submodule.subset_span (Set.mem_range_self g)⟩,?_,rfl⟩
  intro h
  change Matrix.trace (ρ g * ρ h) ∈ Metric.closedBall (0 : Padic ℓ) 1
  simpa only [Metric.mem_closedBall, dist_zero_right, ← map_mul] using ht (g * h)

theorem trUnit (A : Mat ℓ n) (ha : UnitP A) : ‖A.trace‖ ≤ 1 := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, norm_neg]
  unfold Polynomial.nextCoeff
  split
  · simp
  · apply ha.2

theorem trDense [TopologicalSpace H] (ρ : H →* Mat ℓ n) (hc : Continuous ρ)
    (S : Set H) (hS : Dense S) (ha : ∀ g ∈ S, ‖(ρ g).trace‖ ≤ 1) :
    ∀ g, ‖(ρ g).trace‖ ≤ 1 := by
  have hc' : Continuous (fun g => (ρ g).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hs : IsClosed {g | ‖(ρ g).trace‖ ≤ 1} :=
    isClosed_le hc'.norm continuous_const
  exact fun g => closure_minimal (show S ⊆ {g | ‖(ρ g).trace‖ ≤ 1} from ha) hs (hS g)

section

theorem ocConst (hp : p.Prime) (P : Polynomial ℤ) (h : Pure p P) :
    P.coeff 0 = P.leadingCoeff ∨ P.coeff 0 = -P.leadingCoeff := by
  let Q := P.map (algebraMap ℤ ℂ)
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hl : Q.leadingCoeff = (P.leadingCoeff : ℂ) := leadingCoeff_map_of_injective hinj P
  have hn : Q ≠ 0 := by
    obtain ⟨r, hr⟩ := h.1
    have hpn := hp.ne_zero
    intro hq
    rw [hq, leadingCoeff_zero, hr, Int.cast_pow, Int.cast_natCast] at hl
    exact (pow_ne_zero r (Nat.cast_ne_zero.mpr hpn)) hl.symm
  have ht : ‖Q.roots.prod‖ = 1 := by
    rw [Multiset.norm_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    exact h.2 z (by rw [← eval_map_algebraMap]; exact (mem_roots hn).mp hz)
  have hnrm : ‖(P.coeff 0 : ℂ)‖ = ‖(P.leadingCoeff : ℂ)‖ := by
    have hc : Q.coeff 0 = (P.coeff 0 : ℂ) := coeff_map _ _
    rw [← hc, (IsAlgClosed.splits Q).coeff_zero_eq_leadingCoeff_mul_prod_roots,
      norm_mul, ht, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hl]
  rw [Complex.norm_intCast, Complex.norm_intCast, abs_eq_abs] at hnrm
  exact_mod_cast hnrm

theorem ocPrime (hp : p.Prime) (hne : p ≠ ℓ) (L : Type)
    [NormedField L] [IsUltrametricDist L] (hl : ‖(ℓ : L)‖ < 1) : ‖(p : L)‖ = 1 := by
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one L p)
  by_contra! hlt
  obtain ⟨u, v, huv⟩ := ((Nat.coprime_primes hp (Fact.out : ℓ.Prime)).mpr hne).isCoprime
  have he : (u : L) * (p : L) + (v : L) * (ℓ : L) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → L) huv
  have hu (a : ℤ) (z : L) (hz : ‖z‖ < 1) : ‖(a : L) * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z)
      (IsUltrametricDist.norm_intCast_le_one L a)).trans_lt hz
  have hlt' := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (hu u _ hlt) (hu v _ hl))
  rw [he, norm_one] at hlt'
  exact lt_irrefl _ hlt'

theorem ocTerm {L : Type} [NormedField L] [IsUltrametricDist L]
    (s : Finset ℕ) (f : ℕ → L) (hs : (∑ i ∈ s, f i) = 0)
    (i : ℕ) (hi : i ∈ s) (hp : 0 < ‖f i‖) : ∃ j ∈ s, j ≠ i ∧ ‖f i‖ ≤ ‖f j‖ := by
  rw [← Finset.add_sum_erase s f hi] at hs
  have he : ‖f i‖ = ‖∑ j ∈ s.erase i, f j‖ := by
    rw [eq_neg_of_add_eq_zero_left hs, norm_neg]
  have hn : (s.erase i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [he, h, Finset.sum_empty, norm_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨j, hj, hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hn f
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
  exact ⟨j, hmem, hne, he.le.trans hj'⟩

theorem ocRoots (hp : p.Prime) (hne : p ≠ ℓ) (L : Type)
    [NormedField L] [IsUltrametricDist L] [CharZero L]
    (hl : ‖(ℓ : L)‖ < 1) (P : Polynomial ℤ) (h : Pure p P) (z : L)
    (hz : Polynomial.aeval z P = 0) : ‖z‖ = 1 := by
  have hlead : ‖(P.leadingCoeff : L)‖ = 1 := by
    obtain ⟨r, hr⟩ := h.1
    rw [hr, Int.cast_pow, Int.cast_natCast, norm_pow, ocPrime hp hne L hl, one_pow]
  have hconst : ‖(P.coeff 0 : L)‖ = 1 := by
    rcases ocConst hp P h with he | he
    · rwa [he]
    · rwa [he, Int.cast_neg, norm_neg]
  let f (i : ℕ) := (P.coeff i : L) * z^i
  have hs : (∑ i ∈ Finset.range (P.natDegree + 1), f i) = 0 := by
    simpa only [f, aeval_eq_sum_range, zsmul_eq_mul] using hz
  have hb (j : ℕ) : ‖f j‖ ≤ ‖z‖^j := by
    unfold f
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one L _)
  rcases lt_trichotomy ‖z‖ 1 with hlt | he | hgt
  · have h0 : ‖f 0‖ = 1 := by simp [f, hconst]
    obtain ⟨j, _, hj, hj'⟩ := ocTerm _ f hs 0 (by simp) (by rw [h0]; norm_num)
    rw [h0] at hj'
    exact False.elim ((pow_lt_one₀ (norm_nonneg z) hlt hj).not_ge (hj'.trans (hb j)))
  · exact he
  · have htop : ‖f P.natDegree‖ = ‖z‖^P.natDegree := by
      unfold f
      rw [norm_mul, norm_pow, ← leadingCoeff, hlead, one_mul]
    obtain ⟨j, hj, hj', hj''⟩ := ocTerm _ f hs P.natDegree (by simp)
      (by rw [htop]; positivity)
    rw [htop] at hj''
    rw [Finset.mem_range] at hj
    exact False.elim ((pow_lt_pow_right₀ hgt (show j < P.natDegree by omega)).not_ge
      (hj''.trans (hb j)))

end

section avOrbit
open scoped Matrix.Norms.Elementwise

theorem avFG (ρ : H →* Mat ℓ n) (hc : IsCompact (closure (Set.range ρ))) :
    (Submodule.span (PadicInt ℓ)
      (Set.range (fun p : H × Fin n => (ρ p.1).col p.2))).FG := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨u,hu⟩ := NormedField.exists_lt_norm (Padic ℓ) (max M 0)
  have hu0 := (le_max_right M 0).trans_lt hu
  have hne := norm_pos_iff.mp hu0
  let F : (Fin n → PadicInt ℓ) →ₗ[PadicInt ℓ] (Fin n → Padic ℓ) :=
    { toFun := fun x i => (x i : Padic ℓ) * u
      map_add' := by intro x y; funext i; simp [add_mul]
      map_smul' := by
        intro r x
        funext i
        change ((r * x i : PadicInt ℓ) : Padic ℓ) * u = r • ((x i : Padic ℓ) * u)
        rw [Algebra.smul_def, PadicInt.algebraMap_apply]
        exact mul_assoc .. }
  apply (Submodule.fg_range F).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,j⟩,rfl⟩
  have ht : ‖ρ g‖ ≤ M := hM (ρ g) (subset_closure ⟨g,rfl⟩)
  have hd (i : Fin n) : ‖ρ g i j / u‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ hu0,one_mul]
    exact (Matrix.norm_apply_le_norm _).trans (ht.trans ((le_max_left M 0).trans hu.le))
  refine ⟨fun i => ⟨_, hd i⟩,?_⟩
  funext i
  exact div_mul_cancel₀ _ hne

theorem avLat (ρ : H →* Mat ℓ n) (hc : IsCompact (closure (Set.range ρ))) : Lat ρ := by
  let L := Submodule.span (PadicInt ℓ)
    (Set.range (fun p : H × Fin n => (ρ p.1).col p.2))
  have hspan : Submodule.span (Padic ℓ) (L : Set (Fin n → Padic ℓ)) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun (Padic ℓ) (Fin n)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨(1,i),?_⟩
    change (ρ 1).col i = _
    rw [map_one,Pi.basisFun_apply]
    exact (Matrix.mulVec_single_one (1 : Mat ℓ n) i).symm.trans (Matrix.one_mulVec _)
  have : Submodule.IsLattice (Padic ℓ) L := Submodule.IsLattice.of_fg _ (avFG ρ hc)
  have hr := Submodule.IsLattice.finrank_span_eq_finrank (Padic ℓ) L
  rw [hspan,finrank_top,Module.finrank_pi,Fintype.card_fin] at hr
  have : Module.Free (PadicInt ℓ) L := Submodule.IsLattice.free (Padic ℓ) L
  have : Module.Finite (PadicInt ℓ) L := Submodule.IsLattice.finite (Padic ℓ) L
  let b := Module.finBasisOfFinrankEq (PadicInt ℓ) L hr.symm
  let B : Mat ℓ n := Matrix.of fun i j => (b j).val i
  have hB : IsUnit B := Matrix.linearIndependent_col_iff_isUnit.mp
    (Submodule.IsLattice.basis_linearIndependent (Padic ℓ) L b)
  let F (g : H) := (ρ g).mulVecLin.restrictScalars (PadicInt ℓ)
  have stable (g : H) : Set.MapsTo (F g) (↑L) (↑L) := by
    change L ≤ L.comap (F g)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,i⟩,rfl⟩
    change (ρ g) *ᵥ (ρ x).col i ∈ L
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, ← map_mul, Matrix.mulVec_single_one]
    exact Submodule.subset_span ⟨(g*x,i),rfl⟩
  let E : H →* Module.End (PadicInt ℓ) L := {
    toFun := fun g => (F g).restrict (stable g)
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (ρ 1) *ᵥ x.val = x.val
      rw [map_one, Matrix.one_mulVec]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (ρ (g*h)) *ᵥ x.val = (ρ g) *ᵥ (ρ h) *ᵥ x.val
      rw [map_mul,Matrix.mulVec_mulVec] }
  let τ := ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp E).toHomUnits
  refine ⟨hB.unit,τ,?_⟩
  intro g
  ext i j
  have hs : (∑ k, (b.repr (E g (b j)) k) • (b k).val) = (ρ g) *ᵥ (b j).val := by
    have h := congrArg L.subtype (b.sum_repr (E g (b j)))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  change ((ρ g) *ᵥ (b j).val) i =
    (B * (LinearMap.toMatrix b b (E g)).map (fun z : PadicInt ℓ => (z : Padic ℓ))) i j
  rw [← hs, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, Algebra.smul_def, PadicInt.algebraMap_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, mul_comm]
  rfl

end avOrbit

theorem wsUnits (ρ : H →* Mat ℓ n) (hl : Lat ρ) : ∀ g, UnitP (ρ g) := by
  obtain ⟨B,τ,h⟩ := hl
  intro g
  let f := algebraMap (PadicInt ℓ) (Padic ℓ)
  have hg : ρ g * B.val = B.val * (τ g).val.map f := h g
  constructor
  · have hd := congrArg Matrix.det hg
    rw [det_mul,det_mul,mul_comm (ρ g).det] at hd
    have he : (ρ g).det = f (τ g).val.det := by
      rw [RingHom.map_det]
      exact mul_left_cancel₀ B.det_ne_zero hd
    rw [he]
    exact PadicInt.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp (τ g).isUnit)
  · intro j
    rw [Matrix.charpoly_eq_of_mul_eq_mul B.det_ne_zero hg,Matrix.charpoly_map,Polynomial.coeff_map]
    exact PadicInt.norm_le_one _

theorem wsDiv (hp : p.Prime) (hne : p ≠ ℓ) (A : Mat ℓ n) (P : Polynomial ℤ)
    (h : Pure p P) (hd : A.charpoly ∣ P.map (Int.castRingHom (Padic ℓ))) : ‖A.trace‖ ≤ 1 := by
  obtain ⟨r,hr⟩ := h.1
  obtain ⟨Q,hQ⟩ := hd
  let v := NormedField.toAbsoluteValue (Padic ℓ)
  have hv : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm
  have hp1 : ‖(p : Padic ℓ)‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes (Fact.out : ℓ.Prime) hp).mpr hne.symm)
  have hq : ‖Q.leadingCoeff‖ = 1 := by
    have he := congrArg Polynomial.leadingCoeff hQ
    have hf : Function.Injective (Int.castRingHom (Padic ℓ)) := Int.cast_injective
    rw [leadingCoeff_mul,A.charpoly_monic.leadingCoeff,one_mul,
      leadingCoeff_map_of_injective hf,hr,map_pow,map_natCast] at he
    rw [← he,norm_pow,hp1,one_pow]
  have hq1 : 1 ≤ Q.gaussNorm v 1 := by
    have he := le_gaussNorm v Q (c:=1) zero_le_one Q.natDegree
    rw [coeff_natDegree,one_pow,mul_one] at he
    exact hq ▸ he
  have hprod : (P.map (Int.castRingHom (Padic ℓ))).gaussNorm v 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := exists_eq_gaussNorm v 1 (P.map (Int.castRingHom (Padic ℓ)))
    rw [hi,one_pow,mul_one,coeff_map]
    exact Padic.norm_int_le_one _
  rw [hQ,gaussNorm_mul hv zero_lt_one] at hprod
  have hA : A.charpoly.gaussNorm v 1 ≤ 1 :=
    (le_mul_of_one_le_right (gaussNorm_nonneg v _ zero_le_one) hq1).trans hprod
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,norm_neg,Polynomial.nextCoeff]
  split
  · simp
  · have he := le_gaussNorm v A.charpoly (c:=1) zero_le_one (A.charpoly.natDegree-1)
    rw [one_pow,mul_one] at he
    exact he.trans hA

end WeilX
end

theorem Conjectures.Liuxiv.WeilSlopeTraceLattice : (∀ (p ℓ : ℕ) [Fact ℓ.Prime], p.Prime → p ≠ ℓ →
    let pure := fun P : Polynomial ℤ =>
      (∃ r : ℕ, P.leadingCoeff = (p : ℤ)^r) ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = 1
    (∀ P, pure P → P.coeff 0 = P.leadingCoeff ∨ P.coeff 0 = -P.leadingCoeff) ∧
    (∀ (L : Type) [NormedField L] [IsUltrametricDist L] [CharZero L],
      ‖(ℓ : L)‖ < 1 → ∀ P, pure P → ∀ z : L, Polynomial.aeval z P = 0 → ‖z‖ = 1) ∧
    ∀ (H : Type) [Group H] [TopologicalSpace H] (n : ℕ),
      let I := Fin n
      let K := Padic ℓ
      let M := Matrix I I K
      ∀ (ρ : H →* M), Continuous ρ →
        let A := Submodule.span K (Set.range ρ)
        (∀ X ∈ A, (∀ Y ∈ A, Matrix.trace (X * Y) = 0) → X = 0) →
        let units := ∀ g : H, ‖(ρ g).det‖ = 1 ∧
          ∀ j : ℕ, ‖(ρ g).charpoly.coeff j‖ ≤ 1
        let lattice := ∃ (B : Matrix.GeneralLinearGroup I K)
          (τ : H →* Matrix.GeneralLinearGroup I (PadicInt ℓ)),
          ∀ g, ρ g * B.val = B.val * (τ g).val.map (fun t : PadicInt ℓ => (t : K))
        (units ↔ lattice) ∧ (lattice ↔ IsCompact (closure (Set.range ρ))) ∧
        ((∀ g, ‖Matrix.trace (ρ g)‖ ≤ 1) ↔ units) ∧
        ∀ S : Set H, Dense S →
          (∀ g ∈ S, ∃ P, pure P ∧ (ρ g).charpoly ∣ P.map (Int.castRingHom K)) →
          units ∧ lattice ∧ IsCompact (closure (Set.range ρ))) := by
  intro p ℓ inst hp hne pure
  refine ⟨WeilX.ocConst hp, WeilX.ocRoots hp hne, ?_⟩
  intro H _ _ n I K M ρ hc A nd u lat
  have tu : (∀ g, ‖(ρ g).trace‖ ≤ 1) → IsCompact (closure (Set.range ρ)) :=
    WeilX.trCompact ρ nd
  have ul : u → ∀ g, ‖(ρ g).trace‖ ≤ 1 := fun h g => WeilX.trUnit _ (h g)
  have lk : lat → u := WeilX.wsUnits ρ
  have kl : IsCompact (closure (Set.range ρ)) → lat := WeilX.avLat ρ
  refine ⟨⟨fun h => kl (tu (ul h)),lk⟩, ⟨fun h => tu (ul (lk h)),kl⟩,
    ⟨fun h => lk (kl (tu h)),ul⟩, ?_⟩
  intro S hs hx
  have hh := tu (WeilX.trDense ρ hc S hs (by
    intro g hg
    obtain ⟨P,hP,hD⟩ := hx g hg
    exact WeilX.wsDiv hp hne _ P hP hD))
  exact ⟨lk (kl hh), kl hh, hh⟩
