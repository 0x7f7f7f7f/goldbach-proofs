import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped BigOperators


namespace SC

open SeedC03

lemma fiber_card_mul {F G : NF} (h : F ≤ G) (r : RP) (σ : Emb F r) :
    Nat.card {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ} *
      Module.finrank ℚ F = Module.finrank ℚ G := by
  letI : Algebra F G := (NF.incl h).toRingHom.toAlgebra
  letI : Algebra F (RFld r) := σ.toAlgebra
  haveI : Module.Finite ℚ G := inferInstanceAs (FiniteDimensional ℚ G)
  haveI : FiniteDimensional F G :=
    Module.Finite.of_restrictScalars_finite ℚ F G
  haveI : Module.Free F G := Module.Free.of_divisionRing F G
  haveI : Algebra.IsSeparable F G := inferInstance
  haveI : IsScalarTower ℚ F G := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    show algebraMap ℚ G x = NF.incl h (algebraMap ℚ F x)
    exact ((NF.incl h).commutes x).symm
  have e : {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ} ≃
      (G →ₐ[F] RFld r) :=
    { toFun := fun τ => ⟨τ.1, fun x => DFunLike.congr_fun τ.2 x⟩
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun x => φ.commutes x⟩
      left_inv := fun τ => by cases τ; rfl
      right_inv := fun φ => by ext x; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card F G (RFld r),
    Nat.mul_comm, Module.finrank_mul_finrank ℚ F G]

lemma expect_restrict {F G : NF} (h : F ≤ G) (r : RP)
    (φ : Emb F r → ℝ) :
    𝔼 τ : Emb G r, φ (τ.comp (NF.incl h).toRingHom) =
      𝔼 σ : Emb F r, φ σ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Finset.card_univ,
    ← Fintype.sum_fiberwise (fun τ : Emb G r => τ.comp (NF.incl h).toRingHom)
      (fun τ => φ (τ.comp (NF.incl h).toRingHom))]
  have hcardG : Fintype.card (Emb G r) = Module.finrank ℚ G :=
    NumberField.Embeddings.card G (RFld r)
  have hcardF : Fintype.card (Emb F r) = Module.finrank ℚ F :=
    NumberField.Embeddings.card F (RFld r)
  rw [hcardG, hcardF]
  have hinner : ∀ σ : Emb F r,
      (∑ τ : {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ},
        φ (τ.1.comp (NF.incl h).toRingHom)) =
      (Nat.card {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ} : ℝ) *
        φ σ := by
    intro σ
    calc (∑ τ : {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ},
          φ (τ.1.comp (NF.incl h).toRingHom))
        = ∑ _τ : {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ},
          φ σ :=
        Finset.sum_congr rfl fun τ _ => by rw [τ.2]
      _ = (Nat.card {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ} : ℝ) *
          φ σ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun σ _ => hinner σ)]
  -- fiber card is constant: use a fixed σ₀ to name it
  obtain ⟨σ₀⟩ : Nonempty (Emb F r) := inferInstance
  set k := Nat.card {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ₀}
  have hk : ∀ σ : Emb F r,
      Nat.card {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ} = k := by
    intro σ
    have h1 := fiber_card_mul h r σ
    have h2 := fiber_card_mul h r σ₀
    have hF : 0 < Module.finrank ℚ F := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_right hF (h1.trans h2.symm)
  rw [Finset.sum_congr rfl (fun σ _ => by rw [hk σ] : ∀ σ ∈ Finset.univ,
    (Nat.card {τ : Emb G r // τ.comp (NF.incl h).toRingHom = σ} : ℝ) *
      φ σ = (k : ℝ) * φ σ)]
  rw [← Finset.mul_sum]
  have hkG : k * Module.finrank ℚ F = Module.finrank ℚ G :=
    fiber_card_mul h r σ₀
  have hkpos : (0 : ℝ) < k := by
    have hF : (0 : ℝ) < Module.finrank ℚ F := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have hG : (0 : ℝ) < Module.finrank ℚ G := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := G)
    by_contra hc
    push_neg at hc
    have : (k : ℝ) = 0 := le_antisymm hc (by positivity)
    have hcast : ((k * Module.finrank ℚ F : ℕ) : ℝ) =
        (Module.finrank ℚ G : ℝ) := by exact_mod_cast hkG
    rw [Nat.cast_mul, this] at hcast
    simp at hcast
    linarith
  have hFpos : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcast : (Module.finrank ℚ G : ℝ) =
      (k : ℝ) * Module.finrank ℚ F := by
    have := hkG
    exact_mod_cast this.symm
  rw [hcast]
  field_simp

lemma refine_sum {F G : NF} (h : F ≤ G) (r : RP) (g : Sector F r → ℝ) :
    (∑ t : Sector G r, t.weight * g (t.down h)) =
      ∑ s : Sector F r, s.weight * g s := by
  rw [AV.sum_weight_mul, AV.sum_weight_mul]
  have hdown : ∀ τ : Emb G r, (Emb.av τ).down h =
      Emb.av (τ.comp (NF.incl h).toRingHom) := fun τ => rfl
  simp only [hdown]
  exact expect_restrict h r (fun σ => g (Emb.av σ))

lemma field_formula (d : Bill) (r : RP) (F : NF)
    (hF : ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → d v = d w) :
    (∑ s : Sector F r, s.weight * d s.lift) = d.localDeg r := by
  classical
  set F₀ := d.field.choose with hF₀
  have h₀ : ∀ ⦃q : RP⦄ ⦃v w : Abs q⦄,
      v.restr F₀ = w.restr F₀ → d v = d w := d.field.choose_spec
  -- both sums equal the sum over the common refinement F ⊔ F₀
  have key : ∀ {H : NF}, F ≤ H → F₀ ≤ H →
      (∑ t : Sector H r, t.weight * d t.lift) =
        ∑ s : Sector F r, s.weight * d s.lift := by
    intro H hFH h₀H
    have hval : ∀ t : Sector H r, d t.lift = d (t.down hFH).lift := by
      intro t
      apply hF
      show t.lift.restr F = (t.down hFH).lift.restr F
      rw [AV.restr_lift, ← AV.down_restr, AV.restr_lift]
    refine Eq.trans (Finset.sum_congr rfl ?_) (refine_sum hFH r
      (fun s => d s.lift))
    intro t _
    rw [hval t]
  have key₀ : (∑ t : Sector (F ⊔ F₀) r, t.weight * d t.lift) =
      d.localDeg r := by
    have hval : ∀ t : Sector (F ⊔ F₀) r,
        d t.lift = d (t.down le_sup_right).lift := by
      intro t
      apply h₀
      show t.lift.restr F₀ = (t.down le_sup_right).lift.restr F₀
      rw [AV.restr_lift, ← AV.down_restr, AV.restr_lift]
    refine Eq.trans (Finset.sum_congr rfl ?_) (refine_sum le_sup_right r
      (fun s => d s.lift))
    intro t _
    rw [hval t]
  rw [← key le_sup_left le_sup_right, key₀]

lemma invariant_sup (d : Bill) (r : RP) {F : NF}
    (hF : d.field.choose ≤ F) :
    ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → d v = d w := by
  intro v w hv
  exact d.field.choose_spec (AV.restr_mono hF hv)

lemma localDeg_add (d e : Bill) (r : RP) :
    (d + e).localDeg r = d.localDeg r + e.localDeg r := by
  classical
  set F := d.field.choose ⊔ e.field.choose with hF
  have hd := field_formula d r F (invariant_sup d r le_sup_left)
  have he := field_formula e r F (invariant_sup e r le_sup_right)
  have hde : ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (d + e) v = (d + e) w := by
    intro v w hv
    show d v + e v = d w + e w
    rw [invariant_sup d r le_sup_left hv, invariant_sup e r le_sup_right hv]
  have hsum := field_formula (d + e) r F hde
  rw [← hsum, ← hd, ← he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  show s.weight * (d s.lift + e s.lift) =
    s.weight * d s.lift + s.weight * e s.lift
  ring

lemma localDeg_neg (d : Bill) (r : RP) :
    (-d).localDeg r = -d.localDeg r := by
  classical
  set F := d.field.choose with hF
  have hd := field_formula d r F (invariant_sup d r le_rfl)
  have hneg : ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (-d) v = (-d) w := by
    intro v w hv
    show -d v = -d w
    rw [invariant_sup d r le_rfl hv]
  have hsum := field_formula (-d) r F hneg
  rw [← hsum, ← hd, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  show s.weight * (-d s.lift) = -(s.weight * d s.lift)
  ring

lemma localDeg_smul (c : ℝ) (d : Bill) (r : RP) :
    (c • d).localDeg r = c * d.localDeg r := by
  classical
  set F := d.field.choose with hF
  have hd := field_formula d r F (invariant_sup d r le_rfl)
  have hsm : ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F →
      (c • d) v = (c • d) w := by
    intro v w hv
    show c * d v = c * d w
    rw [invariant_sup d r le_rfl hv]
  have hsum := field_formula (c • d) r F hsm
  rw [← hsum, ← hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  show s.weight * (c * d s.lift) = c * (s.weight * d s.lift)
  ring

lemma localDeg_zero (r : RP) : (0 : Bill).localDeg r = 0 := by
  classical
  unfold Bill.localDeg
  apply Finset.sum_eq_zero
  intro s _
  show s.weight * (0 : ℝ) = 0
  simp

lemma summable_localDeg (d : Bill) :
    Summable fun r : RP => d.localDeg r := by
  classical
  have hcof := d.cofinite
  rw [Filter.eventually_cofinite] at hcof
  refine summable_of_ne_finset_zero (s := hcof.toFinset) ?_
  intro r hr
  rw [Set.Finite.mem_toFinset] at hr
  have hall : ∀ v, d.fn r v = 0 := Classical.byContradiction hr
  unfold Bill.localDeg
  apply Finset.sum_eq_zero
  intro s _
  show s.weight * d.fn r s.lift = 0
  rw [hall]
  simp

end SC

open SC

theorem Conjectures.Bsd.WavebBillDegField : (∀ (d e : Conjectures.Bsd.MegaC14C15.Bill) (r : Conjectures.Bsd.SeedC03.RP) (F : Conjectures.Bsd.SeedC03.NF) (c : ℝ), (∀ ⦃v w : Conjectures.Bsd.SeedC03.Abs r⦄, v.restr F = w.restr F → d v = d w) → (∑ s : Conjectures.Bsd.SeedC03.Sector F r, s.weight * d s.lift = d.localDeg r) ∧ (d + e).localDeg r = d.localDeg r + e.localDeg r ∧ (-d).localDeg r = -d.localDeg r ∧ (c • d).localDeg r = c * d.localDeg r ∧ (0 : Conjectures.Bsd.MegaC14C15.Bill).localDeg r = 0 ∧ (d + e).deg = d.deg + e.deg ∧ (-d).deg = -d.deg ∧ (c • d).deg = c * d.deg ∧ (0 : Conjectures.Bsd.MegaC14C15.Bill).deg = 0) := by
  intro d e r F c hF
  refine ⟨field_formula d r F hF, localDeg_add d e r, localDeg_neg d r,
    localDeg_smul c d r, localDeg_zero r, ?_, ?_, ?_, ?_⟩
  · show (∑' q, (d + e).localDeg q) =
      (∑' q, d.localDeg q) + ∑' q, e.localDeg q
    exact (tsum_congr fun q => localDeg_add d e q).trans
      ((summable_localDeg d).tsum_add (summable_localDeg e))
  · show (∑' q, (-d).localDeg q) = -∑' q, d.localDeg q
    rw [← tsum_neg]
    exact tsum_congr fun q => localDeg_neg d q
  · show (∑' q, (c • d).localDeg q) = c * ∑' q, d.localDeg q
    have h2 := ((summable_localDeg d).hasSum.mul_left c).tsum_eq
    rw [← h2]
    exact tsum_congr fun q => localDeg_smul c d q
  · show (∑' q, (0 : Bill).localDeg q) = 0
    simp only [localDeg_zero, tsum_zero]

