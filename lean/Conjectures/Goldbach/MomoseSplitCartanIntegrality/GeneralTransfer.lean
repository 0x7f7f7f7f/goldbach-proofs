import Conjectures.Goldbach.MomoseSplitCartanIntegrality.Transfer

-- SPDX-License-Identifier: Apache-2.0

/-!
Generalization of `CuspMove.move` and `CuspZeros.transfer` from a single
degree-one place to an arbitrary effective rational divisor `E` with `0 < E.deg`.
-/

section GeneralMove

open Curve Module CuspField Filter TensorProduct
open scoped Topology TensorProduct Classical

noncomputable section

namespace CuspMove

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]

/-- Complementary effective representatives for multiples of an effective divisor `E` of degree `d`. -/
structure DivPair (o : Place ℚ K) (E : Divisor ℚ K) (d c n : ℕ) where
  g : K
  h : K
  g_ne : g ≠ 0
  h_ne : h ≠ 0
  Z : Divisor ℚ K
  Y : Divisor ℚ K
  pos : 0 ≤ Z
  pos' : 0 ≤ Y
  deg : Z.deg = c
  deg' : Y.deg = c
  left : Z = div ℚ g + (point o (c + n * d) - n • E)
  pair : Z + Y = div ℚ h + point o (2 * c)

variable [IsFunctionField ℚ K] (D : Model p K)

theorem divPair_exists (r : Relation p D.x D.y) (E : Divisor ℚ K) (hE : 0 ≤ E)
    {d : ℕ} (hdeg : E.deg = d) (n : ℕ) : Nonempty (DivPair D.o E d (p ^ 2) n) := by
  have hEn : 0 ≤ n • E := nsmul_nonneg hE n
  have hdegn : (n • E).deg = (n * d : ℕ) := by
    rw [map_nsmul, hdeg, nsmul_eq_mul, Nat.cast_mul]
  obtain ⟨g, hg, hZ⟩ := positive_at D hEn hdegn r
  let Z := div ℚ g + (point D.o (p ^ 2 + n * d) - n • E)
  have hdegZ : Z.deg = p ^ 2 := by
    unfold Z
    rw [map_add, deg_div, map_sub, point_degree D.deg_o, hdegn]
    push_cast
    ring
  obtain ⟨h, hh, hY⟩ := positive_at D hZ hdegZ r
  let Y := div ℚ h + (point D.o (p ^ 2 + p ^ 2) - Z)
  have hdegY : Y.deg = p ^ 2 := by
    unfold Y
    rw [map_add, deg_div, map_sub, point_degree D.deg_o, hdegZ]
    push_cast
    ring
  refine ⟨⟨g, h, hg, hh, Z, Y, hZ, hY, hdegZ, hdegY, rfl, ?_⟩⟩
  unfold Y
  rw [two_mul]
  abel

variable {c n d : ℕ} {E : Divisor ℚ K}

def DivPair.productSection (G : DivPair D.o E d c n) : D.affineSections (2 * c) := by
  have hh : G.h ∈ D.V (2 * c) :=
    (Divisor.mem_sections_iff_div_add_nonneg G.h_ne).mpr
      (G.pair ▸ add_nonneg G.pos G.pos')
  exact ⟨⟨G.h, (D.mem_V.mp hh).1⟩, hh⟩

theorem DivPair.productSection_ne (G : DivPair D.o E d c n) : G.productSection D ≠ 0 :=
  fun e => G.h_ne (congrArg (fun f : D.affineSections (2 * c) => f.val.val) e)

theorem DivPair.product (G : DivPair D.o E d c n) (u : D.affineSections (4 * c))
    (hu : u ∈ withZeros D (4 * c) G.Z) (v : D.affineSections (4 * c))
    (hv : v ∈ withZeros D (4 * c) G.Y) :
    ∃ w : D.affineSections (6 * c), u.val * v.val = (G.productSection D).val * w.val := by
  have he : (point D.o (4 * c) - G.Z) + (point D.o (4 * c) - G.Y) =
      -div ℚ G.h + point D.o (6 * c) := by
    have h : point D.o (4 * c) + point D.o (4 * c) =
        point D.o (2 * c) + point D.o (6 * c) := by
      rw [← point_add, ← point_add, show 4 * c + 4 * c = 2 * c + 6 * c by omega]
    rw [sub_add_sub_comm, h, G.pair]
    abel
  have huv := Divisor.mul_mem_sections ((withZeros_mem D).mp hu) ((withZeros_mem D).mp hv)
  rw [he] at huv
  let z := (G.h)⁻¹ * (u.val.val * v.val.val)
  have hz : z ∈ D.V (6 * c) := by
    apply (Divisor.mul_mem_sections_iff (k := ℚ) (inv_ne_zero G.h_ne)).mpr
    rw [div_inv]
    exact huv
  refine ⟨⟨⟨z, (D.mem_V.mp hz).1⟩, hz⟩, ?_⟩
  apply Subtype.ext
  change u.val.val * v.val.val = G.h * z
  unfold z
  rw [mul_inv_cancel_left₀ G.h_ne]

def divMixedSpace (G : ∀ n, DivPair D.o E d c n) (k i j : ℕ) : Submodule ℚ D.o.affineRing :=
  affineZeros D (8 * c + k) ((G i).Z + (G j).Y)

omit [IsFunctionField ℚ K] in
theorem divMixedSpace_mono (G : ∀ n, DivPair D.o E d c n) : Monotone (divMixedSpace D G) :=
  fun _ _ h _ _ => affineZeros_mono D (Nat.add_le_add_left h _) _

omit [IsFunctionField ℚ K] in
theorem divMixedSpace_prod (G : ∀ n, DivPair D.o E d c n) (a : D.o.affineRing) :
    ∃ k, ∀ i j, ∀ u ∈ withZeros D (4 * c) (G i).Z, ∀ v ∈ withZeros D (4 * c) (G j).Y,
      a * (u.val * v.val) ∈ divMixedSpace D G k i j := by
  obtain ⟨k, hk⟩ := D.affine_iff.mp a.property
  refine ⟨k, fun i j u hu v hv => ?_⟩
  have h := Divisor.mul_mem_sections hk (Divisor.mul_mem_sections
    ((withZeros_mem D).mp hu) ((withZeros_mem D).mp hv))
  change a.val * (u.val.val * v.val.val) ∈
    (point D.o (8 * c + k) - ((G i).Z + (G j).Y)).sections
  have he : point D.o (8 * c + k) - ((G i).Z + (G j).Y) =
      point D.o k + ((point D.o (4 * c) - (G i).Z) + (point D.o (4 * c) - (G j).Y)) := by
    rw [show 8 * c = 4 * c + 4 * c by omega, point_add, point_add]
    abel
  rw [he]
  exact h

omit [IsFunctionField ℚ K] in
theorem divMixedSpace_le (G : ∀ n, DivPair D.o E d c n) (k i j : ℕ) :
    divMixedSpace D G k i j ≤ D.affineSections (8 * c + k) := by
  intro a ha
  exact Divisor.sections_mono (sub_le_self (point D.o (8 * c + k))
    (add_nonneg (G i).pos (G j).pos')) (show a.val ∈ (point D.o (8 * c + k) -
      ((G i).Z + (G j).Y)).sections from ha)

theorem divRepresentative (G : ∀ n, DivPair D.o E d c n) {i j k : ℕ} (hij : j < i)
    {w : D.o.affineRing} (hw : w ∈ divMixedSpace D G k i j) (hw₀ : w ≠ 0) :
    ∃ R : Divisor ℚ K, 0 ≤ R ∧ R.deg = ↑(6 * c + k) ∧
      div ℚ w.val + point D.o (8 * c + k) = R + ((G i).Z + (G j).Y) ∧
      ∃ f : K, f ≠ 0 ∧ div ℚ f =
        (i - j) • E - point D.o ((i - j) * d) - (R - point D.o (6 * c + k)) := by
  let R := div ℚ w.val + (point D.o (8 * c + k) - ((G i).Z + (G j).Y))
  have hn : w.val ≠ 0 := fun e => hw₀ (Subtype.ext e)
  have hR : 0 ≤ R := (Divisor.mem_sections_iff_div_add_nonneg hn).mp hw
  refine ⟨R, hR, ?_, ?_, (G i).g * (G j).h * (G j).g⁻¹ * w.val⁻¹,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (G i).g_ne (G j).h_ne)
      (inv_ne_zero (G j).g_ne)) (inv_ne_zero hn), ?_⟩
  · unfold R
    rw [map_add, deg_div, map_sub, map_add, (G i).deg, (G j).deg', point_degree D.deg_o]
    omega
  · unfold R
    abel
  · rw [Curve.div_mul (mul_ne_zero (mul_ne_zero (G i).g_ne (G j).h_ne) (inv_ne_zero (G j).g_ne))
        (inv_ne_zero hn),
      Curve.div_mul (mul_ne_zero (G i).g_ne (G j).h_ne) (inv_ne_zero (G j).g_ne),
      Curve.div_mul (G i).g_ne (G j).h_ne, Curve.div_inv, Curve.div_inv]
    have hz : (G j).Y = div ℚ (G j).h + point D.o (2 * c) - (G j).Z := by
      rw [← (G j).pair]
      abel
    have h₁ : point D.o (c + i * d) = point D.o (c + j * d) + point D.o ((i - j) * d) := by
      rw [← point_add]
      congr 1
      have : j * d + (i - j) * d = i * d := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hij.le]
      omega
    have h₂ : i • E = j • E + (i - j) • E := by
      rw [← add_nsmul, Nat.add_sub_of_le hij.le]
    have h₃ : point D.o (8 * c + k) = point D.o (2 * c) + point D.o (6 * c + k) := by
      rw [← point_add, show 2 * c + (6 * c + k) = 8 * c + k by omega]
    unfold R
    rw [hz, (G i).left, (G j).left, h₁, h₂, h₃]
    abel

omit [IsFunctionField ℚ K] in
theorem movable_divisor_of_accurate {p : ℕ} [Fact p.Prime]
    (D : Model p K) (r : Relation p D.x D.y)
    (C : Counter K) (hc : Accurate D r C)
    (E : Divisor ℚ K) (hE : 0 ≤ E) {d : ℕ} (hdeg : E.deg = d) :
    ∃ s : ℕ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (m : ℕ) (R : Divisor ℚ K),
      0 < m ∧ 0 ≤ R ∧ R.deg = s ∧ C.count ρ R = R.deg ∧
      ∃ f : K, f ≠ 0 ∧ div ℚ f =
        m • E - point D.o (m * d) - (R - point D.o s) := by
  have := D.functionField r
  obtain ⟨_, hDed, hFt⟩ := D.affine_structure r
  let c := p ^ 2
  let G : ∀ n, DivPair D.o E d c n := fun n => Classical.choice (divPair_exists D r E hE hdeg n)
  let P := fun n => withZeros D (4 * c) (G n).Z
  let Q := fun n => withZeros D (4 * c) (G n).Y
  obtain ⟨l, i, j, k, u, v, w, a, b, h, hij, hu, hv, hw, ha, hb, hh, hum, hvm, hwm, hd⟩ :=
    (D.chart r).mixed_sections p P Q
      (fun n => withZeros_rank D _ (G n).pos (G n).deg)
      (fun n => withZeros_rank D _ (G n).pos' (G n).deg')
      (fun n => (G n).productSection D) (fun n => (G n).productSection_ne D)
      (fun n => (G n).product D) (divMixedSpace D G) (divMixedSpace_mono D G)
      (divMixedSpace_prod D G)
  have h₁ := hc l (4 * c) (fun n => (u n).val) a ha (fun n => (u n).property) hum
  have h₂ := hc l (4 * c) (fun n => (v n).val) b hb (fun n => (v n).property) hvm
  have h₃ := hc l (8 * c + k) w h hh (fun n => divMixedSpace_le D G _ _ _ (hw n)) hwm
  refine ⟨6 * c + k, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₁, h₂, h₃] with ρ hρ h₁' h₂' h₃'
  obtain ⟨n, hn, ⟨hu₀, heu⟩, ⟨hv₀, hev⟩, hw₀, hew⟩ :=
    (hij.and (h₁'.and (h₂'.and h₃'))).exists
  obtain ⟨R, hR, hRdeg, he, hf⟩ := divRepresentative D G hn (hw n) hw₀
  have hU := C.lower_bound D (hu n) hu₀ hρ
  have hV := C.lower_bound D (hv n) hv₀ hρ
  rw [heu] at hU
  rw [hev] at hV
  rw [he, map_add, map_add] at hew
  refine ⟨i n - j n, R, Nat.sub_pos_of_lt hn, hR, hRdeg,
    (C.le_deg ρ hρ _ hR).antisymm ?_, hf⟩
  change (D.chart r).degree h + 6 * c ≤ (D.chart r).degree a + (D.chart r).degree b at hd
  omega

end CuspMove

end

end GeneralMove

section GeneralTransfer

open Curve ColemanLog CuspOperators CuspField.ClassicalJ CuspMove Filter
open scoped Classical Topology

noncomputable section

namespace CuspZeros

variable {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]

theorem move_divisor {K : Type} [Field K] [Algebra ℚ K]
    (D : CuspField.Model p K) (r : CuspField.Relation p D.x D.y)
    (E : Curve.Divisor ℚ K) (hE : 0 ≤ E) {d : ℕ} (hdeg : E.deg = d) :
    ∃ s : ℕ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (m : ℕ) (R : Curve.Divisor ℚ K),
      0 < m ∧ 0 ≤ R ∧ R.deg = s ∧ (fibres D r p).count ρ R = R.deg ∧
      isPrincipal (centered D.o (m • E) - centered D.o R) := by
  obtain ⟨s, hs⟩ := movable_divisor_of_accurate D r _ (accurate D r) E hE hdeg
  refine ⟨s, hs.mono fun ρ ⟨m, R, hm, hR, hRdeg, hrc, f, hf₀, hfdiv⟩ => ?_⟩
  refine ⟨m, R, hm, hR, hRdeg, hrc, ⟨f, hf₀, ?_⟩⟩
  rw [hfdiv, centered, centered, map_nsmul, hdeg, nsmul_eq_mul, hRdeg]
  simp only [point, Nat.cast_mul]

private theorem full_nsmul {K : Type} [Field K] [Algebra ℚ K]
    {o : Place ℚ K} {S : Fibres o ℓ} {E : Curve.Divisor ℚ K}
    (h : S.Full E) (m : ℕ) : S.Full (m • E) := by
  intro P hP
  apply h P
  by_contra hnot
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]

private theorem centered_nsmul {K : Type} [Field K] [Algebra ℚ K]
    (o : Place ℚ K) (E : Curve.Divisor ℚ K) (m : ℕ) :
    centered o (m • E) = (m : ℤ) • centered o E := by
  rw [centered, centered, map_nsmul, smul_sub, natCast_zsmul, Finsupp.smul_single,
    smul_eq_mul, nsmul_eq_mul]

theorem small_link_divisor (s : Finset Word) (b : Word → ℤ)
    {E : Curve.Divisor ℚ (K p)} (hE : 0 ≤ E) (hfull : (localFibres p ℓ).Full E)
    (hEo : E (model p).o = 0) (hsafe : SafeSupport p ((localFibres p ℓ).localize 1 E))
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (R : Curve.Divisor ℚ (K p)), 0 < m ∧ 0 ≤ R ∧ (localFibres p p).Full R ∧
      DiskHecke.small η (combo p s b ((localFibres p p).localize 1 (centered (model p).o R))) ∧
      Linked (localFibres p p) (localFibres p ℓ)
        (combo p s b ((localFibres p p).localize 1 (centered (model p).o R)))
        ((m : ℤ) • combo p s b ((localFibres p ℓ).localize 1 (centered (model p).o E))) := by
  let S := localFibres p p
  let T := localFibres p ℓ
  have hdeg_nonneg : 0 ≤ E.deg := by
    rw [Curve.Divisor.deg_eq_sum]
    exact Finset.sum_nonneg fun P _ => mul_nonneg (hE P) (Int.natCast_nonneg _)
  let d : ℕ := E.deg.toNat
  have hdeg : E.deg = d := (Int.toNat_of_nonneg hdeg_nonneg).symm
  obtain ⟨s', hm⟩ := move_divisor (model p) (relation p) E hE hdeg
  have hpos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hsmall, m, R, hm₀, hr, _, hrc, hpr⟩ :=
    (hpos.and ((combo_shrinks s b p hη).and hm)).exists
  have hf : S.Full R := full_of_count hr hrc
  refine ⟨m, R, hm₀, hr, hf, ?_, ?_⟩
  · rw [localize_centered]
    exact hsmall _ (small_center (small_of_count hr hrc) hρ _)
  · have hEo_m : (m • E) (model p).o = 0 := by
      rw [Finsupp.smul_apply, hEo, smul_zero]
    have hsafe_m : SafeSupport p (T.localize 1 (m • E)) := by
      rw [map_nsmul, ← natCast_zsmul]
      exact hsafe.smul (m : ℤ)
    have hl := link_combo hr (nsmul_nonneg hE m) hf (full_nsmul hfull m)
      hEo_m hsafe_m hpr s b
    rwa [centered_nsmul, map_zsmul, combo_smul] at hl

theorem transfer_divisor {s : Finset Word} {b : Word → ℤ}
    (hk : KillsFibres p s b)
    {E : Curve.Divisor ℚ (K p)} (hE : 0 ≤ E) (hfull : (localFibres p ℓ).Full E)
    (hEo : E (model p).o = 0) (hsafe : SafeSupport p ((localFibres p ℓ).localize 1 E)) :
    Vanishes p (combo p s b ((localFibres p ℓ).localize 1 (centered (model p).o E))) := by
  obtain ⟨η, hη, _, hinv⟩ := inverse (model p) (relation p) (expansion_x p)
  obtain ⟨m, R, hm, hr, hf, hs, hl⟩ := small_link_divisor s b hE hfull hEo hsafe hη
  apply vanish_cancel hm
  refine link_vanish hl ?_
  intro A hd ha he
  apply hinv A hd ha
  · rwa [he]
  rw [he]
  exact centered_vanish hk hr hf

end CuspZeros

end

end GeneralTransfer
