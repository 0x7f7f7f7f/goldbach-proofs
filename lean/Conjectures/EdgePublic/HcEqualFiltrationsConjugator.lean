import Mathlib

open Filter

theorem hc_inv_mul_coe {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) F)ˣ) :
    (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) = 1 :=
  Units.inv_mul A

theorem hc_mul_inv_coe {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) F)ˣ) :
    (A : Matrix (Fin n) (Fin n) F) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) = 1 :=
  Units.mul_inv A

theorem hc_tendsto_pow_pos {F : Type*} [NontriviallyNormedField F]
    (d : ℕ) (hd : 0 < d) :
    Filter.Tendsto (fun s : F => s ^ d) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds 0) := by
  have h := (continuous_pow d).tendsto (0 : F)
  rw [zero_pow (Nat.pos_iff_ne_zero.mp hd)] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem hc_tendsto_zpow_pos {F : Type*} [NontriviallyNormedField F]
    (m : ℤ) (hm : 0 < m) :
    Filter.Tendsto (fun s : F => s ^ m) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds 0) := by
  have hd : 0 < m.toNat := by omega
  have h := hc_tendsto_pow_pos (F := F) m.toNat hd
  have he : (fun s : F => s ^ m) = (fun s : F => s ^ m.toNat) := by
    funext s
    calc s ^ m = s ^ ((m.toNat : ℤ)) := by rw [Int.toNat_of_nonneg hm.le]
      _ = s ^ m.toNat := zpow_natCast s m.toNat
  rwa [he]

theorem hc_scale {F : Type*} [NontriviallyNormedField F]
    (s : F) (hs : s ≠ 0) (a b : ℤ) (x : F) :
    s ^ (a - b) * x = s ^ a * x * s⁻¹ ^ b := by
  rw [inv_zpow, zpow_sub₀ hs, div_eq_mul_inv]
  ring

theorem hc_diag_entry_gen {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (a b : Fin n → F) (c : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (Matrix.diagonal a * c * Matrix.diagonal b) i j = a i * c i j * b j := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem hc_curve_limit {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (c : Matrix (Fin n) (Fin n) F) (w z : Fin n → ℤ)
    (hvan : ∀ i j, w i < z j → c i j = 0) :
    Filter.Tendsto
      (fun s : F => Matrix.diagonal (fun i => s ^ w i) * c *
        Matrix.diagonal (fun i => s⁻¹ ^ z i))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds (Matrix.of (fun i j => if w i = z j then c i j else 0))) := by
  have hX : ∀ i j, Filter.Tendsto
      (fun s : F => (Matrix.diagonal (fun i => s ^ w i) * c *
        Matrix.diagonal (fun i => s⁻¹ ^ z i)) i j)
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds ((Matrix.of (fun i j => if w i = z j then c i j else 0)) i j)) := by
    intro i j
    simp only [hc_diag_entry_gen, Matrix.of_apply]
    rcases lt_trichotomy (w i) (z j) with hlt | heq | hgt
    · have h0 : c i j = 0 := hvan i j hlt
      simp [h0, ne_of_lt hlt]
    · simp only [heq, ↓reduceIte]
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := by simpa using hs
      show c i j = s ^ z j * c i j * s⁻¹ ^ z j
      rw [inv_zpow]
      calc c i j = c i j * (s ^ z j * (s ^ z j)⁻¹) := by
            rw [mul_inv_cancel₀ (zpow_ne_zero _ hs0), mul_one]
        _ = s ^ z j * c i j * (s ^ z j)⁻¹ := by ring
    · simp only [ne_of_gt hgt, ↓reduceIte]
      have hlim : Filter.Tendsto (fun s : F => s ^ (w i - z j) * c i j)
          (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds 0) := by
        simpa using (hc_tendsto_zpow_pos (F := F) (w i - z j)
          (sub_pos.mpr hgt)).mul (tendsto_const_nhds (x := c i j))
      apply Filter.Tendsto.congr' _ hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := by simpa using hs
      show s ^ (w i - z j) * c i j = s ^ w i * c i j * s⁻¹ ^ z j
      exact hc_scale s hs0 (w i) (z j) (c i j)
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => hX i j))

theorem hc_trunc_mul {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (c d : Matrix (Fin n) (Fin n) F) (w z v : Fin n → ℤ)
    (hc : ∀ i j, w i < z j → c i j = 0)
    (hd : ∀ j i, z j < v i → d j i = 0) :
    Matrix.of (fun i j => if w i = z j then c i j else 0) *
      Matrix.of (fun j i => if z j = v i then d j i else 0)
      = Matrix.of (fun i i' => if w i = v i' then (c * d) i i' else 0) := by
  have hterm : ∀ (i i' j : Fin n),
      (if w i = z j then c i j else 0) * (if z j = v i' then d j i' else 0)
        = if w i = v i' then c i j * d j i' else 0 := by
    intro i i' j
    by_cases h : w i = v i'
    · rw [if_pos h]
      by_cases h1 : w i = z j
      · have h2 : z j = v i' := h1.symm.trans h
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1, zero_mul]
        rcases lt_trichotomy (w i) (z j) with hlt | heq | hgt
        · rw [hc i j hlt, zero_mul]
        · exact absurd heq h1
        · have hd0 : d j i' = 0 := hd j i' (by omega)
          rw [hd0, mul_zero]
    · rw [if_neg h]
      by_cases h1 : w i = z j
      · by_cases h2 : z j = v i'
        · exact absurd (h1.trans h2) h
        · rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  ext i i'
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_congr rfl (fun j _ => hterm i i' j)]
  by_cases h : w i = v i' <;> simp [h, Matrix.mul_apply]

theorem hc_of_ite_eq_one {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (e : Matrix (Fin n) (Fin n) F) (w : Fin n → ℤ) (he : e = 1) :
    Matrix.of (fun i j => if w i = w j then e i j else 0) = 1 := by
  ext i j
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [he]
  · by_cases hw : w i = w j <;> simp [hw, he, Matrix.one_apply, hij]

theorem hc_col_inv {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (t : Fin n) :
    (↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec
        (fun j => (A : Matrix (Fin n) (Fin n) F) j t) = Pi.single t 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, ← Matrix.mul_apply,
    Pi.single_apply, Matrix.one_apply]

theorem hc_coord_vanish {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ) (k : ℤ)
    (y : Fin n → F)
    (hy : y ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧
      y = fun j => (A : Matrix (Fin n) (Fin n) F) j i})
    (i : Fin n) (hi : w i < k) :
    ((↑(A⁻¹) : Matrix (Fin n) (Fin n) F).mulVec y) i = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      rw [hc_col_inv A t]
      have hne : t ≠ i := by
        intro hti
        subst hti
        omega
      simp [Pi.single_apply, hne]
  | zero =>
      simp
  | add x y _ _ hx hy =>
      have h := congrFun (map_add
        (Matrix.mulVecLin (↑(A⁻¹) : Matrix (Fin n) (Fin n) F)) x y) i
      simp only [Matrix.mulVecLin_apply] at h
      rw [h]
      change ((↑(A⁻¹) : Matrix (Fin n) (Fin n) F).mulVec x) i
        + ((↑(A⁻¹) : Matrix (Fin n) (Fin n) F).mulVec y) i = 0
      rw [hx, hy]
      simp
  | smul r x _ hx =>
      have h := congrFun (map_smul
        (Matrix.mulVecLin (↑(A⁻¹) : Matrix (Fin n) (Fin n) F)) r x) i
      simp only [Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h, hx]
      simp

theorem hc_entry_col {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (A B : (Matrix (Fin n) (Fin n) F)ˣ) (i j : Fin n) :
    ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) i j
      = ((↑(A⁻¹) : Matrix (Fin n) (Fin n) F).mulVec
          (fun t => (B : Matrix (Fin n) (Fin n) F) t j)) i := by
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem hc_s7c : ∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ),
    (∀ k : ℤ,
      Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧
          y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} =
      Submodule.span F {y : Fin n → F | ∃ i, k ≤ z i ∧
          y = fun j => (B : Matrix (Fin n) (Fin n) F) j i}) →
    ∃ h : (Matrix (Fin n) (Fin n) F)ˣ,
      Filter.Tendsto
        (fun s : F =>
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((B : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s⁻¹ ^ z i) *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)))
        (nhdsWithin 0 ({0}ᶜ : Set F))
        (nhds ((h) : Matrix (Fin n) (Fin n) F)) ∧
      Filter.Tendsto
        (fun s : F =>
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((h) : Matrix (Fin n) (Fin n) F) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s⁻¹ ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))
        (nhdsWithin 0 ({0}ᶜ : Set F))
        (nhds (1 : Matrix (Fin n) (Fin n) F)) ∧
      ∀ s : F,
        ((h) : Matrix (Fin n) (Fin n) F) *
          ((B : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ z i) *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
          (↑h⁻¹ : Matrix (Fin n) (Fin n) F) =
        (A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
  intro F _ n A B w z heq
  set c : Matrix (Fin n) (Fin n) F :=
    (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F) with hcdef
  set d : Matrix (Fin n) (Fin n) F :=
    (↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) with hddef
  set T : Matrix (Fin n) (Fin n) F :=
    Matrix.of (fun i j => if w i = z j then c i j else 0) with hTdef
  set T' : Matrix (Fin n) (Fin n) F :=
    Matrix.of (fun j i => if z j = w i then d j i else 0) with hT'def
  have hcd : c * d = 1 := by
    rw [hcdef, hddef]
    calc ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) *
          ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F))
        = (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            ((B : Matrix (Fin n) (Fin n) F) *
              (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
            (A : Matrix (Fin n) (Fin n) F) := by
          simp only [mul_assoc]
      _ = 1 := by simp [hc_mul_inv_coe B, hc_inv_mul_coe A]
  have hdc : d * c = 1 := by
    rw [hcdef, hddef]
    calc ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) *
          ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F))
        = (↑B⁻¹ : Matrix (Fin n) (Fin n) F) *
            ((A : Matrix (Fin n) (Fin n) F) *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
            (B : Matrix (Fin n) (Fin n) F) := by
          simp only [mul_assoc]
      _ = 1 := by simp [hc_mul_inv_coe A, hc_inv_mul_coe B]
  have hvan1 : ∀ i j, w i < z j → c i j = 0 := by
    intro i j hij
    have hcol : (fun t => (B : Matrix (Fin n) (Fin n) F) t j) ∈
        Submodule.span F {y : Fin n → F | ∃ i, z j ≤ z i ∧
          y = fun t => (B : Matrix (Fin n) (Fin n) F) t i} :=
      Submodule.subset_span ⟨j, le_refl _, rfl⟩
    rw [← heq (z j)] at hcol
    have h0 := hc_coord_vanish A w (z j) _ hcol i hij
    rw [hcdef]
    rw [hc_entry_col A B i j]
    exact h0
  have hvan2 : ∀ j i, z j < w i → d j i = 0 := by
    intro j i hji
    have hcol : (fun t => (A : Matrix (Fin n) (Fin n) F) t i) ∈
        Submodule.span F {y : Fin n → F | ∃ i', w i ≤ w i' ∧
          y = fun t => (A : Matrix (Fin n) (Fin n) F) t i'} :=
      Submodule.subset_span ⟨i, le_refl _, rfl⟩
    rw [heq (w i)] at hcol
    have h0 := hc_coord_vanish B z (w i) _ hcol j hji
    rw [hddef]
    rw [hc_entry_col B A j i]
    exact h0
  have hTT' : T * T' = 1 := by
    have h := hc_trunc_mul c d w z w hvan1 hvan2
    rw [← hTdef, ← hT'def] at h
    rw [h]
    exact hc_of_ite_eq_one (c * d) w hcd
  have hT'T : T' * T = 1 := by
    have h := hc_trunc_mul d c z w z hvan2 hvan1
    rw [← hTdef, ← hT'def] at h
    rw [h]
    exact hc_of_ite_eq_one (d * c) z hdc
  have hTvan : ∀ i j, w i < z j → T i j = 0 := by
    intro i j hij
    rw [hTdef]
    simp [Matrix.of_apply, ne_of_lt hij]
  have htruncT : Matrix.of (fun i j => if w i = z j then T i j else 0) = T := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases h : w i = z j
    · rw [if_pos h]
    · rw [if_neg h, hTdef]
      simp [Matrix.of_apply, h]
  have htruncD : Matrix.of (fun i j => if w i = w j then (T * d) i j else 0)
      = 1 := by
    have h := hc_trunc_mul T d w z w hTvan hvan2
    rw [htruncT, ← hT'def, hTT'] at h
    exact h.symm
  have hDvan : ∀ i j, w i < w j → (T * d) i j = 0 := by
    intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : w i = z k
    · have hd0 : d k j = 0 := hvan2 k j (by omega)
      rw [hd0, mul_zero]
    · have hT0 : T i k = 0 := by
        rw [hTdef]
        simp [Matrix.of_apply, h]
      rw [hT0, zero_mul]
  refine ⟨⟨(A : Matrix (Fin n) (Fin n) F) * T *
      (↑B⁻¹ : Matrix (Fin n) (Fin n) F),
    (B : Matrix (Fin n) (Fin n) F) * T' *
      (↑A⁻¹ : Matrix (Fin n) (Fin n) F), ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : ((A : Matrix (Fin n) (Fin n) F) * T *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((B : Matrix (Fin n) (Fin n) F) * T' *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
      = (A : Matrix (Fin n) (Fin n) F) * (T *
          (((↑B⁻¹ : Matrix (Fin n) (Fin n) F) *
            (B : Matrix (Fin n) (Fin n) F)) * T')) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
        noncomm_ring
    rw [h1, hc_inv_mul_coe B, one_mul, hTT', mul_one, hc_mul_inv_coe A]
  · have h1 : ((B : Matrix (Fin n) (Fin n) F) * T' *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((A : Matrix (Fin n) (Fin n) F) * T *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F))
      = (B : Matrix (Fin n) (Fin n) F) * (T' *
          (((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (A : Matrix (Fin n) (Fin n) F)) * T)) *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F) := by
        noncomm_ring
    rw [h1, hc_inv_mul_coe A, one_mul, hT'T, mul_one, hc_mul_inv_coe B]
  · have hlim := hc_curve_limit c w z hvan1
    rw [← hTdef] at hlim
    have hmul := ((tendsto_const_nhds
      (x := (A : Matrix (Fin n) (Fin n) F))).mul hlim).mul
      (tendsto_const_nhds (x := (↑B⁻¹ : Matrix (Fin n) (Fin n) F)))
    apply Filter.Tendsto.congr _ hmul
    intro s
    symm
    show ((A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((B : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s⁻¹ ^ z i) *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F))
      = (A : Matrix (Fin n) (Fin n) F) *
          (Matrix.diagonal (fun i => s ^ w i) * c *
            Matrix.diagonal (fun i => s⁻¹ ^ z i)) *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F)
    rw [hcdef]
    noncomm_ring
  · have hlim := hc_curve_limit (T * d) w w hDvan
    rw [htruncD] at hlim
    have hmul := ((tendsto_const_nhds
      (x := (A : Matrix (Fin n) (Fin n) F))).mul hlim).mul
      (tendsto_const_nhds (x := (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))
    have hA1 : (A : Matrix (Fin n) (Fin n) F) * 1 *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F) = 1 := by
      simp [hc_mul_inv_coe A]
    rw [hA1] at hmul
    apply Filter.Tendsto.congr _ hmul
    intro s
    symm
    show ((A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((A : Matrix (Fin n) (Fin n) F) * T *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s⁻¹ ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
      = (A : Matrix (Fin n) (Fin n) F) *
          (Matrix.diagonal (fun i => s ^ w i) * (T * d) *
            Matrix.diagonal (fun i => s⁻¹ ^ w i)) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
    rw [hddef]
    calc ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((A : Matrix (Fin n) (Fin n) F) * T *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s⁻¹ ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
        = (A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
              (A : Matrix (Fin n) (Fin n) F)) * T *
            ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) *
              (A : Matrix (Fin n) (Fin n) F)) *
            Matrix.diagonal (fun i => s⁻¹ ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          noncomm_ring
      _ = (A : Matrix (Fin n) (Fin n) F) *
            (Matrix.diagonal (fun i => s ^ w i) *
              (T * ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) *
                (A : Matrix (Fin n) (Fin n) F))) *
              Matrix.diagonal (fun i => s⁻¹ ^ w i)) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          simp only [hc_inv_mul_coe A, mul_one, one_mul, ← mul_assoc]
  · intro s
    have hinter : T * Matrix.diagonal (fun i => s ^ z i)
        = Matrix.diagonal (fun i => s ^ w i) * T := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : w i = z j
      · rw [← h]
        ring
      · have hT0 : T i j = 0 := by
          rw [hTdef]
          simp [Matrix.of_apply, h]
        rw [hT0]
        simp
    show ((A : Matrix (Fin n) (Fin n) F) * T *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((B : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s ^ z i) *
          (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
        ((B : Matrix (Fin n) (Fin n) F) * T' *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
      = (A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
    calc ((A : Matrix (Fin n) (Fin n) F) * T *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((B : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ z i) *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((B : Matrix (Fin n) (Fin n) F) * T' *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
        = (A : Matrix (Fin n) (Fin n) F) * T *
            ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) *
              (B : Matrix (Fin n) (Fin n) F)) *
            Matrix.diagonal (fun i => s ^ z i) *
            ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) *
              (B : Matrix (Fin n) (Fin n) F)) * T' *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          noncomm_ring
      _ = (A : Matrix (Fin n) (Fin n) F) *
            ((T * Matrix.diagonal (fun i => s ^ z i)) * T') *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          simp only [hc_inv_mul_coe B, mul_one, one_mul, ← mul_assoc]
      _ = (A : Matrix (Fin n) (Fin n) F) *
            ((Matrix.diagonal (fun i => s ^ w i) * T) * T') *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          rw [hinter]
      _ = (A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          rw [mul_assoc (Matrix.diagonal (fun i => s ^ w i)) T T', hTT']
          simp [mul_assoc]

theorem Conjectures.EdgePublic.HcEqualFiltrationsConjugator : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ),
    (∀ k : ℤ,
      Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧
          y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} =
      Submodule.span F {y : Fin n → F | ∃ i, k ≤ z i ∧
          y = fun j => (B : Matrix (Fin n) (Fin n) F) j i}) →
    ∃ h : (Matrix (Fin n) (Fin n) F)ˣ,
      Filter.Tendsto
        (fun s : F =>
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((B : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s⁻¹ ^ z i) *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)))
        (nhdsWithin 0 ({0}ᶜ : Set F))
        (nhds ((h) : Matrix (Fin n) (Fin n) F)) ∧
      Filter.Tendsto
        (fun s : F =>
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          ((h) : Matrix (Fin n) (Fin n) F) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s⁻¹ ^ w i) *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))
        (nhdsWithin 0 ({0}ᶜ : Set F))
        (nhds (1 : Matrix (Fin n) (Fin n) F)) ∧
      ∀ s : F,
        ((h) : Matrix (Fin n) (Fin n) F) *
          ((B : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i => s ^ z i) *
            (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
          (↑h⁻¹ : Matrix (Fin n) (Fin n) F) =
        (A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i => s ^ w i) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) := hc_s7c
