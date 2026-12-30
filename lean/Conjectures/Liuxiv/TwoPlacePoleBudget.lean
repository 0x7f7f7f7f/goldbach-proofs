import Mathlib

private theorem poleChar : ∀ (k : Type) [Field k] [Fintype k] (v w D : Polynomial k) (m b : ℕ),
    Irreducible v → Irreducible w → IsCoprime v w →
    D ≠ 0 → IsCoprime D v → IsCoprime D w → 0 < m →
    let F := RatFunc k
    let ok := fun x : F =>
      x.denom ∣ D ∧ IsCoprime x.denom v ∧ IsCoprime x.denom w ∧
        w ^ m ∣ x.num ∧ x.num.natDegree ≤ x.denom.natDegree + b
    ∀ x : F, ok x ↔ ∃ P : Polynomial k,
      (P.natDegree < D.natDegree + b + 1 - m * w.natDegree ∨ P = 0) ∧
      x = algebraMap (Polynomial k) F (w ^ m) * algebraMap (Polynomial k) F P /
        algebraMap (Polynomial k) F D := by
  intro k _ _ v w D m b _ hw _ hD hDv hDw _ F ok x
  have hw0 : w ^ m ≠ 0 := pow_ne_zero _ hw.ne_zero
  have hdeg (P : Polynomial k) (he : x.num * D = w ^ m * P * x.denom) :
      x.num.natDegree ≤ x.denom.natDegree + b ↔
        (P.natDegree < D.natDegree + b + 1 - m * w.natDegree ∨ P = 0) := by
    by_cases hp : P = 0
    · have hn : x.num = 0 := (mul_eq_zero.mp (he.trans (by simp [hp]))).resolve_right hD
      simp [hn, hp]
    have hn : x.num ≠ 0 := left_ne_zero_of_mul
      (he.symm ▸ mul_ne_zero (mul_ne_zero hw0 hp) x.denom_ne_zero : x.num * D ≠ 0)
    have hd := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_mul hn hD, Polynomial.natDegree_mul (mul_ne_zero hw0 hp)
      x.denom_ne_zero, Polynomial.natDegree_mul hw0 hp, Polynomial.natDegree_pow] at hd
    rw [or_iff_left hp]
    omega
  constructor
  · rintro ⟨⟨Q, hQ⟩, _, _, ⟨T, hT⟩, hx⟩
    have he : x.num * D = w ^ m * (T*Q) * x.denom := by rw [hQ, hT]; ring
    refine ⟨T*Q, (hdeg _ he).mp hx, ?_⟩
    rw [← map_mul]
    exact (RatFunc.num_mul_eq_mul_denom_iff hD).mp he
  · rintro ⟨P, hp, he⟩
    rw [← map_mul] at he
    have hd := (RatFunc.denom_dvd hD).mpr ⟨_, he⟩
    have hx := (RatFunc.num_mul_eq_mul_denom_iff hD).mpr he
    refine ⟨hd, hDv.of_isCoprime_of_dvd_left hd, hDw.of_isCoprime_of_dvd_left hd,
      ?_, (hdeg P hx).mpr hp⟩
    apply hDw.symm.pow_left.dvd_of_dvd_mul_right
    rw [hx]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

open Polynomial in
private theorem poleCoeff (k : Type) [Field k] (n : ℕ) :
    ∃ e : (Fin n → k) ≃ {P : Polynomial k // P.natDegree < n ∨ P = 0},
      ∀ c, algebraMap (Polynomial k) (RatFunc k) (e c).val =
        ∑ i, algebraMap k (RatFunc k) (c i) * (RatFunc.X : RatFunc k)^i.val := by
  have h (P : Polynomial k) : P ∈ degreeLT k n ↔ P.natDegree < n ∨ P = 0 := by
    rw [mem_degreeLT]
    by_cases hp : P = 0
    · simp [hp]
    rw [← natDegree_lt_iff_degree_lt hp, or_iff_left hp]
  refine ⟨(degreeLTEquiv k n).symm.toEquiv.trans (Equiv.subtypeEquivRight h), ?_⟩
  intro c
  change algebraMap (Polynomial k) (RatFunc k) (∑ i : Fin n, monomial i.val (c i)) = _
  simp only [← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow]
  rfl

private theorem poleEquiv {k : Type} [Field k] (w D : Polynomial k) (m n : ℕ)
    (hw : w ≠ 0) (hD : D ≠ 0) (ok : RatFunc k → Prop)
    (hc : ∀ x, ok x ↔ ∃ P : Polynomial k, (P.natDegree < n ∨ P=0) ∧
       x = algebraMap (Polynomial k) (RatFunc k) (w^m) *
         algebraMap (Polynomial k) (RatFunc k) P / algebraMap (Polynomial k) (RatFunc k) D) :
    ∃ e : {P : Polynomial k // P.natDegree < n ∨ P=0} ≃ {x : RatFunc k // ok x},
      ∀ P, (e P).val = algebraMap (Polynomial k) (RatFunc k) (w^m) *
        algebraMap (Polynomial k) (RatFunc k) P.val / algebraMap (Polynomial k) (RatFunc k) D := by
  classical
  let i := algebraMap (Polynomial k) (RatFunc k)
  have hi : Function.Injective i := RatFunc.algebraMap_injective k
  have wd : i (w^m) ≠ 0 := fun h => pow_ne_zero m hw (hi (h.trans (map_zero i).symm))
  have dd : i D ≠ 0 := fun h => hD (hi (h.trans (map_zero i).symm))
  let fn : {P : Polynomial k // P.natDegree < n ∨ P=0} → {x : RatFunc k // ok x} :=
    fun P => ⟨i (w^m) * i P.val / i D, (hc _).mpr ⟨P.val,P.property,rfl⟩⟩
  have bij : Function.Bijective fn := by
    constructor
    · intro P Q h
      have eq : i (w^m) * i P.val / i D = i (w^m) * i Q.val / i D :=
        congrArg Subtype.val h
      rw [div_eq_mul_inv,div_eq_mul_inv] at eq
      exact Subtype.ext (hi (mul_left_cancel₀ wd (mul_right_cancel₀ (inv_ne_zero dd) eq)))
    · rintro ⟨x,hx⟩
      obtain ⟨P,hP,rfl⟩ := (hc x).mp hx
      exact ⟨⟨P,hP⟩, rfl⟩
  exact ⟨Equiv.ofBijective fn bij,fun _ => rfl⟩

private theorem poleRest : (∀ (k : Type) [Field k] [Fintype k] (v w D : Polynomial k) (m b : ℕ),
    Irreducible v → Irreducible w → IsCoprime v w →
    D ≠ 0 → IsCoprime D v → IsCoprime D w → 0 < m →
    let F := RatFunc k
    let ok := fun x : F =>
      x.denom ∣ D ∧ IsCoprime x.denom v ∧ IsCoprime x.denom w ∧
        w ^ m ∣ x.num ∧ x.num.natDegree ≤ x.denom.natDegree + b
    let level := fun (I : Type) [DecidableEq I] (g : Matrix I I F) =>
      ∀ i j, ok ((g - 1) i j)
    (∀ x : F, ok x ↔ ∃ P : Polynomial k,
      (P.natDegree < D.natDegree + b + 1 - m * w.natDegree ∨ P = 0) ∧
      x = algebraMap (Polynomial k) F (w^m) * algebraMap (Polynomial k) F P /
        algebraMap (Polynomial k) F D) →
    ((∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 →
        g.transpose * !![0,1;-1,0] * g = !![0,1;-1,0] → level (Fin 2) g → g = 1) ↔
      D.natDegree + b < m * w.natDegree) ∧
    (D.natDegree + b < m * w.natDegree →
      ∀ (I Γ : Type) [Fintype I] [DecidableEq I] [Group Γ]
        (ρ : Γ →* Matrix.GeneralLinearGroup I F) (f : Γ → ℂ),
        Function.Injective ρ → f 1 ≠ 0 → (∀ γ, f γ ≠ 0 → level I (ρ γ).val) →
        (∀ γ, level I (ρ γ).val → γ = 1) ∧
          ∀ δ : Γ, Function.support (fun γ => f (γ * δ)) = {δ⁻¹} ∧
            (∑' γ : Γ, f (γ * δ)) = f 1 ∧ (∑' γ : Γ, f (γ * δ)) ≠ 0) ∧
    (∃ x : F, x ≠ 0 ∧ x.denom = 1 ∧ w ^ m ∣ x.num ∧
      ∀ c : k, (!![1,algebraMap k F c * x;0,1] : Matrix (Fin 2) (Fin 2) F).det = 1)) := by
  intro k _ _ v w D m b _ hw _ hD _ _ _ F ok level hchar
  have hzero : ok 0 := (hchar 0).mpr ⟨0, Or.inr rfl, by simp⟩
  have triv (h : D.natDegree + b < m * w.natDegree)
      (I : Type) [DecidableEq I] (g : Matrix I I F) (hg : level I g) : g = 1 := by
    apply sub_eq_zero.mp
    ext i j
    obtain ⟨P, hP, eq⟩ := (hchar _).mp (hg i j)
    have z : P = 0 := hP.resolve_left (by omega)
    rw [eq, z, map_zero, mul_zero, zero_div]
    rfl
  have hn : algebraMap (Polynomial k) F (w^m) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ hw.ne_zero)
  refine ⟨⟨?_, fun h g _ _ hg => triv h _ g hg⟩, ?_, ?_⟩
  · intro h
    by_contra hh
    let x : F := algebraMap (Polynomial k) F (w^m) / algebraMap (Polynomial k) F D
    have xn : x ≠ 0 := div_ne_zero hn (RatFunc.algebraMap_ne_zero hD)
    have ox : ok x := (hchar x).mpr ⟨1, Or.inl (by rw [Polynomial.natDegree_one]; omega),
      by rw [map_one, mul_one]⟩
    let g : Matrix (Fin 2) (Fin 2) F := !![1,x;0,1]
    have det : g.det = 1 := by simp [g, Matrix.det_fin_two]
    have symp : g.transpose * !![0,1;-1,0] * g = !![0,1;-1,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have lev : level (Fin 2) g := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [g, hzero, ox]
    have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) (h g det symp lev)
    exact xn (by simpa [g] using eq)
  · intro h I Γ _ _ _ ρ f inj h1 supp
    have unique (γ : Γ) (hl : level I (ρ γ).val) : γ = 1 := by
      apply inj
      rw [map_one]
      exact Units.ext (triv h _ _ hl)
    refine ⟨unique, fun δ => ?_⟩
    have zero (γ : Γ) (hne : γ ≠ δ⁻¹) : f (γ * δ) = 0 := by
      by_contra hne'
      exact hne (mul_eq_one_iff_eq_inv.mp (unique _ (supp _ hne')))
    have sm : (∑' γ : Γ, f (γ * δ)) = f 1 := by
      rw [tsum_eq_single δ⁻¹ zero, inv_mul_cancel]
    refine ⟨?_, sm, sm ▸ h1⟩
    ext γ
    change f (γ * δ) ≠ 0 ↔ γ = δ⁻¹
    exact ⟨fun hne => by_contra fun hne' => hne (zero γ hne'),
      fun he => by rw [he, inv_mul_cancel]; exact h1⟩
  · refine ⟨_, hn, RatFunc.denom_algebraMap _, ?_, fun c => ?_⟩
    · rw [RatFunc.num_algebraMap]
    · simp [Matrix.det_fin_two]

theorem Conjectures.Liuxiv.TwoPlacePoleBudget : (∀ (k : Type) [Field k] [Fintype k] (v w D : Polynomial k) (m b : ℕ),
    Irreducible v → Irreducible w → IsCoprime v w →
    D ≠ 0 → IsCoprime D v → IsCoprime D w → 0 < m →
    let F := RatFunc k
    let ok := fun x : F =>
      x.denom ∣ D ∧ IsCoprime x.denom v ∧ IsCoprime x.denom w ∧
        w ^ m ∣ x.num ∧ x.num.natDegree ≤ x.denom.natDegree + b
    let level := fun (I : Type) [DecidableEq I] (g : Matrix I I F) =>
      ∀ i j, ok ((g - 1) i j)
    (∃ f : (Fin (D.natDegree + b + 1 - m * w.natDegree) → k) ≃ {x : F // ok x},
      ∀ c, (f c).val =
        (algebraMap (Polynomial k) F (w ^ m)) *
          (∑ i, algebraMap k F (c i) * (RatFunc.X : RatFunc k) ^ i.val) / algebraMap (Polynomial k) F D) ∧
    ((∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 →
        g.transpose * !![0,1;-1,0] * g = !![0,1;-1,0] → level (Fin 2) g → g = 1) ↔
      D.natDegree + b < m * w.natDegree) ∧
    (D.natDegree + b < m * w.natDegree →
      ∀ (I Γ : Type) [Fintype I] [DecidableEq I] [Group Γ]
        (ρ : Γ →* Matrix.GeneralLinearGroup I F) (f : Γ → ℂ),
        Function.Injective ρ → f 1 ≠ 0 → (∀ γ, f γ ≠ 0 → level I (ρ γ).val) →
        (∀ γ, level I (ρ γ).val → γ = 1) ∧
          ∀ δ : Γ, Function.support (fun γ => f (γ * δ)) = {δ⁻¹} ∧
            (∑' γ : Γ, f (γ * δ)) = f 1 ∧ (∑' γ : Γ, f (γ * δ)) ≠ 0) ∧
    (∃ x : F, x ≠ 0 ∧ x.denom = 1 ∧ w ^ m ∣ x.num ∧
      ∀ c : k, (!![1,algebraMap k F c * x;0,1] : Matrix (Fin 2) (Fin 2) F).det = 1)) := by
  intro k _ _ v w D m b hv hw hvw hD hDv hDw hm F ok level
  classical
  have charac := poleChar k v w D m b hv hw hvw hD hDv hDw hm
  refine ⟨?_,poleRest k v w D m b hv hw hvw hD hDv hDw hm charac⟩
  let n := D.natDegree + b + 1 - m * w.natDegree
  obtain ⟨e,he⟩ := poleCoeff k n
  obtain ⟨f,hf⟩ := poleEquiv w D m n hw.ne_zero hD ok charac
  refine ⟨e.trans f,fun c => ?_⟩
  rw [Equiv.trans_apply,hf,he]
