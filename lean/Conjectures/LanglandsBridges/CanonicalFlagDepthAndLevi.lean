import Mathlib

open PowerSeries in
private theorem cfExp {k : Type} [Field k] {x : PowerSeries k} (e : ℕ) (he : e ≠ 0)
    {m : ℕ} (hx : X^m ∣ x) : X^(e*m) ∣ expand e he x := by
  have h := map_dvd (expand e he) hx
  rwa [map_pow, expand_X, ← pow_mul] at h

open PowerSeries in
private theorem cfMin {k Γ : Type} [Field k] [Fintype Γ]
    (ht : Γ → ℕ) (hh : ∀ g, 0 < ht g)
    (z : Γ → PowerSeries k) (s : Γ) (q : ℕ) (hs : coeff q (z s) ≠ 0) :
    ∃ (l r : ℕ) (hr : r ≠ 0), l * ht s ≤ r * q ∧
      (∀ g, X^(l * ht g) ∣ expand r hr (z g)) ∧
      (∃ g, ¬ X^(l * ht g + 1) ∣ expand r hr (z g)) := by
  classical
  let a (g : Γ) := (z g).order.toNat
  have hzs : z s ≠ 0 := by intro h; simp [h] at hs
  let U := Finset.univ.filter fun g => z g ≠ 0
  have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzs⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image U (fun g => (a g : ℚ) / ht g) ⟨s,hsU⟩
  have hm (g : Γ) (hg : g ∈ U) : a b * ht g ≤ ht b * a g := by
    have hh' (u : Γ) : (0 : ℚ) < ht u := by exact_mod_cast hh u
    have e := (div_le_div_iff₀ (hh' b) (hh' g)).mp (hmin g hg)
    rw [mul_comm _ ((ht b : ℕ) : ℚ)] at e
    exact_mod_cast e
  refine ⟨a b, ht b, (hh b).ne', ?_, ?_, b, ?_⟩
  · have has : a s ≤ q := by
      by_contra! h
      exact hs (X_pow_dvd_iff.mp (X_pow_order_dvd (φ := z s)) q h)
    exact le_trans (hm s hsU) (Nat.mul_le_mul_left _ has)
  · intro g
    by_cases hg : z g = 0
    · simp [hg]
    exact dvd_trans (pow_dvd_pow X (hm g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)))
      (cfExp _ (hh b).ne' (X_pow_order_dvd (φ := z g)))
  · intro hd
    have h := X_pow_dvd_iff.mp hd (a b * ht b) (Nat.lt_succ_self _)
    rw [mul_comm, coeff_expand_mul] at h
    exact (coeff_order (Finset.mem_filter.mp hb).2) h


private theorem cfLeadEval {k Γ : Type} [Field k] [Fintype Γ]
    (ht : Γ → ℕ) (z b : Γ → PowerSeries k) (N l r : ℕ) (hr : r ≠ 0) (hl : 0 < l)
    (hb : ∀ i, PowerSeries.expand r hr (z i) = PowerSeries.X^(l*ht i) * b i)
    (f : MvPolynomial Γ (PowerSeries k))
    (hw : ∀ a ∈ f.support, N ≤ ∑ i, a i * ht i) :
    PowerSeries.coeff (l*N) (PowerSeries.expand r hr (MvPolynomial.eval z f)) =
      ∑ a ∈ f.support, if (∑ i, a i * ht i) = N then
        PowerSeries.coeff 0 (MvPolynomial.lcoeff (PowerSeries k) a f) *
        ∏ i, PowerSeries.constantCoeff (b i) ^ a i else 0 := by
  rw [MvPolynomial.eval_eq',map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hsum : (∑ i, l*ht i*a i) = l*(∑ i, a i * ht i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hprod : (∏ i, PowerSeries.expand r hr (z i)^a i) =
      PowerSeries.X^(l*(∑ i, a i * ht i)) * ∏ i, b i ^ a i := by
    simp only [hb,mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hsum]
  rw [map_mul,map_prod]
  simp only [map_pow]
  rw [hprod,mul_left_comm,PowerSeries.coeff_X_pow_mul']
  rcases (hw a ha).eq_or_lt with h|h
  · rw [h,ite_eq_left le_rfl,Nat.sub_self,ite_eq_left rfl,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul,PowerSeries.constantCoeff_expand,map_prod,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_pow,MvPolynomial.lcoeff_apply]
  · rw [ite_eq_right (Nat.mul_lt_mul_of_pos_left h hl).not_ge,ite_eq_right h.ne']


private theorem cfKey : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (r : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] (β : Γ → Fin r → ℕ)
      (B : Finset (Fin r)) (i : Fin r), i ∈ B →
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let ht := fun g : Γ => ∑ j, β g j
      let out := fun g : Γ => ∃ j ∈ B, β g j ≠ 0
      let mask := fun x : Γ → R => fun g => if out g then x g else 0
      let zeroAtOrigin := fun x : Γ → R => ∀ g, t ∣ x g
      let wt := fun a : Γ →₀ ℕ => ∑ g, a g * ht g
      ∀ (e : ℕ) (he : e ≠ 0) (v : Γ → R)
        (_P F : Γ → MvPolynomial Γ R),
        let _ram : R → R := fun f => PowerSeries.expand e he f
        let lead := fun (g : Γ) (y : Γ → k) =>
          ∑ a ∈ (F g).support,
            if wt a = 1 + ht g then
              PowerSeries.coeff 0 (MvPolynomial.lcoeff R a (F g)) * ∏ h, y h ^ a h
            else 0
        (∀ g, 0 < ht g) →
        mask v = v → zeroAtOrigin v →
        (∀ g, out g → ∀ a ∈ (F g).support, 1 + ht g ≤ wt a) →
        (∀ y : Γ → k, (∀ g, ¬ out g → y g = 0) →
          (∀ g, out g → lead g y = 0) → y = 0) →
        ∀ (z : Γ → R), mask z = z → zeroAtOrigin z →
        ∀ (l r : ℕ) (hr : r ≠ 0),
          (∀ g, t^(l * ht g) ∣ PowerSeries.expand r hr (z g)) →
          (∃ g, ¬ t^(l * ht g + 1) ∣ PowerSeries.expand r hr (z g)) →
          ∃ g, out g ∧ ¬ t^(l * (1 + ht g) + 1) ∣
            PowerSeries.expand r hr (MvPolynomial.eval z (F g))) := by
  intro k _ _ p _ _ n Γ _ _ β B i _ R t ht out mask zeroAtOrigin wt e he v P F ram lead
    _ _ _ hw hdet z hm hz l r hr hd hne
  obtain ⟨j,hj⟩ := hne
  have hl : 0 < l := by
    by_contra! h
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero h
    apply hj
    rw [hl0,zero_mul,zero_add,pow_one]
    change PowerSeries.X ∣ PowerSeries.expand r hr (z j)
    rw [PowerSeries.X_dvd_iff,PowerSeries.constantCoeff_expand]
    exact PowerSeries.X_dvd_iff.mp (hz j)
  choose b hb using hd
  let y : Γ → k := fun g => PowerSeries.constantCoeff (b g)
  have hcoeff (g : Γ) :
      PowerSeries.coeff (l * ht g) (PowerSeries.expand r hr (z g)) = y g := by
    rw [hb]
    change PowerSeries.coeff (l * ht g) (PowerSeries.X ^ (l * ht g) * b g) = _
    rw [PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hy (g : Γ) (hg : ¬ out g) : y g = 0 := by
    have hzg : z g = 0 := by
      have h := (congrFun hm g).symm
      change z g = if out g then z g else 0 at h
      rw [ite_eq_right hg] at h
      exact h
    rw [← hcoeff,hzg,map_zero,map_zero]
  by_contra! h
  have hy0 : y = 0 := by
    apply hdet y hy
    intro g hg
    have hzero := PowerSeries.X_pow_dvd_iff.mp (h g hg) (l*(1+ht g)) (Nat.lt_succ_self _)
    exact (cfLeadEval ht z b (1+ht g) l r hr hl hb (F g) (hw g hg)).symm.trans hzero
  have hbj : PowerSeries.X ∣ b j := PowerSeries.X_dvd_iff.mpr (congrFun hy0 j)
  apply hj
  rw [hb,pow_succ]
  exact mul_dvd_mul_left _ hbj


private theorem cfLevi : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (r : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] (β : Γ → Fin r → ℕ)
      (B : Finset (Fin r)) (i : Fin r), i ∈ B →
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let ht := fun g : Γ => ∑ j, β g j
      let out := fun g : Γ => ∃ j ∈ B, β g j ≠ 0
      let mask := fun x : Γ → R => fun g => if out g then x g else 0
      let zeroAtOrigin := fun x : Γ → R => ∀ g, t ∣ x g
      let wt := fun a : Γ →₀ ℕ => ∑ g, a g * ht g
      ∀ (e : ℕ) (he : e ≠ 0) (v : Γ → R)
        (P F : Γ → MvPolynomial Γ R),
        let ram : R → R := fun f => PowerSeries.expand e he f
        let lead := fun (g : Γ) (y : Γ → k) =>
          ∑ a ∈ (F g).support,
            if wt a = 1 + ht g then
              PowerSeries.coeff 0 (MvPolynomial.lcoeff R a (F g)) * ∏ h, y h ^ a h
            else 0
        (∀ g, 0 < ht g) →
        mask v = v → zeroAtOrigin v →
        (∀ g, out g → ∀ a ∈ (F g).support, 1 + ht g ≤ wt a) →
        (∀ y : Γ → k, (∀ g, ¬ out g → y g = 0) →
          (∀ g, out g → lead g y = 0) → y = 0) →
        (∀ x : Γ → R, zeroAtOrigin x →
          ∃ (z : Γ → R) (D M : Matrix Γ Γ R),
            mask z = z ∧ zeroAtOrigin z ∧
            (∀ g h, PowerSeries.coeff 0 (D g h) = if g = h then 1 else 0) ∧
            (∀ g h, β g i ≠ 0 → β h i = 0 → D g h = 0) ∧
            D.mulVec z = mask (ram ∘ x) - v ∧
            Function.Injective (fun u : Γ → R => M.mulVec u) ∧
            (∀ g h, M g h ≠ 0 → ∀ j ∈ B, β g j = β h j) ∧
            (∀ g, out g → MvPolynomial.eval z (F g) =
              ∑ h, M g h * ram (MvPolynomial.eval x (P h)))) →
        ∀ d : Fin r → ℕ,
          let grade := fun g : Γ => ∑ j, β g j * d j
          let _part := fun g : Γ => ∑ j ∈ B, β g j * d j
          let solvable := ∃ x : Γ → R, zeroAtOrigin x ∧
            ∀ g, t ^ grade g ∣ MvPolynomial.eval x (P g)
          let _n := Finset.univ.sup (fun g => if out g then 0 else grade g)
          (∀ y : Γ → R, mask y = y → zeroAtOrigin y → ram ∘ y = v →
            let levi := ∃ x : Γ → R, zeroAtOrigin x ∧ mask x = y ∧
              ∀ g, ¬ out g → t ^ grade g ∣ MvPolynomial.eval x (P g)
            (levi → solvable))) := by
  classical
  intro k _ _ p _ _ r Γ _ _ β B i _ R t ht out mask zeroAtOrigin wt
    e he v P F ram lead _ _ _ hwt _ hdata d grade part solvable n y _ _ hy levi hl
  obtain ⟨x, hx, hmask, hin⟩ := hl
  obtain ⟨z, D, M, _, _, hD, _, heq, hM, hblock, hF⟩ := hdata x hx
  -- The constant coefficient matrix is the identity, hence D is invertible.
  have hd0 : (PowerSeries.constantCoeff (R := k)).mapMatrix D = 1 := by
    ext g h
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hD g h
  have hd : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det, hd0, Matrix.det_one]
    exact isUnit_one
  have hmx : mask (ram ∘ x) = v := by
    rw [← hy, ← hmask]
    funext g
    by_cases hg : out g <;> simp [mask, ram, hg]
  have hz : z = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hd
    rw [heq, hmx, sub_self, Matrix.mulVec_zero]
  have hzero (g : Γ) (hg : out g) : MvPolynomial.eval z (F g) = 0 := by
    rw [hz, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      ← MvPolynomial.notMem_support_iff]
    intro h
    have hw := hwt g hg 0 h
    simp [wt] at hw
  -- Nonzero entries of M preserve all the coordinates used by the mask.
  have hcompat (g h : Γ) (hm : M g h ≠ 0) : out g ↔ out h := by
    constructor
    · rintro ⟨j, hj, hne⟩
      exact ⟨j, hj, (hblock g h hm j hj) ▸ hne⟩
    · rintro ⟨j, hj, hne⟩
      exact ⟨j, hj, (hblock g h hm j hj).symm ▸ hne⟩
  let u : Γ → R := fun h => ram (MvPolynomial.eval x (P h))
  have hu : mask u = 0 := by
    apply hM
    change M.mulVec (mask u) = M.mulVec 0
    rw [Matrix.mulVec_zero]
    funext g
    change (∑ h, M g h * mask u h) = 0
    by_cases hg : out g
    · rw [← hzero g hg, hF g hg]
      apply Finset.sum_congr rfl
      intro h _
      by_cases hm : M g h = 0
      · simp [hm]
      · simp [mask, (hcompat g h hm).mp hg, u]
    · apply Finset.sum_eq_zero
      intro h _
      by_cases hm : M g h = 0
      · simp [hm]
      · simp [mask, mt (hcompat g h hm).mpr hg]
  refine ⟨x, hx, fun g => ?_⟩
  by_cases hg : out g
  · have h0 : PowerSeries.expand e he (MvPolynomial.eval x (P g)) = 0 := by
      simpa [mask, hg, u, ram] using congrFun hu g
    have hz' : MvPolynomial.eval x (P g) = 0 := by
      ext m
      rw [← PowerSeries.coeff_expand_mul e he _ m, h0, map_zero, map_zero]
    rw [hz']
    exact dvd_zero _
  · exact hin g hg


private theorem cfCoeff (k : Type) [Field k] (Γ : Type) [Fintype Γ] [DecidableEq Γ]
    (D : Matrix Γ Γ (PowerSeries k)) (z : Γ → PowerSeries k) (u : Γ → ℕ)
    (hD : ∀ g h, PowerSeries.coeff 0 (D g h) = if g = h then 1 else 0)
    (hblock : ∀ g h, u g ≠ 0 → u h = 0 → D g h = 0)
    (q : ℕ) (s : Γ) (hs : u s ≠ 0)
    (hlow : ∀ j < q, ∀ g, u g ≠ 0 → PowerSeries.coeff j (D.mulVec z g) = 0) :
    PowerSeries.coeff q (D.mulVec z s) = PowerSeries.coeff q (z s) := by
  induction q using Nat.strong_induction_on generalizing s with
  | ind q ih =>
    have hz (j : ℕ) (hj : j < q) (g : Γ) (hg : u g ≠ 0) :
        PowerSeries.coeff j (z g) = 0 := by
      rw [← ih j hj g hg (fun i hi => hlow i (hi.trans hj))]
      exact hlow j hj g hg
    have hmul (g : Γ) : PowerSeries.coeff q (D s g * z g) =
        PowerSeries.coeff 0 (D s g) * PowerSeries.coeff q (z g) := by
      by_cases hg : u g = 0
      · simp [hblock s g hs hg]
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, q)
        (by simp)]
      · rintro ⟨i, j⟩ hij hne
        have hadd : i + j = q := by simpa using hij
        simp only [ne_eq, Prod.mk.injEq] at hne
        have hj : j < q := by
          omega
        simp [hz j hj g hg]
    simp only [Matrix.mulVec, dotProduct, map_sum, hmul, hD]
    simp

private lemma cfPoly {k : Type} [Field k] {Γ : Type} (x y : Γ → PowerSeries k) (n : ℕ)
    (h : ∀ g, (PowerSeries.X : PowerSeries k)^n ∣ x g - y g)
    (P : MvPolynomial Γ (PowerSeries k)) :
    (PowerSeries.X : PowerSeries k)^n ∣ MvPolynomial.eval x P - MvPolynomial.eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, ← sub_add_sub_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
    exact dvd_mul_sub_mul hp (h i)

theorem Conjectures.LanglandsBridges.CanonicalFlagDepthAndLevi : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (r : ℕ) (Γ : Type) [Fintype Γ] [DecidableEq Γ] (β : Γ → Fin r → ℕ)
      (B : Finset (Fin r)) (i : Fin r), i ∈ B →
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let ht := fun g : Γ => ∑ j, β g j
      let out := fun g : Γ => ∃ j ∈ B, β g j ≠ 0
      let mask := fun x : Γ → R => fun g => if out g then x g else 0
      let zeroAtOrigin := fun x : Γ → R => ∀ g, t ∣ x g
      let wt := fun a : Γ →₀ ℕ => ∑ g, a g * ht g
      ∀ (e : ℕ) (he : e ≠ 0) (v : Γ → R)
        (P F : Γ → MvPolynomial Γ R),
        let ram : R → R := fun f => PowerSeries.expand e he f
        let lead := fun (g : Γ) (y : Γ → k) =>
          ∑ a ∈ (F g).support,
            if wt a = 1 + ht g then
              PowerSeries.coeff 0 (MvPolynomial.lcoeff R a (F g)) * ∏ h, y h ^ a h
            else 0
        (∀ g, 0 < ht g) →
        mask v = v → zeroAtOrigin v →
        (∀ g, out g → ∀ a ∈ (F g).support, 1 + ht g ≤ wt a) →
        (∀ y : Γ → k, (∀ g, ¬ out g → y g = 0) →
          (∀ g, out g → lead g y = 0) → y = 0) →
        (∀ x : Γ → R, zeroAtOrigin x →
          ∃ (z : Γ → R) (D M : Matrix Γ Γ R),
            mask z = z ∧ zeroAtOrigin z ∧
            (∀ g h, PowerSeries.coeff 0 (D g h) = if g = h then 1 else 0) ∧
            (∀ g h, β g i ≠ 0 → β h i = 0 → D g h = 0) ∧
            D.mulVec z = mask (ram ∘ x) - v ∧
            Function.Injective (fun u : Γ → R => M.mulVec u) ∧
            (∀ g h, M g h ≠ 0 → ∀ j ∈ B, β g j = β h j) ∧
            (∀ g, out g → MvPolynomial.eval z (F g) =
              ∑ h, M g h * ram (MvPolynomial.eval x (P h)))) →
        ∀ d : Fin r → ℕ,
          let grade := fun g : Γ => ∑ j, β g j * d j
          let part := fun g : Γ => ∑ j ∈ B, β g j * d j
          let solvable := ∃ x : Γ → R, zeroAtOrigin x ∧
            ∀ g, t ^ grade g ∣ MvPolynomial.eval x (P g)
          let n := Finset.univ.sup (fun g => if out g then 0 else grade g)
          (solvable → ∀ (q : ℕ) (s : Γ), ¬ e ∣ q → β s i ≠ 0 →
            PowerSeries.coeff q (v s) ≠ 0 →
            (∀ u < q, ¬ e ∣ u → ∀ g, β g i ≠ 0 → PowerSeries.coeff u (v g) = 0) →
            ∃ g, out g ∧ part g * e * (if q < e then ht s else 1) ≤ q * (1 + ht g)) ∧
          (∀ y : Γ → R, mask y = y → zeroAtOrigin y → ram ∘ y = v →
            let levi := ∃ x : Γ → R, zeroAtOrigin x ∧ mask x = y ∧
              ∀ g, ¬ out g → t ^ grade g ∣ MvPolynomial.eval x (P g)
            (levi → solvable) ∧
            ((∀ g, out g → n * (1 + ht g) < part g + (1 + ht g)) →
              (solvable → levi)))) := by

  classical
  intro k _ _ p _ _ r Γ _ _ β B i hi R t ht out mask zeroAtOrigin wt e he v P F ram lead
    hh hmv hv hw hl heq d grade part solvable n
  have hcut (x : Γ → R) (hx : zeroAtOrigin x)
      (hs : ∀ g, t ^ grade g ∣ MvPolynomial.eval x (P g)) :
      ∃ (z : Γ → R) (D : Matrix Γ Γ R),
        (∀ g h, PowerSeries.coeff 0 (D g h) = if g = h then 1 else 0) ∧
        (∀ g h, β g i ≠ 0 → β h i = 0 → D g h = 0) ∧
        D.mulVec z = mask (ram ∘ x) - v ∧
        ∀ (s : Γ) (q : ℕ), PowerSeries.coeff q (z s) ≠ 0 →
          ∃ g, out g ∧ part g * e * ht s ≤ q * (1 + ht g) := by
    obtain ⟨z,D,M,hmz,hz,hD,hblock,hzv,_,hM,hF⟩ := heq x hx
    refine ⟨z,D,hD,hblock,hzv,?_⟩
    intro s q hq
    obtain ⟨l,a,ha,hls,hu,hu'⟩ := cfMin ht hh z s q hq
    obtain ⟨g,hg,hord⟩ :=
      cfKey k p r Γ β B i hi e he v P F hh hmv hv hw hl z hmz hz l a ha hu hu'
    have hdiv : t^(e * part g) ∣ MvPolynomial.eval z (F g) := by
      rw [hF g hg]
      apply Finset.dvd_sum
      intro b _
      by_cases hb : M g b = 0
      · simp [hb]
      apply dvd_mul_of_dvd_right
      have hgrade : part g ≤ grade b := by
        calc
          part g = part b := Finset.sum_congr rfl fun j hj => by rw [hM g b hb j hj]
          _ ≤ grade b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact dvd_trans (pow_dvd_pow t (Nat.mul_le_mul_left _ hgrade)) (cfExp e he (hs b))
    have hb : a * (e * part g) ≤ l * (1 + ht g) := by
      by_contra! h
      exact hord (dvd_trans (pow_dvd_pow t h) (cfExp a ha hdiv))
    refine ⟨g,hg,Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero ha)⟩
    calc
      a * (part g * e * ht s) = a * (e * part g) * ht s := by ring
      _ ≤ l * (1 + ht g) * ht s := Nat.mul_le_mul_right _ hb
      _ = l * ht s * (1 + ht g) := by ring
      _ ≤ a * q * (1 + ht g) := Nat.mul_le_mul_right _ hls
      _ = a * (q * (1 + ht g)) := Nat.mul_assoc _ _ _
  constructor
  · rintro ⟨x,hx,hs⟩ q s hqe hsi hcv hmin
    obtain ⟨z,D,hD,hblock,hzv,hbound⟩ := hcut x hx hs
    have hout (g : Γ) (hgi : β g i ≠ 0) : out g := ⟨i,hi,hgi⟩
    have hq : PowerSeries.coeff q (D.mulVec z s) ≠ 0 := by
      rw [hzv, Pi.sub_apply, map_sub]
      have hm : mask (ram ∘ x) s = ram (x s) := ite_eq_left (hout s hsi)
      rw [hm, PowerSeries.coeff_expand_of_not_dvd e he (x s) hqe, zero_sub]
      exact neg_ne_zero.mpr hcv
    by_cases hlt : q < e
    · have hlow (j : ℕ) (hj : j < q) (g : Γ) (hgi : β g i ≠ 0) :
          PowerSeries.coeff j (D.mulVec z g) = 0 := by
        rw [hzv, Pi.sub_apply, map_sub]
        have hm : mask (ram ∘ x) g = ram (x g) := ite_eq_left (hout g hgi)
        rw [hm]
        by_cases hj0 : j = 0
        · subst j
          have hv0 := PowerSeries.X_dvd_iff.mp (hv g)
          have hx0 := PowerSeries.X_dvd_iff.mp (hx g)
          simp [ram, hv0, hx0]
        have hje : ¬ e ∣ j := fun hd =>
          (not_le_of_gt (lt_trans hj hlt)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd)
        rw [PowerSeries.coeff_expand_of_not_dvd e he (x g) hje,
          hmin j hj hje g hgi, sub_zero]
      rw [cfCoeff k Γ D z (fun g => β g i) hD hblock q s hsi hlow] at hq
      rw [ite_eq_left hlt]
      exact hbound s q hq
    · have he' : ∃ b j, j ≤ q ∧ PowerSeries.coeff j (z b) ≠ 0 := by
        by_contra! h
        have hd : t^(q+1) ∣ D.mulVec z s := by
          unfold Matrix.mulVec dotProduct
          exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right
            (PowerSeries.X_pow_dvd_iff.mpr (fun j hj => h b j (by omega))) _
        exact hq (PowerSeries.X_pow_dvd_iff.mp hd q (Nat.lt_succ_self q))
      obtain ⟨b,j,hj,hbj⟩ := he'
      obtain ⟨g,hg,hgb⟩ := hbound b j hbj
      refine ⟨g,hg,?_⟩
      rw [ite_eq_right hlt]
      exact (Nat.mul_le_mul_left (part g * e) (hh b)).trans
        (hgb.trans (Nat.mul_le_mul_right (1 + ht g) hj))
  · intro y hmy hy hyr levi
    refine ⟨cfLevi k p r Γ β B i hi e he v P F hh hmv hv hw hl heq d y hmy hy hyr, ?_⟩
    rintro hgap ⟨x,hx,hs⟩
    obtain ⟨z,D,_,_,hzv,hbound⟩ := hcut x hx hs
    by_cases hn : n = 0
    · refine ⟨y,hy,hmy,?_⟩
      intro g hng
      have hgrad : grade g ≤ n := by
        simpa only [ite_eq_right hng] using
          (Finset.le_sup (f := fun g => if out g then 0 else grade g) (Finset.mem_univ g))
      rw [show grade g = 0 by omega, pow_zero]
      exact one_dvd _
    have hhigh (g : Γ) : t ^ (e * (n-1) + 1) ∣ z g := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro j hj
      by_contra h
      obtain ⟨a,ha,hb⟩ := hbound g j h
      have hb' : part a * e ≤ (e * (n-1)) * (1 + ht a) :=
        calc
          _ = part a * e * 1 := (mul_one _).symm
          _ ≤ part a * e * ht g := Nat.mul_le_mul_left _ (hh g)
          _ ≤ _ := hb.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj))
      rw [mul_comm (part a), mul_assoc] at hb'
      have hc := Nat.le_of_mul_le_mul_left hb' (Nat.pos_of_ne_zero he)
      have hh' := hgap a ha
      rw [show n = n-1+1 by omega, add_mul, one_mul] at hh'
      omega
    let x' : Γ → R := fun g => if out g then y g else x g
    have hx' (g : Γ) : t ∣ x' g := by
      unfold x'
      split
      · exact hy g
      · exact hx g
    have hm' : mask x' = y := by
      rw [← hmy]
      funext g
      by_cases h : out g <;> simp [mask, x', h]
    have hxy (g : Γ) : t^n ∣ x g - x' g := by
      by_cases hg : out g
      · have hd : t ^ (e * (n-1) + 1) ∣ D.mulVec z g := by
          unfold Matrix.mulVec dotProduct
          exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (hhigh b) _
        rw [hzv, Pi.sub_apply, ← hyr, show mask (ram ∘ x) g = ram (x g) from ite_eq_left hg] at hd
        change t ^ (e * (n-1) + 1) ∣ PowerSeries.expand e he (x g) - PowerSeries.expand e he (y g) at hd
        rw [← map_sub] at hd
        rw [show x' g = y g from ite_eq_left hg]
        apply PowerSeries.X_pow_dvd_iff.mpr
        intro j hj
        have h := PowerSeries.X_pow_dvd_iff.mp hd (e*j)
          (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega)))
        rwa [PowerSeries.coeff_expand_mul] at h
      · simp [x',hg]
    refine ⟨x',hx',hm',?_⟩
    intro g hg
    have hgrad : grade g ≤ n := by
      simpa only [ite_eq_right hg] using
        (Finset.le_sup (f := fun g => if out g then 0 else grade g) (Finset.mem_univ g))
    have hdiff := dvd_trans (pow_dvd_pow t hgrad) (cfPoly x x' n hxy (P g))
    simpa using dvd_sub (hs g) hdiff
