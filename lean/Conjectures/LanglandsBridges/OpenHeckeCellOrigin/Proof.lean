import Conjectures.LanglandsBridges.OpenHeckeCellOrigin.Roots

namespace Conjectures.LanglandsBridges.OpenHeckeCellOrigin

-- ============================================================
-- 1. PowerSeries / FractionRing regularity and residue helpers
-- ============================================================
abbrev W (K : Type*) := (Fin 8 → K) × (Λ → K)

noncomputable def tK (k K : Type*) [Field k] [Field K] [Algebra (PowerSeries k) K] : K :=
  algebraMap (PowerSeries k) K PowerSeries.X

def reg {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K] (x : K) : Prop :=
  ∃ a : PowerSeries k, algebraMap (PowerSeries k) K a = x

noncomputable def emb {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K] (x : k) : K :=
  algebraMap (PowerSeries k) K (PowerSeries.C x)

def res {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K] (x : K) (a : k) : Prop :=
  ∃ f : PowerSeries k, algebraMap (PowerSeries k) K f = tK k K * x ∧ PowerSeries.coeff 0 f = a

section AlgHelpers
variable {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]

lemma emb_zero : emb (k := k) (K := K) 0 = 0 := by simp [emb]
lemma emb_add (a b : k) : emb (k := k) (K := K) (a + b) = emb a + emb b := by simp [emb]
lemma emb_neg (a : k) : emb (k := k) (K := K) (-a) = -emb a := by simp [emb]
lemma emb_mul (a b : k) : emb (k := k) (K := K) (a * b) = emb a * emb b := by simp [emb]

lemma reg_zero : reg (k := k) (K := K) 0 := ⟨0, map_zero _⟩
lemma reg_one : reg (k := k) (K := K) 1 := ⟨1, map_one _⟩
lemma reg_emb (c : k) : reg (k := k) (K := K) (emb c) := ⟨PowerSeries.C c, rfl⟩
lemma reg_tK : reg (k := k) (K := K) (tK k K) := ⟨PowerSeries.X, rfl⟩
lemma reg_intCast (n : ℤ) : reg (k := k) (K := K) (n : K) := ⟨(n : PowerSeries k), map_intCast _ n⟩
lemma reg_add {x y : K} (hx : reg (k := k) x) (hy : reg (k := k) y) : reg (k := k) (x + y) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
lemma reg_sub {x y : K} (hx : reg (k := k) x) (hy : reg (k := k) y) : reg (k := k) (x - y) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a - b, map_sub _ a b⟩
lemma reg_neg {x : K} (hx : reg (k := k) x) : reg (k := k) (-x) := by
  rcases hx with ⟨a, rfl⟩; exact ⟨-a, map_neg _ a⟩
lemma reg_mul {x y : K} (hx : reg (k := k) x) (hy : reg (k := k) y) : reg (k := k) (x * y) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
lemma reg_sum {ι : Type*} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, reg (k := k) (f i)) :
    reg (k := k) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using reg_zero (k := k) (K := K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact reg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma dvd_X_of_coeff_zero {f : PowerSeries k} (h0 : PowerSeries.coeff 0 f = 0) :
    ∃ g : PowerSeries k, f = PowerSeries.X * g := by
  have hd : (PowerSeries.X : PowerSeries k) ∣ f := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
  exact hd

lemma dvd_X_sq_of_coeff_zero_one {f : PowerSeries k}
    (h0 : PowerSeries.coeff 0 f = 0) (h1 : PowerSeries.coeff 1 f = 0) :
    ∃ g : PowerSeries k, f = PowerSeries.X ^ 2 * g := by
  obtain ⟨f1, rfl⟩ := dvd_X_of_coeff_zero h0
  have hf1 : PowerSeries.coeff 0 f1 = 0 := by
    simpa [PowerSeries.coeff_succ_X_mul] using h1
  obtain ⟨g, rfl⟩ := dvd_X_of_coeff_zero hf1
  exact ⟨g, by ring⟩

lemma res_of_reg {x : K} (hx : reg (k := k) x) : res (k := k) x 0 := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨PowerSeries.X * a, by simp [tK, map_mul], ?_⟩
  simp

lemma res_zero : res (k := k) (K := K) 0 0 := res_of_reg reg_zero

lemma res_add {x y : K} {a b : k} (hx : res (k := k) x a) (hy : res (k := k) y b) :
    res (k := k) (x + y) (a + b) := by
  rcases hx with ⟨f1, hf1, h1⟩; rcases hy with ⟨f2, hf2, h2⟩
  exact ⟨f1 + f2, by rw [map_add, hf1, hf2, mul_add], by rw [map_add, h1, h2]⟩

lemma res_sub {x y : K} {a b : k} (hx : res (k := k) x a) (hy : res (k := k) y b) :
    res (k := k) (x - y) (a - b) := by
  rcases hx with ⟨f1, hf1, h1⟩; rcases hy with ⟨f2, hf2, h2⟩
  exact ⟨f1 - f2, by rw [map_sub, hf1, hf2, mul_sub], by rw [map_sub, h1, h2]⟩

lemma res_neg {x : K} {a : k} (hx : res (k := k) x a) : res (k := k) (-x) (-a) := by
  rcases hx with ⟨f, hf, h0⟩
  exact ⟨-f, by rw [map_neg, hf, mul_neg], by rw [map_neg, h0]⟩

lemma res_mul_emb {x : K} {a : k} (c : k) (hx : res (k := k) x a) :
    res (k := k) (emb c * x) (c * a) := by
  rcases hx with ⟨f, hf, h0⟩
  refine ⟨PowerSeries.C c * f, ?_, ?_⟩
  · rw [map_mul, hf]; simp only [emb]; ring
  · simp [PowerSeries.coeff_C_mul, h0]

end AlgHelpers

section FracHelpers
variable {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
  [IsFractionRing (PowerSeries k) K]

lemma inc_injective : Function.Injective (algebraMap (PowerSeries k) K) :=
  IsFractionRing.injective (PowerSeries k) K

lemma tK_ne_zero : tK k K ≠ 0 := by
  intro h
  have : (PowerSeries.X : PowerSeries k) = 0 :=
    inc_injective (h.trans (map_zero (algebraMap (PowerSeries k) K)).symm)
  exact PowerSeries.X_ne_zero this

lemma emb_injective : Function.Injective (emb (k := k) (K := K)) :=
  inc_injective.comp PowerSeries.C_injective

lemma reg_of_tK_sq_mul {x : K} {f : PowerSeries k}
    (hf : algebraMap (PowerSeries k) K f = tK k K ^ 2 * x)
    (h0 : PowerSeries.coeff 0 f = 0) (h1 : PowerSeries.coeff 1 f = 0) :
    reg (k := k) x := by
  obtain ⟨g, rfl⟩ := dvd_X_sq_of_coeff_zero_one h0 h1
  refine ⟨g, ?_⟩
  have h2 : tK k K ^ 2 * algebraMap (PowerSeries k) K g = tK k K ^ 2 * x := by
    simpa [tK, map_mul, map_pow] using hf
  exact mul_left_cancel₀ (pow_ne_zero 2 (tK_ne_zero (k := k) (K := K))) h2

lemma res_of_tK_sq_mul {x : K} {f : PowerSeries k}
    (hf : algebraMap (PowerSeries k) K f = tK k K ^ 2 * x)
    (h0 : PowerSeries.coeff 0 f = 0) :
    res (k := k) x (PowerSeries.coeff 1 f) := by
  obtain ⟨g, rfl⟩ := dvd_X_of_coeff_zero h0
  refine ⟨g, ?_, ?_⟩
  · have h2 : tK k K * algebraMap (PowerSeries k) K g = tK k K * (tK k K * x) := by
      have : algebraMap (PowerSeries k) K (PowerSeries.X * g) = tK k K ^ 2 * x := hf
      simpa [tK, map_mul, sq, mul_assoc] using this
    exact mul_left_cancel₀ (tK_ne_zero (k := k) (K := K)) h2
  · simp [PowerSeries.coeff_succ_X_mul]

lemma res_unique {x : K} {a b : k} (ha : res (k := k) x a) (hb : res (k := k) x b) : a = b := by
  rcases ha with ⟨f1, hf1, h1⟩
  rcases hb with ⟨f2, hf2, h2⟩
  have heq : f1 = f2 := inc_injective (hf1.trans hf2.symm)
  rw [← h1, ← h2, heq]

lemma reg_of_res_zero {x : K} (hx : res (k := k) x 0) : reg (k := k) x := by
  rcases hx with ⟨f, hf, h0⟩
  obtain ⟨g, rfl⟩ := dvd_X_of_coeff_zero h0
  refine ⟨g, ?_⟩
  have h2 : tK k K * algebraMap (PowerSeries k) K g = tK k K * x := by
    simpa [tK, map_mul] using hf
  exact mul_left_cancel₀ (tK_ne_zero (k := k) (K := K)) h2

lemma res_mul_reg_zero {x y : K} (hx : reg (k := k) x) (hy : res (k := k) y 0) :
    res (k := k) (x * y) 0 :=
  res_of_reg (reg_mul hx (reg_of_res_zero hy))

lemma res_mul_intCast_zero (n : ℤ) {x : K} (hx : res (k := k) x 0) :
    res (k := k) ((n : K) * x) 0 :=
  res_mul_reg_zero (reg_intCast n) hx

lemma res_sum_zero {ι : Type*} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, res (k := k) (f i) 0) :
    res (k := k) (∑ i ∈ s, f i) 0 :=
  res_of_reg (reg_sum s fun i hi => reg_of_res_zero (hf i hi))

lemma emb_eq_zero_of_tK_zpow_neg_one {c : k}
    (h : reg (k := k) ((tK k K) ^ (-1 : ℤ) * emb c)) : c = 0 := by
  rcases h with ⟨g, hg⟩
  have h1 : algebraMap (PowerSeries k) K (PowerSeries.C c) =
      algebraMap (PowerSeries k) K (PowerSeries.X * g) := by
    rw [map_mul, hg]
    have ht : tK k K * ((tK k K) ^ (-1 : ℤ) * emb c) = emb c := by
      rw [zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ (tK_ne_zero (k := k) (K := K)), one_mul]
    rw [← tK, ht]; rfl
  have h2 : PowerSeries.C c = PowerSeries.X * g := inc_injective h1
  have h3 := congrArg (PowerSeries.coeff 0) h2
  simpa using h3

end FracHelpers

-- ============================================================
-- 2. Action `step`, `scale`, exact 1-step inversion & regularity
-- ============================================================
noncomputable def scale {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
    (l : Λ) (x : W K) : W K :=
  (x.1, fun b => (tK k K) ^ (pair l b) * x.2 b)

open Classical in
noncomputable def step {K : Type*} [Field K] (x : W K) (b : Λ) (c : K) : W K :=
  let h := ∑ j : Fin 8, (pair b (e j) : K) * x.1 j
  ((fun j => x.1 j - c * (b j : K) * x.2 (-b)),
   fun r => if D r r = 1 then x.2 r +
     (if r = b then c ^ 2 * x.2 (-b) - c * h else 0) +
     (if D (r - b) (r - b) = 1 then
       (if D b (r - b) % 2 = 0 then c else -c) * x.2 (r - b) else 0)
     else x.2 r)

lemma step_zero {K : Type*} [Field K] (x : W K) (b : Λ) : step x b 0 = x := by
  rcases x with ⟨x1, x2⟩
  simp only [step, Prod.mk.injEq]
  constructor
  · funext j; ring
  · funext r; split_ifs <;> ring

lemma step_inv {K : Type*} [Field K] (x : W K) (b : Λ) (hb : D b b = 1) (c : K) :
    step (step x b c) b (-c) = x := by
  have hb_ne_neg : -b ≠ b := by
    intro h
    have hz : b = 0 := by
      ext j; have hj := congrFun h j; simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢; omega
    exact D_eq_one_ne_zero hb hz
  have h_neg_b : (step x b c).2 (-b) = x.2 (-b) := by
    simp only [step, D_neg_neg, hb, ↓reduceIte, hb_ne_neg, D_neg_sub_ne_one hb, add_zero]
  have hh : (∑ j : Fin 8, (pair b (e j) : K) * (step x b c).1 j) =
      (∑ j : Fin 8, (pair b (e j) : K) * x.1 j) - 2 * c * x.2 (-b) := by
    have hsplit : ∀ j : Fin 8, (pair b (e j) : K) * (x.1 j - c * (b j : K) * x.2 (-b)) =
        (pair b (e j) : K) * x.1 j - c * x.2 (-b) * ((pair b (e j) * b j : ℤ) : K) := by
      intro j; push_cast; ring
    simp only [step]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum : (∑ j : Fin 8, ((pair b (e j) * b j : ℤ) : K)) = (2 : K) := by
      rw [← Int.cast_sum, sum_pair_e_mul, hb]; norm_num
    rw [hsum]; ring
  apply Prod.ext
  · funext j
    simp only [step] at h_neg_b ⊢
    rw [h_neg_b]; ring
  · funext r
    by_cases hr : D r r = 1
    · by_cases hrb : r = b
      · subst hrb
        simp only [step, hr, D_neg_neg, hb_ne_neg, D_neg_sub_ne_one hb, D_sub_self_ne_one,
          ↓reduceIte, add_zero]
        have hh' : (∑ j : Fin 8, (pair r (e j) : K) * (x.1 j - c * (r j : K) * x.2 (-r))) =
            (∑ j : Fin 8, (pair r (e j) : K) * x.1 j) - 2 * c * x.2 (-r) := hh
        rw [hh']; ring
      · by_cases hsub : D (r - b) (r - b) = 1
        · have hne2 : r - b ≠ b := by
            intro heq
            have hr2 : r = b + b := eq_add_of_sub_eq heq
            have hD4 : D (b + b) (b + b) = 4 := by
              rw [D_add_self_eq, pair_self, hb]; ring
            rw [hr2, hD4] at hr; omega
          simp only [step, hr, hrb, hsub, hne2, D_sub_sub_ne_one hb hr hsub, ↓reduceIte, add_zero]
          split_ifs <;> ring
        · simp only [step, hr, ↓reduceIte, hrb, hsub, add_zero]
    · simp only [step, hr, ↓reduceIte]

lemma foldl_step_inv {K : Type*} [Field K] (b : Fin 56 → Λ) (hb : ∀ i, D (b i) (b i) = 1)
    (v : Fin 56 → K) (l : List (Fin 56)) (x : W K) :
    l.reverse.foldl (fun g i => step g (b i) (v i))
      (l.foldl (fun g i => step g (b i) (-v i)) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih (step x (b i) (-v i))]
    have := step_inv x (b i) (hb i) (-v i)
    simpa using this

lemma step_preserves_reg {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]
    {x : W K} (hx1 : ∀ j, reg (k := k) (x.1 j)) (hx2 : ∀ r, D r r = 1 → reg (k := k) (x.2 r))
    {b : Λ} (hb : D b b = 1) {c : K} (hc : reg (k := k) c) :
    (∀ j, reg (k := k) ((step x b c).1 j)) ∧
    (∀ r, D r r = 1 → reg (k := k) ((step x b c).2 r)) := by
  have hnb : reg (k := k) (x.2 (-b)) := hx2 (-b) (by rw [D_neg_neg]; exact hb)
  constructor
  · intro j
    simp only [step]
    exact reg_sub (hx1 j) (reg_mul (reg_mul hc (reg_intCast (b j))) hnb)
  · intro r hr
    simp only [step, hr, ↓reduceIte]
    have hh : reg (k := k) (∑ j : Fin 8, (pair b (e j) : K) * x.1 j) :=
      reg_sum Finset.univ fun j _ => reg_mul (reg_intCast (pair b (e j))) (hx1 j)
    refine reg_add (reg_add (hx2 r hr) ?_) ?_
    · by_cases hrb : r = b
      · simp only [hrb, ↓reduceIte, sq]
        exact reg_sub (reg_mul (reg_mul hc hc) hnb) (reg_mul hc hh)
      · simp only [hrb, ↓reduceIte]; exact reg_zero
    · by_cases hsub : D (r - b) (r - b) = 1
      · simp only [hsub, ↓reduceIte]
        refine reg_mul ?_ (hx2 (r - b) hsub)
        by_cases hmod : D b (r - b) % 2 = 0
        · simp only [hmod, ↓reduceIte]; exact hc
        · simp only [hmod, ↓reduceIte]; exact reg_neg hc
      · simp only [hsub, ↓reduceIte]; exact reg_zero

-- ============================================================
-- 3. Finite-dimensional linear algebra duality
-- ============================================================
lemma exists_dual_annihilating {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (S : Submodule k V) (hS : S ≠ ⊤) :
    ∃ φ : Module.Dual k V, φ ≠ 0 ∧ ∀ x ∈ S, φ x = 0 := by
  have hne : ∃ v : V, v ∉ S := by
    by_contra hall
    push Not at hall
    apply hS; ext v; simp [hall v]
  obtain ⟨v, hv⟩ := hne
  have hq : S.mkQ v ≠ 0 := by
    intro h; exact hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  let b := Module.Basis.ofVectorSpace k (V ⧸ S)
  have hne_repr : b.repr (S.mkQ v) ≠ 0 := fun h => hq (b.repr.injective (by simpa using h))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (S.mkQ v) idx ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_repr (Finsupp.ext hall)
  refine ⟨(b.coord idx).comp S.mkQ, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f : Module.Dual k V => f v) h0
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.zero_apply] at this
    exact hidx this
  · intro x hx
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]

lemma surjective_B_of_annihilator {k T M : Type*} [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (B : T →ₗ[k] (M →ₗ[k] k)) (hann : ∀ x : M, (∀ p : T, B p x = 0) → x = 0) :
    Function.Surjective B := by
  by_contra hns
  have hne : LinearMap.range B ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
  obtain ⟨φ, hφ0, hφS⟩ := exists_dual_annihilating (LinearMap.range B) hne
  let x : M := (Module.evalEquiv k M).symm φ
  have hx0 : x = 0 := hann x fun p => by
    have h1 : φ (B p) = 0 := hφS (B p) ⟨p, rfl⟩
    have h2 : Module.evalEquiv k M x (B p) = φ (B p) := by simp [x]
    simpa [Module.evalEquiv_apply] using h2.trans h1
  apply hφ0
  have : φ = Module.evalEquiv k M x := by simp [x]
  rw [this, hx0, map_zero]

lemma exists_dual_of_not_surjective_cut {k T M : Type*} [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (B : T →ₗ[k] (M →ₗ[k] k)) (C : T →ₗ[k] k)
    (hB : Function.Surjective B)
    (hns : ¬ Function.Surjective (fun p : T => (B p, C p))) :
    ∃ x : M, ∀ p : T, B p x = C p := by
  let cutL : T →ₗ[k] (M →ₗ[k] k) × k := B.prod C
  have hne : LinearMap.range cutL ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
  obtain ⟨φ, hφ0, hφS⟩ := exists_dual_annihilating (LinearMap.range cutL) hne
  let φ1 : Module.Dual k (M →ₗ[k] k) := φ.comp (LinearMap.inl k (M →ₗ[k] k) k)
  let lam : k := φ (0, 1)
  let x : M := (Module.evalEquiv k M).symm φ1
  have hφ_eq : ∀ (f : M →ₗ[k] k) (c : k), φ (f, c) = f x + c * lam := by
    intro f c
    have hsplit : (f, c) = LinearMap.inl k (M →ₗ[k] k) k f + c • ((0 : M →ₗ[k] k), (1 : k)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have h1 : φ (LinearMap.inl k (M →ₗ[k] k) k f) = f x := by
      have : φ1 f = Module.evalEquiv k M x f := by simp [x]
      simpa [φ1, Module.evalEquiv_apply] using this
    rw [h1]
  have hrel : ∀ p : T, B p x + C p * lam = 0 := fun p => by
    have h1 := hφS (cutL p) ⟨p, rfl⟩
    simpa [cutL, hφ_eq] using h1
  by_cases hlam : lam = 0
  · exfalso
    have hx0 : x = 0 := by
      have h1 : ∀ f : M →ₗ[k] k, f x = 0 := fun f => by
        obtain ⟨p, rfl⟩ := hB f
        simpa [hlam] using hrel p
      have hφ1_0 : φ1 = 0 := by
        ext f
        have : φ1 f = Module.evalEquiv k M x f := by simp [x]
        rw [this, Module.evalEquiv_apply]; exact h1 f
      dsimp only [x]; rw [hφ1_0, map_zero]
    apply hφ0
    apply LinearMap.ext
    rintro ⟨f, c⟩
    simp [hφ_eq, hx0, hlam]
  · refine ⟨(-lam⁻¹) • x, fun p => ?_⟩
    have h1 := hrel p
    rw [map_smul, smul_eq_mul]
    have hBx : B p x = -(C p * lam) := eq_neg_of_add_eq_zero_left h1
    rw [hBx]; field_simp [hlam]

-- ============================================================
-- 4. Main proof components: H=1, Levi lowering, H=6/10 quadratic pole
-- ============================================================
lemma negative_roots_reg_foldl {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]
    (b : Fin 56 → Λ) (hb : ∀ i, D (b i) (b i) = 1 ∧ b i 7 = 1)
    (v : Fin 56 → k) (l : List (Fin 56)) (g0 : W K)
    (hg0 : ∀ r : Λ, D r r = 1 → r ≠ -e 7 → (∀ m, r m ≤ 0) → reg (k := k) (g0.2 r)) :
    ∀ r : Λ, D r r = 1 → r ≠ -e 7 → (∀ m, r m ≤ 0) →
      reg (k := k) ((l.foldl (fun g i => step g (b i) (emb (v i))) g0).2 r) := by
  induction l generalizing g0 with
  | nil => exact hg0
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    intro r hr hne hnp
    have hbi1 := (hb i).1
    have hbi7 := (hb i).2
    have hnn := bRoot_nonneg hbi1 hbi7
    have hrne : r ≠ b i := fun h => by subst h; have := hnp 7; omega
    simp only [step, hr, ↓reduceIte, hrne, add_zero]
    refine reg_add (hg0 r hr hne hnp) ?_
    split_ifs with hsub hmod
    · have hsub_ne : r - b i ≠ -e 7 := by
        intro heq
        have hr_eq : r = b i - e 7 := by
          ext m; have hm := congrFun heq m; simp only [Pi.sub_apply, Pi.neg_apply] at hm ⊢; omega
        have hr0 : r = 0 := by
          ext m
          have h1 := hnp m
          have h2 : 0 ≤ (b i - e 7) m := by
            by_cases hm7 : m = 7
            · subst hm7; simp [e, hbi7]
            · simp only [Pi.sub_apply, e, Ne.symm hm7, ↓reduceIte, sub_zero]; exact hnn m
          have h1' : (b i - e 7) m ≤ 0 := by rw [← hr_eq]; exact h1
          simp only [Pi.zero_apply]; rw [hr_eq]; omega
        exact D_eq_one_ne_zero hr hr0
      have hsub_np : ∀ m, (r - b i) m ≤ 0 := fun m => by
        simp only [Pi.sub_apply]; have := hnp m; have := hnn m; omega
      exact reg_mul (reg_emb (v i)) (hg0 (r - b i) hsub hsub_ne hsub_np)
    · have hsub_ne : r - b i ≠ -e 7 := by
        intro heq
        have hr_eq : r = b i - e 7 := by
          ext m; have hm := congrFun heq m; simp only [Pi.sub_apply, Pi.neg_apply] at hm ⊢; omega
        have hr0 : r = 0 := by
          ext m
          have h1 := hnp m
          have h2 : 0 ≤ (b i - e 7) m := by
            by_cases hm7 : m = 7
            · subst hm7; simp [e, hbi7]
            · simp only [Pi.sub_apply, e, Ne.symm hm7, ↓reduceIte, sub_zero]; exact hnn m
          have h1' : (b i - e 7) m ≤ 0 := by rw [← hr_eq]; exact h1
          simp only [Pi.zero_apply]; rw [hr_eq]; omega
        exact D_eq_one_ne_zero hr hr0
      have hsub_np : ∀ m, (r - b i) m ≤ 0 := fun m => by
        simp only [Pi.sub_apply]; have := hnp m; have := hnn m; omega
      exact reg_mul (reg_neg (reg_emb (v i))) (hg0 (r - b i) hsub hsub_ne hsub_np)
    · exact reg_zero

-- Step H = 1: kill v_{e_7} via the t^{-1} pole of U s z at e_7!
lemma kill_v_e7 {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]
    (b : Fin 56 → Λ) (hb_inj : Function.Injective b)
    (hb : ∀ i, D (b i) (b i) = 1 ∧ b i 7 = 1)
    (v : Fin 56 → k) (c_s : k) (hc_s : c_s ≠ 0)
    (i0 : Fin 56) (hi0 : b i0 = e 7)
    (u0 : W K)
    (hu0_1 : ∀ j, res (k := k) (u0.1 j) 0)
    (hu0_neg7 : res (k := k) (u0.2 (-e 7)) c_s)
    (hu0_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → res (k := k) (u0.2 r) 0)
    (hu0_g0 : ∀ r, D r r = 1 → r 7 = 0 → ht r ≤ 0 → res (k := k) (u0.2 r) 0)
    (hu0_e7 : res (k := k) (u0.2 (e 7)) 0)
    (hfinal : ((List.finRange 56).reverse.foldl (fun g i => step g (b i) (emb (v i))) u0).2 (e 7) = 0) :
    v i0 = 0 := by
  have hinv : ∀ (l : List (Fin 56)) (g : W K), l.Nodup →
      (i0 ∈ l → ∀ j, res (k := k) (g.1 j) 0) →
      res (k := k) (g.2 (-e 7)) c_s →
      (∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → res (k := k) (g.2 r) 0) →
      (∀ r, D r r = 1 → r 7 = 0 → ht r ≤ 0 → res (k := k) (g.2 r) 0) →
      res (k := k) (g.2 (e 7)) (if i0 ∈ l then 0 else v i0 ^ 2 * c_s) →
      res (k := k) ((l.foldl (fun g i => step g (b i) (emb (v i))) g).2 (e 7)) (v i0 ^ 2 * c_s) := by
    intro l
    induction l with
    | nil =>
      intro g _ _ _ _ _ he7
      simpa using he7
    | cons i is ih =>
      intro g hnd hg1 hgneg7 hgneg hgg0 hge7
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hbi1 := (hb i).1
      have hbi7 := (hb i).2
      have hstep_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 →
          res (k := k) ((step g (b i) (emb (v i))).2 r) 0 := by
        intro r hr hr7 hne
        have hrne : r ≠ b i := fun h => by subst h; omega
        simp only [step, hr, ↓reduceIte, hrne, add_zero]
        have hterm : res (k := k)
            (if D (r - b i) (r - b i) = 1 then
              (if D (b i) (r - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (r - b i)
            else 0) 0 := by
          split_ifs with hsub hmod
          · have hsub7 : (r - b i) 7 < 0 := by simp [hbi7]; omega
            have hsubne : r - b i ≠ -e 7 := fun h => by
              have := congrFun h 7; simp [e, hbi7] at this; omega
            simpa using res_mul_emb (v i) (hgneg (r - b i) hsub hsub7 hsubne)
          · have hsub7 : (r - b i) 7 < 0 := by simp [hbi7]; omega
            have hsubne : r - b i ≠ -e 7 := fun h => by
              have := congrFun h 7; simp [e, hbi7] at this; omega
            rw [← emb_neg]; simpa using res_mul_emb (-v i) (hgneg (r - b i) hsub hsub7 hsubne)
          · exact res_zero
        simpa using res_add (hgneg r hr hr7 hne) hterm
      have hstep_neg7 : res (k := k) ((step g (b i) (emb (v i))).2 (-e 7)) c_s := by
        have hne : -e 7 ≠ b i := fun h => by have := congrFun h 7; simp [e, hbi7] at this
        have hD : D (-e 7) (-e 7) = 1 := by rw [D_neg_neg]; exact D_e_self 7
        simp only [step, hD, ↓reduceIte, hne, add_zero]
        have hsub0 : res (k := k)
            (if D (-e 7 - b i) (-e 7 - b i) = 1 then
              (if D (b i) (-e 7 - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (-e 7 - b i)
            else 0) 0 := by
          split_ifs with hsub hmod
          · have hsub7 : (-e 7 - b i) 7 < 0 := by simp [e, hbi7]
            have hsubne : -e 7 - b i ≠ -e 7 := fun h => by
              have := congrFun h 7; simp [e, hbi7] at this
            simpa using res_mul_emb (v i) (hgneg (-e 7 - b i) hsub hsub7 hsubne)
          · have hsub7 : (-e 7 - b i) 7 < 0 := by simp [e, hbi7]
            have hsubne : -e 7 - b i ≠ -e 7 := fun h => by
              have := congrFun h 7; simp [e, hbi7] at this
            rw [← emb_neg]; simpa using res_mul_emb (-v i) (hgneg (-e 7 - b i) hsub hsub7 hsubne)
          · exact res_zero
        simpa using res_add hgneg7 hsub0
      have hstep_g0 : ∀ r, D r r = 1 → r 7 = 0 → ht r ≤ 0 →
          res (k := k) ((step g (b i) (emb (v i))).2 r) 0 := by
        intro r hr hr7 hht
        have hrne : r ≠ b i := fun h => by subst h; omega
        simp only [step, hr, ↓reduceIte, hrne, add_zero]
        have hsub0 : res (k := k)
            (if D (r - b i) (r - b i) = 1 then
              (if D (b i) (r - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (r - b i)
            else 0) 0 := by
          split_ifs with hsub hmod
          · have hsub7 : (r - b i) 7 < 0 := by simp [hr7, hbi7]
            have hsubne : r - b i ≠ -e 7 := fun h => by
              have hrb : ht (r - b i) = ht r - ht (b i) := by
                simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
              have hb_ge := (bRoot_ht_bounds hbi1 hbi7).1
              have he7_ht : ht (-e 7) = -1 := by decide
              rw [h, he7_ht] at hrb
              have hbi_eq1 : ht (b i) = 1 := by omega
              have hbi_e7 := bRoot_ht_eq_one hbi1 hbi7 hbi_eq1
              have hr0 : r = 0 := by
                ext m; have hm := congrFun h m; simp [hbi_e7] at hm; omega
              exact D_eq_one_ne_zero hr hr0
            simpa using res_mul_emb (v i) (hgneg (r - b i) hsub hsub7 hsubne)
          · have hsub7 : (r - b i) 7 < 0 := by simp [hr7, hbi7]
            have hsubne : r - b i ≠ -e 7 := fun h => by
              have hrb : ht (r - b i) = ht r - ht (b i) := by
                simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
              have hb_ge := (bRoot_ht_bounds hbi1 hbi7).1
              have he7_ht : ht (-e 7) = -1 := by decide
              rw [h, he7_ht] at hrb
              have hbi_eq1 : ht (b i) = 1 := by omega
              have hbi_e7 := bRoot_ht_eq_one hbi1 hbi7 hbi_eq1
              have hr0 : r = 0 := by
                ext m; have hm := congrFun h m; simp [hbi_e7] at hm; omega
              exact D_eq_one_ne_zero hr hr0
            rw [← emb_neg]; simpa using res_mul_emb (-v i) (hgneg (r - b i) hsub hsub7 hsubne)
          · exact res_zero
        simpa using res_add (hgg0 r hr hr7 hht) hsub0
      by_cases hii : i = i0
      · subst hii
        have hmem_cons : i ∈ i :: is := List.mem_cons_self
        simp only [hmem_cons, ↓reduceIte] at hge7
        apply ih _ hnd.2
        · intro hc; exact absurd hc hnd.1
        · exact hstep_neg7
        · exact hstep_neg
        · exact hstep_g0
        · simp only [hnd.1, ↓reduceIte]
          have hD7 : D (e 7) (e 7) = 1 := D_e_self 7
          simp only [step, hi0, hD7, ↓reduceIte, D_sub_self_ne_one, add_zero]
          have hh0 : res (k := k) (∑ j : Fin 8, (pair (e 7) (e j) : K) * g.1 j) 0 :=
            res_sum_zero Finset.univ fun j _ =>
              res_mul_intCast_zero (pair (e 7) (e j)) (hg1 hmem_cons j)
          have hsq : res (k := k) (emb (v i) ^ 2 * g.2 (-e 7)) (v i ^ 2 * c_s) := by
            rw [sq, ← emb_mul, ← sq]; exact res_mul_emb (v i ^ 2) hgneg7
          have hch : res (k := k) (emb (v i) * ∑ j : Fin 8, (pair (e 7) (e j) : K) * g.1 j) 0 := by
            simpa using res_mul_emb (v i) hh0
          simpa using res_add hge7 (res_sub hsq hch)
      · have hmem_iff : (i0 ∈ i :: is) ↔ (i0 ∈ is) := by
          simp [List.mem_cons, Ne.symm hii]
        apply ih _ hnd.2
        · intro hmem j
          have hg1_j := hg1 (hmem_iff.mpr hmem) j
          simp only [step]
          have hne_bi : -b i ≠ -e 7 := fun h => hii (hb_inj (by rw [hi0]; exact neg_inj.mp h))
          have hnb : res (k := k) (g.2 (-b i)) 0 :=
            hgneg (-b i) (by rw [D_neg_neg]; exact hbi1) (by simp [hbi7]) hne_bi
          have hterm : res (k := k) (emb (v i) * (b i j : K) * g.2 (-b i)) 0 := by
            rw [mul_assoc]
            simpa using res_mul_emb (v i) (res_mul_intCast_zero (b i j) hnb)
          simpa using res_sub hg1_j hterm
        · exact hstep_neg7
        · exact hstep_neg
        · exact hstep_g0
        · simp only [hmem_iff] at hge7
          have hD7 : D (e 7) (e 7) = 1 := D_e_self 7
          have hne_e7 : e 7 ≠ b i := fun h => hii (hb_inj (h.symm.trans hi0.symm))
          simp only [step, hD7, ↓reduceIte, hne_e7, add_zero]
          have hsub0 : res (k := k)
              (if D (e 7 - b i) (e 7 - b i) = 1 then
                (if D (b i) (e 7 - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (e 7 - b i)
              else 0) 0 := by
            split_ifs with hsub hmod
            · have h7 : (e 7 - b i) 7 = 0 := by simp [e, hbi7]
              have hht : ht (e 7 - b i) ≤ 0 := by
                have h1 : ht (e 7) = 1 := by decide
                have h2 := (bRoot_ht_bounds hbi1 hbi7).1
                have h3 : ht (e 7 - b i) = ht (e 7) - ht (b i) := by
                  simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                omega
              simpa using res_mul_emb (v i) (hgg0 (e 7 - b i) hsub h7 hht)
            · have h7 : (e 7 - b i) 7 = 0 := by simp [e, hbi7]
              have hht : ht (e 7 - b i) ≤ 0 := by
                have h1 : ht (e 7) = 1 := by decide
                have h2 := (bRoot_ht_bounds hbi1 hbi7).1
                have h3 : ht (e 7 - b i) = ht (e 7) - ht (b i) := by
                  simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                omega
              rw [← emb_neg]; simpa using res_mul_emb (-v i) (hgg0 (e 7 - b i) hsub h7 hht)
            · exact res_zero
          simpa using res_add hge7 hsub0
  have hmem0 : i0 ∈ (List.finRange 56).reverse := List.mem_reverse.mpr (List.mem_finRange i0)
  have hnd0 : (List.finRange 56).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange 56)
  have hres := hinv (List.finRange 56).reverse u0 hnd0 (fun _ => hu0_1) hu0_neg7 hu0_neg hu0_g0
    (by simpa [hmem0] using hu0_e7)
  rw [hfinal] at hres
  have hzero : v i0 ^ 2 * c_s = 0 := res_unique hres res_zero
  rcases mul_eq_zero.mp hzero with hsq | hc
  · exact sq_eq_zero_iff.mp hsq
  · exact absurd hc hc_s

-- Step H >= 2: Linear Levi lowering formula on V s x_s at height H - 1!
lemma levi_lowering_foldl {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]
    (b : Fin 56 → Λ) (hb : ∀ i, D (b i) (b i) = 1 ∧ b i 7 = 1)
    (v : Fin 56 → k) (d : Fin 7 → k)
    (H : ℕ) (hH2 : 2 ≤ H) (hv_low : ∀ i, ht (b i) < (H : ℤ) → v i = 0)
    (x0 : W K)
    (hx_pos : ∀ r, D r r = 1 → 0 < r 7 → x0.2 r = 0)
    (hx_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → x0.2 r = 0)
    (hx_g0_low : ∀ r, D r r = 1 → r 7 = 0 → ht r ≤ -2 → x0.2 r = 0)
    (hx_sim : ∀ m : Fin 7, x0.2 (-e ⟨m.val, by omega⟩) = emb (d m)) :
    ∀ l : List (Fin 56),
      let g := l.foldl (fun g i => step g (b i) (-emb (v i))) x0
      (∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → g.2 r = 0) ∧
      (∀ r, D r r = 1 → r 7 = 0 → ht r ≤ -2 → g.2 r = 0) ∧
      (∀ m : Fin 7, g.2 (-e ⟨m.val, by omega⟩) = emb (d m)) ∧
      (∀ r, D r r = 1 → r 7 = 1 → ht r = (H : ℤ) - 1 →
        g.2 r = (l.map fun i =>
          if D (r - b i) (r - b i) = 1 then
            (if D (b i) (r - b i) % 2 = 0 then -emb (v i) else emb (v i)) * x0.2 (r - b i)
          else 0).sum) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨hx_neg, hx_g0_low, hx_sim, fun r hr hr7 _ => hx_pos r hr (by omega)⟩
  | append_singleton l i ih =>
    rcases ih with ⟨hneg, hg0, hsim, htop⟩
    set g := l.foldl (fun g j => step g (b j) (-emb (v j))) x0
    have hfold : (l ++ [i]).foldl (fun g j => step g (b j) (-emb (v j))) x0 =
        step g (b i) (-emb (v i)) := by
      simp [g]
    rw [hfold]
    by_cases hvi : v i = 0
    · have hst : step g (b i) (-emb (v i)) = g := by rw [hvi, emb_zero, neg_zero, step_zero]
      rw [hst]
      refine ⟨hneg, hg0, hsim, fun r hr hr7 hht => ?_⟩
      rw [htop r hr hr7 hht, List.map_append, List.sum_append]
      simp [hvi, emb_zero]
    · have hbi1 := (hb i).1
      have hbi7 := (hb i).2
      have hbi_ge : (H : ℤ) ≤ ht (b i) := by
        by_contra hlt; push Not at hlt; exact hvi (hv_low i hlt)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr hr7 hne
        have hrne : r ≠ b i := fun h => by subst h; omega
        simp only [step, hr, ↓reduceIte, hrne, add_zero, hneg r hr hr7 hne, zero_add]
        by_cases hsub : D (r - b i) (r - b i) = 1
        · simp only [hsub, ↓reduceIte]
          have hsub7 : (r - b i) 7 < 0 := by simp [hbi7]; omega
          have hsubne : r - b i ≠ -e 7 := fun h => by
            have := congrFun h 7; simp [e, hbi7] at this; omega
          rw [hneg (r - b i) hsub hsub7 hsubne, mul_zero]
        · simp only [hsub, ↓reduceIte]
      · intro r hr hr7 hht
        have hrne : r ≠ b i := fun h => by subst h; omega
        simp only [step, hr, ↓reduceIte, hrne, add_zero, hg0 r hr hr7 hht, zero_add]
        by_cases hsub : D (r - b i) (r - b i) = 1
        · simp only [hsub, ↓reduceIte]
          have hsub7 : (r - b i) 7 < 0 := by simp [hr7, hbi7]
          have hsubne : r - b i ≠ -e 7 := fun h => by
            have hrb : ht (r - b i) = ht r - ht (b i) := by
              simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
            have he7 : ht (-e 7) = -1 := by decide
            rw [h, he7] at hrb; omega
          rw [hneg (r - b i) hsub hsub7 hsubne, mul_zero]
        · simp only [hsub, ↓reduceIte]
      · intro m
        have hDm : D (-e ⟨m.val, by omega⟩) (-e ⟨m.val, by omega⟩) = 1 := by
          rw [D_neg_neg]; exact D_e_self _
        have hne : -e ⟨m.val, by omega⟩ ≠ b i := fun h => by
          have := congrFun h 7
          have hm7 : (⟨m.val, by omega⟩ : Fin 8) ≠ 7 := by intro hc; have := congrArg Fin.val hc; simp at this; omega
          simp [e, hm7, hbi7] at this
        simp only [step, hDm, ↓reduceIte, hne, add_zero, hsim m]
        by_cases hsub : D (-e ⟨m.val, by omega⟩ - b i) (-e ⟨m.val, by omega⟩ - b i) = 1
        · simp only [hsub, ↓reduceIte]
          have hm7 : (⟨m.val, by omega⟩ : Fin 8) ≠ 7 := by intro hc; have := congrArg Fin.val hc; simp at this; omega
          have hsub7 : (-e ⟨m.val, by omega⟩ - b i) 7 < 0 := by simp [e, hm7, hbi7]
          have hsubne : -e ⟨m.val, by omega⟩ - b i ≠ -e 7 := fun h => by
            have hrb : ht (-e ⟨m.val, by omega⟩ - b i) = ht (-e ⟨m.val, by omega⟩) - ht (b i) := by
              simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
            have hem : ht (-e ⟨m.val, by omega⟩) = -1 := by
              have : ∀ j : Fin 8, ht (-e j) = -1 := by decide
              exact this _
            have he7 : ht (-e 7) = -1 := by decide
            rw [h, he7, hem] at hrb; omega
          rw [hneg _ hsub hsub7 hsubne, mul_zero, add_zero]
        · simp only [hsub, ↓reduceIte, add_zero]
      · intro r hr hr7 hht
        have hrne : r ≠ b i := fun h => by subst h; omega
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp only [step, hr, ↓reduceIte, hrne, add_zero, htop r hr hr7 hht, neg_neg]
        congr 1
        by_cases hsub : D (r - b i) (r - b i) = 1
        · simp only [hsub, ↓reduceIte]
          have hsub7 : (r - b i) 7 = 0 := by simp [hr7, hbi7]
          have hsub_ht : ht (r - b i) = ht r - ht (b i) := by
            simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
          by_cases hgt : (H : ℤ) < ht (b i)
          · have hle2 : ht (r - b i) ≤ -2 := by omega
            rw [hg0 (r - b i) hsub hsub7 hle2, hx_g0_low (r - b i) hsub hsub7 hle2]
          · have heq : ht (r - b i) = -1 := by omega
            obtain ⟨m, hm⟩ := negRoot_ht_eq_neg_one hsub hsub7 heq
            rw [hm, hsim m, hx_sim m]
        · simp only [hsub, ↓reduceIte]

-- Helper: CharP k 3 abstract matrix elimination (avoids unfolding bRootsList)
private lemma char3_mat_elim {k : Type*} [Field k] [CharP k 3]
    (src dst : List R8) (L : List (List ℕ))
    (hall_i : ((List.finRange src.length).all fun i =>
      let row := L.getD i.val []
      (row.length == dst.length) &&
      (List.finRange src.length).all fun j =>
        let b := src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
        let dot := ((List.finRange dst.length).map fun t =>
          row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) b).sum
        (dot % 3) == (if i == j then 1 else 0)) = true)
    (wR : R8 → k)
    (heq : ∀ r ∈ dst, (src.map fun b => ((leviCoeffNat r b : ℕ) : k) * wR b).sum = 0) :
    ∀ b ∈ src, wR b = 0 := by
  have hrow_sum : ∀ i : Fin src.length,
      wR (src.getD i.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) = 0 := by
    intro i
    have hi := List.all_eq_true.mp hall_i i (List.mem_finRange i)
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨_, hall_j⟩
    set row := L.getD i.val []
    have hzero : (∑ t : Fin dst.length,
        ((row.getD t.val 0 : ℕ) : k) *
          (∑ j : Fin src.length,
            ((leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
              (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) : ℕ) : k) *
              wR (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩))) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have ht_mem : dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∈ dst := by
        rw [List.getD_eq_getElem _ _ t.isLt]; exact List.getElem_mem t.isLt
      have heq_t := heq _ ht_mem
      have hsum_eq : (∑ j : Fin src.length,
            ((leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
              (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) : ℕ) : k) *
              wR (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)) =
          (src.map fun b => ((leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) b : ℕ) : k) * wR b).sum := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
        have hnsrc : n < src.length := by simpa using hn2
        simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ hnsrc]
      rw [hsum_eq, heq_t, mul_zero]
    have hswap : (∑ j : Fin src.length,
        (∑ t : Fin dst.length,
          ((row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
            (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) : ℕ) : k)) *
          wR (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)) = 0 := by
      rw [← hzero]
      simp_rw [Finset.mul_sum, Finset.sum_mul, Nat.cast_mul, mul_assoc]
      exact Finset.sum_comm
    have hcoef : ∀ j : Fin src.length,
        (∑ t : Fin dst.length,
          ((row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
            (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) : ℕ) : k)) =
        if i = j then (1 : k) else 0 := by
      intro j
      have hj := List.all_eq_true.mp hall_j j (List.mem_finRange j)
      simp only [beq_iff_eq] at hj
      have hnat : (∑ t : Fin dst.length,
          row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
            (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)) =
          ((List.finRange dst.length).map fun t =>
            row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
              (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)).sum := by
        rw [← List.sum_ofFn, List.ofFn_eq_map]
      rw [← Nat.cast_sum, hnat]
      set dot := ((List.finRange dst.length).map fun t =>
        row.getD t.val 0 * leviCoeffNat (dst.getD t.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
          (src.getD j.val ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)).sum
      have hj' : dot % 3 = if i == j then 1 else 0 := by simpa [dot, row] using hj
      have hmod3 : (dot : k) = ((dot % 3 : ℕ) : k) := by
        have hdiv : dot = 3 * (dot / 3) + dot % 3 := (Nat.div_add_mod dot 3).symm
        conv_lhs => rw [hdiv]
        push_cast
        have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
        rw [h3, zero_mul, zero_add]
      rw [hmod3, hj']
      by_cases hij : i = j
      · subst hij; simp
      · have hijf : (i == j) = false := beq_false_of_ne hij
        simp [hij, hijf]
    simp_rw [hcoef] at hswap
    simpa using hswap
  intro b hb_mem
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hb_mem
  have := hrow_sum ⟨idx, hlt⟩
  rwa [List.getD_eq_getElem _ _ hlt] at this

lemma char3_levi_elim {k : Type*} [Field k] [CharP k 3]
    (H : ℕ) (hH2 : 2 ≤ H) (hH28 : H ≤ 28) (hH6 : H ≠ 6) (hH10 : H ≠ 10)
    (wR : R8 → k)
    (heq : ∀ r ∈ dstList H,
      ((srcList H).map fun b => ((leviCoeffNat r b : ℕ) : k) * wR b).sum = 0) :
    ∀ b ∈ srcList H, wR b = 0 := by
  have hchk := checkLeftInv_all ⟨H, by omega⟩ hH2 hH6 hH10
  simp only [checkLeftInv, Bool.and_eq_true] at hchk
  exact char3_mat_elim (srcList H) (dstList H) (leftInvMat H) hchk.2 wR heq

-- Step H in {6, 10}: Quadratic t^{-1} pole of U s z at t_* = r1 + r2 - e 7!
lemma kill_quad_pole {k K : Type*} [Field k] [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K]
    (b : Fin 56 → Λ) (hb_inj : Function.Injective b)
    (hb : ∀ i, D (b i) (b i) = 1 ∧ b i 7 = 1)
    (v : Fin 56 → k) (c_s : k) (hc_s : c_s ≠ 0)
    (H : ℕ) (hH2 : 2 ≤ H) (hv_low : ∀ i, ht (b i) < (H : ℤ) → v i = 0)
    (i1 i2 : Fin 56) (hi12 : i1 ≠ i2)
    (hht1 : ht (b i1) = (H : ℤ)) (hht2 : ht (b i2) = (H : ℤ))
    (t_star : Λ) (htD : D t_star t_star = 1) (ht7 : t_star 7 = 1)
    (ht_ht : ht t_star = 2 * (H : ℤ) - 1)
    (hsub1 : t_star - b i1 = b i2 - e 7) (hsub2 : t_star - b i2 = b i1 - e 7)
    (hD1 : D (b i1 - e 7) (b i1 - e 7) = 1) (hD2 : D (b i2 - e 7) (b i2 - e 7) = 1)
    (huniq : ∀ i : Fin 56, ht (b i) = (H : ℤ) → i ≠ i1 → i ≠ i2 →
      D (t_star - b i) (t_star - b i) ≠ 1)
    (u0 : W K)
    (hu0_1 : ∀ j, res (k := k) (u0.1 j) 0)
    (hu0_neg7 : res (k := k) (u0.2 (-e 7)) c_s)
    (hu0_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → res (k := k) (u0.2 r) 0)
    (hu0_g0 : ∀ r, D r r = 1 → r 7 = 0 → res (k := k) (u0.2 r) 0)
    (hu0_ts : res (k := k) (u0.2 t_star) 0)
    (hfinal : ((List.finRange 56).reverse.foldl (fun g i => step g (b i) (emb (v i))) u0).2 t_star = 0) :
    v i1 = 0 ∨ v i2 = 0 := by
  let sgn : Λ → Λ → k := fun β r => if D β r % 2 = 0 then 1 else -1
  have hsgn_pm : ∀ β r, sgn β r = 1 ∨ sgn β r = -1 := fun β r => by
    dsimp [sgn]; split_ifs <;> [left; right] <;> rfl
  have hsgn_emb : ∀ β r (c : k),
      (if D β r % 2 = 0 then emb (k := k) (K := K) c else -emb c) = emb (sgn β r * c) := by
    intro β r c; dsimp [sgn]; split_ifs <;> simp [emb_neg]
  have hinv : ∀ (l : List (Fin 56)) (g : W K), l.Nodup →
      (∀ j, res (k := k) (g.1 j) 0) →
      res (k := k) (g.2 (-e 7)) c_s →
      (∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → res (k := k) (g.2 r) 0) →
      (∀ r, D r r = 1 → r 7 = 0 → ht r < (H : ℤ) - 1 → res (k := k) (g.2 r) 0) →
      res (k := k) (g.2 (b i1 - e 7)) (if i1 ∈ l then 0 else sgn (b i1) (-e 7) * v i1 * c_s) →
      res (k := k) (g.2 (b i2 - e 7)) (if i2 ∈ l then 0 else sgn (b i2) (-e 7) * v i2 * c_s) →
      (∃ sp : k, (sp = 1 ∨ sp = -1) ∧
        res (k := k) (g.2 t_star) (if i1 ∉ l ∧ i2 ∉ l then sp * v i1 * v i2 * c_s else 0)) →
      ∃ sp : k, (sp = 1 ∨ sp = -1) ∧
        res (k := k) ((l.foldl (fun g i => step g (b i) (emb (v i))) g).2 t_star)
          (sp * v i1 * v i2 * c_s) := by
    intro l
    induction l with
    | nil =>
      intro g _ _ _ _ _ _ _ ⟨sp, hsp, hts⟩
      exact ⟨sp, hsp, by simpa using hts⟩
    | cons i is ih =>
      intro g hnd hg1 hgneg7 hgneg hgg0 hr1 hr2 ⟨sp, hsp, hts⟩
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hbi1 := (hb i).1
      have hbi7 := (hb i).2
      have hstep_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 →
          res (k := k) ((step g (b i) (emb (v i))).2 r) 0 := by
        intro r hr hr7 hne
        have hrne : r ≠ b i := fun h => by subst h; omega
        simp only [step, hr, ↓reduceIte, hrne, add_zero]
        have hterm : res (k := k)
            (if D (r - b i) (r - b i) = 1 then
              (if D (b i) (r - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (r - b i)
            else 0) 0 := by
          by_cases hsub : D (r - b i) (r - b i) = 1
          · simp only [hsub, ↓reduceIte, hsgn_emb]
            have hsub7 : (r - b i) 7 < 0 := by simp [hbi7]; omega
            have hsubne : r - b i ≠ -e 7 := fun h => by
              have := congrFun h 7; simp [e, hbi7] at this; omega
            simpa using res_mul_emb _ (hgneg (r - b i) hsub hsub7 hsubne)
          · simp only [hsub, ↓reduceIte]; exact res_zero
        simpa using res_add (hgneg r hr hr7 hne) hterm
      have hstep_neg7 : res (k := k) ((step g (b i) (emb (v i))).2 (-e 7)) c_s := by
        have hne : -e 7 ≠ b i := fun h => by have := congrFun h 7; simp [e, hbi7] at this
        have hD : D (-e 7) (-e 7) = 1 := by rw [D_neg_neg]; exact D_e_self 7
        simp only [step, hD, ↓reduceIte, hne, add_zero]
        have hterm : res (k := k)
            (if D (-e 7 - b i) (-e 7 - b i) = 1 then
              (if D (b i) (-e 7 - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (-e 7 - b i)
            else 0) 0 := by
          by_cases hsub : D (-e 7 - b i) (-e 7 - b i) = 1
          · simp only [hsub, ↓reduceIte, hsgn_emb]
            have hsub7 : (-e 7 - b i) 7 < 0 := by simp [e, hbi7]
            have hsubne : -e 7 - b i ≠ -e 7 := fun h => by
              have := congrFun h 7; simp [e, hbi7] at this
            simpa using res_mul_emb _ (hgneg (-e 7 - b i) hsub hsub7 hsubne)
          · simp only [hsub, ↓reduceIte]; exact res_zero
        simpa using res_add hgneg7 hterm
      have hstep_g1 : ∀ j, res (k := k) ((step g (b i) (emb (v i))).1 j) 0 := by
        intro j
        by_cases hvi : v i = 0
        · rw [hvi, emb_zero, step_zero]; exact hg1 j
        · have hge : (H : ℤ) ≤ ht (b i) := by
            by_contra hlt; push Not at hlt; exact hvi (hv_low i hlt)
          have hne_bi : -b i ≠ -e 7 := fun h => by
            have heq := neg_inj.mp h
            have h1 : ht (e 7) = 1 := by decide
            rw [heq, h1] at hge; omega
          have hnb : res (k := k) (g.2 (-b i)) 0 :=
            hgneg (-b i) (by rw [D_neg_neg]; exact hbi1) (by simp [hbi7]) hne_bi
          simp only [step]
          have hterm : res (k := k) (emb (v i) * (b i j : K) * g.2 (-b i)) 0 := by
            rw [mul_assoc]
            simpa using res_mul_emb (v i) (res_mul_intCast_zero (b i j) hnb)
          simpa using res_sub (hg1 j) hterm
      have hstep_g0 : ∀ r, D r r = 1 → r 7 = 0 → ht r < (H : ℤ) - 1 →
          res (k := k) ((step g (b i) (emb (v i))).2 r) 0 := by
        intro r hr hr7 hht
        by_cases hvi : v i = 0
        · rw [hvi, emb_zero, step_zero]; exact hgg0 r hr hr7 hht
        · have hge : (H : ℤ) ≤ ht (b i) := by
            by_contra hlt; push Not at hlt; exact hvi (hv_low i hlt)
          have hrne : r ≠ b i := fun h => by subst h; omega
          simp only [step, hr, ↓reduceIte, hrne, add_zero]
          have hterm : res (k := k)
              (if D (r - b i) (r - b i) = 1 then
                (if D (b i) (r - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (r - b i)
              else 0) 0 := by
            by_cases hsub : D (r - b i) (r - b i) = 1
            · simp only [hsub, ↓reduceIte, hsgn_emb]
              have hsub7 : (r - b i) 7 < 0 := by simp [hr7, hbi7]
              have hsubne : r - b i ≠ -e 7 := fun h => by
                have hrb : ht (r - b i) = ht r - ht (b i) := by
                  simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                have he7 : ht (-e 7) = -1 := by decide
                rw [h, he7] at hrb; omega
              simpa using res_mul_emb _ (hgneg (r - b i) hsub hsub7 hsubne)
            · simp only [hsub, ↓reduceIte]; exact res_zero
          simpa using res_add (hgg0 r hr hr7 hht) hterm
      have hstep_rk : ∀ (ik : Fin 56), D (b ik - e 7) (b ik - e 7) = 1 →
          res (k := k) (g.2 (b ik - e 7)) (if ik ∈ i :: is then 0 else sgn (b ik) (-e 7) * v ik * c_s) →
          res (k := k) ((step g (b i) (emb (v i))).2 (b ik - e 7))
            (if ik ∈ is then 0 else sgn (b ik) (-e 7) * v ik * c_s) := by
        intro ik hDk hrk
        have hne_bi : b ik - e 7 ≠ b i := fun h => by
          have := congrFun h 7; simp [(hb ik).2, e, hbi7] at this
        simp only [step, hDk, ↓reduceIte, hne_bi, add_zero]
        by_cases hik : i = ik
        · subst hik
          have hmem : i ∈ i :: is := List.mem_cons_self
          simp only [hmem, ↓reduceIte] at hrk
          simp only [hnd.1, ↓reduceIte]
          have hsub_eq : b i - e 7 - b i = -e 7 := by ext m; simp
          have hD7 : D (-e 7) (-e 7) = 1 := by rw [D_neg_neg]; exact D_e_self 7
          rw [hsub_eq]
          simp only [hD7, ↓reduceIte, hsgn_emb]
          have h1 := res_mul_emb (sgn (b i) (-e 7) * v i) hgneg7
          simpa [mul_assoc] using res_add hrk h1
        · have hmem_iff : (ik ∈ i :: is) ↔ (ik ∈ is) := by simp [List.mem_cons, Ne.symm hik]
          simp only [hmem_iff] at hrk
          have hterm : res (k := k)
              (if D (b ik - e 7 - b i) (b ik - e 7 - b i) = 1 then
                (if D (b i) (b ik - e 7 - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (b ik - e 7 - b i)
              else 0) 0 := by
            by_cases hsub : D (b ik - e 7 - b i) (b ik - e 7 - b i) = 1
            · simp only [hsub, ↓reduceIte, hsgn_emb]
              have hsub7 : (b ik - e 7 - b i) 7 < 0 := by simp [(hb ik).2, e, hbi7]
              have hsubne : b ik - e 7 - b i ≠ -e 7 := fun h => by
                have hbi_eq : b ik = b i := by
                  ext m; have hm := congrFun h m; simp at hm; omega
                exact hik (hb_inj hbi_eq.symm)
              simpa using res_mul_emb _ (hgneg _ hsub hsub7 hsubne)
            · simp only [hsub, ↓reduceIte]; exact res_zero
          simpa using res_add hrk hterm
      -- Now update t_star!
      have hts_self : res (k := k)
          (if t_star = b i then
            emb (v i) ^ 2 * g.2 (-b i) - emb (v i) * ∑ j : Fin 8, (pair (b i) (e j) : K) * g.1 j
          else 0) 0 := by
        split_ifs with htb
        · have hne_bi : -b i ≠ -e 7 := fun h => by
            have heq := neg_inj.mp h
            have h1 : ht (e 7) = 1 := by decide
            rw [← htb] at heq; have := congrArg ht heq; rw [ht_ht, h1] at this; omega
          have hnb : res (k := k) (g.2 (-b i)) 0 :=
            hgneg (-b i) (by rw [D_neg_neg]; exact hbi1) (by simp [hbi7]) hne_bi
          have hh0 : res (k := k) (∑ j : Fin 8, (pair (b i) (e j) : K) * g.1 j) 0 :=
            res_sum_zero Finset.univ fun j _ => res_mul_intCast_zero _ (hg1 j)
          have hsq : res (k := k) (emb (v i) ^ 2 * g.2 (-b i)) 0 := by
            rw [sq, ← emb_mul]; simpa using res_mul_emb (v i * v i) hnb
          have hch : res (k := k) (emb (v i) * ∑ j : Fin 8, (pair (b i) (e j) : K) * g.1 j) 0 := by
            simpa using res_mul_emb (v i) hh0
          simpa using res_sub hsq hch
        · exact res_zero
      apply ih _ hnd.2 hstep_g1 hstep_neg7 hstep_neg hstep_g0 (hstep_rk i1 hD1 hr1) (hstep_rk i2 hD2 hr2)
      by_cases hi1_eq : i = i1
      · subst hi1_eq
        have hmem1 : i ∈ i :: is := List.mem_cons_self
        have hnot_both : ¬ (i ∉ i :: is ∧ i2 ∉ i :: is) := fun h => h.1 hmem1
        simp only [hnot_both, ↓reduceIte] at hts
        have hmem2_iff : (i2 ∈ i :: is) ↔ (i2 ∈ is) := by simp [List.mem_cons, hi12.symm]
        simp only [hmem2_iff] at hr2
        simp only [step, htD, ↓reduceIte, hsub1, hD2, hsgn_emb]
        by_cases h2in : i2 ∈ is
        · refine ⟨1, Or.inl rfl, ?_⟩
          have hcond : ¬ (i ∉ is ∧ i2 ∉ is) := fun h => h.2 h2in
          simp only [hcond, ↓reduceIte]
          simp only [h2in, ↓reduceIte] at hr2
          have hterm := res_mul_emb (sgn (b i) (b i2 - e 7) * v i) hr2
          simpa using res_add (res_add hts hts_self) hterm
        · refine ⟨sgn (b i) (b i2 - e 7) * sgn (b i2) (-e 7), ?_, ?_⟩
          · rcases hsgn_pm (b i) (b i2 - e 7) with h1 | h1 <;>
            rcases hsgn_pm (b i2) (-e 7) with h2 | h2 <;> simp [h1, h2]
          · simp only [hnd.1, h2in, not_false_eq_true, and_self, ↓reduceIte]
            simp only [h2in, ↓reduceIte] at hr2
            have hterm := res_mul_emb (sgn (b i) (b i2 - e 7) * v i) hr2
            have hres := res_add (res_add hts hts_self) hterm
            convert hres using 1; ring
      · by_cases hi2_eq : i = i2
        · subst hi2_eq
          have hmem2 : i ∈ i :: is := List.mem_cons_self
          have hnot_both : ¬ (i1 ∉ i :: is ∧ i ∉ i :: is) := fun h => h.2 hmem2
          simp only [hnot_both, ↓reduceIte] at hts
          have hmem1_iff : (i1 ∈ i :: is) ↔ (i1 ∈ is) := by simp [List.mem_cons, hi12]
          simp only [hmem1_iff] at hr1
          simp only [step, htD, ↓reduceIte, hsub2, hD1, hsgn_emb]
          by_cases h1in : i1 ∈ is
          · refine ⟨1, Or.inl rfl, ?_⟩
            have hcond : ¬ (i1 ∉ is ∧ i ∉ is) := fun h => h.1 h1in
            simp only [hcond, ↓reduceIte]
            simp only [h1in, ↓reduceIte] at hr1
            have hterm := res_mul_emb (sgn (b i) (b i1 - e 7) * v i) hr1
            simpa using res_add (res_add hts hts_self) hterm
          · refine ⟨sgn (b i) (b i1 - e 7) * sgn (b i1) (-e 7), ?_, ?_⟩
            · rcases hsgn_pm (b i) (b i1 - e 7) with h1 | h1 <;>
              rcases hsgn_pm (b i1) (-e 7) with h2 | h2 <;> simp [h1, h2]
            · simp only [hnd.1, h1in, not_false_eq_true, and_self, ↓reduceIte]
              simp only [h1in, ↓reduceIte] at hr1
              have hterm := res_mul_emb (sgn (b i) (b i1 - e 7) * v i) hr1
              have hres := res_add (res_add hts hts_self) hterm
              convert hres using 1; ring
        · refine ⟨sp, hsp, ?_⟩
          have hcond_iff : (i1 ∉ i :: is ∧ i2 ∉ i :: is) ↔ (i1 ∉ is ∧ i2 ∉ is) := by
            simp [List.mem_cons, Ne.symm hi1_eq, Ne.symm hi2_eq]
          simp only [hcond_iff] at hts
          by_cases hvi : v i = 0
          · rw [hvi, emb_zero, step_zero]; exact hts
          · have hge : (H : ℤ) ≤ ht (b i) := by
              by_contra hlt; push Not at hlt; exact hvi (hv_low i hlt)
            simp only [step, htD, ↓reduceIte]
            have hterm : res (k := k)
                (if D (t_star - b i) (t_star - b i) = 1 then
                  (if D (b i) (t_star - b i) % 2 = 0 then emb (v i) else -emb (v i)) * g.2 (t_star - b i)
                else 0) 0 := by
              by_cases hsub : D (t_star - b i) (t_star - b i) = 1
              · simp only [hsub, ↓reduceIte, hsgn_emb]
                by_cases heqH : ht (b i) = (H : ℤ)
                · exact absurd hsub (huniq i heqH hi1_eq hi2_eq)
                · have hsub7 : (t_star - b i) 7 = 0 := by simp [ht7, hbi7]
                  have hsub_ht : ht (t_star - b i) < (H : ℤ) - 1 := by
                    have h1 : ht (t_star - b i) = ht t_star - ht (b i) := by
                      simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                    omega
                  simpa using res_mul_emb _ (hgg0 _ hsub hsub7 hsub_ht)
              · simp only [hsub, ↓reduceIte]; exact res_zero
            simpa using res_add (res_add hts hts_self) hterm
  have hmem1 : i1 ∈ (List.finRange 56).reverse := List.mem_reverse.mpr (List.mem_finRange i1)
  have hmem2 : i2 ∈ (List.finRange 56).reverse := List.mem_reverse.mpr (List.mem_finRange i2)
  have hnd0 : (List.finRange 56).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange 56)
  obtain ⟨sp, hsp, hres⟩ := hinv (List.finRange 56).reverse u0 hnd0 hu0_1 hu0_neg7 hu0_neg
    (fun r hr hr7 _ => hu0_g0 r hr hr7)
    (by simpa [hmem1] using hu0_g0 (b i1 - e 7) hD1 (by simp [(hb i1).2, e]))
    (by simpa [hmem2] using hu0_g0 (b i2 - e 7) hD2 (by simp [(hb i2).2, e]))
    ⟨1, Or.inl rfl, by simpa [hmem1] using hu0_ts⟩
  rw [hfinal] at hres
  have hzero : sp * v i1 * v i2 * c_s = 0 := res_unique hres res_zero
  have hsp_ne : sp ≠ 0 := by
    rcases hsp with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  rcases mul_eq_zero.mp hzero with h1 | hc
  · rcases mul_eq_zero.mp h1 with h2 | hv2
    · rcases mul_eq_zero.mp h2 with hsp0 | hv1
      · exact absurd hsp0 hsp_ne
      · exact Or.inl hv1
    · exact Or.inr hv2
  · exact absurd hc hc_s

-- ============================================================
-- 5. Complete Main Theorem
-- ============================================================
theorem main_theorem {k K : Type} [Field k] [IsAlgClosed k] [CharP k 3]
    [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    (q : ℕ) (m w : ℤ) (hq : 0 < q) (hw : 0 < w) (hm : 4 * ((q : ℤ) + 28 * w) < m)
    (a : Fin 120 → Λ) (b : Fin 56 → Λ) (v : Fin q → Fin 56 → k) (y : Fin q → k × k)
    (hb_inj : Function.Injective b) (hb_range : Set.range b = {r | D r r = 1 ∧ r 7 = 1})
    (ha_inj : Function.Injective a) (ha_range : Set.range a = {r | D r r = 1 ∧ ∀ i, 0 ≤ r i})
    (word : List (Fin 56)) (hword : word = List.finRange 56)
    (U V : Fin q → W K → W K)
    (hU : U = fun s x => word.reverse.foldl
      (fun g i => step g (b i) (emb (v s i))) (step x θ (emb (y s).1 + tK k K * emb (y s).2)))
    (hV : V = fun s x => step (word.foldl
      (fun g i => step g (b i) (-(emb (v s i)))) x) θ (-(emb (y s).1 + tK k K * emb (y s).2)))
    {T M : Type} [AddCommGroup T] [Module k T] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (B : T →ₗ[k] (M →ₗ[k] k)) (C : T →ₗ[k] k)
    (loc : Fin q → M → W K)
    (frame : Fin q → (Fin 8 ⊕ Bool × Fin 120) → ℕ → T) (old : Fin q → Fin 120 → ℕ → T)
    (hH1 : ∀ s x, ∀ j : Fin 8 ⊕ Bool × Fin 120,
      reg (k := k) (Sum.elim (scale (k := k) (-θ) (V s (loc s x))).1
        (fun p => (scale (k := k) (-θ) (V s (loc s x))).2 (if p.1 then a p.2 else -a p.2)) j))
    (hH2 : ∀ x : M, (∀ s, ∀ j : Fin 8 ⊕ Bool × Fin 120,
      reg (k := k) (Sum.elim (loc s x).1
        (fun p => (loc s x).2 (if p.1 then a p.2 else -a p.2)) j)) → (∀ p, B p x = 0) → x = 0)
    (hH3 : ∀ s x j, ∃ f : PowerSeries k,
      algebraMap (PowerSeries k) K f = tK k K ^ 2 *
        Sum.elim (V s (loc s x)).1
          (fun p => (V s (loc s x)).2 (if p.1 then a p.2 else -a p.2)) j ∧
      ∀ n < 2, B (frame s j n) x = PowerSeries.coeff n f)
    (hH4 : ∀ s j n, n < 2 → (C (frame s j n) ≠ 0 ↔
      n = 1 ∧ ∃ i, j = Sum.inr (false, i) ∧ a i = e 7))
    (hH5 : ∀ s i n, a i ≠ e 7 →
      (C (old s i n) ≠ 0 ↔ n = 0 ∧ ∃ l, a i = e l))
    (hH6 : ∀ x i, a i ≠ e 7 → (∀ s, reg (k := k) ((loc s x).2 (-a i))) →
      ∀ s (f : PowerSeries k), algebraMap (PowerSeries k) K f = (loc s x).2 (-a i) →
        ∀ n, B (old s i n) x = PowerSeries.coeff n f)
    (hH7 : ∀ x i, 0 < a i 7 → (∃ s, (loc s x).2 (a i) ≠ 0) →
      (m - (q : ℤ)) * a i 7 ≤ (1 + ∑ j, a i j) * w + 2 * (q : ℤ)) :
    Function.Surjective B ∧
    ((v ≠ 0 ∨ y ≠ 0) → Function.Surjective (fun p : T => (B p, C p))) ∧
    ∀ (E F : ℤ → Type) (sp : ∀ i, E i → F i),
      (Function.Surjective (fun p : T => (B p, C p)) → ∀ i, Function.Bijective (sp i)) →
      ((∃ i, ¬ Function.Bijective (sp i)) → v = 0 ∧ y = 0) := by
  have hb_props : ∀ i : Fin 56, D (b i) (b i) = 1 ∧ b i 7 = 1 := fun i => by
    have : b i ∈ Set.range b := ⟨i, rfl⟩
    rwa [hb_range] at this
  have ha_props : ∀ i : Fin 120, D (a i) (a i) = 1 ∧ ∀ l, 0 ≤ a i l := fun i => by
    have : a i ∈ Set.range a := ⟨i, rfl⟩
    rwa [ha_range] at this
  have hUV : ∀ s x, U s (V s x) = x := fun s x => by
    rw [hU, hV]; dsimp only
    have h1 := step_inv (word.foldl (fun g i => step g (b i) (-emb (v s i))) x) θ D_θ_self
      (-(emb (y s).1 + tK k K * emb (y s).2))
    rw [neg_neg] at h1
    rw [h1]
    exact foldl_step_inv b (fun i => (hb_props i).1) (fun i => emb (v s i)) word x
  have hU_reg : ∀ s (z : W K),
      (∀ j, reg (k := k) (z.1 j)) → (∀ r, D r r = 1 → reg (k := k) (z.2 r)) →
      (∀ j, reg (k := k) ((U s z).1 j)) ∧ (∀ r, D r r = 1 → reg (k := k) ((U s z).2 r)) := by
    intro s z hz1 hz2
    rw [hU]
    have hreg_h : reg (k := k) (emb (y s).1 + tK k K * emb (y s).2) :=
      reg_add (reg_emb _) (reg_mul reg_tK (reg_emb _))
    have hst := step_preserves_reg hz1 hz2 D_θ_self hreg_h
    have hfold : ∀ (l : List (Fin 56)) (g : W K),
        (∀ j, reg (k := k) (g.1 j)) → (∀ r, D r r = 1 → reg (k := k) (g.2 r)) →
        (∀ j, reg (k := k) ((l.foldl (fun g i => step g (b i) (emb (v s i))) g).1 j)) ∧
        (∀ r, D r r = 1 → reg (k := k) ((l.foldl (fun g i => step g (b i) (emb (v s i))) g).2 r)) := by
      intro l
      induction l with
      | nil => intro g hg1 hg2; exact ⟨hg1, hg2⟩
      | cons i is ih =>
        intro g hg1 hg2
        simp only [List.foldl_cons]
        have hs := step_preserves_reg hg1 hg2 (hb_props i).1 (reg_emb (v s i))
        exact ih _ hs.1 hs.2
    exact hfold word.reverse _ hst.1 hst.2
  have hroot_mem_a : ∀ r : Λ, D r r = 1 → (∃ i, a i = r) ∨ (∃ i, -a i = r) := by
    intro r hr
    rcases root_pos_or_neg hr with hp | hn
    · left; have : r ∈ Set.range a := by rw [ha_range]; exact ⟨hr, hp⟩
      exact this
    · right
      have : -r ∈ Set.range a := by
        rw [ha_range]; exact ⟨by rw [D_neg_neg]; exact hr, fun l => by simp; exact hn l⟩
      rcases this with ⟨i, hi⟩
      exact ⟨i, by rw [hi, neg_neg]⟩
  -- Part 1: Function.Surjective B
  have hSurjB : Function.Surjective B := by
    apply surjective_B_of_annihilator B
    intro x hBx
    apply hH2 x _ hBx
    intro s
    have hz_all : ∀ j : Fin 8 ⊕ Bool × Fin 120,
        reg (k := k) (Sum.elim (V s (loc s x)).1
          (fun p => (V s (loc s x)).2 (if p.1 then a p.2 else -a p.2)) j) := by
      intro j
      obtain ⟨f, hf, hcoeff⟩ := hH3 s x j
      have h0 : PowerSeries.coeff 0 f = 0 := by rw [← hcoeff 0 (by omega), hBx]
      have h1 : PowerSeries.coeff 1 f = 0 := by rw [← hcoeff 1 (by omega), hBx]
      exact reg_of_tK_sq_mul hf h0 h1
    have hz1 : ∀ j, reg (k := k) ((V s (loc s x)).1 j) := fun j => hz_all (Sum.inl j)
    have hz2 : ∀ r, D r r = 1 → reg (k := k) ((V s (loc s x)).2 r) := by
      intro r hr
      rcases hroot_mem_a r hr with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simpa using hz_all (Sum.inr (true, i))
      · simpa using hz_all (Sum.inr (false, i))
    have hx_reg := hU_reg s (V s (loc s x)) hz1 hz2
    rw [hUV s (loc s x)] at hx_reg
    intro j
    rcases j with j | ⟨fl, i⟩
    · exact hx_reg.1 j
    · cases fl
      · simpa using hx_reg.2 (-a i) (by rw [D_neg_neg]; exact (ha_props i).1)
      · simpa using hx_reg.2 (a i) (ha_props i).1
  -- Part 2: (v ≠ 0 ∨ y ≠ 0) → Function.Surjective cut
  have hSurjCut : (v ≠ 0 ∨ y ≠ 0) → Function.Surjective (fun p : T => (B p, C p)) := by
    intro hne
    by_contra hns
    obtain ⟨x, hBC⟩ := exists_dual_of_not_surjective_cut B C hSurjB hns
    -- Show v s = 0 ∧ y s = (0, 0) for every s : Fin q!
    have hall_zero : ∀ s : Fin q, (∀ i : Fin 56, v s i = 0) ∧ y s = (0, 0) := by
      -- First: global properties of loc s x across all s!
      have hpos_zero : ∀ s' : Fin q, ∀ r : Λ, D r r = 1 → 0 < r 7 → (loc s' x).2 r = 0 := by
        intro s' r hr hr7
        have hnn : ∀ l, 0 ≤ r l := by
          rcases root_pos_or_neg hr with hp | hn
          · exact hp
          · exfalso; have := hn 7; omega
        have hr_mem : r ∈ Set.range a := by rw [ha_range]; exact ⟨hr, hnn⟩
        rcases hr_mem with ⟨i, rfl⟩
        by_contra hnz
        have hbd := hH7 x i hr7 ⟨s', hnz⟩
        have hr7_le2 := root_r7_le_two hr
        by_cases h2 : a i 7 = 2
        · have hθ := root_r7_eq_two hr h2
          have hsum_θ : ∑ j : Fin 8, θ j = 29 := by decide
          rw [hθ, hsum_θ] at hbd
          have hθ7 : θ 7 = 2 := rfl
          rw [hθ7] at hbd
          omega
        · have h1 : a i 7 = 1 := by omega
          have hht_le := (bRoot_ht_bounds hr h1).2
          have hsum_le : ∑ j : Fin 8, a i j ≤ 28 := hht_le
          rw [h1] at hbd
          nlinarith
      -- Existence of a i_l = e l for all l : Fin 8
      have he_mem : ∀ l : Fin 8, ∃ i : Fin 120, a i = e l := fun l => by
        have : e l ∈ Set.range a := by
          rw [ha_range]; exact ⟨D_e_self l, fun j => by simp only [e]; split_ifs <;> omega⟩
        exact this
      obtain ⟨i7, hi7⟩ := he_mem 7
      -- Regularity & pole structure of z(s') = V s' (loc s' x) for EVERY s'!
      have hz_reg_ne : ∀ s' : Fin q,
          (∀ j : Fin 8, reg (k := k) ((V s' (loc s' x)).1 j)) ∧
          (∀ r : Λ, D r r = 1 → r ≠ -e 7 → reg (k := k) ((V s' (loc s' x)).2 r)) ∧
          ∃ c_s : k, c_s ≠ 0 ∧ res (k := k) ((V s' (loc s' x)).2 (-e 7)) c_s := by
        intro s'
        have hreg_j : ∀ j : Fin 8 ⊕ Bool × Fin 120, j ≠ Sum.inr (false, i7) →
            reg (k := k) (Sum.elim (V s' (loc s' x)).1
              (fun p => (V s' (loc s' x)).2 (if p.1 then a p.2 else -a p.2)) j) := by
          intro j hjne
          obtain ⟨f, hf, hcoeff⟩ := hH3 s' x j
          have h0 : PowerSeries.coeff 0 f = 0 := by
            rw [← hcoeff 0 (by omega), hBC]
            by_contra hne0
            have := (hH4 s' j 0 (by omega)).mp hne0; omega
          have h1 : PowerSeries.coeff 1 f = 0 := by
            rw [← hcoeff 1 (by omega), hBC]
            by_contra hne0
            obtain ⟨_, i', rfl, hai'⟩ := (hH4 s' j 1 (by omega)).mp hne0
            exact hjne (by congr 2; exact ha_inj (hai'.trans hi7.symm))
          exact reg_of_tK_sq_mul hf h0 h1
        refine ⟨fun j => hreg_j (Sum.inl j) (by simp), ?_, ?_⟩
        · intro r hr hrne
          rcases hroot_mem_a r hr with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · simpa using hreg_j (Sum.inr (true, i)) (by simp)
          · have hine : i ≠ i7 := fun h => hrne (by rw [h, hi7])
            simpa using hreg_j (Sum.inr (false, i)) (by simp [hine])
        · obtain ⟨f, hf, hcoeff⟩ := hH3 s' x (Sum.inr (false, i7))
          have h0 : PowerSeries.coeff 0 f = 0 := by
            rw [← hcoeff 0 (by omega), hBC]
            by_contra hne0; have := (hH4 s' _ 0 (by omega)).mp hne0; omega
          have h1_ne : PowerSeries.coeff 1 f ≠ 0 := by
            rw [← hcoeff 1 (by omega), hBC]
            exact (hH4 s' _ 1 (by omega)).mpr ⟨rfl, i7, rfl, hi7⟩
          refine ⟨PowerSeries.coeff 1 f, h1_ne, ?_⟩
          have hres := res_of_tK_sq_mul hf h0
          simpa [hi7] using hres
      -- For EVERY s' and EVERY a i ≠ e 7, (loc s' x).2 (-a i) is regular!
      have hloc_neg_reg : ∀ i : Fin 120, a i ≠ e 7 → ∀ s' : Fin q,
          reg (k := k) ((loc s' x).2 (-a i)) := by
        intro i hai s'
        rw [← hUV s' (loc s' x), hU]
        obtain ⟨hz1, hz2, _⟩ := hz_reg_ne s'
        have hreg_h : reg (k := k) (emb (y s').1 + tK k K * emb (y s').2) :=
          reg_add (reg_emb _) (reg_mul reg_tK (reg_emb _))
        have hu0_neg : ∀ r : Λ, D r r = 1 → r ≠ -e 7 → (∀ l, r l ≤ 0) →
            reg (k := k) ((step (V s' (loc s' x)) θ (emb (y s').1 + tK k K * emb (y s').2)).2 r) := by
          intro r hr hrne hnp
          have hne_θ : r ≠ θ := fun h => by subst h; have := hnp 7; have hθ7 : θ 7 = 2 := rfl; omega
          simp only [step, hr, ↓reduceIte, hne_θ, add_zero]
          refine reg_add (hz2 r hr hrne) ?_
          split_ifs with hsub hmod
          · have hsub_ne : r - θ ≠ -e 7 := fun h => by
              have h1 := congrFun h 7
              change r 7 - θ 7 = -(e 7 7) at h1
              have hθ7 : θ 7 = 2 := rfl; have he7 : e 7 7 = 1 := rfl; have := hnp 7; omega
            exact reg_mul hreg_h (hz2 (r - θ) hsub hsub_ne)
          · have hsub_ne : r - θ ≠ -e 7 := fun h => by
              have h1 := congrFun h 7
              change r 7 - θ 7 = -(e 7 7) at h1
              have hθ7 : θ 7 = 2 := rfl; have he7 : e 7 7 = 1 := rfl; have := hnp 7; omega
            exact reg_mul (reg_neg hreg_h) (hz2 (r - θ) hsub hsub_ne)
          · exact reg_zero
        have hfinal := negative_roots_reg_foldl b hb_props (v s') word.reverse
          (step (V s' (loc s' x)) θ (emb (y s').1 + tK k K * emb (y s').2)) hu0_neg
        exact hfinal (-a i) (by rw [D_neg_neg]; exact (ha_props i).1)
          (fun h => hai (neg_inj.mp h)) (fun l => by simp; exact (ha_props i).2 l)
      -- Now fix s : Fin q!
      intro s
      obtain ⟨hz1, hz2, c_s, hc_s, hres_neg7⟩ := hz_reg_ne s
      -- From (H5)+(H6): exact values of (loc s x).2 (-a i) for a i ≠ e 7!
      have hloc_neg_val : ∀ i : Fin 120, a i ≠ e 7 →
          (loc s x).2 (-a i) = emb (C (old s i 0)) := by
        intro i hai
        obtain ⟨f, hf⟩ := hloc_neg_reg i hai s
        have hcoeff := hH6 x i hai (hloc_neg_reg i hai) s f hf
        have hf_eq : f = PowerSeries.C (C (old s i 0)) := by
          ext n
          rw [← hcoeff n, hBC]
          cases n with
          | zero => simp
          | succ n =>
            simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
            by_contra hne0
            have := (hH5 s i (n + 1) hai).mp hne0
            omega
        rw [← hf, hf_eq]; rfl
      have hloc_nonsimple : ∀ r : Λ, D r r = 1 → (∀ l, r l ≤ 0) →
          (∀ l : Fin 8, r ≠ -e l) → (loc s x).2 r = 0 := by
        intro r hr hnp hns_r
        have hr_mem : -r ∈ Set.range a := by
          rw [ha_range]; exact ⟨by rw [D_neg_neg]; exact hr, fun l => by simp; exact hnp l⟩
        rcases hr_mem with ⟨i, hi⟩
        have hri : r = -a i := by rw [hi, neg_neg]
        have hai : a i ≠ e 7 := fun h => hns_r 7 (by rw [hri, h])
        rw [hri, hloc_neg_val i hai]
        have hC0 : C (old s i 0) = 0 := by
          by_contra hne0
          obtain ⟨_, l, hl⟩ := (hH5 s i 0 hai).mp hne0
          exact hns_r l (by rw [hri, hl])
        rw [hC0, emb_zero]
      -- Construct d : Fin 7 → k with d l ≠ 0 and (loc s x).2 (-e l) = emb (d l)
      let iOf : Fin 7 → Fin 120 := fun l => (he_mem ⟨l.val, by omega⟩).choose
      have hiOf : ∀ l : Fin 7, a (iOf l) = e ⟨l.val, by omega⟩ := fun l =>
        (he_mem ⟨l.val, by omega⟩).choose_spec
      let d : Fin 7 → k := fun l => C (old s (iOf l) 0)
      have hd_ne : ∀ l : Fin 7, d l ≠ 0 := fun l => by
        have hai : a (iOf l) ≠ e 7 := by
          rw [hiOf l]; intro heq
          have := congrFun heq 7
          have hl7 : (⟨l.val, by omega⟩ : Fin 8) ≠ 7 := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [e, hl7] at this
        exact (hH5 s (iOf l) 0 hai).mpr ⟨rfl, ⟨l.val, by omega⟩, hiOf l⟩
      have hloc_sim : ∀ l : Fin 7, (loc s x).2 (-e ⟨l.val, by omega⟩) = emb (d l) := fun l => by
        have hai : a (iOf l) ≠ e 7 := by
          rw [hiOf l]; intro heq
          have := congrFun heq 7
          have hl7 : (⟨l.val, by omega⟩ : Fin 8) ≠ 7 := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [e, hl7] at this
        rw [← hiOf l]; exact hloc_neg_val (iOf l) hai
      -- Properties of u0 = step (V s (loc s x)) θ (h s)
      set z := V s (loc s x)
      set hs := emb (k := k) (K := K) (y s).1 + tK k K * emb (y s).2
      set u0 := step z θ hs
      have hreg_hs : reg (k := k) hs := reg_add (reg_emb _) (reg_mul reg_tK (reg_emb _))
      have hu0_1 : ∀ j, res (k := k) (u0.1 j) 0 := fun j => by
        simp only [u0, step]
        have hnt : reg (k := k) (z.2 (-θ)) := hz2 (-θ) (by rw [D_neg_neg]; exact D_θ_self) (by
          intro h; have := congrFun h 7; have hθ7 : θ 7 = 2 := rfl; simp [e, hθ7] at this)
        exact res_of_reg (reg_sub (hz1 j) (reg_mul (reg_mul hreg_hs (reg_intCast (θ j))) hnt))
      have hu0_neg7 : res (k := k) (u0.2 (-e 7)) c_s := by
        have hD7 : D (-e 7) (-e 7) = 1 := by rw [D_neg_neg]; exact D_e_self 7
        have hne_θ : -e 7 ≠ θ := fun h => by
          have := congrFun h 7; have hθ7 : θ 7 = 2 := rfl; simp [e, hθ7] at this
        have hsub_ne : D (-e 7 - θ) (-e 7 - θ) ≠ 1 := by
          intro hsub
          have h1 := root_r7_le_two (by rw [D_neg_neg]; exact hsub)
          have hθ7 : θ 7 = 2 := rfl
          simp [e, hθ7] at h1
        simp only [u0, step, hD7, ↓reduceIte, hne_θ, hsub_ne, add_zero]
        exact hres_neg7
      have hu0_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → res (k := k) (u0.2 r) 0 := by
        intro r hr hr7 hrne
        have hne_θ : r ≠ θ := fun h => by subst h; have hθ7 : θ 7 = 2 := rfl; omega
        simp only [u0, step, hr, ↓reduceIte, hne_θ, add_zero]
        refine res_of_reg (reg_add (hz2 r hr hrne) ?_)
        split_ifs with hsub hmod
        · have hsub_ne : r - θ ≠ -e 7 := fun h => by
            have := congrFun h 7; have hθ7 : θ 7 = 2 := rfl; simp [e, hθ7] at this; omega
          exact reg_mul hreg_hs (hz2 (r - θ) hsub hsub_ne)
        · have hsub_ne : r - θ ≠ -e 7 := fun h => by
            have := congrFun h 7; have hθ7 : θ 7 = 2 := rfl; simp [e, hθ7] at this; omega
          exact reg_mul (reg_neg hreg_hs) (hz2 (r - θ) hsub hsub_ne)
        · exact reg_zero
      have hu0_g0 : ∀ r, D r r = 1 → r 7 = 0 → res (k := k) (u0.2 r) 0 := by
        intro r hr hr7
        have hne_θ : r ≠ θ := fun h => by subst h; have hθ7 : θ 7 = 2 := rfl; omega
        have hrne : r ≠ -e 7 := fun h => by have := congrFun h 7; simp [e, hr7] at this
        simp only [u0, step, hr, ↓reduceIte, hne_θ, add_zero]
        refine res_of_reg (reg_add (hz2 r hr hrne) ?_)
        split_ifs with hsub hmod
        · have hsub_ne : r - θ ≠ -e 7 := fun h => by
            have := congrFun h 7; have hθ7 : θ 7 = 2 := rfl; simp [e, hθ7, hr7] at this
          exact reg_mul hreg_hs (hz2 (r - θ) hsub hsub_ne)
        · have hsub_ne : r - θ ≠ -e 7 := fun h => by
            have := congrFun h 7; have hθ7 : θ 7 = 2 := rfl; simp [e, hθ7, hr7] at this
          exact reg_mul (reg_neg hreg_hs) (hz2 (r - θ) hsub hsub_ne)
        · exact reg_zero
      have hu0_g1_lt28 : ∀ r, D r r = 1 → r 7 = 1 → ht r < 28 → res (k := k) (u0.2 r) 0 := by
        intro r hr hr7 hht
        have hne_θ : r ≠ θ := fun h => by subst h; have hθ7 : θ 7 = 2 := rfl; omega
        have hrne : r ≠ -e 7 := fun h => by have := congrFun h 7; simp [e, hr7] at this
        simp only [u0, step, hr, ↓reduceIte, hne_θ, add_zero]
        refine res_of_reg (reg_add (hz2 r hr hrne) ?_)
        split_ifs with hsub hmod
        · have hsub_ne : r - θ ≠ -e 7 := fun h => by
            have h1 : ht (r - θ) = ht r - ht θ := by
              simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
            have hθht : ht θ = 29 := by decide
            have he7ht : ht (-e 7) = -1 := by decide
            rw [h, he7ht, hθht] at h1; omega
          exact reg_mul hreg_hs (hz2 (r - θ) hsub hsub_ne)
        · have hsub_ne : r - θ ≠ -e 7 := fun h => by
            have h1 : ht (r - θ) = ht r - ht θ := by
              simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
            have hθht : ht θ = 29 := by decide
            have he7ht : ht (-e 7) = -1 := by decide
            rw [h, he7ht, hθht] at h1; omega
          exact reg_mul (reg_neg hreg_hs) (hz2 (r - θ) hsub hsub_ne)
        · exact reg_zero
      have hfold_eq : (List.finRange 56).reverse.foldl (fun g i => step g (b i) (emb (v s i))) u0 =
          loc s x := by
        have := hUV s (loc s x); rwa [hU, hword] at this
      -- Step 1: Strong induction on H (1 ≤ H ≤ 28) killing ALL v s i = 0!
      have hv_all_zero : ∀ H : ℕ, ∀ i : Fin 56, ht (b i) ≤ (H : ℤ) → v s i = 0 := by
        intro H
        induction H with
        | zero =>
          intro i hi; have := (bRoot_ht_bounds (hb_props i).1 (hb_props i).2).1; omega
        | succ H ih =>
          intro i hi
          by_cases hlt : ht (b i) ≤ (H : ℤ)
          · exact ih i hlt
          · have hht_eq : ht (b i) = (H + 1 : ℕ) := by omega
            have hv_low : ∀ j : Fin 56, ht (b j) < ((H + 1 : ℕ) : ℤ) → v s j = 0 :=
              fun j hj => ih j (by omega)
            by_cases hH0 : H = 0
            · subst hH0
              have hbi_e7 : b i = e 7 := bRoot_ht_eq_one (hb_props i).1 (hb_props i).2 hht_eq
              have hfin : ((List.finRange 56).reverse.foldl
                  (fun g j => step g (b j) (emb (v s j))) u0).2 (e 7) = 0 := by
                rw [hfold_eq]; exact hpos_zero s (e 7) (D_e_self 7) (by simp [e])
              exact kill_v_e7 b hb_inj hb_props (v s) c_s hc_s i hbi_e7 u0
                hu0_1 hu0_neg7 hu0_neg (fun r hr hr7 _ => hu0_g0 r hr hr7)
                (hu0_g1_lt28 (e 7) (D_e_self 7) (by simp [e]) (by decide)) hfin
            · -- H + 1 ≥ 2: use Levi lowering!
              have hH_ge2 : 2 ≤ H + 1 := by omega
              have hH_le28 : H + 1 ≤ 28 := by
                have := (bRoot_ht_bounds (hb_props i).1 (hb_props i).2).2; omega
              -- Set up Levi lowering from levi_lowering_foldl
              have hx_neg : ∀ r, D r r = 1 → r 7 < 0 → r ≠ -e 7 → (loc s x).2 r = 0 := by
                intro r hr hr7 hrne
                have hnp := negRoot_of_lt_zero_r7 hr hr7
                refine hloc_nonsimple r hr hnp fun l => ?_
                by_cases hl7 : l = 7
                · subst hl7; exact hrne
                · intro heq; have := congrFun heq 7; simp [e, hl7] at this; omega
              have hx_g0_low : ∀ r, D r r = 1 → r 7 = 0 → ht r ≤ -2 → (loc s x).2 r = 0 := by
                intro r hr hr7 hht
                have hnp : ∀ l, r l ≤ 0 := by
                  rcases root_pos_or_neg hr with hp | hn
                  · exfalso; have := hp 0; have := hp 1; have := hp 2; have := hp 3
                    have := hp 4; have := hp 5; have := hp 6; have := hp 7
                    simp only [ht, Fin.sum_univ_eight] at hht; omega
                  · exact hn
                refine hloc_nonsimple r hr hnp fun l heq => ?_
                have h1 : ∀ j : Fin 8, ht (-e j) = -1 := by decide
                rw [heq, h1 l] at hht; omega
              have hlevi_res := levi_lowering_foldl b hb_props (v s) d (H + 1) hH_ge2 hv_low
                (loc s x) (hpos_zero s) hx_neg hx_g0_low hloc_sim word
              rcases hlevi_res with ⟨hg_neg, _, _, hg_top⟩
              -- Map b : Fin 56 ≃ bRootsList
              have hV_top : ∀ r : Λ, D r r = 1 → r 7 = 1 → ht r = ((H + 1 : ℕ) : ℤ) - 1 →
                  z.2 r = (word.map fun j =>
                    if D (r - b j) (r - b j) = 1 then
                      (if D (b j) (r - b j) % 2 = 0 then -emb (v s j) else emb (v s j)) *
                        (loc s x).2 (r - b j)
                    else 0).sum := by
                intro r hr hr7 hht
                set g0 := word.foldl (fun g j => step g (b j) (-emb (v s j))) (loc s x)
                have hzr : z.2 r = (step g0 θ (-hs)).2 r := by simp only [z, hV, hs, g0]
                rw [hzr]
                have hrne_θ : r ≠ θ := fun h => by subst h; have hθ7 : θ 7 = 2 := rfl; omega
                simp only [step, hr, ↓reduceIte, hrne_θ, add_zero]
                by_cases hsub : D (r - θ) (r - θ) = 1
                · simp only [hsub, ↓reduceIte]
                  have hsub7 : (r - θ) 7 < 0 := by have hθ7 : θ 7 = 2 := rfl; simp [hr7, hθ7]
                  have hsubne : r - θ ≠ -e 7 := fun h => by
                    have h1 : ht (r - θ) = ht r - ht θ := by
                      simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                    have hθht : ht θ = 29 := by decide
                    have he7ht : ht (-e 7) = -1 := by decide
                    rw [h, he7ht, hθht] at h1; omega
                  have hg0_neg : g0.2 (r - θ) = 0 := hg_neg (r - θ) hsub hsub7 hsubne
                  rw [hg0_neg, mul_zero, add_zero]
                  exact hg_top r hr hr7 hht
                · simp only [hsub, ↓reduceIte, add_zero]
                  exact hg_top r hr hr7 hht
              -- Rescaled vector wR : R8 → k
              let vOf : R8 → k := fun β => if h : ∃ j : Fin 56, toR8 (b j) = β then v s h.choose else 0
              have hvOf_b : ∀ j : Fin 56, vOf (toR8 (b j)) = v s j := fun j => by
                have hex : ∃ j' : Fin 56, toR8 (b j') = toR8 (b j) := ⟨j, rfl⟩
                dsimp only [vOf]; simp only [hex, ↓reduceDIte]
                congr 1; exact hb_inj (toR8_inj hex.choose_spec)
              let scaleD : R8 → k := fun r =>
                d 0 ^ r.c0.toNat * d 1 ^ r.c1.toNat * d 2 ^ r.c2.toNat * d 3 ^ r.c3.toNat *
                d 4 ^ r.c4.toNat * d 5 ^ r.c5.toNat * d 6 ^ r.c6.toNat
              have hscaleD_ne : ∀ r : R8, scaleD r ≠ 0 := fun r => by
                dsimp only [scaleD]
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                  (pow_ne_zero _ (hd_ne 0)) (pow_ne_zero _ (hd_ne 1))) (pow_ne_zero _ (hd_ne 2)))
                  (pow_ne_zero _ (hd_ne 3))) (pow_ne_zero _ (hd_ne 4))) (pow_ne_zero _ (hd_ne 5)))
                  (pow_ne_zero _ (hd_ne 6))
              let wR : R8 → k := fun β => vOf β * scaleD β
              have hwR_zero_iff : ∀ β : R8, wR β = 0 ↔ vOf β = 0 := fun β => by
                dsimp only [wR]; exact ⟨fun h => (mul_eq_zero.mp h).resolve_right (hscaleD_ne β),
                  fun h => by rw [h, zero_mul]⟩
              -- Show that for every r ∈ dstList (H + 1), the F3 Levi sum vanishes!
              have hlevi_eq : ∀ r ∈ dstList (H + 1),
                  ((srcList (H + 1)).map fun β => ((leviCoeffNat r β : ℕ) : k) * wR β).sum = 0 := by
                intro r hr_mem
                have hr_flt := List.mem_filter.mp hr_mem
                have hr_b := (bRoots_complete (ofR8 r)).mpr (by rw [toR8_ofR8]; exact hr_flt.1)
                have hr_ht : ht (ofR8 r) = ((H + 1 : ℕ) : ℤ) - 1 := by
                  rw [ht_eq_htR8, toR8_ofR8]; exact beq_iff_eq.mp hr_flt.2
                have hz_tO : reg (k := k) ((tK k K) ^ (-1 : ℤ) * z.2 (ofR8 r)) := by
                  have hnn := bRoot_nonneg hr_b.1 hr_b.2
                  have hmem_a : ofR8 r ∈ Set.range a := by rw [ha_range]; exact ⟨hr_b.1, hnn⟩
                  rcases hmem_a with ⟨ia, hia⟩
                  have h1 := hH1 s x (Sum.inr (true, ia))
                  simp only [scale, Sum.elim_inr, ↓reduceIte, hia, pair_neg_θ, hr_b.2] at h1
                  exact h1
                have hz_expr := hV_top (ofR8 r) hr_b.1 hr_b.2 hr_ht
                -- Simplify each summand in word to emb of a k-value!
                have hterm_k : ∀ j : Fin 56,
                    (if D (ofR8 r - b j) (ofR8 r - b j) = 1 then
                      (if D (b j) (ofR8 r - b j) % 2 = 0 then -emb (k := k) (K := K) (v s j) else emb (v s j)) *
                        (loc s x).2 (ofR8 r - b j)
                    else 0) =
                    emb (-(if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                      ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * v s j *
                        (if h : ∃ l : Fin 7, ofR8 r - b j = -e ⟨l.val, by omega⟩ then d h.choose else 0)
                    else 0)) := by
                  intro j
                  by_cases hsub : D (ofR8 r - b j) (ofR8 r - b j) = 1
                  · have hbj1 := (hb_props j).1
                    have hbj7 := (hb_props j).2
                    have hsub7 : (ofR8 r - b j) 7 = 0 := by simp [hr_b.2, hbj7]
                    have hsub_ht : ht (ofR8 r - b j) = ht (ofR8 r) - ht (b j) := by
                      simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                    by_cases hltj : ht (b j) < ((H + 1 : ℕ) : ℤ)
                    · have hv0 := hv_low j hltj
                      have hnej : ht (b j) ≠ ((H + 1 : ℕ) : ℤ) := by omega
                      simp only [hsub, hv0, hnej, ↓reduceIte, emb_zero, neg_zero, ite_self, zero_mul]
                    · by_cases hgtj : ((H + 1 : ℕ) : ℤ) < ht (b j)
                      · have hle2 : ht (ofR8 r - b j) ≤ -2 := by omega
                        have hnej : ht (b j) ≠ ((H + 1 : ℕ) : ℤ) := by omega
                        rw [hx_g0_low (ofR8 r - b j) hsub hsub7 hle2]
                        simp only [hsub, hnej, ↓reduceIte, mul_zero, neg_zero, emb_zero]
                      · have heqj : ht (b j) = ((H + 1 : ℕ) : ℤ) := by omega
                        have hht1 : ht (ofR8 r - b j) = -1 := by omega
                        obtain ⟨l, hl⟩ := negRoot_ht_eq_neg_one hsub hsub7 hht1
                        have hex_l : ∃ l' : Fin 7, ofR8 r - b j = -e ⟨l'.val, by omega⟩ := ⟨l, hl⟩
                        have hl_eq : hex_l.choose = l := by
                          have h1' : -e ⟨hex_l.choose.val, by omega⟩ = -e ⟨l.val, by omega⟩ :=
                            hex_l.choose_spec.symm.trans hl
                          have h2 := congrFun (neg_inj.mp h1') ⟨l.val, by omega⟩
                          by_contra hne
                          have hne8 : (⟨hex_l.choose.val, by omega⟩ : Fin 8) ≠ ⟨l.val, by omega⟩ :=
                            fun hc => hne (Fin.ext (by simpa using congrArg Fin.val hc))
                          simp [e, hne8] at h2
                        have hloc_eq : (loc s x).2 (ofR8 r - b j) = emb (d l) := by
                          rw [hl]; exact hloc_sim l
                        have hD8 : DR8 (subR8 r (toR8 (b j))) (subR8 r (toR8 (b j))) = 1 := by
                          calc DR8 (subR8 r (toR8 (b j))) (subR8 r (toR8 (b j)))
                              = DR8 (toR8 (ofR8 r - b j)) (toR8 (ofR8 r - b j)) := by rw [toR8_sub, toR8_ofR8]
                            _ = D (ofR8 r - b j) (ofR8 r - b j) := (D_eq_DR8 _ _).symm
                            _ = 1 := hsub
                        have hmod_eq : DR8 (toR8 (b j)) (subR8 r (toR8 (b j))) % 2 =
                            D (b j) (ofR8 r - b j) % 2 := by
                          rw [D_eq_DR8, toR8_sub, toR8_ofR8]
                        have h2eq : ((2 : ℕ) : k) = -1 := by
                          have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
                          have h2 : ((2 : ℕ) : k) = 2 := by norm_num
                          rw [h2]; linear_combination h3
                        simp only [hsub, heqj, hex_l, hl_eq, hloc_eq, ↓reduceIte, ↓reduceDIte]
                        dsimp only [leviCoeffNat]
                        rw [hD8, beq_self_eq_true, hmod_eq]
                        simp only [↓reduceIte]
                        by_cases hmod : D (b j) (ofR8 r - b j) % 2 = 0
                        · simp only [hmod, beq_self_eq_true, ↓reduceIte, Nat.cast_one, one_mul,
                            emb_neg, emb_mul, neg_mul]
                        · have hmodf : (D (b j) (ofR8 r - b j) % 2 == 0) = false := beq_false_of_ne hmod
                          simp only [hmod, hmodf, Bool.false_eq_true, ↓reduceIte, h2eq]
                          rw [← emb_mul]; congr 1; ring
                  · have hD8f : (DR8 (subR8 r (toR8 (b j))) (subR8 r (toR8 (b j))) == 1) = false := by
                      have h1 : DR8 (subR8 r (toR8 (b j))) (subR8 r (toR8 (b j))) = D (ofR8 r - b j) (ofR8 r - b j) := by
                        rw [D_eq_DR8, toR8_sub, toR8_ofR8]
                      rw [h1]; exact beq_false_of_ne hsub
                    simp [hsub, leviCoeffNat, hD8f, emb_zero]
                -- Pull emb out of the sum over word!
                have hsum_emb : ∀ (L : List (Fin 56)) (f : Fin 56 → k),
                    (L.map fun j => emb (k := k) (K := K) (f j)).sum = emb (L.map f).sum := by
                  intro L f; induction L with
                  | nil => simp [emb_zero]
                  | cons a as ih => simp [emb_add, ih]
                rw [hz_expr] at hz_tO
                simp_rw [hterm_k] at hz_tO
                rw [hsum_emb] at hz_tO
                have hsum0 := emb_eq_zero_of_tK_zpow_neg_one hz_tO
                -- Multiply hsum0 by -scaleD r!
                have hmul0 : -scaleD r * (word.map fun j =>
                    -(if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                      ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * v s j *
                        (if h : ∃ l : Fin 7, ofR8 r - b j = -e ⟨l.val, by omega⟩ then d h.choose else 0)
                    else 0)).sum = 0 := by rw [hsum0, mul_zero]
                have hscale_step : ∀ (j : Fin 56),
                    scaleD r * (if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                      ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * v s j *
                        (if h : ∃ l : Fin 7, ofR8 r - b j = -e ⟨l.val, by omega⟩ then d h.choose else 0)
                    else 0) =
                    if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                      ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * wR (toR8 (b j))
                    else 0 := by
                  intro j
                  by_cases heqj : ht (b j) = ((H + 1 : ℕ) : ℤ)
                  · simp only [heqj, ↓reduceIte]
                    by_cases hsub : D (ofR8 r - b j) (ofR8 r - b j) = 1
                    · have hsub7 : (ofR8 r - b j) 7 = 0 := by simp [hr_b.2, (hb_props j).2]
                      have hsub_ht : ht (ofR8 r - b j) = -1 := by
                        have h1 : ht (ofR8 r - b j) = ht (ofR8 r) - ht (b j) := by
                          simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
                        omega
                      obtain ⟨l, hl⟩ := negRoot_ht_eq_neg_one hsub hsub7 hsub_ht
                      have hex_l : ∃ l' : Fin 7, ofR8 r - b j = -e ⟨l'.val, by omega⟩ := ⟨l, hl⟩
                      have hl_eq : hex_l.choose = l := by
                        have h1' : -e ⟨hex_l.choose.val, by omega⟩ = -e ⟨l.val, by omega⟩ :=
                          hex_l.choose_spec.symm.trans hl
                        have h2 := congrFun (neg_inj.mp h1') ⟨l.val, by omega⟩
                        by_contra hne
                        have hne8 : (⟨hex_l.choose.val, by omega⟩ : Fin 8) ≠ ⟨l.val, by omega⟩ :=
                          fun hc => hne (Fin.ext (by simpa using congrArg Fin.val hc))
                        simp [e, hne8] at h2
                      simp only [hex_l, hl_eq, ↓reduceDIte]
                      have hsc : scaleD r * d l = scaleD (toR8 (b j)) := by
                        have hrnn := bRoot_nonneg hr_b.1 hr_b.2
                        have hcoord : ∀ idx : Fin 8, b j idx = ofR8 r idx + e ⟨l.val, by omega⟩ idx := fun idx => by
                          have := congrFun hl idx; simp only [Pi.sub_apply, Pi.neg_apply] at this; omega
                        have htoNat : ∀ idx : Fin 7,
                            (b j ⟨idx.val, by omega⟩).toNat =
                              (ofR8 r ⟨idx.val, by omega⟩).toNat + if idx = l then 1 else 0 := fun idx => by
                          have h1 := hcoord ⟨idx.val, by omega⟩
                          have h2 := hrnn ⟨idx.val, by omega⟩
                          by_cases hidx : idx = l
                          · subst hidx; simp only [e, ↓reduceIte] at h1 ⊢; omega
                          · have hne8 : (⟨l.val, by omega⟩ : Fin 8) ≠ ⟨idx.val, by omega⟩ :=
                              fun hc => hidx (Fin.ext (show idx.val = l.val by
                                have := congrArg Fin.val hc; simp at this; exact this.symm))
                            simp only [e, hne8, hidx, ↓reduceIte, add_zero] at h1 ⊢; omega
                        dsimp only [scaleD, toR8]
                        have h0 : (b j 0).toNat = r.c0.toNat + if (0 : Fin 7) = l then 1 else 0 := htoNat 0
                        have h1 : (b j 1).toNat = r.c1.toNat + if (1 : Fin 7) = l then 1 else 0 := htoNat 1
                        have h2 : (b j 2).toNat = r.c2.toNat + if (2 : Fin 7) = l then 1 else 0 := htoNat 2
                        have h3 : (b j 3).toNat = r.c3.toNat + if (3 : Fin 7) = l then 1 else 0 := htoNat 3
                        have h4 : (b j 4).toNat = r.c4.toNat + if (4 : Fin 7) = l then 1 else 0 := htoNat 4
                        have h5 : (b j 5).toNat = r.c5.toNat + if (5 : Fin 7) = l then 1 else 0 := htoNat 5
                        have h6 : (b j 6).toNat = r.c6.toNat + if (6 : Fin 7) = l then 1 else 0 := htoNat 6
                        fin_cases l <;> (rw [h0, h1, h2, h3, h4, h5, h6]; simp [pow_add]; ring)
                      dsimp only [wR]; rw [hvOf_b j, ← hsc]; ring
                    · have hD8f : (DR8 (subR8 r (toR8 (b j))) (subR8 r (toR8 (b j))) == 1) = false := by
                        have h1 : DR8 (subR8 r (toR8 (b j))) (subR8 r (toR8 (b j))) = D (ofR8 r - b j) (ofR8 r - b j) := by
                          rw [D_eq_DR8, toR8_sub, toR8_ofR8]
                        rw [h1]; exact beq_false_of_ne hsub
                      simp [leviCoeffNat, hD8f]
                  · simp only [heqj, ↓reduceIte, mul_zero]
                have hfin_sum : (∑ j : Fin 56,
                    if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                      ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * wR (toR8 (b j))
                    else 0) = 0 := by
                  refine Eq.trans ?_ hmul0
                  rw [← List.sum_ofFn, List.ofFn_eq_map, hword]
                  have hdist : ∀ (L : List (Fin 56)) (f : Fin 56 → k),
                      -scaleD r * (L.map fun j => -(f j)).sum = (L.map fun j => scaleD r * f j).sum := by
                    intro L f; induction L with
                    | nil => simp
                    | cons a as ih => simp [mul_add, ih]
                  rw [hdist]
                  congr 1; apply List.map_congr_left; intro j _; exact (hscale_step j).symm
                -- Convert sum over Fin 56 to sum over srcList (H + 1)
                have hperm : ((List.finRange 56).map fun j => toR8 (b j)).Perm bRootsList := by
                  apply List.perm_of_nodup_nodup_toFinset_eq
                  · exact (List.nodup_finRange 56).map (f := fun j => toR8 (b j))
                      (fun j1 j2 heq => hb_inj (toR8_inj heq))
                  · exact bRootsList_nodup
                  · ext β
                    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
                    rw [← toR8_ofR8 β, ← bRoots_complete (ofR8 β)]
                    have hmem_range : (D (ofR8 β) (ofR8 β) = 1 ∧ ofR8 β 7 = 1) ↔ ofR8 β ∈ Set.range b := by
                      rw [hb_range]; rfl
                    rw [hmem_range]
                    constructor
                    · rintro ⟨j, hj⟩; exact ⟨j, toR8_inj hj⟩
                    · rintro ⟨j, hj⟩; exact ⟨j, by rw [hj, toR8_ofR8]⟩
                have hperm_src : ((List.finRange 56).map fun j => toR8 (b j)).filter
                    (fun β => htR8 β == ((H + 1 : ℕ) : ℤ)) |>.Perm (srcList (H + 1)) :=
                  hperm.filter _
                have hsum_eq : ((srcList (H + 1)).map fun β => ((leviCoeffNat r β : ℕ) : k) * wR β).sum =
                    (∑ j : Fin 56,
                      if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                        ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * wR (toR8 (b j))
                      else 0) := by
                  rw [← (hperm_src.map _).sum_eq]
                  rw [← List.sum_ofFn, List.ofFn_eq_map]
                  have hgen : ∀ (L : List (Fin 56)),
                      ((L.map fun j => toR8 (b j)).filter (fun β => htR8 β == ((H + 1 : ℕ) : ℤ)) |>.map
                        fun β => ((leviCoeffNat r β : ℕ) : k) * wR β).sum =
                      (L.map fun j => if ht (b j) = ((H + 1 : ℕ) : ℤ) then
                        ((leviCoeffNat r (toR8 (b j)) : ℕ) : k) * wR (toR8 (b j)) else 0).sum := by
                    intro L; induction L with
                    | nil => rfl
                    | cons j js ih =>
                      simp only [List.map_cons, List.filter_cons, List.sum_cons, ← ht_eq_htR8]
                      by_cases hhj : ht (b j) = ((H + 1 : ℕ) : ℤ)
                      · simp only [hhj, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
                      · have hhf : (ht (b j) == ((H + 1 : ℕ) : ℤ)) = false := beq_false_of_ne hhj
                        simp only [hhj, hhf, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
                  exact hgen (List.finRange 56)
                rw [hsum_eq, hfin_sum]
              -- Case split: H + 1 = 6, H + 1 = 10, or generic!
              have hbi_src : toR8 (b i) ∈ srcList (H + 1) :=
                List.mem_filter.mpr ⟨(bRoots_complete (b i)).mp (hb_props i),
                  beq_iff_eq.mpr (by rw [← ht_eq_htR8]; exact hht_eq)⟩
              have hex_of_bRoots : ∀ β ∈ bRootsList, ∃ j : Fin 56, b j = ofR8 β := fun β hβ => by
                have h1 := (bRoots_complete (ofR8 β)).mpr (by rw [toR8_ofR8]; exact hβ)
                have h2 : ofR8 β ∈ Set.range b := by rw [hb_range]; exact h1
                exact h2
              by_cases hH6 : H + 1 = 6
              · rw [hH6] at hlevi_eq hbi_src hht_eq hv_low
                have heq6 := hlevi_eq ⟨1, 0, 0, 0, 1, 1, 1, 1⟩ (by rw [dstList_6]; simp)
                rw [srcList_6] at heq6 hbi_src
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                  levi_6_check.1, levi_6_check.2, Nat.cast_one, one_mul] at heq6
                obtain ⟨i1, hi1⟩ := hex_of_bRoots ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ (by decide)
                obtain ⟨i2, hi2⟩ := hex_of_bRoots ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ (by decide)
                have hi12 : i1 ≠ i2 := fun h => by
                  have hbi : ofR8 ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ = ofR8 ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ := by
                    rw [← hi1, ← hi2, h]
                  have h8 := congrArg toR8 hbi
                  rw [toR8_ofR8, toR8_ofR8] at h8; exact absurd h8 (by decide)
                have hbi1_r8 : toR8 (b i1) = ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ := by rw [hi1, toR8_ofR8]
                have hbi2_r8 : toR8 (b i2) = ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ := by rw [hi2, toR8_ofR8]
                have ht6_b := (bRoots_complete (ofR8 t6R8)).mpr (by rw [toR8_ofR8]; exact quad_6_check.1)
                have hfin6 : ((List.finRange 56).reverse.foldl
                    (fun g j => step g (b j) (emb (v s j))) u0).2 (ofR8 t6R8) = 0 := by
                  rw [hfold_eq]; exact hpos_zero s (ofR8 t6R8) ht6_b.1 (by omega)
                have hquad := kill_quad_pole b hb_inj hb_props (v s) c_s hc_s 6 (by omega) hv_low
                  i1 i2 hi12 (by rw [hi1, ht_eq_htR8, toR8_ofR8]; decide)
                  (by rw [hi2, ht_eq_htR8, toR8_ofR8]; decide)
                  (ofR8 t6R8) ht6_b.1 ht6_b.2 (by rw [ht_eq_htR8, toR8_ofR8]; exact quad_6_check.2.1)
                  (toR8_inj (by rw [hi1, hi2, toR8_sub, toR8_sub, toR8_ofR8, toR8_ofR8, toR8_ofR8, toR8_e]; exact quad_6_check.2.2.1))
                  (toR8_inj (by rw [hi1, hi2, toR8_sub, toR8_sub, toR8_ofR8, toR8_ofR8, toR8_ofR8, toR8_e]; exact quad_6_check.2.2.2.1))
                  (by rw [hi1, D_eq_DR8, toR8_sub, toR8_ofR8, toR8_e]; exact quad_6_check.2.2.2.2.1)
                  (by rw [hi2, D_eq_DR8, toR8_sub, toR8_ofR8, toR8_e]; exact quad_6_check.2.2.2.2.2)
                  (fun j hj hne1 hne2 => by
                    have hjm : toR8 (b j) ∈ srcList 6 := List.mem_filter.mpr
                      ⟨(bRoots_complete (b j)).mp (hb_props j), beq_iff_eq.mpr (by rw [← ht_eq_htR8]; exact hj)⟩
                    rw [srcList_6] at hjm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
                    rcases hjm with h1 | h2
                    · exact absurd (hb_inj (toR8_inj (h1.trans hbi1_r8.symm))) hne1
                    · exact absurd (hb_inj (toR8_inj (h2.trans hbi2_r8.symm))) hne2)
                  u0 hu0_1 hu0_neg7 hu0_neg hu0_g0
                  (hu0_g1_lt28 (ofR8 t6R8) ht6_b.1 ht6_b.2 (by rw [ht_eq_htR8, toR8_ofR8, quad_6_check.2.1]; omega))
                  hfin6
                have hw1_iff : wR ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ = 0 ↔ v s i1 = 0 := by
                  rw [hwR_zero_iff, ← toR8_ofR8 ⟨1, 0, 1, 0, 1, 1, 1, 1⟩, ← hi1, hvOf_b]
                have hw2_iff : wR ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ = 0 ↔ v s i2 = 0 := by
                  rw [hwR_zero_iff, ← toR8_ofR8 ⟨1, 1, 0, 0, 1, 1, 1, 1⟩, ← hi2, hvOf_b]
                have hboth : wR ⟨1, 0, 1, 0, 1, 1, 1, 1⟩ = 0 ∧ wR ⟨1, 1, 0, 0, 1, 1, 1, 1⟩ = 0 := by
                  rcases hquad with hv1 | hv2
                  · have h1 := hw1_iff.mpr hv1; exact ⟨h1, by rwa [h1, zero_add] at heq6⟩
                  · have h2 := hw2_iff.mpr hv2; exact ⟨by rwa [h2, add_zero] at heq6, h2⟩
                rw [← hvOf_b i, ← hwR_zero_iff]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hbi_src
                rcases hbi_src with h1 | h2
                · rw [h1]; exact hboth.1
                · rw [h2]; exact hboth.2
              · by_cases hH10 : H + 1 = 10
                · rw [hH10] at hlevi_eq hbi_src hht_eq hv_low
                  have heq10a := hlevi_eq ⟨2, 1, 1, 0, 2, 1, 1, 1⟩ (by rw [dstList_10]; simp)
                  have heq10b := hlevi_eq ⟨2, 1, 1, 1, 1, 1, 1, 1⟩ (by rw [dstList_10]; simp)
                  rw [srcList_10] at heq10a heq10b hbi_src
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                    levi_10_check.1, levi_10_check.2.1, levi_10_check.2.2.1,
                    levi_10_check.2.2.2.1, levi_10_check.2.2.2.2.1, levi_10_check.2.2.2.2.2,
                    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add] at heq10a heq10b
                  obtain ⟨i1, hi1⟩ := hex_of_bRoots ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ (by decide)
                  obtain ⟨i2, hi2⟩ := hex_of_bRoots ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ (by decide)
                  have hi12 : i1 ≠ i2 := fun h => by
                    have hbi : ofR8 ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ = ofR8 ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ := by
                      rw [← hi1, ← hi2, h]
                    have h8 := congrArg toR8 hbi
                    rw [toR8_ofR8, toR8_ofR8] at h8; exact absurd h8 (by decide)
                  have hbi1_r8 : toR8 (b i1) = ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ := by rw [hi1, toR8_ofR8]
                  have hbi2_r8 : toR8 (b i2) = ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ := by rw [hi2, toR8_ofR8]
                  have ht10_b := (bRoots_complete (ofR8 t10R8)).mpr (by rw [toR8_ofR8]; exact quad_10_check.1)
                  have hfin10 : ((List.finRange 56).reverse.foldl
                      (fun g j => step g (b j) (emb (v s j))) u0).2 (ofR8 t10R8) = 0 := by
                    rw [hfold_eq]; exact hpos_zero s (ofR8 t10R8) ht10_b.1 (by omega)
                  have hquad := kill_quad_pole b hb_inj hb_props (v s) c_s hc_s 10 (by omega) hv_low
                    i1 i2 hi12 (by rw [hi1, ht_eq_htR8, toR8_ofR8]; decide)
                    (by rw [hi2, ht_eq_htR8, toR8_ofR8]; decide)
                    (ofR8 t10R8) ht10_b.1 ht10_b.2 (by rw [ht_eq_htR8, toR8_ofR8]; exact quad_10_check.2.1)
                    (toR8_inj (by rw [hi1, hi2, toR8_sub, toR8_sub, toR8_ofR8, toR8_ofR8, toR8_ofR8, toR8_e]; exact quad_10_check.2.2.1))
                    (toR8_inj (by rw [hi1, hi2, toR8_sub, toR8_sub, toR8_ofR8, toR8_ofR8, toR8_ofR8, toR8_e]; exact quad_10_check.2.2.2.1))
                    (by rw [hi1, D_eq_DR8, toR8_sub, toR8_ofR8, toR8_e]; exact quad_10_check.2.2.2.2.1)
                    (by rw [hi2, D_eq_DR8, toR8_sub, toR8_ofR8, toR8_e]; exact quad_10_check.2.2.2.2.2.1)
                    (fun j hj hne1 hne2 => by
                      have hjm : toR8 (b j) ∈ srcList 10 := List.mem_filter.mpr
                        ⟨(bRoots_complete (b j)).mp (hb_props j), beq_iff_eq.mpr (by rw [← ht_eq_htR8]; exact hj)⟩
                      rw [srcList_10] at hjm
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
                      rcases hjm with h1 | h2 | h3
                      · exact absurd (hb_inj (toR8_inj (h1.trans hbi1_r8.symm))) hne1
                      · exact absurd (hb_inj (toR8_inj (h2.trans hbi2_r8.symm))) hne2
                      · rw [D_eq_DR8, toR8_sub, toR8_ofR8, h3]; exact quad_10_check.2.2.2.2.2.2)
                    u0 hu0_1 hu0_neg7 hu0_neg hu0_g0
                    (hu0_g1_lt28 (ofR8 t10R8) ht10_b.1 ht10_b.2 (by rw [ht_eq_htR8, toR8_ofR8, quad_10_check.2.1]; omega))
                    hfin10
                  have hw1_iff : wR ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ = 0 ↔ v s i1 = 0 := by
                    rw [hwR_zero_iff, ← toR8_ofR8 ⟨2, 1, 1, 0, 2, 2, 1, 1⟩, ← hi1, hvOf_b]
                  have hw2_iff : wR ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ = 0 ↔ v s i2 = 0 := by
                    rw [hwR_zero_iff, ← toR8_ofR8 ⟨2, 1, 1, 1, 2, 1, 1, 1⟩, ← hi2, hvOf_b]
                  have h12 : wR ⟨2, 1, 1, 0, 2, 2, 1, 1⟩ = 0 ∧ wR ⟨2, 1, 1, 1, 2, 1, 1, 1⟩ = 0 := by
                    rcases hquad with hv1 | hv2
                    · have h1 := hw1_iff.mpr hv1; exact ⟨h1, by rwa [h1, zero_add] at heq10a⟩
                    · have h2 := hw2_iff.mpr hv2; exact ⟨by rwa [h2, add_zero] at heq10a, h2⟩
                  have h3 : wR ⟨2, 1, 2, 1, 1, 1, 1, 1⟩ = 0 := by rwa [h12.2, zero_add] at heq10b
                  rw [← hvOf_b i, ← hwR_zero_iff]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbi_src
                  rcases hbi_src with h1 | h2 | h3'
                  · rw [h1]; exact h12.1
                  · rw [h2]; exact h12.2
                  · rw [h3']; exact h3
                · -- Generic height H + 1 ∈ {2..28} \ {6, 10}!
                  have hzero_all := char3_levi_elim (H + 1) hH_ge2 hH_le28 hH6 hH10 wR hlevi_eq
                  rw [← hvOf_b i, ← hwR_zero_iff]
                  exact hzero_all (toR8 (b i)) hbi_src
      have hv_s_zero : ∀ i : Fin 56, v s i = 0 := fun i =>
        hv_all_zero 28 i (bRoot_ht_bounds (hb_props i).1 (hb_props i).2).2
      -- Step 2: Kill y s = (0, 0) from (step z θ hs).2 (θ - e 7) = 0!
      have hy_s_zero : y s = (0, 0) := by
        have hu0_eq : u0 = loc s x := by
          have hfold_id : ∀ (l : List (Fin 56)) (g : W K),
              l.foldl (fun g i => step g (b i) (emb (v s i))) g = g := by
            intro l; induction l with
            | nil => intro g; rfl
            | cons i is ih => intro g; simp only [List.foldl_cons, hv_s_zero i, emb_zero, step_zero]; exact ih g
          rw [← hfold_eq, hfold_id]
        set r_top : Λ := θ - e 7
        have hr_top_D : D r_top r_top = 1 := by decide
        have hr_top_7 : r_top 7 = 1 := by decide
        have hloc_top : (loc s x).2 r_top = 0 := hpos_zero s r_top hr_top_D (by omega)
        have hne_θ : r_top ≠ θ := by decide
        have hsub_eq : r_top - θ = -e 7 := by ext j; simp [r_top]
        have hD7 : D (-e 7) (-e 7) = 1 := by rw [D_neg_neg]; exact D_e_self 7
        have hstep_top : z.2 r_top + (if D θ (-e 7) % 2 = 0 then hs else -hs) * z.2 (-e 7) = 0 := by
          have := congrArg (fun g : W K => g.2 r_top) hu0_eq
          simp only [u0, step, hr_top_D, ↓reduceIte, hne_θ, add_zero, hsub_eq, hD7, hloc_top] at this
          exact this
        -- z.2 r_top ∈ t O (from H1!)
        have hz_top_tO : reg (k := k) ((tK k K) ^ (-1 : ℤ) * z.2 r_top) := by
          have hnn := bRoot_nonneg hr_top_D hr_top_7
          have hmem_a : r_top ∈ Set.range a := by rw [ha_range]; exact ⟨hr_top_D, hnn⟩
          rcases hmem_a with ⟨ia, hia⟩
          have h1 := hH1 s x (Sum.inr (true, ia))
          simp only [scale, Sum.elim_inr, ↓reduceIte, hia, pair_neg_θ, hr_top_7] at h1
          exact h1
        obtain ⟨g_top, hg_top⟩ := hz_top_tO
        obtain ⟨f7, hf7, hf7_0⟩ := hres_neg7
        have hsign : D θ (-e 7) % 2 = 1 := by decide
        have hstep_top' : z.2 r_top - hs * z.2 (-e 7) = 0 := by
          simpa [hsign, sub_eq_add_neg] using hstep_top
        have heq_O : PowerSeries.X ^ 2 * g_top =
            (PowerSeries.C (y s).1 + PowerSeries.X * PowerSeries.C (y s).2) * f7 := by
          apply inc_injective (K := K)
          have h1 : algebraMap (PowerSeries k) K (PowerSeries.X ^ 2 * g_top) = tK k K * z.2 r_top := by
            rw [map_mul, map_pow, hg_top]
            have : tK k K ^ 2 * ((tK k K) ^ (-1 : ℤ) * z.2 r_top) = tK k K * z.2 r_top := by
              rw [sq, zpow_neg_one, mul_assoc, ← mul_assoc (tK k K) (tK k K)⁻¹,
                mul_inv_cancel₀ (tK_ne_zero (k := k) (K := K)), one_mul]
            exact this
          have h2 : algebraMap (PowerSeries k) K
              ((PowerSeries.C (y s).1 + PowerSeries.X * PowerSeries.C (y s).2) * f7) =
              tK k K * (hs * z.2 (-e 7)) := by
            rw [map_mul, map_add, map_mul, hf7]
            simp only [hs, emb, tK]; ring
          rw [h1, h2]
          have h3 : z.2 r_top = hs * z.2 (-e 7) := sub_eq_zero.mp hstep_top'
          rw [h3]
        have hy1 : (y s).1 = 0 := by
          have hc0 := congrArg (PowerSeries.coeff 0) heq_O
          simp only [sq, mul_assoc, PowerSeries.coeff_zero_X_mul, add_mul, map_add,
            PowerSeries.coeff_C_mul, hf7_0, add_zero] at hc0
          exact (mul_eq_zero.mp hc0.symm).resolve_right hc_s
        have hy2 : (y s).2 = 0 := by
          rw [hy1, map_zero, zero_add] at heq_O
          have hc1 := congrArg (PowerSeries.coeff 1) heq_O
          simp only [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
            PowerSeries.coeff_C_mul, hf7_0] at hc1
          exact (mul_eq_zero.mp hc1.symm).resolve_right hc_s
        exact Prod.ext hy1 hy2
      exact ⟨hv_s_zero, hy_s_zero⟩
    rcases hne with hv_ne | hy_ne
    · apply hv_ne; funext s i; exact (hall_zero s).1 i
    · apply hy_ne; funext s; exact (hall_zero s).2
  -- Part 3: 1-line contrapositive!
  refine ⟨hSurjB, hSurjCut, fun E F sp hsp ⟨i, hni⟩ => ?_⟩
  by_contra hne
  exact hni (hsp (hSurjCut (not_and_or.mp hne)) i)

end Conjectures.LanglandsBridges.OpenHeckeCellOrigin
