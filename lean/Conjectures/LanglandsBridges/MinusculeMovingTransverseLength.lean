import Mathlib

section
namespace Min59
noncomputable section

abbrev W (n : ℕ) := (Fin (9*n) ⊕ Fin (17*n)) ⊕ (Fin (23*n) ⊕ (Fin (7*n) ⊕ Fin (8*n)))
abbrev ini (n : ℕ) := 54*n+1
def wH {n : ℕ} (j : Fin (9*n)) : W n := Sum.inl (Sum.inl j)
def wL {n : ℕ} (j : Fin (17*n)) : W n := Sum.inl (Sum.inr j)
def wN {n : ℕ} (j : Fin (23*n)) : W n := Sum.inr (Sum.inl j)
def wU {n : ℕ} (j : Fin (7*n)) : W n := Sum.inr (Sum.inr (Sum.inl j))
def wV {n : ℕ} (j : Fin (8*n)) : W n := Sum.inr (Sum.inr (Sum.inr j))

structure Params (n r : ℕ) (k : Type) where
  h : Fin r → Fin (9*n) → k
  dh : Fin r → Fin (9*n) → k
  l : Fin r → Fin (17*n) → k
  dl : Fin r → Fin (17*n) → k
  a : Fin r → Fin (23*n) → k
  da : Fin r → Fin (23*n) → k
  u : Fin r → Fin (7*n) → k
  v : Fin r → Fin (8*n) → k
  dv : Fin r → Fin (8*n) → k
  B : Fin r → k
  Z : Fin r → k
  b : Fin r → k

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n r d : ℕ}

def Full (h : Fin r → Fin d → k) : Prop :=
  ∀ s : Finset (Fin r), d ≤ s.card → ∀ v : Fin d → k,
    (∀ i ∈ s, (∑ j, h i j * v j) = 0) → v = 0

structure Valid (p : Params n r k) : Prop where
  h : Full p.h
  l : Full p.l
  a : Full p.a
  dv : Full p.dv
  B : ∀ i, p.B i ≠ 0
  fst : ∀ i : Fin r, i.val < 7*n →
      (∀ j, p.u i j = if j.val = i.val then 1 else 0) ∧ (∀ j, p.v i j = 0)

def row (x : W n → A) (w : Fin d → W n) (h : Fin d → k) : A :=
  ∑ j, algebraMap k A (h j) * x (w j)

variable (p : Params n r k) (x : W n → A) (y : Fin r → A)
def H (i : Fin r) := row x wH (p.h i)
def H' (i : Fin r) := row x wH (p.dh i)
def L (i : Fin r) := row x wL (p.l i)
def L' (i : Fin r) := row x wL (p.dl i)
def N (i : Fin r) := row x wN (p.a i)
def N' (i : Fin r) := row x wN (p.da i)
def R (i : Fin r) := row x wU (p.u i) + row x wV (p.v i)
def R' (i : Fin r) := row x wV (p.dv i)
def Q (i : Fin r) := (y i)^2 + R p x i

def EqAt (i : Fin r) : Prop :=
  (i.val < 7*n → y i = 0) ∧
  L p x i + H p x i * y i = 0 ∧
  L' p x i + H' p x i * y i + H p x i * algebraMap k A (p.Z i) +
      algebraMap k A (p.B i) * Q p x y i = 0 ∧
  N p x i + Q p x y i * y i = 0 ∧
  N' p x i + Q p x y i * algebraMap k A (p.Z i) + R' p x i * y i +
      algebraMap k A (p.B i * p.b i) * H p x i = 0

abbrev PS (n r : ℕ) (k : Type) := MvPowerSeries (W n ⊕ Fin r) k
def Xw (n r : ℕ) (k : Type) [Field k] (j : W n) : PS n r k := MvPowerSeries.X (Sum.inl j)
def Yj (n r : ℕ) (k : Type) [Field k] (i : Fin r) : PS n r k := MvPowerSeries.X (Sum.inr i)

def rel (i : Fin r) (f : A) : Prop :=
  (i.val < 7*n ∧ f = y i) ∨
  f = L p x i + H p x i * y i ∨
  f = L' p x i + H' p x i * y i + H p x i * algebraMap k A (p.Z i) +
      algebraMap k A (p.B i) * Q p x y i ∨
  f = N p x i + Q p x y i * y i ∨
  f = N' p x i + Q p x y i * algebraMap k A (p.Z i) + R' p x i * y i +
      algebraMap k A (p.B i * p.b i) * H p x i

def eqIdeal (s : ℕ) : Ideal (PS n r k) :=
  Ideal.span {f | ∃ i : Fin r, i.val < s ∧ rel p (Xw n r k) (Yj n r k) i f}

end
end Min59
end

section
namespace Min59

variable {n r : ℕ} {k : Type} [Field k]

abbrev Prefix (n : ℕ) := W n ⊕ Fin (ini n)

def inj (hr : 54*n<r) : Prefix n → W n ⊕ Fin r := Sum.map id (Fin.castLE hr)

theorem inj_injective (hr : 54*n<r) : Function.Injective (inj hr) :=
  Sum.map_injective.mpr ⟨Function.injective_id, fun _ _ h => Fin.ext (congrArg (@Fin.val r) h)⟩

private theorem eval_rel {A : Type} [CommRing A] [Algebra k A]
    (p : Params n r k) (g : PS n r k →ₐ[k] A) (i : Fin r) :
    (∀ z, rel p (Xw n r k) (Yj n r k) i z → g z = 0) ↔
      EqAt p (fun j => g (Xw n r k j)) (fun j => g (Yj n r k j)) i := by
  simp only [rel, EqAt, or_imp, forall_and, and_imp]
  simp [H,H',L,L',N,N',R,R',Q,row, map_add, map_mul, map_pow, map_sum, AlgHom.commutes]

theorem eq_map {A : Type} [CommRing A] [Algebra k A] (p : Params n r k) (s : ℕ)
    (g : PS n r k →ₐ[k] A) :
    eqIdeal p s ≤ RingHom.ker g.toRingHom ↔
      ∀ i : Fin r, i.val < s → EqAt p (fun j => g (Xw n r k j)) (fun j => g (Yj n r k j)) i := by
  rw [eqIdeal, Ideal.span_le]
  constructor
  · intro h i hi
    exact (eval_rel p g i).mp (fun z hz => h ⟨i,hi,hz⟩)
  · rintro h z ⟨i,hi,hz⟩
    exact (eval_rel p g i).mpr (h i hi) z hz

end Min59
end

section
namespace Min59
open MvPolynomial

variable {n r : ℕ} {k : Type} [Field k]

private lemma deg_add {σ : Type} {a b : MvPolynomial σ k} {u v : ℕ}
    (ha : a.totalDegree ≤ u) (hb : b.totalDegree ≤ v) :
    (a+b).totalDegree ≤ max u v :=
  (totalDegree_add a b).trans (max_le_max ha hb)

private lemma deg_mul {σ : Type} {a b : MvPolynomial σ k} {u v : ℕ}
    (ha : a.totalDegree ≤ u) (hb : b.totalDegree ≤ v) :
    (a*b).totalDegree ≤ u+v :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

set_option maxHeartbeats 800000 in
theorem equations (p : Params n r k) (hr : 54*n<r) :
    ∃ F : Fin (ini n) × Fin 5 → MvPolynomial (Prefix n) k,
      (∀ i, (F i).totalDegree ≤ 3) ∧ ∀ (A : Type) [CommRing A] [Algebra k A]
        (x : Prefix n → A) (g : PS n r k →ₐ[k] A),
        (∀ i, g (MvPowerSeries.X (inj hr i)) = x i) →
        ((∀ i, MvPolynomial.aeval x (F i) = 0) ↔ eqIdeal p (ini n) ≤ RingHom.ker g.toRingHom) := by
  let j : Fin (ini n) → Fin r := Fin.castLE hr
  let X₀ : W n → MvPolynomial (Prefix n) k := fun a => X (Sum.inl a)
  let Y : Fin (ini n) → MvPolynomial (Prefix n) k := fun a => X (Sum.inr a)
  let q := fun i => Y i ^ 2 + R p X₀ (j i)
  let F : Fin (ini n) × Fin 5 → MvPolynomial (Prefix n) k := fun ij =>
    let i := ij.1
    let l := j i
    ![if l.val < 7*n then Y i else 0,
      L p X₀ l + H p X₀ l * Y i,
      L' p X₀ l + H' p X₀ l * Y i + H p X₀ l * C (p.Z l) + C (p.B l) * q i,
      N p X₀ l + q i * Y i,
      N' p X₀ l + q i * C (p.Z l) + R' p X₀ l * Y i + C (p.B l * p.b l) * H p X₀ l] ij.2
  refine ⟨F, ?_, ?_⟩
  · have lin {d : ℕ} (w : Fin d → W n) (h : Fin d → k) :
        (row X₀ w h).totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      intro a _
      exact deg_mul (totalDegree_C _).le (totalDegree_X _).le
    rintro ⟨i,m⟩
    have hy : (Y i).totalDegree ≤ 1 := (totalDegree_X _).le
    have hq : (q i).totalDegree ≤ 2 :=
      deg_add (totalDegree_X_pow _ _).le (deg_add (lin _ _) (lin _ _))
    have hc (a : k) : (C a : MvPolynomial (Prefix n) k).totalDegree ≤ 0 :=
      (totalDegree_C a).le
    fin_cases m
    · change (if (j i).val < 7*n then Y i else 0).totalDegree ≤ 3
      split
      · exact hy.trans (by decide)
      · simp
    · exact (deg_add (lin wL (p.l (j i))) (deg_mul (lin wH (p.h (j i))) hy)).trans (by decide)
    · exact (deg_add (deg_add (deg_add (lin wL (p.dl (j i))) (deg_mul (lin wH (p.dh (j i))) hy))
        (deg_mul (lin wH (p.h (j i))) (hc (p.Z (j i))))) (deg_mul (hc (p.B (j i))) hq)).trans (by decide)
    · exact (deg_add (lin wN (p.a (j i))) (deg_mul hq hy)).trans (by decide)
    · exact (deg_add (deg_add (deg_add (lin wN (p.da (j i))) (deg_mul hq (hc (p.Z (j i)))))
        (deg_mul (lin wV (p.dv (j i))) hy))
        (deg_mul (hc (p.B (j i) * p.b (j i))) (lin wH (p.h (j i))))).trans (by decide)
  · intro A _ _ x g hg
    have hX (i : W n) : g (Xw n r k i) = x (Sum.inl i) := hg (Sum.inl i)
    have hY (i : Fin (ini n)) : g (Yj n r k (j i)) = x (Sum.inr i) := hg (Sum.inr i)
    have he (i : Fin (ini n)) :
        (∀ m : Fin 5, aeval x (F (i,m)) = 0) ↔
        EqAt p (fun a => g (Xw n r k a)) (fun a => g (Yj n r k a)) (j i) := by
      by_cases hs : (j i).val < 7*n <;> simp [hs, Fin.forall_fin_succ, F, EqAt, H, H', L, L', N, N', Q, R, R', row, hX, hY,
        X₀, Y, q]
    rw [eq_map]
    constructor
    · intro h i hi
      exact (he ⟨i.val,hi⟩).mp (fun m => h _)
    · rintro h ⟨i,m⟩
      exact (he i).mpr (h (j i) i.isLt) m

end Min59
end

section
namespace Min59

theorem retraction (P U : Type) [CommRing P] [CommRing U] [Algebra P U] [IsNoetherianRing U]
    (ρ : U →ₐ[P] P) (h : ∀ x, ρ x = 0 → IsNilpotent x) : Module.Finite P U := by
  apply Module.finite_of_surjective_of_ker_le_nilradical ρ
  · exact fun p => ⟨algebraMap P U p, ρ.commutes p⟩
  · exact fun x hx => mem_nilradical.mpr (h x hx)
  · exact IsNoetherian.noetherian _

variable {σ k : Type} [Field k]

theorem eval_nil [Finite σ] {A : Type} [CommRing A] [Algebra k A]
    (x : σ → A) (hx : ∀ i, IsNilpotent (x i)) :
    ∃ f : MvPowerSeries σ k →ₐ[k] A, ∀ i, f (MvPowerSeries.X i) = x i := by
  let y : σ → MvPowerSeries σ A := fun i => MvPowerSeries.C (x i)
  have hy : MvPowerSeries.HasSubst y :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun i => by simpa [y] using hx i)
  let g : MvPowerSeries σ A →ₐ[k] A :=
    { MvPowerSeries.constantCoeff with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
  refine ⟨g.comp (MvPowerSeries.substAlgHom (R := k) hy), fun i => ?_⟩
  rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X]
  exact MvPowerSeries.constantCoeff_C _

private theorem tail_mem (I : Ideal (MvPowerSeries σ k)) (n : σ → ℕ)
    (hn : ∀ i, (MvPowerSeries.X i)^n i ∈ I) (s : Finset σ)
    (f : MvPowerSeries σ k)
    (hf : ∀ m : σ →₀ ℕ, (∀ i ∈ s, m i < n i) → MvPowerSeries.coeff m f = 0) : f ∈ I := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = 0 := MvPowerSeries.ext fun m => (hf m (by simp)).trans (map_zero _).symm
    rw [he]
    exact I.zero_mem
  | @insert i s _ ih =>
    let g : MvPowerSeries σ k := fun m => if m i < n i then MvPowerSeries.coeff m f else 0
    have hg : g ∈ I := by
      apply ih
      intro m hm
      change (if m i < n i then MvPowerSeries.coeff m f else 0) = 0
      split
      · rename_i hi
        apply hf
        simpa [hi] using hm
      · rfl
    have hd : (MvPowerSeries.X i)^n i ∣ f - g := by
      apply MvPowerSeries.X_pow_dvd_iff.mpr
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact (ite_eq_left hm).symm
    exact (I.sub_mem_iff_left hg).mp (I.mem_of_dvd hd (hn i))

theorem quot_nil [Finite σ] (I : Ideal (MvPowerSeries σ k))
    (hx : ∀ i, IsNilpotent (Ideal.Quotient.mk I (MvPowerSeries.X i))) :
    Algebra.adjoin k (Set.range (fun i : σ => Ideal.Quotient.mk I (MvPowerSeries.X i))) = ⊤ ∧
    Module.Finite k (MvPowerSeries σ k ⧸ I) := by
  classical
  let _ := Fintype.ofFinite σ
  let x : σ → MvPowerSeries σ k ⧸ I := fun i => Ideal.Quotient.mk I (MvPowerSeries.X i)
  let S := Algebra.adjoin k (Set.range x)
  choose n hn using (show ∀ i, ∃ n : ℕ, x i ^ n = 0 from hx)
  have hn' (i) : (MvPowerSeries.X i)^n i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hn i
  have hpoly (p : MvPolynomial σ k) : Ideal.Quotient.mk I (p : MvPowerSeries σ k) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.coe_C]
      exact S.algebraMap_mem r
    | add p q hp hq =>
      rw [MvPolynomial.coe_add, map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]
      exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  have htop : S = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    let b := Finsupp.equivFunOnFinite.symm n
    let p := MvPowerSeries.trunc' k b f
    have he : Ideal.Quotient.mk I f = Ideal.Quotient.mk I (p : MvPowerSeries σ k) := by
      apply Ideal.Quotient.eq.mpr
      apply tail_mem I n hn' Finset.univ
      intro m hm
      have hle : m ≤ b := fun i => (hm i (Finset.mem_univ i)).le
      rw [map_sub, MvPolynomial.coeff_coe, sub_eq_zero]
      exact (MvPowerSeries.coeff_trunc' m b f).trans (ite_eq_left hle) |>.symm
    rw [he]
    exact hpoly p
  refine ⟨htop, ?_⟩
  have hfin : Module.Finite k S := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range x)
    rintro _ ⟨i,rfl⟩
    apply IsIntegral.of_pow (Nat.succ_pos (n i))
    rw [pow_succ, hn, zero_mul]
    exact isIntegral_zero
  exact Module.Finite.of_surjective S.val.toLinearMap (fun z =>
    ⟨⟨z, show z ∈ S by rw [htop]; exact Algebra.mem_top⟩, rfl⟩)

end Min59
end

section
namespace Min59
open MvPolynomial

lemma truncated_finite {σ k : Type} [Finite σ] [CommRing k] (F : Set (MvPolynomial σ k))
    (d : ℕ) : Module.Finite k (MvPolynomial σ k ⧸
      Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ k)^d)) := by
  let J := Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ k)^d)
  let y : σ → MvPolynomial σ k ⧸ J := fun i => Ideal.Quotient.mkₐ k J (X i)
  have htop : Algebra.adjoin k (Set.range y) = ⊤ := by
    have hae : aeval y = Ideal.Quotient.mkₐ k J := by
      apply MvPolynomial.algHom_ext
      intro i
      exact aeval_X y i
    rw [Algebra.adjoin_range_eq_range_aeval, hae]
    exact (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective k J)
  have hi : ∀ z ∈ Set.range y, IsIntegral k z := by
    rintro _ ⟨i,rfl⟩
    have hz : y i ^ d = 0 := by
      unfold y
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inr ⟨i,rfl⟩)
    apply IsIntegral.of_pow (Nat.succ_pos d)
    rw [pow_succ, hz, zero_mul]
    exact isIntegral_zero
  have hf := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range y) hi
  rw [htop] at hf
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := k) (A := MvPolynomial σ k ⧸ J)).toLinearEquiv

private lemma trunc_pow_drop (k : Type) [Field k] {B : Type} [CommRing B] [Algebra k B]
    [Module.Finite k B] (x : B) (d : ℕ) (hx : x^d = 0) (hd : Module.finrank k B < d) :
    x^(d-1) = 0 := by
  let f := Algebra.lmul k B x
  have h1 (n : ℕ) : (1:B) ∈ LinearMap.ker (f^n) ↔ x^n = 0 := by
    unfold f
    rw [LinearMap.mem_ker, ← map_pow, Algebra.coe_lmul_eq_mul]
    change x^n * 1 = 0 ↔ _
    rw [mul_one]
  apply (h1 _).mp
  rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (show Module.finrank k B ≤ d-1 by omega),
    ← Module.End.ker_pow_eq_ker_pow_finrank_of_le hd.le]
  exact (h1 d).mpr hx

theorem truncated_zero {σ k A : Type} [Finite σ] [Field k] [CommRing A] [Algebra k A]
    (F : Set (MvPolynomial σ k)) (d : ℕ) (x : σ → A)
    (hn : ∀ i, IsNilpotent (x i)) (hf : ∀ p ∈ F, MvPolynomial.aeval x p = 0)
    (hd : Module.finrank k (MvPolynomial σ k ⧸
      Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ k)^d)) < d) :
    ∀ i, x i ^ d = 0 := by
  let J := Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ k)^d)
  have : Module.Finite k (MvPolynomial σ k ⧸ J) := truncated_finite F d
  have hdrop (i : σ) : (X i : MvPolynomial σ k) ^ (d-1) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    apply trunc_pow_drop k _ d _ hd
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i,rfl⟩)
  let I := Ideal.span (Set.range x)
  let N := Ideal.span (Set.range fun i => x i ^ d)
  have hle : J ≤ Ideal.comap (aeval x) N := by
    apply Ideal.span_le.mpr
    rintro p (hp | ⟨i,rfl⟩)
    · exact Ideal.mem_comap.mpr ((hf p hp).symm ▸ N.zero_mem)
    · apply Ideal.mem_comap.mpr
      rw [map_pow, aeval_X]
      exact Ideal.subset_span ⟨i,rfl⟩
  have hmem (i : σ) : x i ^ (d-1) ∈ N := by
    simpa only [map_pow, aeval_X] using (Ideal.mem_comap.mp (hle (hdrop i)))
  have hjac : I ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    apply le_trans _ Ideal.radical_le_jacobson
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn'⟩ := hn i
    exact ⟨n, Ideal.mem_bot.mpr hn'⟩
  have hN : N = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson I N (Submodule.fg_span
      (Set.finite_range fun i => x i ^ d)) _ hjac
    change N ≤ I * N
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change x i ^ d ∈ I * N
    have hd' : 0 < d := Nat.zero_lt_of_lt hd
    rw [show x i ^ d = x i * x i ^ (d-1) by
      rw [← pow_succ', Nat.sub_add_cancel hd']]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i,rfl⟩) (hmem i)
  intro i
  apply Ideal.mem_bot.mp
  rw [← hN]
  exact Ideal.subset_span ⟨i,rfl⟩

end Min59
end

section
namespace Min59

theorem minor {k : Type} [Field k] {n m : ℕ} (A : Matrix (Fin n) (Fin m) k) :
    ∃ (r : Fin A.rank → Fin n) (c : Fin A.rank → Fin m), (A.submatrix r c).det ≠ 0 := by
  classical
  have h := Submodule.exists_fun_fin_finrank_span_eq k (Set.range A.col)
  rw [← A.rank_eq_finrank_span_cols] at h
  obtain ⟨f, hf, hspan, _⟩ := h
  choose c hc using hf
  let C := A.submatrix id c
  have hC : C.col = f := funext hc
  have hrank : Module.finrank k (Submodule.span k (Set.range C.row)) = A.rank := by
    rw [← C.rank_eq_finrank_span_row, C.rank_eq_finrank_span_cols, hC, hspan,
      ← A.rank_eq_finrank_span_cols]
  have h' := Submodule.exists_fun_fin_finrank_span_eq k (Set.range C.row)
  rw [hrank] at h'
  obtain ⟨g, hg, _, hli⟩ := h'
  choose r hr using hg
  have hR : (A.submatrix r c).row = g := funext hr
  rw [← hR] at hli
  exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero⟩

end Min59
end

section
namespace Min59

open scoped TensorProduct
open MvPolynomial

noncomputable def special {R σ k : Type} [CommRing R] [Field k]
    (F : Set (MvPolynomial σ R)) (φ : R →+* k) (d : ℕ) : Ideal (MvPolynomial σ k) :=
  Ideal.span ((MvPolynomial.map φ '' F) ∪ Set.range fun i : σ => (X i : MvPolynomial σ k)^d)

private theorem matrix_exists {R M : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n m : ℕ, ∃ A : Matrix (Fin n) (Fin m) R,
      ∀ (k : Type) [Field k] [Algebra R k],
        Module.finrank k (k ⊗[R] M) + (A.map (algebraMap R k)).rank = n := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m,h,hh⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  let f := (LinearMap.ker g).subtype.comp h
  have hfg : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    unfold f
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hh),
      Submodule.range_subtype]
  let b := Pi.basisFun R (Fin n)
  let c := Pi.basisFun R (Fin m)
  refine ⟨n,m,LinearMap.toMatrix c b f,?_⟩
  intro k _ _
  have he : Function.Exact (f.baseChange k) (g.baseChange k) :=
    lTensor_exact k hfg hg
  have hs : Function.Surjective (g.baseChange k) := g.baseChange_surjective k hg
  let b' := Algebra.TensorProduct.basis k b
  let c' := Algebra.TensorProduct.basis k c
  have : Module.Finite k (k ⊗[R] (Fin n → R)) := Module.Finite.of_basis b'
  have hd := (g.baseChange k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, he.linearMap_ker_eq,
    Module.finrank_eq_card_basis b', Fintype.card_fin] at hd
  rw [← LinearMap.toMatrix_baseChange, Matrix.rank_eq_finrank_range_toLin _ b' c',
    Matrix.toLin_toMatrix]
  exact hd

private theorem spec_dim {R σ k : Type} [CommRing R] [Field k] [Algebra R k]
    (F : Set (MvPolynomial σ R)) (d : ℕ) :
    let I := Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ R)^d)
    Module.finrank k (MvPolynomial σ k ⧸ special F (algebraMap R k) d) =
      Module.finrank k (k ⊗[R] (MvPolynomial σ R ⧸ I)) := by
  intro I
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) R k
  let t := Algebra.TensorProduct.includeRight (A := k) (B := MvPolynomial σ R) (R := R)
  have he : special F (algebraMap R k) d = (I.map t).map (e : _ →+* _) := by
    unfold special I
    rw [Ideal.map_span, Ideal.map_span, Set.image_image, Set.image_union]
    have h : (fun x => (e : _ →+* _) (t x)) = MvPolynomial.map (algebraMap R k) := by
      funext x
      change e (1 ⊗ₜ[R] x) = _
      exact (MvPolynomial.algebraTensorAlgEquiv_tmul R k 1 x).trans (one_smul k _)
    rw [h]
    simp only [← Set.range_comp,
      Function.comp_def, map_pow, map_X]
  let E := (Algebra.TensorProduct.tensorQuotientEquiv (R := R) k (MvPolynomial σ R) k I).trans
    (Ideal.quotientEquivAlg (I.map t) _ e he)
  exact E.toLinearEquiv.finrank_eq.symm

variable {R σ : Type} [CommRing R] [IsNoetherianRing R] [Finite σ]

private def cert (F : Set (MvPolynomial σ R)) (d : ℕ) (x : R) : Prop :=
  ∀ (k : Type) [Field k] (φ : R →+* k), φ x ≠ 0 →
    Module.finrank k (MvPolynomial σ k ⧸ special F φ d) < d

private theorem exists_cert (F : Set (MvPolynomial σ R)) (d : ℕ)
    (k : Type) [Field k] (φ : R →+* k)
    (h : Module.finrank k (MvPolynomial σ k ⧸ special F φ d) < d) :
    ∃ x : R, cert F d x ∧ φ x ≠ 0 := by
  let I := Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ R)^d)
  have : Module.Finite R (MvPolynomial σ R ⧸ I) := truncated_finite F d
  obtain ⟨n,m,A,hA⟩ := matrix_exists (R := R) (M := MvPolynomial σ R ⧸ I)
  have hdim (L : Type) [Field L] (ψ : R →+* L) :
      Module.finrank L (MvPolynomial σ L ⧸ special F ψ d) + (A.map ψ).rank = n := by
    let := ψ.toAlgebra
    have hs := spec_dim (k := L) F d
    exact (congrArg (· + (A.map ψ).rank) hs).trans (hA L)
  -- This minor remains a rank lower bound at any point where it is nonzero.
  obtain ⟨r,c,hdet⟩ := minor (A.map φ)
  have hd (L : Type) [Field L] (ψ : R →+* L) :
      ψ (A.submatrix r c).det = ((A.map ψ).submatrix r c).det := by
    rw [RingHom.map_det]
    rfl
  refine ⟨(A.submatrix r c).det,?_, by rw [hd]; exact hdet⟩
  intro L _ ψ hn
  rw [hd] at hn
  have hl := Matrix.rank_submatrix_le (A.map ψ) r c
  rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hl
  have he := hdim k φ
  have he' := hdim L ψ
  omega

theorem uniform_bound (F : Set (MvPolynomial σ R)) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (φ : R →+* k),
      (∃ d : ℕ, Module.finrank k (MvPolynomial σ k ⧸ special F φ d) < d) →
      ∃ d ≤ N, Module.finrank k (MvPolynomial σ k ⧸ special F φ d) < d := by
  classical
  -- A finite subset generates the ideal of all such witnesses.
  let Z := {x : R | ∃ d : ℕ, cert F d x}
  have hfg : (Submodule.span R Z).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Z).mp hfg
  have hw : ∀ x ∈ s, ∃ d, cert F d x := fun x hx => hs hx
  choose! D hD using hw
  refine ⟨s.sup D,?_⟩
  rintro k _ φ ⟨d,h⟩
  obtain ⟨x,hx,hφ⟩ := exists_cert F d k φ h
  by_contra hbad
  have hz : Submodule.span R Z ≤ RingHom.ker φ := by
    rw [hspan,Submodule.span_le]
    intro y hy
    change y ∈ s at hy
    apply RingHom.mem_ker.mpr
    by_contra hny
    exact hbad ⟨D y, Finset.le_sup hy, hD y hy k φ hny⟩
  exact hφ (hz (Submodule.subset_span (show x ∈ Z from ⟨d,hx⟩)))

end Min59
end

section
namespace Min59

open MvPolynomial

theorem small_truncation {σ τ k : Type} [Finite σ] [Finite τ] [Field k]
    (I : Ideal (MvPowerSeries τ k)) (ι : σ → τ) (F : Set (MvPolynomial σ k))
    (hn : ∀ i, IsNilpotent (Ideal.Quotient.mk I (MvPowerSeries.X (ι i))))
    (he : ∀ (A : Type) [CommRing A] [Algebra k A] (x : σ → A),
      (∀ p ∈ F, MvPolynomial.aeval x p = 0) → ∀ (g : MvPowerSeries τ k →ₐ[k] A),
      (∀ i, g (MvPowerSeries.X (ι i)) = x i) → I ≤ RingHom.ker g.toRingHom)
    (hι : Function.Injective ι) :
    ∃ d : ℕ, Module.finrank k (MvPolynomial σ k ⧸
      Ideal.span (F ∪ Set.range fun i : σ => (MvPolynomial.X i : MvPolynomial σ k)^d)) < d := by
  classical
  let _ := Fintype.ofFinite σ
  choose e he' using (show ∀ i, ∃ n : ℕ, (Ideal.Quotient.mk I (MvPowerSeries.X (ι i)))^n = 0 from hn)
  let N := Finset.univ.sup e
  have hN (i : σ) : (MvPowerSeries.X (ι i))^N ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact pow_eq_zero_of_le (Finset.le_sup (f := e) (Finset.mem_univ i)) (he' i)
  let J (d : ℕ) := Ideal.span (F ∪ Set.range fun i : σ => (X i : MvPolynomial σ k)^d)
  let d := N + Module.finrank k (MvPolynomial σ k ⧸ J N) + 1
  let A := MvPolynomial σ k ⧸ J d
  let x : σ → A := fun i => Ideal.Quotient.mkₐ k (J d) (X i)
  have hnil (i : σ) : IsNilpotent (x i) := by
    refine ⟨d, ?_⟩
    unfold x
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i,rfl⟩)
  have hx (p) (hp : p ∈ F) : MvPolynomial.aeval x p = 0 := by
    have eq : MvPolynomial.aeval x = Ideal.Quotient.mkₐ k (J d) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X x i
    rw [eq, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl hp)
  let y := Function.extend ι x (0 : τ → A)
  have hy (i : σ) : y (ι i) = x i := hι.extend_apply x _ i
  have hynil (j : τ) : IsNilpotent (y j) := by
    by_cases h : ∃ i, ι i = j
    · obtain ⟨i,rfl⟩ := h
      rw [hy]
      exact hnil i
    · unfold y
      rw [Function.extend_apply' _ _ _ h]
      exact IsNilpotent.zero
  obtain ⟨g,hg⟩ := eval_nil (k := k) y hynil
  have hker := he A x hx g (fun i => (hg _).trans (hy i))
  have hpow (i : σ) : (X i : MvPolynomial σ k)^N ∈ J d := by
    have hz : g ((MvPowerSeries.X (ι i))^N) = 0 := hker (hN i)
    rw [map_pow, hg, hy] at hz
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hz
  have eq : J d = J N := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro p (hp | ⟨i,rfl⟩)
      · exact Ideal.subset_span (Or.inl hp)
      · have hle : N ≤ d := by unfold d; omega
        exact (J N).mem_of_dvd (pow_dvd_pow (X i) hle) (Ideal.subset_span (Or.inr ⟨i,rfl⟩))
    · apply Ideal.span_le.mpr
      rintro p (hp | ⟨i,rfl⟩)
      · exact Ideal.subset_span (Or.inl hp)
      · exact hpow i
  refine ⟨d, ?_⟩
  change Module.finrank k (MvPolynomial σ k ⧸ J d) < d
  rw [eq]
  exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

end Min59
end

section
namespace Min59

open MvPolynomial

private theorem parameter_family (σ ι : Type) [Finite σ] [Finite ι] (D : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (U : ι → MvPolynomial σ R),
    ∀ (k : Type) [Field k] (F : ι → MvPolynomial σ k), (∀ i, (F i).totalDegree ≤ D) →
    ∃ φ : R →+* k, MvPolynomial.map φ '' Set.range U = Set.range F := by
  classical
  have hM : Set.Finite {m : σ →₀ ℕ | ∀ i, m i ≤ D} :=
    (Set.Finite.pi' fun _ : σ => Set.finite_le_nat D).preimage DFunLike.coe_injective.injOn
  let L := hM.toFinset
  let R := MvPolynomial (ι × ↥L) ℤ
  let U : ι → MvPolynomial σ R := fun i => ∑ m : ↥L, monomial m.val (X (i,m))
  refine ⟨R,inferInstance,by unfold R; infer_instance,U,?_⟩
  intro k _ F hF
  let φ : R →+* k := eval₂Hom (Int.castRingHom k) fun z => (F z.1).coeff z.2.val
  have he : MvPolynomial.map φ ∘ U = F := by
    funext i
    have hs : (F i).support ⊆ L := by
      intro m hm
      apply hM.mem_toFinset.mpr
      exact fun j => (degreeOf_le_iff.mp (degreeOf_le_totalDegree (F i) j) m hm).trans (hF i)
    change MvPolynomial.map φ (∑ m : ↥L, monomial m.val (X (i,m))) = F i
    have hφ (m : ↥L) : φ (X (i,m)) = (F i).coeff m.val := eval₂Hom_X' _ _ _
    simp only [map_sum, map_monomial, hφ]
    rw [Finset.sum_coe_sort L (fun m => monomial m ((F i).coeff m)),
      ← Finset.sum_subset hs, support_sum_monomial_coeff]
    intro m _ hm
    rw [notMem_support_iff.mp hm, map_zero]
  exact ⟨φ, by rw [← Set.range_comp, he]⟩

theorem uniform_nil (σ ι : Type) [Finite σ] [Finite ι] (D : ℕ) :
    ∃ N : ℕ, ∀ (k τ : Type) [Field k] [Finite τ] (I : Ideal (MvPowerSeries τ k))
      (j : σ → τ) (F : ι → MvPolynomial σ k),
      (∀ i, (F i).totalDegree ≤ D) → Function.Injective j →
      (∀ i, IsNilpotent (Ideal.Quotient.mk I (MvPowerSeries.X (j i)))) →
      (∀ (A : Type) [CommRing A] [Algebra k A] (x : σ → A) (g : MvPowerSeries τ k →ₐ[k] A),
        (∀ i, g (MvPowerSeries.X (j i)) = x i) →
        ((∀ i, MvPolynomial.aeval x (F i) = 0) ↔ I ≤ RingHom.ker g.toRingHom)) →
      ∀ i, (Ideal.Quotient.mk I (MvPowerSeries.X (j i))) ^ N = 0 := by
  obtain ⟨R,_,_,U,hU⟩ := parameter_family σ ι D
  obtain ⟨N,hN⟩ := uniform_bound (Set.range U)
  refine ⟨N,?_⟩
  intro k τ _ _ I j F hF hj hn he
  obtain ⟨φ,hφ⟩ := hU k F hF
  have hb := hN k φ
  unfold special at hb
  rw [hφ] at hb
  have hsmall := small_truncation I j (Set.range F) hn (by
    intro A _ _ x hx g hg
    exact (he A x g hg).mp fun i => hx (F i) (Set.mem_range_self i)) hj
  obtain ⟨d,hd,hsmall'⟩ := hb hsmall
  let A := MvPowerSeries τ k ⧸ I
  let g := Ideal.Quotient.mkₐ k I
  let x : σ → A := fun i => g (MvPowerSeries.X (j i))
  have hker : I ≤ RingHom.ker g.toRingHom := by
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hx := (he A x g (fun _ => rfl)).mpr hker
  have hzero := truncated_zero (Set.range F) d x hn (by rintro _ ⟨i,rfl⟩; exact hx i) hsmall'
  intro i
  exact pow_eq_zero_of_le hd (hzero i)

end Min59
end

section
namespace Min59

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {r : ℕ}

noncomputable def small (y : Fin r → A) (s : Finset (Fin r)) (U : Submodule k A) (d : ℕ) :=
  Submodule.span k {z : A | ∃ t : Finset (Fin r), t ⊆ s ∧ t.card ≤ d ∧
    ∃ x ∈ U, z = x * ∏ i ∈ t, y i}

private theorem rank_le_of_span {ι : Type} [Fintype ι] (f : ι → A) {U : Submodule k A}
    (h : U ≤ Submodule.span k (Set.range f)) :
    Module.Finite k ↥U ∧ Module.finrank k ↥U ≤ Fintype.card ι := by
  classical
  have : Module.Finite k ↥(Submodule.span k (Set.range f)) :=
    Module.Finite.span_of_finite k (Set.finite_range f)
  exact ⟨Submodule.finiteDimensional_of_le h, (Submodule.finrank_mono h).trans
    (finrank_range_le_card f)⟩

private theorem pad (y : Fin r → A) (t : Finset (Fin r)) (d : ℕ) (ht : t.card ≤ d) :
    ∃ w : Fin d → Option (Fin r), (∏ i ∈ t, y i) = ∏ j, (w j).elim 1 y := by
  induction t using Finset.induction_on generalizing d with
  | empty => exact ⟨fun _ => none, by simp⟩
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi] at ht
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨w, hw⟩ := ih d (by omega)
      refine ⟨Fin.cons (some i) w, ?_⟩
      rw [Fin.prod_univ_succ, Finset.prod_insert hi, hw]
      simp

theorem small_bound (y : Fin r → A) (s : Finset (Fin r)) (U : Submodule k A) (d : ℕ)
    [Module.Finite k ↥U] :
    Module.Finite k ↥(small y s U d) ∧
    Module.finrank k ↥(small y s U d) ≤ Module.finrank k ↥U * (1+r)^d := by
  let b := Module.finBasis k U
  let f : Fin (Module.finrank k U) × (Fin d → Option (Fin r)) → A :=
    fun p => (b p.1 : A) * ∏ j, (p.2 j).elim 1 y
  suffices h : small y s U d ≤ Submodule.span k (Set.range f) by
    have hh := rank_le_of_span f h
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin, Nat.add_comm r 1] using hh
  apply Submodule.span_le.mpr
  rintro _ ⟨t, _, ht, x, hx, rfl⟩
  obtain ⟨w, hw⟩ := pad y t d ht
  let u : U := ⟨x, hx⟩
  have he : x = ∑ i, b.repr u i • (b i : A) := by
    simpa only [map_sum, map_smul] using! congrArg U.subtype (b.sum_repr u).symm
  rw [he, hw, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,w),rfl⟩)

theorem bounded_adjoin {k A σ : Type} [Field k] [CommRing A] [Algebra k A] [Fintype σ]
    (x : σ → A) (N : ℕ) (hx : ∀ i, x i ^ N = 0) :
    Module.Finite k ↥(Algebra.adjoin k (Set.range x)) ∧
    Module.finrank k ↥(Algebra.adjoin k (Set.range x)) ≤ N^(Fintype.card σ) := by
  classical
  let f : (σ → Fin N) → A := fun m => ∏ i, x i ^ (m i).val
  suffices h : (Algebra.adjoin k (Set.range x)).toSubmodule ≤ Submodule.span k (Set.range f) by
    have hh := rank_le_of_span f h
    rw [Fintype.card_fun, Fintype.card_fin] at hh
    exact hh
  apply (Algebra.adjoin_toSubmodule_le k).mpr
  intro z hz
  obtain ⟨m,rfl⟩ := Submonoid.exists_of_mem_closure_range x z hz
  by_cases h : ∀ i, m i < N
  · exact Submodule.subset_span ⟨fun i => ⟨m i,h i⟩,rfl⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have h0 : x i ^ m i = 0 := by
    rw [← Nat.add_sub_of_le hi, pow_add, hx, zero_mul]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
  exact Submodule.zero_mem _

end Min59
end

section
namespace Min59
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {r n d : ℕ}

theorem row_mem (M : Submodule k A) {x : W n → A} {w : Fin d → W n}
    (hx : ∀ j, x (w j) ∈ M) (h : Fin d → k) : row x w h ∈ M := by
  exact M.sum_mem fun j _ => by rw [← Algebra.smul_def]; exact M.smul_mem _ (hx j)

theorem solve_rows (M : Submodule k A) {x : W n → A} {w : Fin d → W n}
    {h : Fin r → Fin d → k} (hf : Full h) (s : Finset (Fin r)) (hs : d ≤ s.card)
    (he : ∀ i ∈ s, row x w (h i) ∈ M) : ∀ j, x (w j) ∈ M := by
  intro j
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  let φ := f.comp M.mkQ
  suffices hφ : (fun i => φ (x (w i))) = 0 from congrFun hφ j
  refine hf s hs _ ?_
  intro i hi
  have hh : φ (row x w (h i)) = 0 := by
    unfold φ
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero M).mpr (he i hi), map_zero]
  simp only [row, ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul] at hh
  exact hh

def test (U : Subalgebra k A) (P : Submodule k A) (z : A) : Submodule k A := by
  refine { carrier := {w | ∀ u ∈ U, w * (u * z) ∈ P}, add_mem' := ?_,
           zero_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb u hu
    rw [add_mul]
    exact P.add_mem (ha u hu) (hb u hu)
  · intro u _; rw [zero_mul]; exact P.zero_mem
  · intro c a ha u hu
    rw [smul_mul_assoc]
    exact P.smul_mem _ (ha u hu)

theorem test_mul {U : Subalgebra k A} {P : Submodule k A} {z a b : A}
    (ha : a ∈ test U P z) (hb : b ∈ U) : a*b ∈ test U P z := by
  intro u hu
  rw [mul_assoc, ← mul_assoc b]
  exact ha (b*u) (U.mul_mem hb hu)

theorem test_prod {U : Subalgebra k A} {P : Submodule k A} {z a b : A} :
    a ∈ test U P (b*z) ↔ a*b ∈ test U P z := by
  change (∀ u ∈ U, a * (u * (b*z)) ∈ P) ↔ (∀ u ∈ U, a*b * (u*z) ∈ P)
  simp only [mul_left_comm _ b z, mul_assoc]

theorem scalar_mem (M : Submodule k A) {a : A} (ha : a ∈ M) (c : k) :
    a * algebraMap k A c ∈ M := by
  rw [mul_comm, ← Algebra.smul_def]
  exact M.smul_mem _ ha

theorem solve_coeff (M : Submodule k A) {c : k} {a b : A} (hc : c ≠ 0)
    (h : a + algebraMap k A c * b = 0) (ha : a ∈ M) : b ∈ M := by
  have he : algebraMap k A c * b = -a := eq_neg_of_add_eq_zero_right h
  have hx := M.smul_mem c⁻¹ (M.neg_mem ha)
  rw [← he, ← Algebra.smul_def, inv_smul_smul₀ hc] at hx
  exact hx

theorem solve_right (M : Submodule k A) {a b : A} (h : a + b = 0)
    (ha : a ∈ M) : b ∈ M := by
  rw [eq_neg_of_add_eq_zero_right h]
  exact M.neg_mem ha

theorem solve_left (M : Submodule k A) {a b : A} (h : a + b = 0)
    (hb : b ∈ M) : a ∈ M := by
  rw [eq_neg_of_add_eq_zero_left h]
  exact M.neg_mem hb

end Min59
end

section
namespace Min59
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n r : ℕ}

def headSet (n r : ℕ) := (Finset.univ : Finset (Fin r)).filter (fun i => i.val < ini n)
def tailSet (n r : ℕ) := (Finset.univ : Finset (Fin r)).filter (fun i => ini n ≤ i.val)

theorem head_card (hr : 54*n < r) : ini n ≤ (headSet n r).card := by
  have hh : Set.InjOn (Fin.castLE (show ini n ≤ r from hr)) (Finset.univ : Finset (Fin (ini n))) :=
    (Fin.castLE_injective _).injOn
  have hs : (Finset.univ : Finset (Fin (ini n))).image (Fin.castLE hr) ⊆ headSet n r := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hh, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem fourth_row (p : Params n r k) (hp : Valid p) (x : W n → A) (y : Fin r → A)
    (he : ∀ i, EqAt p x y i) {U : Subalgebra k A} (hy : ∀ i : Fin r, i.val < ini n → y i ∈ U)
    {P : Submodule k A} {z : A}
    (hH : ∀ j, x (wH j) ∈ test U P z) (hL : ∀ j, x (wL j) ∈ test U P z)
    (i : Fin r) (hi : i.val < ini n) : Q p x y i ∈ test U P z := by
  let M := test U P z
  apply solve_coeff M (hp.B i) (he i).2.2.1
  exact M.add_mem (M.add_mem (row_mem M hL _) (test_mul (row_mem M hH _) (hy i hi)))
    (scalar_mem M (row_mem M hH _) _)

theorem finish_rows (p : Params n r k) (hp : Valid p) (hr : 54*n < r)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i)
    {U : Subalgebra k A} (hy : ∀ i : Fin r, i.val < ini n → y i ∈ U)
    {P : Submodule k A} {z : A}
    (hH : ∀ j, x (wH j) ∈ test U P z) (hV : ∀ j, x (wV j) ∈ test U P z) :
    ∀ j, x j ∈ test U P z := by
  let M := test U P z
  have hcard := head_card hr
  unfold ini at hcard
  have hL : ∀ j, x (wL j) ∈ M := by
    apply solve_rows M hp.l (headSet n r) (by omega)
    intro i hi
    exact solve_left M (he i).2.1 (test_mul (row_mem M hH _) (hy i (Finset.mem_filter.mp hi).2))
  have hQ := fourth_row p hp x y he hy hH hL
  have hN : ∀ j, x (wN j) ∈ M := by
    apply solve_rows M hp.a (headSet n r) (by omega)
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact solve_left M (he i).2.2.2.1 (test_mul (hQ i hi') (hy i hi'))
  have hU : ∀ j, x (wU j) ∈ M := by
    intro j
    let i : Fin r := ⟨j.val,by omega⟩
    have hi : i.val < 7*n := j.isLt
    have h := hQ i (by unfold ini; omega)
    rw [Q,(he i).1 hi,zero_pow (by decide : 2 ≠ 0),zero_add,R] at h
    have hh := M.sub_mem h (row_mem M hV (p.v i))
    rw [add_sub_cancel_right] at hh
    have hm : ∀ l : Fin (7*n), p.u i l = if l = j then 1 else 0 := by
      intro l
      rw [(hp.fst i hi).1 l]
      simp [i, Fin.ext_iff]
    simpa [row,hm] using hh
  rintro ((j|j)|j|(j|j))
  · exact hH j
  · exact hL j
  · exact hN j
  · exact hU j
  · exact hV j

theorem induct_rows (p : Params n r k) (hp : Valid p) (hr : 54*n < r)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i)
    {U : Subalgebra k A} (hy : ∀ i : Fin r, i.val < ini n → y i ∈ U)
    (P : Submodule k A) (v : Finset (Fin r)) (hc : 9*n ≤ v.card)
    (ih : ∀ i ∈ v, ∀ j, x j ∈ test U P (∏ l ∈ v.erase i, y l)) :
    ∀ j, x j ∈ test U P (∏ l ∈ v, y l) := by
  let M := test U P (∏ l ∈ v, y l)
  have hH : ∀ j, x (wH j) ∈ M := by
    apply solve_rows M hp.h v hc
    intro i hi
    unfold M
    rw [← Finset.mul_prod_erase v y hi, test_prod]
    exact solve_right _ (he i).2.1 (row_mem _ (fun j => ih i hi (wL j)) _)
  apply finish_rows p hp hr x y he hy hH
  apply solve_rows M hp.dv v (by omega)
  intro i hi
  unfold M
  rw [← Finset.mul_prod_erase v y hi, test_prod]
  let M' := test U P (∏ l ∈ v.erase i, y l)
  have hh : ∀ j, x (wH j) ∈ M' := fun j => ih i hi _
  have hQ : Q p x y i ∈ M' := by
    apply solve_coeff M' (hp.B i) (he i).2.2.1
    refine M'.add_mem (M'.add_mem (row_mem _ (fun j => ih i hi (wL j)) _) ?_)
      (scalar_mem _ (row_mem _ hh _) _)
    apply test_prod.mp
    rw [Finset.mul_prod_erase v y hi]
    exact row_mem M hH _
  have hd : algebraMap k A (p.B i * p.b i) * H p x i ∈ M' := by
    rw [mul_comm]
    exact scalar_mem M' (row_mem _ hh _) _
  have hh' := solve_left M' (he i).2.2.2.2 hd
  have hx := M'.add_mem (row_mem _ (fun j => ih i hi (wN j)) (p.da i)) (scalar_mem _ hQ (p.Z i))
  exact (M'.add_mem_iff_right hx).mp hh'

end Min59
end

section
namespace Min59

variable {σ k A : Type} [Field k] [CommRing A] [Algebra k A] {r : ℕ}

private theorem reduce_quad (x : σ → A) (y : Fin r → A)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim x y)) = ⊤)
    (hquad : ∀ i, ∃ a ∈ Algebra.adjoin k (Set.range x),
      ∃ b ∈ Algebra.adjoin k (Set.range x), y i ^ 2 = a + b * y i)
    (V : Submodule k A)
    (hV : ∀ u ∈ Algebra.adjoin k (Set.range x), ∀ v : Finset (Fin r),
      u * ∏ i ∈ v, y i ∈ V) : V = ⊤ := by
  suffices h : (Algebra.adjoin k (Set.range (Sum.elim x y))).toSubmodule ≤ V by
    rw [hgen] at h
    exact top_unique h
  apply (Algebra.adjoin_toSubmodule_le k).mpr
  intro z hz
  change z ∈ Submonoid.closure (Set.range (Sum.elim x y)) at hz
  suffices h : ∀ u ∈ Algebra.adjoin k (Set.range x), ∀ v : Finset (Fin r),
      z * (u * ∏ i ∈ v, y i) ∈ V by
    simpa using h 1 (one_mem _) ∅
  induction hz using Submonoid.closure_induction_right with
  | one =>
    intro u hu v
    rw [one_mul]
    exact hV u hu v
  | mul_right z _ w hw ih =>
    intro u hu v
    rcases hw with ⟨j | i,rfl⟩
    · change z * x j * _ ∈ V
      rw [mul_assoc z, ← mul_assoc (x j)]
      exact ih _ (mul_mem (Algebra.subset_adjoin ⟨j,rfl⟩) hu) v
    · change z * y i * _ ∈ V
      by_cases hi : i ∈ v
      · obtain ⟨a,ha,b,hb,he⟩ := hquad i
        have eq : z * y i * (u * ∏ j ∈ v, y j) =
            z * ((u*a) * ∏ j ∈ v.erase i, y j) + z * ((u*b) * ∏ j ∈ v, y j) := by
          rw [← Finset.mul_prod_erase v y hi]
          calc
            _ = z * u * y i ^ 2 * (∏ j ∈ v.erase i, y j) := by ring
            _ = _ := by rw [he]; ring
        rw [eq]
        exact V.add_mem (ih _ (mul_mem hu ha) _) (ih _ (mul_mem hu hb) _)
      · rw [mul_assoc z, mul_left_comm (y i), ← Finset.prod_insert hi]
        exact ih u hu _

private theorem pure_bound (y : Fin r → A) (t : ℕ) (ht : t ≤ r)
    (hz : ∀ i : Fin r, i.val < t → y i = 0) (k : Type) [Field k] [Algebra k A] :
    ∃ V : Submodule k A, Module.Finite k ↥V ∧ Module.finrank k ↥V ≤ 2^(r-t) ∧
      ∀ v : Finset (Fin r), (∏ i ∈ v, y i) ∈ V := by
  classical
  let e : Fin (r-t) ↪ Fin r :=
    ⟨fun j => ⟨j.val+t,by omega⟩, fun i j h =>
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let s := Finset.univ.map e
  let f : ↥(s.powerset) → A := fun v => ∏ i ∈ v.val, y i
  refine ⟨Submodule.span k (Set.range f), Module.Finite.span_of_finite k (Set.finite_range f),
    (finrank_range_le_card f).trans ?_, ?_⟩
  · rw [Fintype.card_coe, Finset.card_powerset]
    simp [s]
  intro v
  by_cases hv : v ⊆ s
  · exact Submodule.subset_span ⟨⟨v,Finset.mem_powerset.mpr hv⟩, rfl⟩
  obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp hv
  have hi' : i.val < t := by
    by_contra hh
    exact hin (Finset.mem_map.mpr ⟨⟨i.val-t,by omega⟩, Finset.mem_univ _,
      Fin.ext (show i.val-t+t = i.val from Nat.sub_add_cancel (Nat.le_of_not_gt hh))⟩)
  rw [Finset.prod_eq_zero hi (hz i hi')]
  exact Submodule.zero_mem _

theorem span_bound (x : σ → A) (y : Fin r → A) (t : ℕ) (ht : t ≤ r)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim x y)) = ⊤)
    (hz : ∀ i : Fin r, i.val < t → y i = 0)
    (hquad : ∀ i, ∃ a ∈ Algebra.adjoin k (Set.range x),
      ∃ b ∈ Algebra.adjoin k (Set.range x), y i ^ 2 = a + b * y i)
    (P : Submodule k A) [Module.Finite k ↥P]
    (hP : ∀ (j : σ) (u : A), u ∈ Algebra.adjoin k (Set.range x) →
      ∀ v : Finset (Fin r), x j * (u * ∏ i ∈ v, y i) ∈ P) :
    Module.finrank k A ≤ 2^(r-t) + Module.finrank k ↥P := by
  obtain ⟨V, hV, hd, hm⟩ := pure_bound y t ht hz k
  have hall : V ⊔ P = ⊤ := by
    apply reduce_quad x y hgen hquad
    intro u hu v
    change u ∈ (Algebra.adjoin k (Set.range x)).toSubmodule at hu
    rw [Algebra.adjoin_eq_span] at hu
    induction hu using Submodule.span_induction with
    | mem z hz' =>
      change z ∈ Submonoid.closure (Set.range x) at hz'
      induction hz' using Submonoid.closure_induction_left with
      | one =>
        rw [one_mul]
        exact Submodule.mem_sup_left (hm v)
      | mul_left w hw z hz' _ =>
        obtain ⟨j,rfl⟩ := hw
        have hmem : z ∈ (Algebra.adjoin k (Set.range x)).toSubmodule := by
          rw [Algebra.adjoin_eq_span]
          exact Submodule.subset_span hz'
        rw [mul_assoc]
        exact Submodule.mem_sup_right (hP j z hmem v)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u w _ _ hu hw => rw [add_mul]; exact Submodule.add_mem _ hu hw
    | smul a u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu
  have hle := Submodule.finrank_add_le_finrank_add_finrank V P
  rw [hall, finrank_top] at hle
  exact hle.trans (Nat.add_le_add_right hd _)

end Min59
end

section
namespace Min59

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n r : ℕ}

theorem tail_rows (p : Params n r k) (hp : Valid p) (hr : 54*n < r)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i)
    (U : Subalgebra k A) (hx : ∀ j, x j ∈ U) (hy : ∀ i : Fin r, i.val < ini n → y i ∈ U)
    (t : Finset (Fin r)) (ht : t ⊆ tailSet n r) :
    ∀ j, x j ∈ test U (small y (tailSet n r) U.toSubmodule (9*n)) (∏ l ∈ t, y l) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hc : t.card ≤ 9*n
    · intro j u hu
      apply Submodule.subset_span
      exact ⟨t,ht,hc,x j * u,U.mul_mem (hx j) hu,(mul_assoc _ _ _).symm⟩
    apply induct_rows p hp hr x y he hy _ t (by omega)
    exact fun i hi => ih (t.erase i) (Finset.erase_ssubset hi)
      ((Finset.erase_subset _ _).trans ht)

theorem all_rows (p : Params n r k) (hp : Valid p) (hr : 54*n < r)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i)
    (U : Subalgebra k A) (hx : ∀ j, x j ∈ U) (hy : ∀ i : Fin r, i.val < ini n → y i ∈ U)
    (j : W n) (u : A) (hu : u ∈ Algebra.adjoin k (Set.range x)) (t : Finset (Fin r)) :
    x j * (u * ∏ i ∈ t, y i) ∈ small y (tailSet n r) U.toSubmodule (9*n) := by
  have hU : Algebra.adjoin k (Set.range x) ≤ U := Algebra.adjoin_le (by
    rintro _ ⟨i,rfl⟩
    exact hx i)
  have hs : t.filter (fun i => ¬ i.val < ini n) ⊆ tailSet n r := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt (Finset.mem_filter.mp hi).2⟩
  rw [← Finset.prod_filter_mul_prod_filter_not (s := t) (fun i => i.val < ini n) y, ← mul_assoc u]
  apply tail_rows p hp hr x y he U hx hy _ hs j
  exact U.mul_mem (hU hu) (U.prod_mem (fun i hi => hy i (Finset.mem_filter.mp hi).2))

theorem square_relation (p : Params n r k) (hp : Valid p)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i) (i : Fin r) :
    ∃ a ∈ Algebra.adjoin k (Set.range x), ∃ b ∈ Algebra.adjoin k (Set.range x),
      y i ^ 2 = a + b * y i := by
  let U := Algebra.adjoin k (Set.range x)
  let c := algebraMap k A
  have hm (j) : x j ∈ U.toSubmodule := Algebra.subset_adjoin (Set.mem_range_self _)
  have hH : H p x i ∈ U := row_mem U.toSubmodule (fun j => hm (wH j)) _
  have hH' : H' p x i ∈ U := row_mem U.toSubmodule (fun j => hm (wH j)) _
  have hL : L' p x i ∈ U := row_mem U.toSubmodule (fun j => hm (wL j)) _
  have hR : R p x i ∈ U := U.add_mem (row_mem U.toSubmodule (fun j => hm (wU j)) _)
    (row_mem U.toSubmodule (fun j => hm (wV j)) _)
  have hi : c ((p.B i)⁻¹) ∈ U := U.algebraMap_mem _
  refine ⟨-(c ((p.B i)⁻¹) * (L' p x i + H p x i * c (p.Z i)) + R p x i),
    U.neg_mem (U.add_mem (U.mul_mem hi (U.add_mem hL (U.mul_mem hH (U.algebraMap_mem _)))) hR),
    -(c ((p.B i)⁻¹) * H' p x i),U.neg_mem (U.mul_mem hi hH'),?_⟩
  have he' : L' p x i + H' p x i * y i + H p x i * c (p.Z i) +
      c (p.B i) * (y i^2 + R p x i) = 0 := (he i).2.2.1
  have hmul := congrArg (fun z => c ((p.B i)⁻¹) * z) he'
  rw [mul_add, ← mul_assoc (c _) (c _), ← map_mul, inv_mul_cancel₀ (hp.B i), map_one,
    one_mul, mul_zero] at hmul
  linear_combination hmul

theorem rank_control (p : Params n r k) (hp : Valid p) (hr : 54*n < r)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim x y)) = ⊤)
    (U : Subalgebra k A) (hx : ∀ j, x j ∈ U) (hy : ∀ i : Fin r, i.val < ini n → y i ∈ U)
    [Module.Finite k ↥U] :
    Module.finrank k A ≤ 2^(r-7*n) + Module.finrank k ↥U * (1+r)^(12*n) := by
  obtain ⟨hfin,hsize⟩ := small_bound y (tailSet n r) U.toSubmodule (9*n)
  have hbound := span_bound x y (7*n) (by omega) hgen (fun i h => (he i).1 h)
    (square_relation p hp x y he) _ (all_rows p hp hr x y he U hx hy)
  exact hbound.trans (Nat.add_le_add_left (hsize.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega)))) _)

end Min59
end

section
namespace Min59
open MvPolynomial

variable {k : Type} [Field k] {r t : ℕ}

noncomputable def squareExp (r t : ℕ) (x : Fin (r-t) → Fin 2) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if h : i.val < t then 0 else (x ⟨i.val - t, by omega⟩).val

private theorem exp_inj (ht : t ≤ r) : Function.Injective (squareExp r t) := by
  intro x y h
  funext j
  apply Fin.ext
  have he := DFunLike.congr_fun h (⟨j.val+t, by omega⟩ : Fin r)
  simpa [squareExp] using he

private def gens (r t : ℕ) : Set (Fin r →₀ ℕ) :=
  {m | ∃ i : Fin r, m = Finsupp.single i 2 ∨ (i.val < t ∧ m = Finsupp.single i 1)}

private theorem gen_eq (r t : ℕ) :
    {f : MvPolynomial (Fin r) k | ∃ i : Fin r, f = X i ^ 2 ∨ (i.val < t ∧ f = X i)} =
    (fun m => monomial m (1 : k)) '' gens r t := by
  ext f
  constructor
  · rintro ⟨i, rfl | ⟨hi,rfl⟩⟩
    · exact ⟨_, ⟨i,Or.inl rfl⟩, (X_pow_eq_monomial ..).symm⟩
    · exact ⟨_, ⟨i,Or.inr ⟨hi,rfl⟩⟩,rfl⟩
  · rintro ⟨m, ⟨i,rfl | ⟨hi,rfl⟩⟩,rfl⟩
    · exact ⟨i, Or.inl (X_pow_eq_monomial ..).symm⟩
    · exact ⟨i, Or.inr ⟨hi,rfl⟩⟩

private theorem exp_iff (m : Fin r →₀ ℕ) :
    m ∈ Set.range (squareExp r t) ↔ ¬ ∃ g ∈ gens r t, g ≤ m := by
  constructor
  · rintro ⟨x,rfl⟩ ⟨g,⟨i,rfl | ⟨hi,rfl⟩⟩,hg⟩
    · have he := Finsupp.single_le_iff.mp hg
      simp only [squareExp, Finsupp.coe_equivFunOnFinite_symm] at he
      split at he <;> omega
    · have he := Finsupp.single_le_iff.mp hg
      simp [squareExp, hi] at he
  · intro h
    have hsmall (i : Fin r) : m i < 2 := by
      exact lt_of_not_ge fun h' => h ⟨_, ⟨i, Or.inl rfl⟩, Finsupp.single_le_iff.mpr h'⟩
    have hzero (i : Fin r) (hi : i.val < t) : m i = 0 := by
      by_contra hh
      exact h ⟨_, ⟨i, Or.inr ⟨hi,rfl⟩⟩, Finsupp.single_le_iff.mpr (by omega)⟩
    refine ⟨fun j => ⟨m ⟨j.val+t,by omega⟩, hsmall _⟩, ?_⟩
    ext i
    simp only [squareExp, Finsupp.coe_equivFunOnFinite_symm]
    split
    · exact (hzero _ ‹_›).symm
    · exact congrArg m (Fin.ext (by dsimp; omega))

noncomputable def squareCoeffs (k : Type) [Field k] (r t : ℕ) :
    MvPolynomial (Fin r) k →ₗ[k] ((Fin (r-t) → Fin 2) → k) :=
  LinearMap.pi fun x => lcoeff k (squareExp r t x)

theorem square_sum (ht : t ≤ r) (v : (Fin (r-t) → Fin 2) → k) :
    squareCoeffs k r t (∑ x, monomial (squareExp r t x) (v x)) = v := by
  classical
  funext x
  change (∑ y, monomial (squareExp r t y) (v y)).coeff (squareExp r t x) = v x
  simp [coeff_monomial, (exp_inj ht).eq_iff]

theorem square_ker (k : Type) [Field k] (r t : ℕ) :
    let D := Ideal.span {f : MvPolynomial (Fin r) k |
      ∃ i : Fin r, f = X i ^ 2 ∨ (i.val < t ∧ f = X i)}
    LinearMap.ker (Ideal.Quotient.mkₐ k D).toLinearMap = LinearMap.ker (squareCoeffs k r t) := by
  intro D
  ext p
  change Ideal.Quotient.mk D p = 0 ↔ squareCoeffs k r t p = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  unfold D
  rw [gen_eq, mem_ideal_span_monomial_image]
  constructor
  · intro h
    funext x
    change p.coeff (squareExp r t x) = 0
    by_contra hx
    exact (exp_iff _).mp ⟨x,rfl⟩ (h _ (mem_support_iff.mpr hx))
  · intro h m hm
    by_contra he
    obtain ⟨x,rfl⟩ := (exp_iff m).mpr he
    exact mem_support_iff.mp hm (congrFun h x)

theorem square_expand (ht : t ≤ r) (p : MvPolynomial (Fin r) k) :
    let D := Ideal.span {f : MvPolynomial (Fin r) k |
      ∃ i : Fin r, f = X i ^ 2 ∨ (i.val < t ∧ f = X i)}
    Ideal.Quotient.mk D p = Ideal.Quotient.mk D
      (∑ x, monomial (squareExp r t x) (p.coeff (squareExp r t x))) := by
  intro D
  let φ := (Ideal.Quotient.mkₐ k D).toLinearMap
  change φ p = φ (∑ x, monomial (squareExp r t x) (squareCoeffs k r t p x))
  have he : LinearMap.ker φ = LinearMap.ker (squareCoeffs k r t) := square_ker k r t
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, he, LinearMap.mem_ker,
    map_sub, square_sum ht, sub_self]

theorem square_rank {k : Type} [Field k] (r t : ℕ) (ht : t ≤ r) :
    let T := MvPolynomial (Fin r) k
    let y : Fin r → T := MvPolynomial.X
    let D := Ideal.span {f : T | ∃ i : Fin r, f = y i ^ 2 ∨ (i.val < t ∧ f = y i)}
    Module.Finite k (T ⧸ D) ∧ Module.finrank k (T ⧸ D) = 2^(r-t) := by
  intro T y D
  let φ := (Ideal.Quotient.mkₐ k D).toLinearMap
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have hc : Function.Surjective (squareCoeffs k r t) := fun v => ⟨_, square_sum ht v⟩
  let E := (φ.quotKerEquivOfSurjective hφ).symm.trans
    ((Submodule.quotEquivOfEq _ _ (square_ker k r t)).trans
      ((squareCoeffs k r t).quotKerEquivOfSurjective hc))
  refine ⟨Module.Finite.equiv E.symm, E.finrank_eq.trans ?_⟩
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end Min59
end

section
namespace Min59

variable {k : Type} [Field k] {n r : ℕ}

noncomputable def polyD (n r : ℕ) (k : Type) [Field k] : Ideal (MvPolynomial (Fin r) k) :=
  Ideal.span {f | ∃ i : Fin r, f = MvPolynomial.X i ^ 2 ∨ (i.val < 7*n ∧ f = MvPolynomial.X i)}

abbrev Target (n r : ℕ) (k : Type) [Field k] := MvPolynomial (Fin r) k ⧸ polyD n r k
abbrev Source (p : Params n r k) := PS n r k ⧸ eqIdeal p r

theorem project (p : Params n r k) :
    ∃ f : Source p →ₐ[k] Target n r k, Function.Surjective f ∧
      (∀ i, f (Ideal.Quotient.mk (eqIdeal p r) (Yj n r k i)) =
        Ideal.Quotient.mk (polyD n r k) (MvPolynomial.X i)) ∧
      (∀ j, f (Ideal.Quotient.mk (eqIdeal p r) (Xw n r k j)) = 0) := by
  let D := polyD n r k
  let m := Ideal.Quotient.mkₐ k D
  let y (i : Fin r) := m (MvPolynomial.X i)
  have hy (i) : y i ^ 2 = 0 := by
    change Ideal.Quotient.mk D (MvPolynomial.X i) ^ 2 = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,Or.inl rfl⟩)
  have h0 (i : Fin r) (hi : i.val < 7*n) : y i = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,Or.inr ⟨hi,rfl⟩⟩)
  let z : W n ⊕ Fin r → Target n r k := Sum.elim (fun _ => 0) y
  obtain ⟨g,hg⟩ := eval_nil (k := k) z (by
    rintro (j|i)
    · exact ⟨1,zero_pow (by decide : 1 ≠ 0)⟩
    · exact ⟨2,hy i⟩)
  have hgX (j) : g (Xw n r k j) = 0 := hg (Sum.inl j)
  have hgY (i) : g (Yj n r k i) = y i := hg (Sum.inr i)
  have hker : eqIdeal p r ≤ RingHom.ker g.toRingHom := by
    apply (eq_map p r g).mpr
    intro i _
    simp only [hgX,hgY]
    exact ⟨h0 i, by simp [L,H,row], by simp [L',H',H,row,Q,R,hy],
      by simp [N,row,Q,R,hy], by simp [N',Q,R',H,row,R,hy]⟩
  let f := Ideal.Quotient.liftₐ (eqIdeal p r) g (fun _ hv => hker hv)
  refine ⟨f,?_,hgY,hgX⟩
  intro a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective a
  change ∃ b, f b = m q
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap _ _ a,?_⟩
    exact (f.commutes a).trans (m.commutes a).symm
  | add q t hq ht =>
    obtain ⟨b,hb⟩ := hq
    obtain ⟨c,hc⟩ := ht
    exact ⟨b+c, by rw [map_add,hb,hc,map_add]⟩
  | mul_X q i hq =>
    obtain ⟨b,hb⟩ := hq
    refine ⟨b * Ideal.Quotient.mk (eqIdeal p r) (Yj n r k i),?_⟩
    rw [map_mul,hb,map_mul]
    exact congrArg _ (hgY i)

end Min59
end

section
namespace Min59
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n r : ℕ}

theorem nil_roots (p : Params n r k) (hp : Valid p)
    (x : W n → A) (y : Fin r → A) (he : ∀ i, EqAt p x y i)
    (hx : ∀ j, IsNilpotent (x j)) : ∀ i, IsNilpotent (y i) := by
  let M := (nilradical A).restrictScalars k
  have hw (j) : x j ∈ M := (show x j ∈ nilradical A from mem_nilradical.mpr (hx j))
  intro i
  have hQ : Q p x y i ∈ M := by
    apply solve_coeff M (hp.B i) (he i).2.2.1
    refine M.add_mem (M.add_mem (row_mem _ (fun j => hw (wL j)) _) ?_)
      (scalar_mem _ (row_mem _ (fun j => hw (wH j)) _) _)
    exact Ideal.mul_mem_right _ _ (row_mem M (fun j => hw (wH j)) (p.dh i))
  have hR : R p x i ∈ M :=
    M.add_mem (row_mem _ (fun j => hw (wU j)) _) (row_mem _ (fun j => hw (wV j)) _)
  have hh := M.sub_mem hQ hR
  rw [Q, add_sub_cancel_right] at hh
  obtain ⟨d,hd⟩ := mem_nilradical.mp (show (y i)^2 ∈ nilradical A from hh)
  exact ⟨2*d,by rw [pow_mul,hd]⟩

theorem length_bound (n : ℕ) :
    ∃ c : ℕ, ∀ (k : Type) [Field k] (r : ℕ) (_ : 54*n < r) (p : Params n r k), Valid p →
      (∀ j, ∃ d : ℕ, Xw n r k j ^ d ∈ eqIdeal p (ini n)) →
      (∀ i : Fin r, i.val < ini n → ∃ d : ℕ, Yj n r k i ^ d ∈ eqIdeal p (ini n)) →
      Module.Finite k (Source p) ∧
        Module.finrank k (Source p) ≤ 2^(r-7*n) + c * (1+r)^(12*n) := by
  obtain ⟨b,hb⟩ := uniform_nil (Prefix n) (Fin (ini n) × Fin 5) 3
  refine ⟨b ^ Fintype.card (Prefix n),?_⟩
  intro k _ r hr p hp hx hy
  let I := eqIdeal p (ini n)
  let J := eqIdeal p r
  have hle : I ≤ J := by
    apply Ideal.span_mono
    rintro q ⟨i,_,he⟩
    exact ⟨i,i.isLt,he⟩
  have hn (i : Prefix n) :
      IsNilpotent (Ideal.Quotient.mk I (MvPowerSeries.X (inj hr i))) := by
    have hs : ∃ d : ℕ, MvPowerSeries.X (inj hr i) ^ d ∈ I := by
      rcases i with j|j
      · exact hx j
      · exact hy (Fin.castLE hr j) j.isLt
    obtain ⟨d,hd⟩ := hs
    exact ⟨d,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hd⟩
  obtain ⟨F,hF,heq⟩ := equations p hr
  have hnil := hb k (W n ⊕ Fin r) I (inj hr) F hF (inj_injective hr) hn heq
  let g := Ideal.Quotient.mkₐ k J
  let z : Prefix n → Source p := fun i => g (MvPowerSeries.X (inj hr i))
  have hz (i) : z i ^ b = 0 := by
    change Ideal.Quotient.mk J _ ^ b = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_pow]; exact hnil i)))
  let x j := g (Xw n r k j)
  let y i := g (Yj n r k i)
  have he : ∀ i, EqAt p x y i := fun i =>
    (eq_map p r g).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h) i i.isLt
  have hx' (j) : IsNilpotent (x j) := ⟨b, hz (Sum.inl j)⟩
  have hy' := nil_roots p hp x y he hx'
  obtain ⟨hgen,hfin⟩ := quot_nil J (by
    rintro (j|i)
    · exact hx' j
    · exact hy' i)
  let U := Algebra.adjoin k (Set.range z)
  obtain ⟨hU,hbound⟩ := bounded_adjoin (k := k) z b hz
  have hxU (j) : x j ∈ U := Algebra.subset_adjoin (Set.mem_range_self (Sum.inl j))
  have hyU (i : Fin r) (hi : i.val < ini n) : y i ∈ U :=
    Algebra.subset_adjoin (Set.mem_range_self (Sum.inr (⟨i.val,hi⟩ : Fin (ini n))))
  have hgen' : Algebra.adjoin k (Set.range (Sum.elim x y)) = ⊤ := by
    have e : Sum.elim x y =
        (fun i => Ideal.Quotient.mk J (MvPowerSeries.X i)) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact hgen
  exact ⟨hfin, (rank_control p hp hr x y he hgen' U hxU hyU).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbound) _)⟩

end Min59
end

theorem Conjectures.LanglandsBridges.MinusculeMovingTransverseLength : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n → ∃ C : ℕ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (r : ℕ), 54*n < r →
      let J := Fin r
      let full := fun (d : ℕ) (U : J → Fin d → k) =>
        ∀ s : Finset J, d ≤ s.card → ∀ v : Fin d → k,
          (∀ i ∈ s, (∑ j, U i j * v j) = 0) → v = 0
      let V := Fin (7*n) ⊕ Fin (8*n)
      let W := (Fin (9*n) ⊕ Fin (17*n)) ⊕ (Fin (23*n) ⊕ V)
      let A := MvPowerSeries (W ⊕ J) k
      let X : W ⊕ J → A := MvPowerSeries.X
      let c : k → A := MvPowerSeries.C
      let ev := fun {d : ℕ} (U : J → Fin d → k) (p : Fin d → W) (i : J) =>
        ∑ j, c (U i j) * X (Sum.inl (p j))
      ∀ (h dh : J → Fin (9*n) → k) (l dl : J → Fin (17*n) → k)
        (a da : J → Fin (23*n) → k) (u : J → Fin (7*n) → k)
        (v dv : J → Fin (8*n) → k) (B Z b : J → k),
        full (9*n) h → full (17*n) l → full (23*n) a → full (8*n) dv →
        (∀ i, B i ≠ 0) →
        (∀ i : J, i.val < 7*n →
          (∀ j, u i j = if j.val = i.val then 1 else 0) ∧ (∀ j, v i j = 0)) →
        let H := ev h (fun j => Sum.inl (Sum.inl j))
        let H' := ev dh (fun j => Sum.inl (Sum.inl j))
        let L := ev l (fun j => Sum.inl (Sum.inr j))
        let L' := ev dl (fun j => Sum.inl (Sum.inr j))
        let N := ev a (fun j => Sum.inr (Sum.inl j))
        let N' := ev da (fun j => Sum.inr (Sum.inl j))
        let R := fun i => ev u (fun j => Sum.inr (Sum.inr (Sum.inl j))) i +
          ev v (fun j => Sum.inr (Sum.inr (Sum.inr j))) i
        let R' := ev dv (fun j => Sum.inr (Sum.inr (Sum.inr j)))
        let Y := fun i : J => X (Sum.inr i)
        let Q := fun i => (Y i)^2 + R i
        let rel := fun (i : J) (f : A) =>
          (i.val < 7*n ∧ f = Y i) ∨
          f = L i + H i * Y i ∨
          f = L' i + H' i * Y i + H i * c (Z i) + c (B i) * Q i ∨
          f = N i + Q i * Y i ∨
          f = N' i + Q i * c (Z i) + R' i * Y i + c (B i * b i) * H i
        let I := fun s : ℕ => Ideal.span {f : A | ∃ i : J, i.val < s ∧ rel i f}
        let m := 54*n+1
        (∀ j : W, ∃ d : ℕ, X (Sum.inl j) ^ d ∈ I m) →
        (∀ i : J, i.val < m → ∃ d : ℕ, (Y i)^d ∈ I m) →
        let T := MvPolynomial J k
        let y : J → T := MvPolynomial.X
        let D := Ideal.span {f : T | ∃ i : J, f = y i ^ 2 ∨ (i.val < 7*n ∧ f = y i)}
        let s : ℕ := 2^(r-7*n)
        (∀ (P U : Type) [CommRing P] [CommRing U] [Algebra P U] [IsNoetherianRing U]
          (ρ : U →ₐ[P] P), (∀ x, ρ x = 0 → IsNilpotent x) → Module.Finite P U) ∧
        Module.Finite k (A ⧸ I r) ∧
        Module.finrank k (T ⧸ D) = s ∧
        s ≤ Module.finrank k (A ⧸ I r) ∧
        Module.finrank k (A ⧸ I r) ≤ s + C * (1+r)^(12*n) ∧
        ∃ f : (A ⧸ I r) →ₐ[k] (T ⧸ D), Function.Surjective f ∧
          (∀ i, f (Ideal.Quotient.mk (I r) (Y i)) = Ideal.Quotient.mk D (y i)) ∧
          (∀ j : W, f (Ideal.Quotient.mk (I r) (X (Sum.inl j))) = 0) ∧
          Module.finrank k ↥(LinearMap.ker f.toLinearMap) ≤ C * (1+r)^(12*n)) := by
  classical
  intro n _
  obtain ⟨C,hC⟩ := Min59.length_bound n
  refine ⟨C,?_⟩
  intro k _ _ _ r hr J full V W A X c ev h dh l dl a da u v dv B Z b hh hl ha hdv hB hf
    H H' L L' N N' R R' Y Q rel I m hx hy T y D s
  let p : Min59.Params n r k := ⟨h,dh,l,dl,a,da,u,v,dv,B,Z,b⟩
  have hp : Min59.Valid p := ⟨hh,hl,ha,hdv,hB,hf⟩
  obtain ⟨hfin,hbound⟩ := hC k r hr p hp hx hy
  obtain ⟨hfin',hdim⟩ := Min59.square_rank (k := k) r (7*n) (by omega)
  obtain ⟨f,hs,hfy,hfx⟩ := Min59.project p
  have hd : Module.finrank k (Min59.Target n r k) = 2^(r-7*n) := hdim
  have ht := f.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hd] at ht
  have lower : 2^(r-7*n) ≤ Module.finrank k (Min59.Source p) := by omega
  have upper : Module.finrank k ↥(LinearMap.ker f.toLinearMap) ≤ C * (1+r)^(12*n) := by omega
  exact ⟨Min59.retraction,hfin,hdim,lower,hbound,f,hs,hfy,hfx,upper⟩
