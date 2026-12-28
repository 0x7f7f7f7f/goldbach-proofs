import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Selection
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Sieve2
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Sieve3

-- Rational.Align.Lower
section

/-!
Counting the prime rows. The alphabet has 24 letters throughout. The
majorant for 26 edges controls the density, and a second majorant with
a smaller sieve level controls the relative count for a long span.
The two extra edges detect a small positive common difference.
-/

namespace Hqq17.Align.PrimeCount

open GreenTao Finset Filter Probe Transfer
open scoped Topology
noncomputable section

variable {r M N : ℕ}

private theorem cons_inj {T : Fin r → ℕ} (hi : Function.Injective T)
    {a : ℕ} (ha : ∀ i, T i ≠ a) :
    Function.Injective (show Fin (r+1) → ℕ from Fin.cons a T) := by
  intro i j
  have hb (i : Fin r) : a ≠ T i := Ne.symm (ha i)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Fin.cons_zero,Fin.cons_succ,ha,hb,hi.eq_iff]

private def extended (T : Fin r → ℕ) (M : ℕ) : Fin (r+2) → ℕ :=
  Fin.cons (M+1) (Fin.cons (M+2) T)

private def embedding (T : Fin r → ℕ) (hi : Function.Injective T)
    (ht : ∀ i, T i ≤ M) : Fin (r+2) ↪ Fin (M+3) where
  toFun j := ⟨extended T M j,by
    cases j using Fin.cases with
    | zero => simp [extended]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [extended]
      | succ i =>
        simp only [extended,Fin.cons_succ]
        have := ht i
        omega⟩
  inj' := by
    intro i j h
    have h' : Function.Injective (extended T M) := by
      apply cons_inj (cons_inj hi (a := M+2) (fun i => by have := ht i; omega))
      intro u
      cases u using Fin.cases with
      | zero => simp
      | succ v =>
        simp only [Fin.cons_succ]
        have := ht v
        omega
    exact h' (congrArg Fin.val h)

private def mask (r : ℕ) := univ.filter (fun i : Fin (r+2) => 2 ≤ i.val)

private def intervalTest [NeZero N] (r R U : ℕ) (y : ZMod N)
    (i : Fin (r+2)) (z : ZMod N) :=
  if i.val = 0 then Window.first R (z+y) else Window.second R U (z+y)

private theorem weighted_test [NeZero N] (T : Fin r → ℕ) (hi : Function.Injective T)
    (ht : ∀ i, T i ≤ M) (R U : ℕ) (f : ZMod N → ℝ) (y : ZMod N) :
    weighted (embedding T hi ht) (mask r) f (intervalTest r R U y) =
      Window.test T M R U f y := by
  unfold weighted Window.test
  apply congrArg (fun z : ℝ => z/(N : ℝ)^2)
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp [sites,embedding,extended,mask,intervalTest,score,Fin.cons_succ,Fin.cons_zero]

private theorem transfer_test [NeZero N] (T : Fin r → ℕ) (hi : Function.Injective T)
    (ht : ∀ i, T i ≤ M) (f g : ZMod N → ℝ) {γ : ℝ}
    (h : ∀ (e : Fin (r+2) ↪ Fin (M+3)) (A : Finset (Fin (r+2)))
      (u : Fin (r+2) → ZMod N → ℝ), (∀ i z, 0 ≤ u i z ∧ u i z ≤ 1) →
      |weighted e A f u - weighted e A g u| ≤ γ) (R U : ℕ) (y : ZMod N) :
    |Window.test T M R U f y - Window.test T M R U g y| ≤ γ := by
  rw [← weighted_test T hi ht,← weighted_test T hi ht]
  apply h
  intro i z
  unfold intervalTest
  split
  · exact Window.first_bounds _ _
  · exact Window.second_bounds _ _ _

private def enumerator : Index ≃ Fin 24 :=
  Fintype.equivFinOfCardEq (by simp [Index])

def points (s : Layout) : Fin 24 → ℕ := s.site ∘ enumerator.symm

theorem span_min (s : Layout) : 23 ≤ s.span := by
  have := s.gap
  have := s.pos
  unfold Layout.span
  omega

/-- The scale loss for the second majorant is allowed to depend on the
entire span. The constant in the lower bound is fixed first. -/
theorem transfer_rows {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ s : Layout, ∀ l : ℝ, 0 < l → l ≤ 1 →
    ∃ (η θ : ℝ) (N₀ : ℕ), 0 < η ∧ 0 < θ ∧
      ∀ {N : ℕ} [Fact N.Prime], N₀ ≤ N →
      ∀ ν μ f : ZMod N → ℝ, LinearForms 26 N ν η → LinearForms (s.span+3) N μ θ →
      (∀ x, 0 ≤ f x ∧ f x ≤ ν x) → (∀ x, l*f x ≤ μ x) → 4*δ ≤ avg N f →
      ∃ U : ℕ, 2*s.span*U ≤ N ∧ a*((N : ℝ)^2/s.span) ≤
        ∑ d ∈ Ico 1 U, total (points s) f (d : ZMod N) := by
  obtain ⟨a,ha,ht⟩ := Window.transfer (Fin 24) hδ
  refine ⟨a,ha,?_⟩
  intro s l hl hl'
  have hs := span_min s
  obtain ⟨γ,N₁,hγ,ht'⟩ := ht s.span (by omega)
  obtain ⟨η,θ,N₂,hη,hθ,hmodel⟩ := two_scales (r := 25) (by decide) hδ hl hl' hγ
  refine ⟨η,θ,max (s.span+3) (max N₁ N₂),hη,hθ,?_⟩
  intro N _ hN ν μ f hν hμ hf hlμ hm
  obtain ⟨g,hg,hg',h⟩ := hmodel (K := s.span+3) (by omega) (by omega) (by omega)
    ν μ f hν hμ hf hlμ hm
  have hi : Function.Injective (points s) := s.inj.comp enumerator.symm.injective
  exact ht' (by omega) (points s) f g (fun x => (hf x).1) hg hg'
    (transfer_test _ hi (fun i => s.le_span _) f g h)

/-- Support of the function to be modelled. These are inequalities on
the primes themselves, so there is no loss from rounding the endpoints. -/
def eligible (w c N n : ℕ) : Prop :=
  let W := wheel w
  let p := W*n + c % W
  W*N < 4*p ∧ 3*p ≤ W*N ∧ p.Prime ∧ p ≡ c [MOD 312*W]

def primeWeight (w c N : ℕ) [NeZero N] (G : ℝ) (x : ZMod N) : ℝ := by
  classical
  exact if eligible w c N x.val then G else 0

private def encode (w c : ℕ) [NeZero N] (z : ℕ × ZMod N) : ℕ × ℕ :=
  (wheel w*z.2.val + c % wheel w,wheel w*z.1)

private theorem encode_inj (w c : ℕ) [NeZero N] :
    Function.Injective (encode (N := N) w c) := by
  have hw : 0 < wheel w := wheel_pos _
  intro u v h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (Nat.eq_of_mul_eq_mul_left hw h2) ?_
  have hv : u.2.val = v.2.val :=
    Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel h1)
  rw [← ZMod.natCast_zmod_val u.2,hv,ZMod.natCast_zmod_val]

private theorem row_mem [NeZero N] (s : Layout) (w c d : ℕ) (x : ZMod N)
    (hd : 0 < d) (hd' : 2*s.span*d ≤ N)
    (h : ∀ i, eligible w c N (x + (s.site i : ZMod N)*(d : ZMod N)).val) :
    encode w c (d,x) ∈ rows s w c N := by
  have hw : 0 < wheel w := wheel_pos _
  have h₀ : eligible w c N x.val := by
    simpa [Layout.site] using h (0,11)
  have hx : 3*x.val ≤ N := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_left_comm]
    exact le_trans (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) h₀.2.1
  have hs (i : Index) : eligible w c N (x.val+s.site i*d) := by
    have hle := Nat.mul_le_mul_right d (s.le_span i)
    have hu : x.val + s.site i*d < N := by
      rw [mul_assoc] at hd'
      have hn := NeZero.pos N
      omega
    have he : x + (s.site i : ZMod N)*(d : ZMod N) = ((x.val+s.site i*d : ℕ) : ZMod N) := by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    simpa only [he,ZMod.val_cast_of_lt hu] using h i
  have he (i : Index) : s.row (wheel w*x.val + c % wheel w) (wheel w*d) i =
      wheel w*(x.val+s.site i*d) + c % wheel w := by
    unfold Layout.row
    ring
  have hend : s.site (1,0) = s.span := by simp [Layout.site,Layout.span,add_comm]
  have h₁ := (hs (1,0)).2.1
  rw [← he,Layout.row,hend] at h₁
  have h₂ := h₀.1
  have h₃ := h₀.2.1
  have hdN : d ≤ N := (Nat.le_mul_of_pos_left d
    (by have := span_min s; omega : 0 < 2*s.span)).trans hd'
  simp only [encode]
  refine mem_rows.mpr ⟨by omega,Nat.mul_pos hw hd,Nat.mul_le_mul_left _ hdN,
    dvd_mul_right _ _,h₂.le,h₁,?_⟩
  intro i
  rw [he]
  exact (hs i).2.2

theorem count_rows [NeZero N] (s : Layout) (w c U : ℕ)
    (hu : 2*s.span*U ≤ N) {G : ℝ} (hG : 0 ≤ G) :
    (∑ d ∈ Ico 1 U, total (points s) (primeWeight w c N G) (d : ZMod N)) ≤
      (rows s w c N).card * G^24 := by
  classical
  let F (z : ℕ × ZMod N) := score (points s) (primeWeight w c N G) z.2 (z.1 : ZMod N)
  let B := Ico 1 U ×ˢ (univ : Finset (ZMod N))
  let A := B.filter fun z => F z ≠ 0
  have hmem : A.image (encode w c) ⊆ rows s w c N := by
    intro r hr
    obtain ⟨⟨d,x⟩,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    obtain ⟨hd,hd'⟩ := mem_Ico.mp (mem_product.mp hz).1
    refine row_mem s w c d x hd ((Nat.mul_le_mul_left _ hd'.le).trans hu) ?_
    intro i
    by_contra he
    apply hn
    apply prod_eq_zero (mem_univ (enumerator i))
    simp [points,primeWeight,he]
  have hcard : A.card ≤ (rows s w c N).card := by
    rw [← card_image_of_injective A (encode_inj w c)]
    exact card_le_card hmem
  have hz : (∑ z ∈ B, F z) = ∑ z ∈ A, F z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hn
    by_contra he
    exact hn (mem_filter.mpr ⟨hz,he⟩)
  have hle (z : ℕ × ZMod N) : F z ≤ G^24 := by
    have hb (x : ZMod N) : 0 ≤ primeWeight w c N G x ∧ primeWeight w c N G x ≤ G := by
      unfold primeWeight
      split <;> simp [hG]
    calc
      _ ≤ ∏ _i : Fin 24, G := prod_le_prod₀ (fun _ _ => (hb _).1) (fun _ _ => (hb _).2)
      _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]
  calc
    _ = ∑ z ∈ B, F z := by rw [sum_product]; rfl
    _ = ∑ z ∈ A, F z := hz
    _ ≤ ∑ _z ∈ A, G^24 := sum_le_sum fun z _ => hle z
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hG _)

/- The fixed-progression estimate follows the Chebyshev argument of
HqqDenominatorGuard.RowsOfPrimes, with closer endpoints and an explicit
constant independent of the modulus. -/
private def primes (q c X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun p => p.Prime ∧ p ≡ c [MOD q]

private theorem interval {q c : ℕ} [NeZero q] (hc : c.Coprime q) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (100*q.totient) ≤
        ∑ p ∈ primes q c (X/3) \ primes q c (X/4), Real.log p := by
  let t : ℝ := (q.totient : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  have hlim := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb : ∀ᶠ n : ℕ in atTop,
      (9*t/10)*n ≤ ∑ p ∈ primes q c n, Real.log p ∧
      (∑ p ∈ primes q c n, Real.log p) ≤ (11*t/10)*n := by
    filter_upwards [hlim.eventually (Ioo_mem_nhds (by linarith : 9*t/10 < t)
      (by linarith : t < 11*t/10)),eventually_gt_atTop 0] with n hn h0
    simp only [Function.comp_apply,Nat.floor_natCast] at hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr h0
    exact ⟨((lt_div_iff₀ hn').mp hn.1).le,((div_lt_iff₀ hn').mp hn.2).le⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop (4*n+100)] with X hX
  have hl := (hn (X/3) (by omega)).1
  have hu := (hn (X/4) (by omega)).2
  have he : primes q c (X/4) ⊆ primes q c (X/3) :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl (by omega))
  have hs : (∑ p ∈ primes q c (X/3) \ primes q c (X/4), Real.log p) +
      (∑ p ∈ primes q c (X/4), Real.log p) = ∑ p ∈ primes q c (X/3), Real.log p :=
    sum_sdiff he
  have hb' : (X : ℝ) + 110 * (↑(X/4 : ℕ) : ℝ) ≤ 90 * (↑(X/3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : X + 110*(X/4) ≤ 90*(X/3))
  rw [show (X : ℝ)/(100*q.totient) = X*t/100 by unfold t; ring]
  linarith only [hl,hu,hs,mul_le_mul_of_nonneg_left hb' ht.le]

private theorem residue_bound (D W : ℕ) (hW : 0 < W) :
    (D*W).totient ≤ D * W.totient := by
  let A (n : ℕ) := (range n).filter fun a => a.Coprime n
  have ha (n : ℕ) : (A n).card = n.totient := by
    unfold A Nat.totient
    congr 1
    ext x
    simp only [mem_filter,Nat.coprime_comm]
  let F (z : ℕ × ℕ) := W*z.1+z.2
  have hh : Set.SurjOn F (↑(range D ×ˢ A W)) (↑(A (D*W))) := by
    intro p hp
    obtain ⟨hle,hcop⟩ := mem_filter.mp hp
    have hc := hcop.of_dvd_right (dvd_mul_left W D)
    have hi : p/W ∈ range D :=
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (mem_range.mp hle))
    have hj : p % W ∈ A W := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hW),?_⟩
      rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
      exact hc.symm.gcd_eq_one
    have hm : (p/W,p % W) ∈ range D ×ˢ A W := mem_product.mpr ⟨hi,hj⟩
    exact ⟨(p/W,p % W),hm,Nat.div_add_mod p W⟩
  simpa only [card_product,card_range,ha] using card_le_card_of_surjOn F hh

private def support (w c N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (eligible w c N)

private theorem prime_support (w c N : ℕ) :
    primes (312*wheel w) c (wheel w*N/3) \ primes (312*wheel w) c (wheel w*N/4) ⊆
      (support w c N).image (fun n => wheel w*n + c % wheel w) := by
  classical
  intro p hp
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hp
  obtain ⟨hp',hpr,he⟩ := mem_filter.mp hl
  obtain ⟨hpos,hhi⟩ := mem_Ioc.mp hp'
  have hlo : wheel w*N/4 < p := by
    by_contra! hn
    exact hu (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,hn⟩,hpr,he⟩)
  have hw := show 0 < wheel w from wheel_pos w
  have hd : p/wheel w < N :=
    (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; omega)
  have hm : wheel w*(p/wheel w) + c % wheel w = p := by
    have hh : p % wheel w = c % wheel w := he.of_dvd (dvd_mul_left _ _)
    rw [← hh,Nat.div_add_mod]
  refine mem_image.mpr ⟨p/wheel w,mem_filter.mpr ⟨mem_range.mpr hd,?_⟩,hm⟩
  simp only [eligible,hm]
  exact ⟨by omega,by omega,hpr,he⟩

private theorem support_density (w c : ℕ) (h : Class w c) :
    ∀ᶠ N : ℕ in atTop,
      (wheel w : ℝ)*N / (62400*(wheel w).totient) ≤
        ((support w c N).card : ℝ) * Real.log N := by
  let W := wheel w
  have hw : 0 < W := wheel_pos w
  let _ : NeZero (312*W) := ⟨by positivity⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp (interval h.cop)
  filter_upwards [eventually_ge_atTop (max n W)] with N hN
  have hwN : W ≤ N := le_trans (le_max_right _ _) hN
  have hl := hn (W*N) ((le_trans (le_max_left _ _) hN).trans (Nat.le_mul_of_pos_left N hw))
  let Q := primes (312*W) c (W*N/3) \ primes (312*W) c (W*N/4)
  have hq : Q.card ≤ (support w c N).card :=
    (card_le_card (prime_support w c N)).trans card_image_le
  have hsum : (∑ p ∈ Q, Real.log p) ≤ ((support w c N).card : ℝ) * (2*Real.log N) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hw.trans_le hwN)
    calc
      _ ≤ ∑ _p ∈ Q, 2*Real.log (N : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp0,hp3⟩ := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
        have hpN : p ≤ N^2 := le_trans (by omega : p ≤ W*N)
          (by rw [sq]; exact Nat.mul_le_mul_right _ hwN)
        have hh := Real.log_le_log (Nat.cast_pos.mpr hp0 : 0 < (p : ℝ))
          (Nat.cast_le.mpr hpN)
        simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using hh
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (by positivity)
  have ht : ((312*W).totient : ℝ) ≤ 312 * (W.totient : ℝ) := by
    exact_mod_cast residue_bound 312 W hw
  have ht0 : 0 < ((312*W).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by positivity))
  have ho : ((W*N : ℕ) : ℝ) / (100*(312*(W.totient : ℝ))) ≤
      ((support w c N).card : ℝ) * (2*Real.log N) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 100))).trans (hl.trans hsum)
  rw [Nat.cast_mul] at ho
  change (W : ℝ)*N / (62400*W.totient) ≤ _
  rw [show (W : ℝ)*N / (62400*W.totient) = (W : ℝ)*N / (100*(312*(W.totient : ℝ)))/2 by ring]
  linarith only [ho]

/- The following four sieve-level estimates are from the private
arithmetic lemmas of GreenTao.PrimeDensity, in the verified module. -/
private lemma gtExpo_ge_four (k : ℕ) (hk : 3 ≤ k) : 4 ≤ gtExpo k := by
  unfold gtExpo
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  nlinarith

private lemma one_le_gtR (k N : ℕ) (hN : 1 ≤ N) : 1 ≤ gtR k N := by
  unfold gtR
  refine Nat.le_floor ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hE : (0 : ℝ) ≤ (1 : ℝ) / (gtExpo k : ℝ) := by positivity
  exact_mod_cast Real.one_le_rpow hN1 hE

private lemma gtR_le_self (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N) : gtR k N ≤ N := by
  have hE4 : 4 ≤ gtExpo k := gtExpo_ge_four k hk
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : (1 : ℝ) / (gtExpo k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < gtExpo k by omega))]
    exact_mod_cast (show 1 ≤ gtExpo k by omega)
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hfl : ((gtR k N : ℕ) : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hrpow
  exact_mod_cast hfl

private lemma selbergG_lower (k w N X : ℕ) (hk : 3 ≤ k) (hNp : N.Prime) (hX4 : 4 ≤ X)
    (C_W : ℝ)
    (happrox : ∀ u : ℕ, 1 ≤ u →
      |selbergG (wheel w) u - (((wheel w).totient : ℝ) / (wheel w : ℝ)) * Real.log (u : ℝ)| ≤ C_W)
    (hNW : (X : ℝ) / (wheel w : ℝ) < (N : ℝ))
    (hlog1 : 2 * (Real.log (wheel w : ℝ) + (gtExpo k : ℝ) * Real.log 2) ≤ Real.log (X : ℝ))
    (hlog2 : 4 * (gtExpo k : ℝ) * C_W * ((wheel w : ℝ) / ((wheel w).totient : ℝ)) ≤ Real.log (X : ℝ)) :
    (((wheel w).totient : ℝ) / (wheel w : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤
      selbergG (wheel w) (gtR k N) := by
  have hW_pos : 0 < wheel w := wheel_pos w
  have hWR_pos : (0 : ℝ) < (wheel w : ℝ) := by exact_mod_cast hW_pos
  have hφ_pos : (0 : ℝ) < ((wheel w).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hW_pos
  have hE4 : 4 ≤ gtExpo k := gtExpo_ge_four k hk
  have hE_pos : (0 : ℝ) < (gtExpo k : ℝ) := by exact_mod_cast (show 0 < gtExpo k by omega)
  have hR1 : 1 ≤ gtR k N := one_le_gtR k N hNp.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have h2R : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ 2 * (gtR k N : ℝ) := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) < (gtR k N : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hR1R : (1 : ℝ) ≤ (gtR k N : ℝ) := by exact_mod_cast hR1
    linarith
  have hlogR1 : (1 / (gtExpo k : ℝ)) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (gtR k N : ℝ) := by
    have h1 := Real.log_le_log hrpow_pos h2R
    rw [Real.log_rpow hN_pos,
      Real.log_mul (by norm_num) (by exact_mod_cast (show gtR k N ≠ 0 by omega))] at h1
    linarith
  have hlogN_ge : Real.log (X : ℝ) - Real.log (wheel w : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (div_pos hX_pos hWR_pos) hNW.le
    rw [Real.log_div hX_pos.ne' hWR_pos.ne'] at h1
    exact h1
  have hlogR2 : (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤ Real.log (gtR k N : ℝ) := by
    have h1 : (1 / (gtExpo k : ℝ)) * (Real.log (X : ℝ) - Real.log (wheel w : ℝ)) ≤
        (1 / (gtExpo k : ℝ)) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
    have h2 : (1 / (2 * (gtExpo k : ℝ))) * (2 * (Real.log (wheel w : ℝ) +
        (gtExpo k : ℝ) * Real.log 2)) ≤ (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have hrew : (1 / (2 * (gtExpo k : ℝ))) * (2 * (Real.log (wheel w : ℝ) +
        (gtExpo k : ℝ) * Real.log 2)) =
        (1 / (gtExpo k : ℝ)) * Real.log (wheel w : ℝ) + Real.log 2 := by
      field_simp [hE_pos.ne']
    have hrew2 : (1 / (gtExpo k : ℝ)) * (Real.log (X : ℝ) - Real.log (wheel w : ℝ)) - Real.log 2 =
        (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) +
        ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) -
          ((1 / (gtExpo k : ℝ)) * Real.log (wheel w : ℝ) + Real.log 2)) := by
      field_simp [hE_pos.ne']
      ring
    linarith
  have hG_app := (abs_le.mp (happrox (gtR k N) hR1)).1
  have hphi_pos : (0 : ℝ) < ((wheel w).totient : ℝ) / (wheel w : ℝ) := div_pos hφ_pos hWR_pos
  have hG_main : (((wheel w).totient : ℝ) / (wheel w : ℝ)) *
      ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) - C_W ≤ selbergG (wheel w) (gtR k N) := by
    have hmul := mul_le_mul_of_nonneg_left hlogR2 hphi_pos.le
    linarith
  have hCW_le : C_W ≤ (((wheel w).totient : ℝ) / (wheel w : ℝ)) *
      (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) := by
    have hfac_pos : (0 : ℝ) < (((wheel w).totient : ℝ) / (wheel w : ℝ)) *
        (1 / (4 * (gtExpo k : ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog2 hfac_pos.le
    have hrew : (((wheel w).totient : ℝ) / (wheel w : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) *
        (4 * (gtExpo k : ℝ) * C_W * ((wheel w : ℝ) / ((wheel w).totient : ℝ))) = C_W := by
      field_simp [hE_pos.ne', hWR_pos.ne', hφ_pos.ne']
    linarith
  have hsplit : (((wheel w).totient : ℝ) / (wheel w : ℝ)) *
      ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) =
      2 * ((((wheel w).totient : ℝ) / (wheel w : ℝ)) *
        (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) := by
    field_simp [hE_pos.ne', hWR_pos.ne']
    ring
  linarith

def rate (k : ℕ) : ℝ := 1 / (4*(gtExpo k : ℝ))

def scale (w N : ℕ) : ℝ := ((wheel w).totient : ℝ)/(wheel w : ℝ)*Real.log N

theorem rate_bounds {k : ℕ} (h : 3 ≤ k) : 0 < rate k ∧ rate k ≤ 1 := by
  have h4 : (4 : ℝ) ≤ gtExpo k := by exact_mod_cast gtExpo_ge_four k h
  have hp : 0 < (gtExpo k : ℝ) := by linarith
  unfold rate
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem scale_pos (w : ℕ) (hN : 1 < N) : 0 < scale w N := by
  have hw : 0 < wheel w := wheel_pos w
  have ht := Nat.totient_pos.mpr hw
  have hl := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  unfold scale
  positivity

private theorem enough (k w : ℕ) (hk : 3 ≤ k) (hw : 5 ≤ wheel w) :
    ∀ᶠ N : ℕ in atTop, N.Prime →
      rate k * scale w N ≤ selbergG (wheel w) (gtR k N) := by
  obtain ⟨C,_,hC⟩ := TZPS.sqfHarmonic_approx (show 1 ≤ wheel w by omega)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 4,
    hlog.eventually_ge_atTop (2*(Real.log (wheel w) + (gtExpo k : ℝ)*Real.log 2)),
    hlog.eventually_ge_atTop (4*(gtExpo k : ℝ)*C*((wheel w : ℝ)/(wheel w).totient))]
    with N h4 h₁ h₂
  intro hp
  have hw' : (1 : ℝ) < wheel w := by exact_mod_cast (show 1 < wheel w by omega)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hp.pos
  have h := selbergG_lower k w N N hk hp h4 C hC (div_lt_self hN hw') h₁ h₂
  simpa only [rate,scale,mul_assoc,mul_comm,mul_left_comm] using h

private theorem majorize {k w c : ℕ} [NeZero N] (hk : 3 ≤ k) (hw : 5 ≤ wheel w)
    {G : ℝ} (hG : G ≤ selbergG (wheel w) (gtR k N)) (x : ZMod N) :
    primeWeight w c N G x ≤ Smooth.major k (wheel w) N (c % wheel w) x := by
  classical
  unfold primeWeight Smooth.major
  split
  next hx =>
    have hsmall := gtR_le_self k N hk (NeZero.pos N)
    have hW := Nat.mul_le_mul_right N hw
    have hpos := hx.1
    rw [selbergNu_of_prime _ _ _ _ hx.2.2.1 (by omega)]
    exact hG
  exact selbergNu_nonneg _ _ _ _

private theorem mass {w c : ℕ} [NeZero N] (G : ℝ) :
    avg N (primeWeight w c N G) = ((support w c N).card : ℝ)*G/N := by
  classical
  unfold avg primeWeight
  rw [sum_zmod_val_eq N (fun n => if eligible w c N n then G else 0),
    ← sum_filter,sum_const,nsmul_eq_mul]
  rfl

private theorem dense_weight {w c : ℕ} (hc : Class w c) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      4*(rate 26/249600) ≤ avg N (primeWeight w c N (rate 26*scale w N)) := by
  filter_upwards [support_density w c hc,eventually_gt_atTop 0] with N hN hp
  intro _
  have hw : 0 < wheel w := wheel_pos w
  have ht := Nat.totient_pos.mpr hw
  have hr := (rate_bounds (k := 26) (by decide)).1
  have hm : 0 < rate 26*((wheel w).totient : ℝ)/(wheel w : ℝ)/N := by positivity
  rw [mass]
  unfold scale
  convert mul_le_mul_of_nonneg_right hN hm.le using 1
  · field_simp
    ring
  · ring

private theorem both_forms (k : ℕ) (hk : 3 ≤ k) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ c, Class w c → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ [Fact N.Prime],
        let f := primeWeight w c N (rate 26*scale w N)
        ∃ ν μ : ZMod N → ℝ, LinearForms 26 N ν η ∧ LinearForms k N μ θ ∧
          (∀ x, 0 ≤ f x ∧ f x ≤ ν x) ∧ (∀ x, rate k * f x ≤ μ x) ∧
          4*(rate 26/249600) ≤ avg N f := by
  obtain ⟨w₁,h₁⟩ := Smooth.linear_forms wheel (fun _ _ hp => dvd_wheel hp.pos) 26 (by decide) η hη
  obtain ⟨w₂,h₂⟩ := Smooth.linear_forms wheel (fun _ _ hp => dvd_wheel hp.pos) k hk θ hθ
  refine ⟨max 5 (max w₁ w₂),?_⟩
  intro w hw c hc
  have hW : 5 ≤ wheel w := Nat.le_of_dvd (wheel_pos w)
    (dvd_wheel (by decide : 0 < 5) (by omega))
  obtain ⟨N₁,hν⟩ := h₁ w (by omega)
  obtain ⟨N₂,hμ⟩ := h₂ w (by omega)
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp (enough 26 w (by decide) hW)
  obtain ⟨N₄,h₄⟩ := eventually_atTop.mp (enough k w hk hW)
  obtain ⟨N₅,h₅⟩ := eventually_atTop.mp (dense_weight hc)
  refine ⟨N₁+N₂+N₃+N₄+N₅,?_⟩
  intro N hN _ f
  have hp : N.Prime := Fact.out
  have hb := Nat.mod_lt c (show 0 < wheel w by omega)
  have hcop : (c % wheel w).Coprime (wheel w) := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact (hc.cop.of_dvd_right (dvd_mul_left (wheel w) 312)).symm.gcd_eq_one
  have hpos := scale_pos w hp.one_lt
  obtain ⟨hr,hr'⟩ := rate_bounds (k := 26) (by decide)
  refine ⟨_,_,hν N hp (by omega) _ hb hcop,hμ N hp (by omega) _ hb hcop,?_,?_,h₅ N (by omega)⟩
  · intro x
    refine ⟨?_,majorize (by decide : 3 ≤ 26) hW (h₃ N (by omega) hp) x⟩
    unfold f primeWeight
    split <;> positivity
  intro x
  have he : rate k * f x = primeWeight w c N (rate k*(rate 26*scale w N)) x := by
    unfold f primeWeight
    split <;> simp
  rw [he]
  apply majorize hk hW
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpos.le hr')
    (rate_bounds hk).1.le) (h₄ N (by omega) hp)

private theorem unscale (s : Layout) (w c N : ℕ) (hp : N.Prime) (a : ℝ)
    (h : a * ((N : ℝ)^2/s.span) ≤ (rows s w c N).card * (rate 26*scale w N)^24) :
    a * normal s w N ≤ (rows s w c N).card := by
  have hr := (rate_bounds (k := 26) (by decide)).2
  have hpos := scale_pos w hp.one_lt
  have hle : rate 26 * scale w N ≤ scale w N := mul_le_of_le_one_left hpos.le hr
  have hw : 0 < wheel w := wheel_pos w
  have ht := Nat.totient_pos.mpr hw
  have hl := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hp.one_lt)
  have hn : normal s w N * scale w N^24 = (N : ℝ)^2/s.span := by
    unfold normal scale
    rw [mul_assoc,← mul_pow]
    rw [show (wheel w : ℝ)/(wheel w).totient/Real.log N *
        (((wheel w).totient : ℝ)/wheel w*Real.log N) = 1 by field_simp,one_pow,mul_one]
  apply le_of_mul_le_mul_right _ (pow_pos hpos 24)
  rw [mul_assoc,hn]
  have h0 : 0 ≤ rate 26*scale w N := (mul_pos (rate_bounds (by decide)).1 hpos).le
  exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 24) (Nat.cast_nonneg _))

theorem lower_bound : LowerBound := by
  have hrate := (rate_bounds (k := 26) (by decide)).1
  obtain ⟨a,ha,ht⟩ := transfer_rows (δ := rate 26/249600) (by positivity)
  refine ⟨a,ha,?_⟩
  intro s
  have hs := span_min s
  have hk : 3 ≤ s.span+3 := by omega
  obtain ⟨hl,hu⟩ := rate_bounds hk
  obtain ⟨η,θ,N₁,hη,hθ,h⟩ := ht s _ hl hu
  obtain ⟨w₀,hw⟩ := both_forms _ hk hη hθ
  refine ⟨w₀,?_⟩
  intro w hw' c hc
  obtain ⟨N₂,hN⟩ := hw w hw' c hc
  refine ⟨max N₁ N₂,?_⟩
  intro N hn hp
  let _ : Fact N.Prime := ⟨hp⟩
  obtain ⟨ν,μ,hν,hμ,hf,hf',hm⟩ := hN N (by omega)
  obtain ⟨U,hU,hc'⟩ := h (by omega) ν μ _ hν hμ hf hf' hm
  exact unscale s w c N hp a (hc'.trans
    (count_rows s w c U hU (mul_pos hrate (scale_pos w hp.one_lt)).le))

end
end Hqq17.Align.PrimeCount

end

-- Rational.Align.Upper
section

/-!
Summing the conflict estimates for the integer layouts. First fix the
two cutoffs uniformly in the layout. Only then choose w and the size of
the box. The classification of events is that of Align.Conflict.
-/

namespace Hqq17.Align.Sift

open Finset Probe Filter
open scoped Classical
noncomputable section

private def smallSet (T : ℕ) := (Ioc 2 T).filter Nat.Prime
private def middleSet (T Y : ℕ) := (Ioc T Y).filter Nat.Prime

private def pairsOfSites := (univ : Finset (Index × Index)).filter fun z => z.1 ≠ z.2

private def atPower (s : Layout) (w c N T : ℕ) (i : Index) (p : ℕ) :=
  (rows s w c N).filter fun z => Hit (p^(2*(2*T))) (s.row z.1 z.2 i)

private def atPrime (s : Layout) (w c N : ℕ) (i j : Index) (q : ℕ) :=
  (rows s w c N).filter (clash s i j q)

private def lastPart (s : Layout) (w c N Y : ℕ) (i j : Index) :=
  (rows s w c N).filter fun z => ∃ q : ℕ, q.Prime ∧ Y < q ∧ clash s i j q z

private def event (s : Layout) (w c N T Y : ℕ) (ij : Index × Index) :=
  (smallSet T).biUnion (atPower s w c N T ij.1) ∪
    (middleSet T Y).biUnion (atPrime s w c N ij.1 ij.2) ∪
    lastPart s w c N Y ij.1 ij.2

variable {s : Layout} {w c N R T Y : ℕ}

private theorem cover_events :
    badRows T (2*(2*T)) s w c N ⊆ pairsOfSites.biUnion (event s w c N T Y) := by
  intro z hz
  obtain ⟨hz,q,hq,h₂,hh⟩ := mem_filter.mp hz
  rcases hh with ⟨hqt,i,hi⟩ | ⟨ht,h⟩
  · obtain ⟨j,hj⟩ := exists_ne i
    exact mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj.symm⟩,
      mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₂,hqt⟩,hq⟩,mem_filter.mpr ⟨hz,hi⟩⟩))⟩
  have he : ∃ i j, i ≠ j ∧ clash s i j q z := by
    rcases h with ⟨i,hi⟩ | ⟨i,j,hij,hi,hj⟩
    · obtain ⟨j,hj⟩ := exists_ne i
      exact ⟨i,j,hj.symm,Or.inl hi⟩
    exact ⟨i,j,hij,Or.inr ⟨hi,hj⟩⟩
  obtain ⟨i,j,hij,he⟩ := he
  refine mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,?_⟩
  rcases le_or_gt q Y with hl | hl
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,hl⟩,hq⟩,mem_filter.mpr ⟨hz,he⟩⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨hz,q,hq,hl,he⟩)

private theorem small_count (T : ℕ) : (smallSet T).card ≤ T := by
  apply (card_le_card (filter_subset _ _)).trans
  rw [Nat.card_Ioc]
  omega

private theorem uniform_power {p : ℕ} (hp : 2 < p) (ht : 0 < T) :
    8/(p : ℝ)^(2*T) ≤ 8/(T : ℝ)^2 := by
  have h : T^2 ≤ p^(2*T) := by
    rw [mul_comm 2 T,pow_mul]
    exact Nat.pow_le_pow_left
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.le _)) _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h)

private theorem sum_small {i j : Index} {C : ℝ} (h : Scale s w N Y R)
    (hc : Class w c) (hij : i ≠ j) (hC : BoxEstimate C Y) (hC' : 0 < C)
    (ht : 312 ≤ T) (hw : T^(2*(2*T)) ≤ w) :
    (((smallSet T).biUnion (atPower s w c N T i)).card : ℝ) ≤
      (constant C*(8/(T : ℝ)))*normal s w N := by
  have hp := normal_pos s w h.size
  have hcu := constant_pos hC'
  have hn : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb (p) (hpm : p ∈ smallSet T) :
      ((atPower s w c N T i p).card : ℝ) ≤ constant C*(8/(T : ℝ)^2)*normal s w N := by
    obtain ⟨hm,hp'⟩ := mem_filter.mp hpm
    obtain ⟨hp2,hpt⟩ := mem_Ioc.mp hm
    apply le_trans (power_bound h hc hij hC hC' hp' hp2
      (by omega : 0 < 2*T) ((Nat.pow_le_pow_left hpt _).trans hw)
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (uniform_power hp2 (by omega)) hcu.le) hp.le
  apply (union_bound _ hb).trans
  calc
    _ ≤ (T : ℝ)*(constant C*(8/(T : ℝ)^2)*normal s w N) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_count T)) (by positivity)
    _ = _ := by field_simp

private theorem sum_middle {i j : Index} {C : ℝ} (h : Scale s w N Y R)
    (hc : Class w c) (hij : i ≠ j) (hC : BoxEstimate C Y) (hC' : 0 < C)
    (ht : 312 ≤ T) :
    (((middleSet T Y).biUnion (atPrime s w c N i j)).card : ℝ) ≤
      (constant C*(128/(T : ℝ)))*normal s w N := by
  have hp := normal_pos s w h.size
  have hcu := constant_pos hC'
  have hb (q) (hqm : q ∈ middleSet T Y) :
      ((atPrime s w c N i j q).card : ℝ) ≤
        (constant C*64*normal s w N)*(1/((q : ℝ)-1)^2) := by
    obtain ⟨hm,hp'⟩ := mem_filter.mp hqm
    obtain ⟨hqt,hqy⟩ := mem_Ioc.mp hm
    have hq : 1 < (q : ℝ) := by exact_mod_cast hp'.one_lt
    have hu : (1 : ℝ)/(q : ℝ)^2 ≤ 1/((q : ℝ)-1)^2 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (sub_pos.mpr hq) _)
        (pow_le_pow_left₀ (sub_pos.mpr hq).le (by linarith) _)
    apply le_trans (clash_bound h hc hij hC hC' hp' (ht.trans_lt hqt) hqy
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2))
    rw [show constant C*(64/(q : ℝ)^2)*normal s w N =
      (constant C*64*normal s w N)*(1/(q : ℝ)^2) by ring]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  calc
    _ ≤ ↑(∑ q ∈ middleSet T Y, (atPrime s w c N i j q).card) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ q ∈ middleSet T Y, (constant C*64*normal s w N)*(1/((q : ℝ)-1)^2) := by
      rw [Nat.cast_sum]
      exact sum_le_sum hb
    _ ≤ _ := by
      rw [← mul_sum]
      have hu := TZPS.sum_inv_prime_sub_one_sq_le T Y (by omega)
      exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ constant C*64*normal s w N)).trans_eq
        (by ring)

private theorem sum_event {C ε : ℝ} (h : Scale s w N Y R)
    (hc : Class w c) (hC : BoxEstimate C Y) (hC' : 0 < C)
    (ht : 312 ≤ T) (hw : T^(2*(2*T)) ≤ w) (hε : 136*constant C/T ≤ ε)
    (htail : 524288*(R : ℝ)^4/Y ≤ ε*normal s w N)
    (z : Index × Index) (hz : z ∈ pairsOfSites) :
    ((event s w c N T Y z).card : ℝ) ≤ 2*ε*normal s w N := by
  have hij : z.1 ≠ z.2 := (mem_filter.mp hz).2
  have h₁ := sum_small h hc hij hC hC' ht hw
  have h₂ := sum_middle h hc hij hC hC' ht
  obtain ⟨A,he,ha⟩ := large_clash h hc hij (B := lastPart s w c N Y z.1 z.2)
    (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2)
  have h₃ : ((lastPart s w c N Y z.1 z.2).card : ℝ) ≤ ε*normal s w N := by
    rw [he]
    exact (tail_count h ha).trans htail
  have hu (X Z : Finset (ℕ × ℕ)) : ((X ∪ Z).card : ℝ) ≤ (X.card : ℝ) + Z.card :=
    by exact_mod_cast card_union_le X Z
  unfold event
  apply (hu _ _).trans
  apply (add_le_add ((hu _ _).trans (add_le_add h₁ h₂)) h₃).trans
  have hh := mul_le_mul_of_nonneg_right hε (normal_pos s w h.size).le
  rw [show constant C*(8/(T : ℝ))*normal s w N + constant C*(128/(T : ℝ))*normal s w N =
    136*constant C/T*normal s w N by ring]
  exact (add_le_add hh (le_refl (ε*normal s w N))).trans_eq (by ring)

theorem upper_bound : UpperBound := by
  obtain ⟨C,hC,hbox⟩ := box_estimates
  intro a ha
  let ε := a/2000
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (136*constant C/ε)
  let T := k+312
  have ht : 312 ≤ T := by unfold T; omega
  have hε : 136*constant C/(T : ℝ) ≤ ε := by
    have hle : (k : ℝ) ≤ T := Nat.cast_le.mpr (by unfold T; omega)
    have htt : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    rw [div_le_iff₀ htt,mul_comm ε]
    exact (div_le_iff₀ he).mp (hk.le.trans hle)
  refine ⟨T,2*(2*T),by omega,?_⟩
  intro s
  refine ⟨max s.span (max 256 (T^(2*(2*T)))),?_⟩
  intro w hw c hc
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hbox.and (tail_small s w he))
  obtain ⟨N₀,hN⟩ := large_scale s (by omega : 256 ≤ w) (by omega) B
  refine ⟨N₀,?_⟩
  intro N hn _
  obtain ⟨Y,R,hY,hs⟩ := hN N hn
  obtain ⟨h₁,h₂⟩ := hB Y hY
  have hb := sum_event hs hc h₁ hC ht (by omega) hε (h₂ N R hs)
  have hpair : pairsOfSites.card ≤ 576 := by
    apply (card_le_card (filter_subset _ _)).trans
    simp [Index]
  have hp := normal_pos s w hs.size
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (cover_events (Y := Y)))) ?_
  apply lt_of_le_of_lt (union_bound _ hb)
  calc
    _ ≤ 576 * (2*ε*normal s w N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hpair) (by positivity)
    _ < _ := by unfold ε; linarith only [mul_pos ha hp]

end
end Hqq17.Align.Sift

namespace Hqq17.Align

/-- The same constant works for every gap, denominator multiple, prime
residue modulus and threshold. The orientation is the one in oriented. -/
theorem grid_selection : GridSelection :=
  selection_of_bounds PrimeCount.lower_bound Sift.upper_bound

end Hqq17.Align

end
