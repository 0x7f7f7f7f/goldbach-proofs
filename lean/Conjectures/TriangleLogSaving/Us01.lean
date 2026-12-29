import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.SieveMethods.LargeSieve

-- Use the arithmetic and primitive character large sieve inequalities of the verified Lixiang module.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}

def rough (n x : ℕ) :=
  ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x

def sample (N : ℕ) := (Finset.range N).filter fun q =>
  N < 2*q ∧ 4*q ≤ 3*N ∧ Nat.Prime q ∧ rough N (N-q)

def residues (N p : ℕ) : Finset ℕ := {N % p,0}

def fa (N p : ℕ) : ℝ := if p ∣ N then 0 else p / ((p:ℝ) - 1)^2
def fb (p : ℕ) : ℝ := ((p:ℝ) - 1)⁻¹

lemma fpos (N p : ℕ) : 0 ≤ fa N p := by unfold fa; split <;> positivity
lemma gpos (hp : p.Prime) : 0 ≤ fb p := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact inv_nonneg.mpr (by linarith)

lemma resCard (he : Even N) (hp : p.Prime) :
    (residues N p).card < p ∧
    fa N p + fb p ≤ ((residues N p).card : ℝ) / ((p:ℝ) - (residues N p).card) := by
  unfold residues fa fb
  split
  · rename_i h
    simp only [Nat.mod_eq_zero_of_dvd h,insert_eq_of_mem (mem_singleton_self _),card_singleton,
      Nat.cast_one,one_div,zero_add,le_refl,and_true]
    exact hp.one_lt
  · rename_i h
    have hp3 : 2 < p := lt_of_le_of_ne hp.two_le
      (by rintro rfl; exact h (even_iff_two_dvd.mp he))
    have hx : (2:ℝ) < p := by exact_mod_cast hp3
    have hz : N % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
    rw [card_insert_of_notMem (by simpa using hz),card_singleton]
    refine ⟨hp3,?_⟩
    norm_num
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    field_simp
    linarith

lemma prodF (ha : 1 ≤ a) (hs : Squarefree a) (hc : a.Coprime N) :
    (∏ p ∈ a.primeFactors, fa N p) = (a:ℝ) / (a.totient:ℝ)^2 := by
  rw [totient_squarefree_eq_prod ha hs,Nat.cast_prod, ← Finset.prod_pow]
  conv_rhs => lhs; rw [← Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn : ¬ p ∣ N := (hpp.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)))
  rw [fa,ite_eq_right hpn,Nat.cast_sub hpp.one_le,Nat.cast_one]

lemma prodG (ha : 1 ≤ a) (hs : Squarefree a) :
    (∏ p ∈ a.primeFactors, fb p) = (a.totient:ℝ)⁻¹ := by
  rw [totient_squarefree_eq_prod ha hs,Nat.cast_prod, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [fb,Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]

end ArcSieve
end

-- Assign coprime squarefree factors to the two forbidden residues. The extra factor a over phi of a offsets the cost of excluding its primes from b.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}

lemma injectSum {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β)
    (u : α → ℝ) (v : β → ℝ) (hi : Set.InjOn f s) (hm : ∀ x ∈ s, f x ∈ t)
    (hv : ∀ y ∈ t, 0 ≤ v y) (he : ∀ x ∈ s, u x ≤ v (f x)) :
    ∑ x ∈ s, u x ≤ ∑ y ∈ t, v y := by
  calc
    _ ≤ ∑ x ∈ s, v (f x) := sum_le_sum he
    _ = ∑ y ∈ s.image f, v y := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun y hy _ => hv y hy)

def goodDiv (D N : ℕ) := (Icc 1 D).filter (fun a => Squarefree a ∧ a.Coprime N)

lemma gd : a ∈ goodDiv D N ↔ (1 ≤ a ∧ a ≤ D) ∧ Squarefree a ∧ a.Coprime N := by
  simp only [goodDiv, mem_filter,mem_Icc]

lemma smaller (he : Even N) (D : ℕ) :
    (∑ a ∈ goodDiv D N, ∑ b ∈ goodDiv D a,
       (a:ℝ) / (a.totient:ℝ)^2 * (b.totient:ℝ)⁻¹) ≤ sieveWeightSum (residues N) (D^2) := by
  let S := (goodDiv D N).sigma (goodDiv D)
  let T := ((Icc 1 (D^2)).filter Squarefree).sigma (fun q => q.primeFactors.powerset)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) := fun x => ⟨x.1*x.2,x.1.primeFactors⟩
  let u : (Σ _ : ℕ, ℕ) → ℝ := fun x => (x.1:ℝ)/(x.1.totient:ℝ)^2 * (x.2.totient:ℝ)⁻¹
  let v : (Σ _ : ℕ, Finset ℕ) → ℝ :=
    fun y => (∏ p ∈ y.2, fa N p) * ∏ p ∈ y.1.primeFactors \ y.2, fb p
  have hi : Set.InjOn f ↑S := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy eq
    have ha := gd.mp (mem_sigma.mp hx).1
    have hc := gd.mp (mem_sigma.mp hy).1
    dsimp only at ha hc
    have hac : a.primeFactors = c.primeFactors := congrArg (fun t => t.2) eq
    have e : a = c := by
      rw [← Nat.prod_primeFactors_of_squarefree ha.2.1,hac,
        Nat.prod_primeFactors_of_squarefree hc.2.1]
    subst c
    have e' := Nat.eq_of_mul_eq_mul_left ha.1.1 (show a*b=a*d from congrArg Sigma.fst eq)
    subst d; rfl
  have hm : ∀ x ∈ S, f x ∈ T := by
    rintro ⟨a,b⟩ hx
    obtain ⟨⟨ha,ha'⟩,hs,_⟩ := gd.mp (mem_sigma.mp hx).1
    obtain ⟨⟨hb,hb'⟩,ht,hc⟩ := gd.mp (mem_sigma.mp hx).2
    change (⟨a*b,a.primeFactors⟩ : Σ _ : ℕ, Finset ℕ) ∈ T
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hb,?_
      ⟩,(Nat.squarefree_mul hc.symm).mpr ⟨hs,ht⟩⟩,mem_powerset.mpr ?_⟩
    · rw [sq]; exact Nat.mul_le_mul ha' hb'
    · change a.primeFactors ⊆ (a*b).primeFactors
      rw [Nat.primeFactors_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)]
      exact subset_union_left
  have hv : ∀ y ∈ T, 0 ≤ v y := by
    rintro ⟨q,t⟩ _
    exact mul_nonneg (prod_nonneg fun p _ => fpos N p)
      (prod_nonneg fun p hp => gpos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
  have hu : ∀ x ∈ S, u x ≤ v (f x) := by
    rintro ⟨a,b⟩ hx
    obtain ⟨⟨ha,_⟩,hs,hc⟩ := gd.mp (mem_sigma.mp hx).1
    obtain ⟨⟨hb,_⟩,ht,hd⟩ := gd.mp (mem_sigma.mp hx).2
    have hi' : (a*b).primeFactors \ a.primeFactors = b.primeFactors := by
      rw [Nat.primeFactors_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)]
      ext p
      simp only [Finset.mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,disjoint_left.mp hd.disjoint_primeFactors h⟩⟩
    dsimp [u,v,f]
    rw [hi',prodF ha hs hc,prodG hb ht]
  have h := injectSum S T f u v hi hm hv hu
  unfold S T at h
  rw [sum_sigma,sum_sigma] at h
  apply h.trans
  apply sum_le_sum
  intro q _
  change (∑ t ∈ q.primeFactors.powerset, (∏ p ∈ t, fa N p) *
    ∏ p ∈ q.primeFactors \ t, fb p) ≤ _
  rw [← prod_add]
  exact prod_le_prod₀ (fun p hp => add_nonneg (fpos N p) (gpos (Nat.prime_of_mem_primeFactors hp)))
    (fun p hp => (resCard he (Nat.prime_of_mem_primeFactors hp)).2)
end ArcSieve
end

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}

def rat (N : ℕ) : ℝ := (N : ℝ) / N.totient

lemma rat_pos (hn : 1 ≤ N) : 0 < rat N :=
  div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn))

lemma coprime_sum (hn : 1 ≤ N) (D : ℕ) :
    Real.log ((D:ℝ)+1) ≤ rat N * ∑ b ∈ goodDiv D N, (b.totient:ℝ)⁻¹ := by
  have h := sum_squarefree_inv_totient_ge_log_succ (D:ℝ)
  rw [Nat.floor_natCast] at h
  exact h.trans (sum_squarefree_coprime_inv_totient_ge N D hn)

lemma lower (hn : 1 ≤ N) (he : Even N) (D : ℕ) :
    Real.log ((D:ℝ)+1)^2 ≤ rat N * sieveWeightSum (residues N) (D^2) := by
  let L := Real.log ((D:ℝ)+1)
  have hL : 0 ≤ L := Real.log_nonneg (by simp)
  calc
    _ ≤ L * (rat N * ∑ b ∈ goodDiv D N, (b.totient:ℝ)⁻¹) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (coprime_sum hn D) hL
    _ = rat N * (∑ b ∈ goodDiv D N, L * (b.totient:ℝ)⁻¹) := by
      rw [← Finset.mul_sum,mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (rat_pos hn).le
      apply le_trans _ (smaller he D)
      apply sum_le_sum
      intro a ha
      have ha1 := (gd.mp ha).1.1
      have ht : 0 < (a.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha1)
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_right (coprime_sum ha1 D) (inv_pos.mpr ht).le
      apply h.trans
      unfold rat
      exact le_of_eq (by ring)

lemma getD (hn : 1 ≤ N) : ∃ D : ℕ, 1 ≤ D ∧ D^6 ≤ N ∧ N < (D+1)^6 := by
  have ex : ∃ d : ℕ, N < (d+1)^6 :=
    ⟨N,lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_self_pow (by decide) _)⟩
  let D := Nat.find ex
  have hD : N < (D+1)^6 := Nat.find_spec ex
  have hd : D ≠ 0 := by
    intro h
    rw [h,zero_add,one_pow] at hD
    omega
  refine ⟨D,Nat.one_le_iff_ne_zero.mpr hd,?_,hD⟩
  have hm : ¬ N < (D-1+1)^6 := Nat.find_min ex (show D-1 < D by omega)
  rw [Nat.sub_add_cancel (by omega)] at hm
  exact le_of_not_gt hm

lemma avoided (hd : D^6 ≤ N) (hp : p.Prime) (hpD : p ≤ D^2)
    (hq : q ∈ sample N) : q % p ∉ residues N p := by
  obtain ⟨hqn,hq',_,hqpr,hrough⟩ := mem_filter.mp hq
  have hlt := mem_range.mp hqn
  have hp3 := (Nat.pow_le_pow_left hpD 3).trans (show (D^2)^3 ≤ N by rw [← pow_mul];exact hd)
  have hp2 := hp.two_le
  have hpn : 2*p ≤ N := le_trans (by nlinarith [Nat.mul_le_mul_left p (show 2 ≤ p^2 by nlinarith)]) hp3
  have hpn' : p ≤ N := by omega
  have hq0 : q % p ≠ 0 := by
    intro h
    have ha := (Nat.dvd_prime hqpr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hqn' : q % p ≠ N % p := by
    intro h
    have hu : Nat.ModEq p q N := h
    exact hrough p (mem_Icc.mpr ⟨hp2,hpn'⟩) hp hp3
      ((Nat.modEq_iff_dvd' hlt.le).mp hu)
  simpa only [residues,mem_insert,mem_singleton,not_or] using And.intro hqn' hq0
end ArcSieve
end

-- The sieve level is D squared, where D is the integer sixth root of N.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}

def scale (N : ℕ) := (N : ℝ) / (Real.log N)^2

lemma log_pos (hn : 8 ≤ N) : 0 < Real.log (N:ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < N by omega))

lemma scale_pos (hn : 8 ≤ N) : 0 < scale N := by
  have := log_pos hn
  unfold scale
  positivity

lemma sample_bound (hn : 8 ≤ N) (he : Even N) :
    ((sample N).card:ℝ) ≤ 72 * rat N * scale N := by
  have hn1 : 1 ≤ N := by omega
  obtain ⟨D,hD,hd,hu⟩ := getD hn1
  have h0 := rat_pos hn1
  have hlog := log_pos hn
  have hsub : sample N ⊆ Ioc 0 (0+N) := by
    intro q hq
    have h := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨h.2.2.2.1.pos,by simpa only [zero_add] using (mem_range.mp h.1).le⟩
  have hD' : 1 ≤ D^2 := one_le_pow₀ hD
  have hΩ : ∀ p, Nat.Prime p → p ≤ D^2 →
      residues N p ⊆ range p ∧ (residues N p).card < p := by
    intro p hp _
    exact ⟨by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_range.mpr (Nat.mod_lt _ hp.pos)
      · rw [mem_singleton.mp hx]; exact mem_range.mpr hp.pos, (resCard he hp).1⟩
  have hb := arithmetic_large_sieve_sifted_card (residues N) (sample N) 0 hn1 hD' hsub hΩ
    (fun _ hp hpD _ hq => avoided hd hp hpD hq)
  have hG := one_le_sieveWeightSum hD' (fun p hp hpD => (hΩ p hp hpD).2.le)
  have hMG := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hG)).mp hb
  have h4 : ((D^2:ℕ):ℝ)^2 ≤ N := by
    exact_mod_cast (show (D^2)^2 ≤ N by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hD (by decide : 2*2 ≤ 6)).trans hd)
  have hl : Real.log (N:ℝ) ≤ 6 * Real.log ((D:ℝ)+1) := by
    have h := Real.log_le_log (show (0:ℝ)<N by positivity)
      (show (N:ℝ) ≤ ((D:ℝ)+1)^6 by exact_mod_cast hu.le)
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hl2 : Real.log (N:ℝ)^2 ≤ 36 * (rat N * sieveWeightSum (residues N) (D^2)) := by
    nlinarith [lower hn1 he D, pow_le_pow_left₀ hlog.le hl 2]
  rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((sample N).card:ℝ) * _ := mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = 36 * rat N * (((sample N).card:ℝ) * sieveWeightSum (residues N) (D^2)) := by ring
    _ ≤ 36 * rat N * (2*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring
end ArcSieve
end

-- Positive powers of a character need only be considered strictly below its order.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}

abbrev Pair := Σ l : ℕ, ZMod l → ℂ
abbrev CP := Σ l : ℕ, DirichletCharacter ℂ l

def allowed (N : ℕ) (e : Pair) :=
  let l := e.1
  let χ := e.2
  N < l ∧ l < 2*N ∧ Nat.Prime l ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
  (∀ x y, χ (x*y) = χ x * χ y) ∧ (∀ x, x ≠ 0 → ‖χ x‖ = 1) ∧
  (∃ x, x ≠ 0 ∧ χ x ≠ 1)

def char (e : Pair) : DirichletCharacter ℂ e.1 :=
  if h : ∃ χ : DirichletCharacter ℂ e.1, ∀ x, χ x = e.2 x then h.choose else 1

def val (e : Pair) (q : ℕ) := e.2 (q : ZMod e.1)
def period (e : Pair) := orderOf (char e)
def liftPair (h : ℕ) (e : Pair) : CP := ⟨e.1, char e ^ h⟩

lemma charVal {e : Pair} (he : allowed N e) (x : ZMod e.1) : char e x = e.2 x := by
  have : Fact e.1.Prime := ⟨he.2.2.1⟩
  have hex : ∃ χ : DirichletCharacter ℂ e.1, ∀ y, χ y = e.2 y := by
    obtain ⟨h0,h1,hm,_⟩ := he.2.2.2
    exact ⟨⟨{toFun:=e.2,map_one':=h1,map_mul':=hm},by
      intro y hy
      have heq : y=0 := by simpa using hy
      rw [heq];exact h0⟩,fun _ => rfl⟩
  rw [char,dite_eq_left hex]
  exact hex.choose_spec x

lemma periodBound {e : Pair} (he : allowed N e) :
    0 < period e ∧ period e ≤ 2*N := by
  have : Fact e.1.Prime := ⟨he.2.2.1⟩
  refine ⟨orderOf_pos _,?_⟩
  have hc : Nat.card (DirichletCharacter ℂ e.1) = e.1.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ e.1
  exact orderOf_le_card.trans (hc.le.trans ((Nat.totient_le _).trans he.2.1.le))

lemma valRoot {e : Pair} (he : allowed N e) (hq : q ∈ sample N) :
    val e q ^ period e = 1 := by
  have : Fact e.1.Prime := ⟨he.2.2.1⟩
  have hq0 := (mem_filter.mp hq).2.2.2.1.pos
  have hql := (mem_range.mp (mem_filter.mp hq).1).trans he.1
  have hunit : IsUnit (q : ZMod e.1) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hz := ZMod.val_natCast_of_lt hql
    rw [h,ZMod.val_zero] at hz
    omega
  rw [val,← charVal he,← MulChar.pow_apply' _ (periodBound he).1.ne',period,pow_orderOf_eq_one,
    MulChar.one_apply hunit]

lemma fiber (l : ℕ) [Fact l.Prime] (ψ : DirichletCharacter ℂ l) (hh : 0 < h) :
    (univ.filter (fun χ : DirichletCharacter ℂ l => χ ^ h = ψ)).card ≤ h := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod l)ˣ)
  let f := fun χ : DirichletCharacter ℂ l => χ (g : ZMod l)
  have hi : Function.Injective f := by
    intro χ θ hχ
    apply MulChar.ext
    intro x
    obtain ⟨k,rfl⟩ := hg x
    change χ (↑(g^k) : ZMod l) = θ (↑(g^k) : ZMod l)
    rw [Units.val_pow_eq_pow_val,map_pow,map_pow,show χ (g:ZMod l) = θ (g:ZMod l) from hχ]
  let P := Polynomial.X^h - Polynomial.C (f ψ)
  have hs : (univ.filter (fun χ => χ^h=ψ)).image f ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp ht
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hh _)]
    have heq := congrArg f (mem_filter.mp hχ).2
    unfold f at heq
    rw [MulChar.pow_apply' _ hh.ne'] at heq
    simpa [Polynomial.IsRoot,sub_eq_zero,f] using heq
  have ht := card_le_card hs
  rw [card_image_of_injective _ hi] at ht
  exact ht.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots_X_pow_sub_C hh _))
end ArcSieve
end

-- Push each selected pair to its powered primitive character, with multiplicity at most h.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}

variable {V : Finset Pair}

def prim (l : ℕ) := univ.filter (fun χ : DirichletCharacter ℂ l => χ.IsPrimitive)
def world (N : ℕ) : Finset CP := (Icc 1 (2*N)).sigma prim

lemma inWorld {e : Pair} (he : allowed N e) (hper : h < period e) (hh : 0 < h) :
    liftPair h e ∈ world N := by
  have : Fact e.1.Prime := ⟨he.2.2.1⟩
  have hp : char e ^ h ≠ 1 := by
    intro hw
    exact (not_le.mpr hper) (orderOf_le_of_pow_eq_one hh hw)
  have hpri : (char e ^ h).IsPrimitive :=
    ((Nat.dvd_prime he.2.2.1).mp (DirichletCharacter.conductor_dvd_level _)).resolve_left
      (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hp)
  exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨he.2.2.1.pos,he.2.1.le⟩,
    mem_filter.mpr ⟨mem_univ _,hpri⟩⟩

lemma powerFib (hv : ∀ e ∈ V, allowed N e) (hh : 0 < h) (j : CP) :
    (V.filter fun e => liftPair h e = j).card ≤ h := by
  rcases j with ⟨l,ψ⟩
  by_cases hp : Nat.Prime l
  · have : Fact l.Prime := ⟨hp⟩
    let f : DirichletCharacter ℂ l → Pair := fun χ => ⟨l,fun x => χ x⟩
    have hs : (V.filter fun e => liftPair h e = ⟨l,ψ⟩) ⊆
        (univ.filter fun χ => χ^h = ψ).image f := by
      rintro ⟨k,t⟩ he
      obtain ⟨hV,heq⟩ := mem_filter.mp he
      have e : k=l := congrArg Sigma.fst heq
      subst k
      refine mem_image.mpr ⟨char ⟨l,t⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · exact eq_of_heq (Sigma.mk.inj heq).2
      · exact congrArg (fun z => (⟨l,z⟩ : Pair)) (funext (charVal (hv _ hV)))
    exact (card_le_card hs).trans (card_image_le.trans (fiber _ ψ hh))
  · rw [filter_eq_empty_iff.mpr (by
      intro e he eq
      apply hp
      rw [← show e.1 = l from congrArg Sigma.fst eq]
      exact (hv _ he).2.2.1),card_empty]
    omega

lemma upperPower (hv : ∀ e ∈ V, allowed N e) (hh : 0 < h)
    (hper : ∀ e ∈ V, h < period e) (f : CP → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ e ∈ V, f (liftPair h e) ≤ (h:ℝ) * ∑ j ∈ world N, rat j.1 * f j := by
  rw [← sum_fiberwise_of_maps_to (fun e he => inWorld (hv e he) (hper e he) hh),Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have hj1 : 1 ≤ j.1 := (mem_Icc.mp (mem_sigma.mp hj).1).1
  have hr : 1 ≤ rat j.1 := by
    unfold rat
    rw [one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hj1))]
    exact_mod_cast Nat.totient_le _
  calc
    _ = ∑ _e ∈ V.filter (fun e => liftPair h e = j), f j :=
      sum_congr rfl fun e he => congrArg f (mem_filter.mp he).2
    _ = ((V.filter (fun e => liftPair h e = j)).card:ℝ) * f j := by rw [sum_const,nsmul_eq_mul]
    _ ≤ h * f j := mul_le_mul_of_nonneg_right (by exact_mod_cast powerFib hv hh j) (hf j)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hf j) hr) (by positivity)
end ArcSieve
end

-- Products of two primes have at most two ordered representations.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}

def prodIndex (x : ℕ × ℕ) := x.1 * x.2
def portions (S : Finset ℕ) (n : ℕ) := (S ×ˢ S).filter (fun x => prodIndex x = n)
def squareCoeffs (S : Finset ℕ) (v : ℕ → ℂ) (n : ℕ) :=
  ∑ x ∈ portions S n, v x.1 * v x.2

lemma inNat (hs : S ⊆ sample N) {x : ℕ × ℕ} (hx : x ∈ S ×ˢ S) :
    prodIndex x ∈ Ioc 0 (0+N^2) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have h1 := mem_filter.mp (hs ha)
  have h2 := mem_filter.mp (hs hb)
  rw [zero_add,sq]
  exact mem_Ioc.mpr ⟨Nat.mul_pos h1.2.2.2.1.pos h2.2.2.2.1.pos,
    Nat.mul_le_mul (mem_range.mp h1.1).le (mem_range.mp h2.1).le⟩

lemma multiplicity (hs : S ⊆ sample N) (n : ℕ) : (portions S n).card ≤ 2 := by
  rcases (portions S n).eq_empty_or_nonempty with h|⟨⟨a,b⟩,hab⟩
  · rw [h,card_empty]; omega
  have sub : portions S n ⊆ {(a,b),(b,a)} := by
    rintro ⟨c,d⟩ hcd
    have p : Nat.Prime a := (mem_filter.mp (hs (mem_product.mp (mem_filter.mp hab).1).1)).2.2.2.1
    have q : Nat.Prime c := (mem_filter.mp (hs (mem_product.mp (mem_filter.mp hcd).1).1)).2.2.2.1
    have r : Nat.Prime d := (mem_filter.mp (hs (mem_product.mp (mem_filter.mp hcd).1).2)).2.2.2.1
    have e : a*b = c*d := (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
    rcases p.dvd_mul.mp (show a ∣ c*d by rw [← e];exact dvd_mul_right _ _) with hc|hd
    · have h := ((Nat.dvd_prime q).mp hc).resolve_left p.ne_one
      subst c
      have he := Nat.eq_of_mul_eq_mul_left p.pos e
      subst d; simp
    · have h := ((Nat.dvd_prime r).mp hd).resolve_left p.ne_one
      subst d
      rw [mul_comm c a] at e
      have he := Nat.eq_of_mul_eq_mul_left p.pos e
      subst c; simp
  exact (card_le_card sub).trans (card_le_two)

lemma coeffEnergy (hs : S ⊆ sample N) (hv : ∀ q ∈ S, ‖v q‖ ≤ 2) :
    ∑ n ∈ Ioc 0 (0+N^2), ‖squareCoeffs S v n‖^2 ≤ 32 * (S.card:ℝ)^2 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 (0+N^2), ∑ _x ∈ portions S n, (32:ℝ) := by
      apply sum_le_sum
      intro n _
      have h : ‖squareCoeffs S v n‖ ≤ ∑ _x ∈ portions S n, (4:ℝ) := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro x hx
        obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
        rw [norm_mul]
        nlinarith [hv _ ha,hv _ hb,norm_nonneg (v x.1),norm_nonneg (v x.2)]
      rw [sum_const,nsmul_eq_mul] at h ⊢
      have ht : ((portions S n).card:ℝ) ≤ 2 := by exact_mod_cast multiplicity hs n
      nlinarith [norm_nonneg (squareCoeffs S v n),Nat.cast_nonneg (α:=ℝ) (portions S n).card]
    _ = _ := by
      unfold portions
      rw [sum_fiberwise_of_maps_to (fun _ hx => inNat hs hx),sum_const,nsmul_eq_mul,
        card_product,Nat.cast_mul]
      ring

lemma coeffId (hs : S ⊆ sample N) (j : CP) :
    ∑ n ∈ Ioc 0 (0+N^2), squareCoeffs S v n * j.2 n =
      (∑ q ∈ S, v q * j.2 q)^2 := by
  calc
    _ = ∑ n ∈ Ioc 0 (0+N^2), ∑ x ∈ portions S n,
        (v x.1 * j.2 x.1) * (v x.2 * j.2 x.2) := by
      apply sum_congr rfl
      intro n _
      rw [squareCoeffs,Finset.sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [← (mem_filter.mp hx).2,prodIndex,Nat.cast_mul,map_mul]
      ring
    _ = _ := by
      unfold portions
      rw [sum_fiberwise_of_maps_to (fun _ hx => inNat hs hx),sum_product,sq,Finset.sum_mul]
      simp only [Finset.mul_sum]
end ArcSieve
end

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}

def transform (S : Finset ℕ) (v : ℕ → ℂ) (e : Pair) (h : ℕ) :=
  ∑ q ∈ S, v q * val e q ^ h

lemma worldSieve (hn : 8 ≤ N) (hs : S ⊆ sample N) (hv : ∀ q ∈ S, ‖v q‖ ≤ 2) :
    ∑ j ∈ world N, rat j.1 * ‖∑ q ∈ S, v q * j.2 q‖^4 ≤ 160 * (N:ℝ)^2 * (S.card:ℝ)^2 := by
  let a := squareCoeffs S v
  have h := character_large_sieve_add_sq a 0 (show 1 ≤ N^2 by nlinarith) (show 1 ≤ 2*N by omega)
  calc
    _ = ∑ j ∈ world N, rat j.1 * ‖∑ n ∈ Ioc 0 (0+N^2), a n * j.2 n‖^2 := by
      apply sum_congr rfl
      intro j _
      rw [show (∑ n ∈ Ioc 0 (0+N^2), a n * j.2 n) = _ from coeffId (v:=v) hs j,
        norm_pow,← pow_mul]
    _ ≤ (((N^2:ℕ):ℝ) + ((2*N:ℕ):ℝ)^2) * ∑ n ∈ Ioc 0 (0+N^2), ‖a n‖^2 := by
      rw [world,sum_sigma]
      simp only [← Finset.mul_sum]
      exact h
    _ ≤ (((N^2:ℕ):ℝ) + ((2*N:ℕ):ℝ)^2) * (32*(S.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (coeffEnergy hs hv) (by positivity)
    _ = _ := by push_cast; ring

lemma fourth (hn : 8 ≤ N) (hs : S ⊆ sample N) (hv : ∀ q ∈ S, ‖v q‖ ≤ 2)
    (hh : 0 < h) (he : ∀ e ∈ V, allowed N e) (hper : ∀ e ∈ V, h < period e) :
    ∑ e ∈ V, ‖transform S v e h‖^4 ≤ (h:ℝ) * (160 * (N:ℝ)^2 * (S.card:ℝ)^2) := by
  let f := fun j : CP => ‖∑ q ∈ S, v q * j.2 q‖^4
  calc
    _ = ∑ e ∈ V, f (liftPair h e) := by
      apply sum_congr rfl
      intro e hV
      unfold transform f liftPair
      dsimp only
      simp only [val,MulChar.pow_apply' _ hh.ne',charVal (he e hV)]
    _ ≤ (h:ℝ) * ∑ j ∈ world N, rat j.1 * f j := upperPower he hh hper f (by intro j; unfold f; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (worldSieve hn hs hv) (by positivity)

end ArcSieve
end

-- Split into halves. The fourth power cost of combining maximal initial segments is strictly less than the gain from the sum of squared lengths.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}

def initial (S : Finset ℕ) (a : ℕ) := S.filter (fun i => i < a)
def tailSet (S : Finset ℕ) (a : ℕ) := S.filter (fun i => ¬i < a)

lemma bisect (hs : S ⊆ sample N) (h2 : 2 ≤ S.card) :
    ∃ a, (initial S a).card = S.card / 2 ∧
      (initial S a).card + (tailSet S a).card = S.card := by
  have ex : ∃ a, S.card / 2 ≤ (initial S a).card := by
    refine ⟨N,?_⟩
    have hw : initial S N = S := filter_true_of_mem fun x hx =>
      mem_range.mp (mem_filter.mp (hs hx)).1
    rw [hw]; omega
  let a := Nat.find ex
  have hl : S.card / 2 ≤ (initial S a).card := Nat.find_spec ex
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hl
    simp [initial] at hl
    omega
  have hle : ¬ S.card / 2 ≤ (initial S (a-1)).card := Nat.find_min ex
    (show a - 1 < a by omega)
  have sub : initial S a ⊆ insert (a-1) (initial S (a-1)) := by
    intro i hi
    obtain ⟨h1,h3⟩ := mem_filter.mp hi
    by_cases heq : i = a-1
    · exact mem_insert.mpr (Or.inl heq)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h1,by omega⟩))
  have hl' := (card_le_card sub).trans (card_insert_le _ _)
  exact ⟨a,by omega,card_filter_add_card_filter_not _⟩

lemma sumFourth (x y : ℂ) :
    ‖x+y‖^4 ≤ 3/2 * ‖x‖^4 + 15000 * ‖y‖^4 := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  by_cases h : 10*‖y‖ ≤ ‖x‖
  · calc
      _ ≤ ((11/10)*‖x‖)^4 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) _
      _ ≤ _ := by nlinarith [show 0 ≤ ‖x‖^4 by positivity,show 0 ≤ ‖y‖^4 by positivity]
  · calc
      _ ≤ (11*‖y‖)^4 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) _
      _ ≤ _ := by nlinarith [show 0 ≤ ‖x‖^4 by positivity,show 0 ≤ ‖y‖^4 by positivity]

lemma splitTransform (S : Finset ℕ) (a t : ℕ) (v : ℕ → ℂ) (e : Pair) (h : ℕ) :
    ‖transform (initial S t) v e h‖^4 ≤
      3/2 * ‖transform (initial (initial S a) t) v e h‖^4 +
      3/2 * ‖transform (initial (tailSet S a) t) v e h‖^4 +
      15000 * ‖transform (initial S a) v e h‖^4 := by
  rcases le_total t a with ht|ht
  · have hst : initial (initial S a) t = initial S t := by
      ext i; simp only [initial,mem_filter]; grind
    rw [hst]
    linarith [show 0 ≤ ‖transform (initial S t) v e h‖^4 by positivity,
      show 0 ≤ ‖transform (initial (tailSet S a) t) v e h‖^4 by positivity,
      show 0 ≤ ‖transform (initial S a) v e h‖^4 by positivity]
  have he : transform (initial S t) v e h =
      transform (initial (tailSet S a) t) v e h + transform (initial S a) v e h := by
    have hs : initial S t = initial (tailSet S a) t ∪ initial S a := by
      ext i; simp only [initial,tailSet,mem_filter,mem_union]; grind
    rw [hs,transform,Finset.sum_union]
    · rfl
    · exact disjoint_left.mpr fun _ h1 h2 =>
        (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).2
  rw [he]
  exact (sumFourth _ _).trans (by rw [add_assoc]; exact le_add_of_nonneg_left (by positivity))
end ArcSieve
end

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}

lemma balance {a b m : ℕ} (he : a = m/2) (hs : a+b=m) (hm : 2 ≤ m) :
    (a:ℝ)^2 + (b:ℝ)^2 ≤ 5/9 * (m:ℝ)^2 := by
  have hab : (a:ℝ)+(b:ℝ)=m := by exact_mod_cast hs
  have hba : (a:ℝ)≤b := by exact_mod_cast (show a≤b by omega)
  have hb : (b:ℝ)≤2*a := by exact_mod_cast (show b≤2*a by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*(b:ℝ)-a by linarith)]

lemma maximal (hn : 8 ≤ N) (hs : S ⊆ sample N) (hv : ∀ q ∈ S, ‖v q‖ ≤ 2)
    (hh : 0 < h) (he : ∀ e ∈ V, allowed N e) (hper : ∀ e ∈ V, h < period e)
    (t : Pair → ℕ) :
    ∑ e ∈ V, ‖transform (initial S (t e)) v e h‖^4 ≤
      20000000 * h * (N:ℝ)^2 * (S.card:ℝ)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h2 : 2 ≤ S.card
    · obtain ⟨a,ha,hb⟩ := bisect hs h2
      let L := initial S a
      let R := tailSet S a
      have hl : L ⊆ S := filter_subset _ _
      have hr : R ⊆ S := filter_subset _ _
      have hll : L ⊂ S := ⟨hl,fun h => by
        have hh' : S.card ≤ (initial S a).card := card_le_card h
        omega⟩
      have hrr : R ⊂ S := ⟨hr,fun h => by
        have hh' : S.card ≤ (tailSet S a).card := card_le_card h
        omega⟩
      have hL := ih L hll (hl.trans hs) (fun q hq => hv q (hl hq))
      have hR := ih R hrr (hr.trans hs) (fun q hq => hv q (hr hq))
      have hf := fourth hn (hl.trans hs) (v:=v) (fun q hq => hv q (hl hq)) hh he hper
      apply (sum_le_sum (fun e (_ : e ∈ V) => splitTransform S a (t e) v e h)).trans
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.mul_sum,
        ← Finset.mul_sum]
      refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hR (by norm_num))) (mul_le_mul_of_nonneg_left hf (by norm_num))) ?_
      have bal : (L.card:ℝ)^2 + (R.card:ℝ)^2 ≤ 5/9 * (S.card:ℝ)^2 := balance ha hb h2
      have hbal := mul_le_mul_of_nonneg_left bal (show 0 ≤ (h:ℝ) * N^2 by positivity)
      linarith [show 0 ≤ (h:ℝ) * N^2 * (R.card:ℝ)^2 by positivity,
        show 0 ≤ (h:ℝ) * N^2 * (S.card:ℝ)^2 by positivity]
    · have hu : ∀ e, ‖transform (initial S (t e)) v e h‖^4 ≤ ‖transform S v e h‖^4 := by
        intro e
        by_cases hS : S.card = 0
        · rw [card_eq_zero.mp hS]; simp [initial]
        obtain ⟨x,hx⟩ := card_eq_one.mp (show S.card = 1 by omega)
        rw [hx]
        by_cases ht : x < t e
        · simp only [initial,filter_singleton,ite_eq_left ht,le_refl]
        · simp only [initial,filter_singleton,ite_eq_right ht,transform,Finset.sum_empty,norm_zero,
            zero_pow (by decide : 4 ≠ 0)]
          positivity
      exact (sum_le_sum (fun e _ => hu e)).trans ((fourth hn hs hv hh he hper).trans
        (by linarith [show 0 ≤ (h:ℝ) * N^2 * (S.card:ℝ)^2 by positivity]))
end ArcSieve
end

-- Obtain independent intervals for the different pairs by differencing two initial sums.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}

def segment (S : Finset ℕ) (a b : ℕ) :=
  S.filter (fun q => a ≤ q ∧ q ≤ b)

lemma segment_sub : segment S a b ⊆ S := filter_subset _ _

lemma segment_val (S : Finset ℕ) (a b : ℕ) (v : ℕ → ℂ) (e : Pair) (h : ℕ) :
    transform (segment S a b) v e h = transform (initial S (b+1)) v e h -
      transform (initial S (min a (b+1))) v e h := by
  have hsub : initial S (min a (b+1)) ⊆ initial S (b+1) := by
    intro q hq; simp only [initial,mem_filter] at hq ⊢; grind
  have hdiff : segment S a b = initial S (b+1) \ initial S (min a (b+1)) := by
    ext q; simp only [segment,initial,mem_filter,Finset.mem_sdiff]; grind
  rw [hdiff,transform,Finset.sum_sdiff_eq_sub hsub]
  rfl

lemma intervalFourth (hn : 8 ≤ N) (hs : S ⊆ sample N) (hv : ∀ q ∈ S, ‖v q‖ ≤ 2)
    (hh : 0 < h) (he : ∀ e ∈ V, allowed N e) (hper : ∀ e ∈ V, h < period e)
    (l r : Pair → ℕ) :
    ∑ e ∈ V, ‖transform (segment S (l e) (r e)) v e h‖^4 ≤
      400000000000 * h * (N:ℝ)^2 * (S.card:ℝ)^2 := by
  let x := fun e => transform (initial S (r e+1)) v e h
  let y := fun e => transform (initial S (min (l e) (r e+1))) v e h
  have hx : ∑ e ∈ V, ‖x e‖^4 ≤ _ := maximal hn hs hv hh he hper (fun e => r e+1)
  have hy : ∑ e ∈ V, ‖y e‖^4 ≤ _ := maximal hn hs hv hh he hper (fun e => min (l e) (r e+1))
  calc
    _ ≤ ∑ e ∈ V, (3/2 * ‖x e‖^4 + 15000 * ‖y e‖^4) := by
      apply sum_le_sum
      intro e _
      rw [segment_val,sub_eq_add_neg]
      simpa only [norm_neg] using sumFourth (x e) (-y e)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      linarith [show 0 ≤ (h:ℝ) * N^2 * (S.card:ℝ)^2 by positivity]
end ArcSieve
end

-- Round both angular endpoints upwards on the finite cyclic group. The two complementary windows have exactly m points in total.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}

def root (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
def Arc (a b : ℝ) (z : ℂ) : Prop :=
  ∃ y ∈ Set.Ico a (a+b), z = Complex.exp (Complex.I*y)
def Window (m : ℕ) (c : ℤ) (k : ℕ) (z : ℂ) : Prop :=
  ∃ r : ℕ, r < k ∧ z = root m ^ c * root m ^ r

lemma root_ne (m : ℕ) : root m ≠ 0 := Complex.exp_ne_zero _
lemma root_norm (m : ℕ) : ‖root m‖ = 1 := by
  unfold root
  rw [show (2 * (Real.pi:ℂ) * Complex.I / m) = ↑(2*Real.pi/(m:ℝ)) * Complex.I by
    push_cast;ring,Complex.norm_exp_ofReal_mul_I]

lemma exp_index (hm : 0 < m) (z : ℂ) (hz : z^m = 1) (y : ℝ)
    (hy : z = Complex.exp (Complex.I*y)) :
    ∃ j : ℤ, (m:ℝ)*y/(2*Real.pi)=j ∧ z=root m ^ j := by
  have hx := hz
  rw [hy,← Complex.exp_nat_mul] at hx
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp hx
  refine ⟨j,?_,?_⟩
  · rw [div_eq_iff Real.two_pi_pos.ne']
    have h := congrArg Complex.im hj
    simp at h
    linarith
  · rw [hy,root,← Complex.exp_int_mul]
    congr 1
    have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← mul_div_assoc,← hj,mul_comm (m:ℂ),mul_div_cancel_right₀ _ h0]

lemma exp_exists (hm : 0 < m) (z : ℂ) (hz : z^m = 1) (a : ℝ) :
    ∃ y ∈ Set.Ico a (a+2*Real.pi), z = Complex.exp (Complex.I*y) := by
  have hz' : ‖z‖=1 := by
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨i,_,hi⟩ := (Complex.isPrimitiveRoot_exp m hm.ne').eq_pow_of_pow_eq_one hz
    rw [← hi,norm_pow,show ‖Complex.exp (2 * Real.pi * Complex.I / m)‖=1 from root_norm m,one_pow]
  let u := Complex.arg z
  let j := ⌈(a-u)/(2*Real.pi)⌉
  refine ⟨u+j*(2*Real.pi),⟨?_,?_⟩,?_⟩
  · have h := (div_le_iff₀ Real.two_pi_pos).mp (Int.le_ceil ((a-u)/(2*Real.pi)))
    change a ≤ u + (⌈(a-u)/(2*Real.pi)⌉:ℤ)*(2*Real.pi)
    linarith
  · have h := (lt_div_iff₀ Real.two_pi_pos).mp
      (show (j:ℝ)-1 < (a-u)/(2*Real.pi) by
        unfold j;linarith [Int.ceil_lt_add_one ((a-u)/(2*Real.pi))])
    linarith
  · push_cast
    rw [show Complex.I * ((u:ℂ) + j * (2 * Real.pi)) =
      u*Complex.I + j * (2*Real.pi*Complex.I) by ring,Complex.exp_add,
      Complex.exp_eq_one_iff.mpr ⟨j,rfl⟩,mul_one]
    simpa only [hz',Complex.ofReal_one,one_mul,u] using (Complex.norm_mul_exp_arg_mul_I z).symm

lemma arc_windows (hm : 0 < m) {a b : ℝ} (hb : 0 < b) (hu : b ≤ 2*Real.pi) :
    ∃ (c d : ℤ) (k j : ℕ), k+j=m ∧ ∀ z : ℂ, z^m=1 →
      (Arc a b z → Window m c k z) ∧ (¬ Arc a b z → Window m d j z) := by
  let u := fun x : ℝ => (m:ℝ)*x/(2*Real.pi)
  let c := ⌈u a⌉
  let d := ⌈u (a+b)⌉
  have mono : Monotone u := fun x y h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) Real.two_pi_pos.le
  have hcd : c ≤ d := Int.ceil_mono (mono (by linarith : a ≤ a+b))
  have htop : ⌈u (a+2*Real.pi)⌉ = c + m := by
    have hh : u (a+2*Real.pi) = u a + m := by unfold u;field_simp
    rw [hh,Int.ceil_add_natCast]
  have hd : d ≤ c + m := htop ▸ Int.ceil_mono (mono (by linarith : a+b ≤ a+2*Real.pi))
  refine ⟨c,d,(d-c).toNat,(c+m-d).toNat,by omega,fun z hz => ⟨?_,?_⟩⟩
  · rintro ⟨y,hy,hz'⟩
    obtain ⟨i,hi,he⟩ := exp_index hm z hz y hz'
    have hc : c ≤ i := Int.ceil_le.mpr ((mono hy.1).trans hi.le)
    have hi' : i < d := Int.lt_ceil.mpr (by
      rw [← hi]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hy.2 (by positivity)) Real.two_pi_pos)
    refine ⟨(i-c).toNat,by omega,?_⟩
    rw [← zpow_natCast,← zpow_add₀ (root_ne m),show c + ((i-c).toNat:ℤ) = i by omega,he]
  · intro h
    obtain ⟨y,hy,hyz⟩ := exp_exists hm z hz a
    have hby : a+b ≤ y := le_of_not_gt fun ht => h ⟨y,⟨hy.1,ht⟩,hyz⟩
    obtain ⟨i,hi,he⟩ := exp_index hm z hz y hyz
    have hdi : d ≤ i := Int.ceil_le.mpr ((mono hby).trans hi.le)
    have hi' : i < c + m := by
      rw [← htop,Int.lt_ceil,← hi]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hy.2 (by positivity)) Real.two_pi_pos
    refine ⟨(i-d).toNat,by omega,?_⟩
    rw [← zpow_natCast,← zpow_add₀ (root_ne m),show d + ((i-d).toNat:ℤ)=i by omega,he]
end ArcSieve
end

-- Average a window enlarged by d minus one over d translates. It majorizes the original window even when the enlarged window wraps around.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}

def geom (z : ℂ) (k : ℕ) := ∑ i ∈ range k, z^i
def base (m : ℕ) (c : ℤ) (p r : ℕ) :=
  root m ^ p / (root m ^ c * root m ^ r)

def coef (m : ℕ) (c : ℤ) (k d h : ℕ) :=
  ∑ p ∈ range d, ∑ r ∈ range (k+d-1), base m c p r ^ h

lemma rootPow (hm : 0 < m) : root m ^ m = 1 :=
  (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one

lemma powFlip (hz : z^m=1) (hh : h ≤ m) :
    z^(m-h) = conj (z^h) := by
  have hz' : ‖z^h‖ = 1 := by
    by_cases hh0 : h = 0
    · simp [hh0]
    have hm : NeZero m := ⟨by omega⟩
    obtain ⟨i,_,hi⟩ := (Complex.isPrimitiveRoot_exp m hm.out).eq_pow_of_pow_eq_one hz
    rw [← hi,norm_pow,norm_pow,show ‖Complex.exp (2 * Real.pi * Complex.I / m)‖=1 from root_norm m,
      one_pow,one_pow]
  apply (mul_left_cancel₀ (show z^h ≠ 0 by intro h0; simp [h0] at hz'))
  rw [← pow_add,Nat.add_sub_of_le hh,hz,Complex.mul_conj,← Complex.sq_norm,hz']
  norm_num

lemma basePow (hm : 0 < m) (c : ℤ) (p r : ℕ) : base m c p r ^ m = 1 := by
  unfold base
  rw [div_pow,mul_pow,← pow_mul,mul_comm p m,pow_mul,rootPow hm,one_pow,
    ← pow_mul,mul_comm r m,pow_mul,rootPow hm,one_pow,mul_one]
  have he : (root m ^ c)^m = (root m ^ m)^c := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  rw [he,rootPow hm,one_zpow,div_one]

lemma coef_zero (m k d : ℕ) (c : ℤ) : coef m c k d 0 = (d:ℂ)*(k+d-1:ℕ) := by
  simp [coef]

lemma coef_flip (hm : 0 < m) (hh : h ≤ m) :
    coef m c k d (m-h) = conj (coef m c k d h) := by
  simp only [coef,map_sum,powFlip (basePow hm _ _ _) hh]

lemma fourier (m k d : ℕ) (c : ℤ) (z : ℂ) :
    ∑ h ∈ range m, coef m c k d h * z^h =
      ∑ p ∈ range d, ∑ r ∈ range (k+d-1), geom (base m c p r * z) m := by
  simp only [coef,Finset.sum_mul,geom,mul_pow]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

lemma geom_pos (hz : z^m=1) : 0 ≤ (geom z m).re := by
  by_cases h : z=1
  · simp [h,geom]
  rw [geom,geom_sum_eq h,hz,sub_self,zero_div,Complex.zero_re]

lemma pointUpper (hm : 0 < m) (hz : z^m=1) (c : ℤ) (k d : ℕ)
    (P : Prop) [Decidable P] (hp : P → Window m c k z) :
    (if P then (d:ℝ)*m else 0) ≤ (∑ h ∈ range m, coef m c k d h * z^h).re := by
  rw [fourier,Complex.re_sum]
  have hn (p r : ℕ) : 0 ≤ (geom (base m c p r * z) m).re :=
    geom_pos (by rw [mul_pow,basePow hm,hz,one_mul])
  split
  · rename_i hP
    obtain ⟨i,hi,rfl⟩ := hp hP
    rw [← show (∑ _p ∈ range d, (m:ℝ)) = (d:ℝ)*m by simp]
    apply sum_le_sum
    intro p hp'
    have hp1 := mem_range.mp hp'
    rw [Complex.re_sum]
    refine le_trans ?_ (single_le_sum (f:=fun r =>
      (geom (base m c p r * (root m ^ c * root m ^ i)) m).re) (fun r _ => hn p r)
      (mem_range.mpr (show i+p < k+d-1 by omega)))
    have he : base m c p (i+p) * (root m ^ c * root m ^ i) = 1 := by
      unfold base
      rw [pow_add]
      have hne := root_ne m
      field_simp
    simp [he,geom]
  · exact sum_nonneg fun p _ => by
      rw [Complex.re_sum]; exact sum_nonneg fun r _ => hn p r
end ArcSieve
end

-- Two geometric sums give frequency decay. For short periods take d equal to one so there is no endpoint error.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}

lemma coefEq (m k d h : ℕ) (c : ℤ) :
    coef m c k d h = geom (root m ^ h) d *
      (((root m ^ c)⁻¹)^h * geom ((root m ^ h)⁻¹) (k+d-1)) := by
  unfold coef geom
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro p _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [base,div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow,← pow_mul,
    mul_comm h p,mul_comm h r]
  ring

lemma phase_lower (hh : 0 < h) (h2 : 2*h ≤ m) :
    4*(h:ℝ)/m ≤ ‖root m ^ h - 1‖ := by
  have hm : 0 < m := by omega
  have hm' : 0 < (m:ℝ) := by positivity
  have hl := Real.le_sin_mul (show 0 ≤ 2*(h:ℝ)/m by positivity)
    (show 2*(h:ℝ)/m ≤ 1 by rw [div_le_iff₀ hm',one_mul];exact_mod_cast h2)
  rw [root,← Complex.exp_nat_mul,show (h:ℂ)*(2*Real.pi*Complex.I/m) =
    Complex.I * ↑(2*Real.pi*h/(m:ℝ)) by push_cast;ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  rw [show 2*Real.pi*h/(m:ℝ)/2 = Real.pi/2 * (2*h/(m:ℝ)) by ring]
  exact le_trans (by rw [show 4*(h:ℝ)/m = 2*(2*h/m) by ring]; exact mul_le_mul_of_nonneg_left hl (by norm_num) : 4*(h:ℝ)/m ≤ 2*Real.sin (Real.pi/2*(2*h/(m:ℝ)))) (le_abs_self _)

lemma geom_est (hh : 0 < h) (h2 : 2*h ≤ m) (k : ℕ) :
    ‖geom (root m ^ h) k‖ ≤ (m:ℝ)/h := by
  have hm : 0 < m := by omega
  have he : ‖geom (root m ^ h) k‖ * ‖root m ^ h - 1‖ ≤ 2 := by
    rw [← norm_mul,geom,geom_sum_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_pow,root_norm,one_pow,one_pow,norm_one];norm_num
  have hs := (mul_le_mul_of_nonneg_left (phase_lower hh h2)
    (norm_nonneg (geom (root m ^ h) k))).trans he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)< m)] at hs
  rw [le_div_iff₀ (by positivity)]
  linarith [show 0 ≤ (m:ℝ) by positivity]

lemma invGeom {x : ℂ} (hx : ‖x‖=1) (k : ℕ) : ‖geom x⁻¹ k‖ = ‖geom x k‖ := by
  have hinv : x⁻¹ = conj x := by
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj,← Complex.sq_norm,hx];norm_num
  have he : geom x⁻¹ k = conj (geom x k) := by simp only [hinv,geom,map_sum,map_pow]
  rw [he,Complex.norm_conj]

def wt (X : ℝ) (h : ℕ) := min (1/(h:ℝ)) (X/(h:ℝ)^2)

lemma wt_nn (hx : 0 < X) (h : ℕ) : 0 ≤ wt X h := le_min (by positivity) (by positivity)

lemma coef_est (hh : 0 < h) (h2 : 2*h ≤ m) (hd : (m:ℝ) ≤ X*d) :
    ‖coef m c k d h‖ ≤ (d:ℝ)*m * wt X h := by
  have hm : 0 < m := by omega
  have hh' : 0 < (h:ℝ) := by positivity
  rw [coefEq,norm_mul,norm_mul,norm_pow,norm_inv,norm_zpow,root_norm,one_zpow,
    inv_one,one_pow,one_mul,invGeom (by rw [norm_pow,root_norm,one_pow])]
  have h1 : ‖geom (root m ^ h) d‖ ≤ (d:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [norm_pow,root_norm]
  have h3 := geom_est hh h2 (k+d-1)
  rw [wt,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · exact (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)).trans (by exact le_of_eq (by ring))
  · apply (mul_le_mul (geom_est hh h2 d) h3 (norm_nonneg _) (by positivity)).trans
    field_simp
    linarith
end ArcSieve
end

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

def transformR (S : Finset ℕ) (w : ℕ → ℝ) (e : Pair) (h : ℕ) :=
  transform S (fun q => (w q:ℂ)) e h

def modes (S : Finset ℕ) (w : ℕ → ℝ) (e : Pair) (X : ℝ) :=
  ∑ h ∈ Ico 1 (period e), wt X h * ‖transformR S w e h‖

lemma transFlip (hs : S ⊆ sample N) (he : allowed N e) (hh : h ≤ period e) :
    transformR S w e (period e-h) = conj (transformR S w e h) := by
  simp only [transformR,transform,map_sum,map_mul,Complex.conj_ofReal]
  exact sum_congr rfl fun q hq => by rw [powFlip (valRoot he (hs hq)) hh]

lemma halves {f g : ℕ → ℝ} (hf : ∀ h ∈ Ico 1 m, f (m-h) = f h)
    (hg : ∀ h, 0 ≤ g h) (hle : ∀ h, 0 < h → 2*h ≤ m → f h ≤ g h) :
    ∑ h ∈ Ico 1 m, f h ≤ 2 * ∑ h ∈ Ico 1 m, g h := by
  rw [← sum_filter_add_sum_filter_not (Ico 1 m) (fun h => 2*h ≤ m),two_mul]
  apply add_le_add
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun h => 2*h ≤ m) (Ico 1 m)) (fun i _ _ => hg i))
    apply sum_le_sum
    intro i hi
    exact hle i (mem_Ico.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
  · refine injectSum _ _ (fun h => m-h) _ _ ?_ ?_ (fun i _ => hg i) ?_
    · intro a ha b hb eq
      have h1 := (mem_Ico.mp (mem_filter.mp ha).1).2
      have h2 := (mem_Ico.mp (mem_filter.mp hb).1).2
      dsimp only at eq
      omega
    · intro i hi
      have hh := mem_Ico.mp (mem_filter.mp hi).1
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro i hi
      obtain ⟨hi',hu⟩ := mem_filter.mp hi
      have hh := mem_Ico.mp hi'
      rw [← hf i hi']
      exact hle _ (by omega) (by omega)

lemma offDiagonal (hs : S ⊆ sample N) (he : allowed N e)
    (hx : 0 < X) (hd : (period e:ℝ) ≤ X*d) (c : ℤ) (k : ℕ) :
    ∑ h ∈ Ico 1 (period e), (coef (period e) c k d h * transformR S w e h).re ≤
      2 * ((d:ℝ)*period e * modes S w e X) := by
  have hm := (periodBound he).1
  unfold modes
  rw [Finset.mul_sum]
  apply halves
  · intro h hh
    have hu := (mem_Ico.mp hh).2.le
    rw [coef_flip hm hu,transFlip hs he hu,← map_mul,Complex.conj_re]
  · intro h
    exact mul_nonneg (by positivity) (mul_nonneg (wt_nn hx h) (norm_nonneg _))
  · intro h hh h2
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coef_est hh h2 hd) (norm_nonneg _)

lemma zeroMode (S : Finset ℕ) (e : Pair) (c : ℤ) (k d : ℕ) (w : ℕ → ℝ) :
    (coef (period e) c k d 0 * transformR S w e 0).re =
      (d:ℝ) * (k+d-1:ℕ) * ∑ q ∈ S, w q := by
  rw [coef_zero]
  have hu : transformR S w e 0 = ↑(∑ q ∈ S, w q) := by simp [transformR,transform]
  rw [hu]
  norm_cast

lemma interchange (S : Finset ℕ) (e : Pair) (c : ℤ) (k d : ℕ) (w : ℕ → ℝ) :
    ∑ q ∈ S, w q * (∑ h ∈ range (period e), coef (period e) c k d h * val e q ^ h).re =
    ∑ h ∈ range (period e), (coef (period e) c k d h * transformR S w e h).re := by
  simp only [transformR,transform,Complex.re_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro q _
  rw [mul_left_comm]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end ArcSieve
end

-- Apply the positive majorant separately to the arc and its complement.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

lemma major (hs : S ⊆ sample N) (he : allowed N e) (hx : 0 < X)
    (hw : ∀ q, 0 ≤ w q) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ q ∈ S, P q → Window (period e) c k (val e q)) :
    ∑ q ∈ S.filter P, w q ≤ ((k:ℝ)/period e + 1/X) * ∑ q ∈ S, w q + 2 * modes S w e X := by
  let m := period e
  let d := ⌊(m:ℝ)/X⌋₊+1
  have hm : 0 < m := (periodBound he).1
  have hd : 0 < d := Nat.succ_pos _
  have hd' : (m:ℝ) ≤ X*d := by
    rw [mul_comm,← div_le_iff₀ hx]
    simpa only [d,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one ((m:ℝ)/X)).le
  have hu : ((k+d-1:ℕ):ℝ) ≤ (m:ℝ) * ((k:ℝ)/m + 1/X) := by
    rw [show k+d-1 = k+⌊(m:ℝ)/X⌋₊ by unfold d;omega,Nat.cast_add,mul_add,
      mul_div_cancel₀ _ (show (m:ℝ)≠0 by positivity),← mul_div_assoc,mul_one]
    exact add_le_add le_rfl (Nat.floor_le (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)*m by positivity)
  let f := fun h => (coef m c k d h * transformR S w e h).re
  calc
    _ = ∑ q ∈ S, w q * (if P q then (d:ℝ)*m else 0) := by
      rw [Finset.sum_filter,Finset.mul_sum]
      exact sum_congr rfl fun q _ => by split <;> ring
    _ ≤ ∑ q ∈ S, w q * (∑ h ∈ range m, coef m c k d h * val e q ^ h).re :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
        (pointUpper hm (valRoot he (hs hq)) c k d (P q) (hp q hq)) (hw q)
    _ = ∑ h ∈ range m, f h := interchange S e c k d w
    _ = f 0 + ∑ h ∈ Ico 1 m, f h := by
      rw [← sum_range_add_sum_Ico f hm,sum_range_one]
    _ ≤ (d:ℝ) * ((m:ℝ)*((k:ℝ)/m+1/X)) * (∑ q ∈ S, w q) +
        2 * ((d:ℝ)*m * modes S w e X) := by
      apply add_le_add _ (offDiagonal hs he hx hd' c k)
      rw [show f 0 = _ from zeroMode S e c k d w]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
        (sum_nonneg fun q _ => hw q)
    _ = _ := by unfold m;ring

lemma discrepancy (hs : S ⊆ sample N) (he : allowed N e) (hx : 0 < X)
    (hw : ∀ q, 0 ≤ w q) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ q ∈ S, P q → Window (period e) c k (val e q))
    {c' : ℤ} {j : ℕ} (hp' : ∀ q ∈ S, ¬P q → Window (period e) c' j (val e q))
    (hj : k+j=period e) :
    |(∑ q ∈ S.filter P, w q) - ((k:ℝ)/period e) * ∑ q ∈ S, w q| ≤
      (1/X) * ∑ q ∈ S, w q + 2 * modes S w e X := by
  have h1 := major hs he hx hw P hp
  have h2 := major hs he hx hw (fun q => ¬P q) hp'
  have hm : (period e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (periodBound he).1.ne'
  have heq : (j:ℝ)/period e = 1-(k:ℝ)/period e := by
    rw [eq_sub_iff_add_eq,← add_div,add_comm (j:ℝ),← Nat.cast_add,hj,div_self hm]
  rw [heq] at h2
  have ht := sum_filter_add_sum_filter_not S P w
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end ArcSieve
end

-- Decompose the centered observable using two nonnegative weights whose masses are known.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

def li (n : ℕ) := (-1:ℝ)^n.primeFactorsList.length
def plus (N q : ℕ) := 1+li (N-q)
def ones (_ : ℕ) := (1:ℝ)
def mean (N : ℕ) (S : Finset ℕ) := (∑ q ∈ S, li (N-q)) / S.card

lemma pbound (N q : ℕ) : 0 ≤ plus N q ∧ plus N q ≤ 2 := by
  have h : |li (N-q)|=1 := by simp [li,abs_pow]
  have hi := abs_le.mp h.le
  unfold plus
  constructor <;> linarith

lemma mass (hn : S.Nonempty) (N : ℕ) :
    ∑ q ∈ S, plus N q = (1+mean N S) * S.card := by
  have h0 : (S.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.card_pos.ne'
  simp only [plus,mean,Finset.sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_mul,one_mul,div_mul_cancel₀ _ h0]

lemma meanBound (hn : S.Nonempty) (N : ℕ) :
    0 ≤ 1+mean N S ∧ 1+mean N S ≤ 2 := by
  have h0 : (0:ℝ) < S.card := Nat.cast_pos.mpr hn.card_pos
  have h1 : 0 ≤ ∑ q ∈ S, plus N q := sum_nonneg fun q _ => (pbound _ _).1
  have h2 : ∑ q ∈ S, plus N q ≤ ∑ _q ∈ S, (2:ℝ) := sum_le_sum fun q _ => (pbound _ _).2
  rw [mass hn] at h1 h2
  rw [sum_const,nsmul_eq_mul,mul_comm] at h2
  exact ⟨nonneg_of_mul_nonneg_left h1 h0,le_of_mul_le_mul_left h2 h0⟩

lemma centered (hs : S ⊆ sample N) (hn : S.Nonempty) (he : allowed N e) (hx : 0 < X)
    {a b : ℝ} (hb : 0 < b) (hu : b ≤ 2*Real.pi) :
    |∑ q ∈ S.filter (fun q => Arc a b (val e q)), (li (N-q)-mean N S)| ≤
      4*(S.card:ℝ)/X + 2*modes S (plus N) e X + 4*modes S ones e X := by
  let P := fun q => Arc a b (val e q)
  obtain ⟨c,c',k,j,hj,hw⟩ := arc_windows (periodBound he).1 (a:=a) hb hu
  have hp : ∀ q ∈ S, P q → Window (period e) c k (val e q) :=
    fun q hq => (hw _ (valRoot he (hs hq))).1
  have hq : ∀ q ∈ S, ¬P q → Window (period e) c' j (val e q) :=
    fun q hq => (hw _ (valRoot he (hs hq))).2
  have hd := discrepancy hs he hx (w:=plus N) (fun q => (pbound _ _).1) P hp hq hj
  have hi := discrepancy hs he hx (w:=ones) (fun _ => zero_le_one) P hp hq hj
  let Y := (k:ℝ)/period e
  let A := (∑ q ∈ S.filter P, plus N q)-Y*(∑ q ∈ S, plus N q)
  let B := (∑ q ∈ S.filter P, ones q)-Y*(∑ q ∈ S, ones q)
  have ho : ∑ q ∈ S, ones q = (S.card:ℝ) := by simp [ones]
  have hbnd := meanBound hn N
  have hmass : ∑ q ∈ S, plus N q ≤ 2*S.card := by
    rw [mass hn]; exact mul_le_mul_of_nonneg_right hbnd.2 (by positivity)
  have heq : ∑ q ∈ S.filter P, (li (N-q)-mean N S) = A - (1+mean N S)*B := by
    unfold A B
    rw [mass hn,ho]
    simp only [plus,ones,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      sum_const,nsmul_eq_mul]
    ring
  change |∑ q ∈ S.filter P, (li (N-q)-mean N S)| ≤ _
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hbnd.1]
  apply (add_le_add hd (mul_le_mul hbnd.2 hi (abs_nonneg _) (by norm_num))).trans
  rw [ho]
  have hc := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 1/X by positivity)
  simp only [div_eq_mul_inv] at hc ⊢
  linarith
end ArcSieve
end

-- Telescope a bounded function of the fourth root. This estimates the full frequency sum without a logarithmic loss.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

def quart (x : ℝ) := Real.sqrt (Real.sqrt x)
lemma quart_four (hx : 0 ≤ X) : quart X ^ 4 = X := by
  rw [show 4=2*2 by decide,pow_mul,quart,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]

lemma quart_pos (hx : 0 < X) : 0 < quart X := by unfold quart; positivity

lemma quart_mono : Monotone quart := fun _ _ h => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

def ant (X x : ℝ) := quart X * quart x / (quart X + quart x)

lemma bound_mono {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (he : a^4-b^4=1) :
    1 ≤ 4*a^3*(a-b) := by
  have ha := hb.trans hab
  have h1 := mul_le_mul_of_nonneg_left hab (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab 2) ha
  have h3 := pow_le_pow_left₀ hb hab 3
  calc
    (1:ℝ) = (a^3+a^2*b+a*b^2+b^3)*(a-b) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab)

lemma bound_factor {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    min (1/a^4) (A^4/(a^4)^2) * a^4 * (A+a)^2 ≤ 4*A^2 := by
  rcases le_total a A with h|h
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity)) (sq_nonneg _)).trans
    rw [div_mul_cancel₀ _ (by positivity)]
    nlinarith
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by positivity)) (sq_nonneg _)).trans
    calc
      _ ≤ A^4/(a^4)^2 * a^4 * (4*a^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith

lemma stepBound (hx : 0 < X) (n : ℕ) :
    wt X (n+1) * quart ((n+1:ℕ):ℝ) ≤ 16 * (ant X ((n+1:ℕ):ℝ)-ant X n) := by
  let a := quart ((n+1:ℕ):ℝ)
  let b := quart n
  let A := quart X
  have ha : 0 < a := quart_pos (by positivity)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hA : 0 < A := quart_pos hx
  have hab : b ≤ a := quart_mono (by push_cast;linarith)
  have he : a^4-b^4=1 := by
    unfold a b;rw [quart_four (by positivity),quart_four (by positivity)];push_cast;ring
  have hf := bound_factor ha hA
  rw [show a^4 = ((n+1:ℕ):ℝ) from quart_four (by positivity), show A^4 = X from quart_four hx.le] at hf
  have hu : wt X (n+1) * a^4 * (A+a)^2 ≤ 4*A^2 := by
    rw [show a^4 = ((n+1:ℕ):ℝ) from quart_four (by positivity)]
    exact hf
  have hw := wt_nn hx (n+1)
  have hl : (A+a)*(A+b) ≤ (A+a)^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change wt X (n+1) * a ≤ 16 * (A*a/(A+a)-A*b/(A+b))
  rw [div_sub_div _ _ (by positivity) (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ wt X (n+1)*a * (A+a)^2 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ wt X (n+1)*a * (A+a)^2 * (4*a^3*(a-b)) :=
      le_mul_of_one_le_right (by positivity) (bound_mono hb hab he)
    _ = wt X (n+1)*a^4*(A+a)^2 * (4*(a-b)) := by ring
    _ ≤ 4*A^2*(4*(a-b)) := mul_le_mul_of_nonneg_right hu (by linarith)
    _ = _ := by ring

end ArcSieve
end

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

def rho (X : ℝ) (h : ℕ) := wt X h * quart h

lemma rho_nonneg (hx : 0 < X) (h : ℕ) : 0 ≤ rho X h :=
  mul_nonneg (wt_nn hx _) (Real.sqrt_nonneg _)

lemma sum_rho (hx : 0 < X) (n : ℕ) :
    ∑ h ∈ Ico 1 n, rho X h ≤ 16 * quart X := by
  let F := fun k : ℕ => ant X (k:ℝ)
  have hF (k : ℕ) : 0 ≤ F k ∧ F k ≤ quart X := by
    have h1 := quart_pos hx
    have h2 : 0 ≤ quart k := Real.sqrt_nonneg _
    unfold F ant
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ h ∈ range (n-1), 16*(F (h+1)-F h) := by
      apply sum_le_sum
      intro h _
      rw [Nat.add_comm 1 h]
      exact stepBound hx h
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_range_sub]
      linarith [(hF (n-1)).2,(hF 0).1]

lemma weightedSq {s : Finset ℕ} (w f : ℕ → ℝ) (hw : ∀ h, 0 ≤ w h) :
    (∑ i ∈ s, w i * f i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*f i)
  simpa only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (hw _)] using h

lemma weightedFourth {s : Finset ℕ} (w f : ℕ → ℝ) (hw : ∀ h, 0 ≤ w h) :
    (∑ i ∈ s, w i * f i)^4 ≤ (∑ i ∈ s, w i)^3 * ∑ i ∈ s, w i * f i ^ 4 := by
  have h1 := weightedSq (s:=s) w f hw
  have h2 := weightedSq (s:=s) w (fun i => f i^2) hw
  simp only [← pow_mul,show 2*2=4 by decide] at h2
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [← pow_mul,show 2*2=4 by decide,mul_pow] at h3
  rw [show 3=2+1 by decide,pow_succ (∑ i ∈ s, w i),mul_assoc]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

lemma modeFourth (hx : 0 < X) (S : Finset ℕ) (e : Pair) (w : ℕ → ℝ) :
    modes S w e X ^ 4 ≤ (16 * quart X)^3 *
      ∑ h ∈ Ico 1 (period e), rho X h * (‖transformR S w e h‖^4 / h) := by
  let f := fun h : ℕ => ‖transformR S w e h‖ / quart h
  have h0 : modes S w e X = ∑ h ∈ Ico 1 (period e), rho X h * f h := by
    apply sum_congr rfl
    intro h hh
    have hq := quart_pos (Nat.cast_pos.mpr (show 0<h from (mem_Ico.mp hh).1))
    unfold f rho
    field_simp
  rw [h0]
  apply (weightedFourth _ _ (rho_nonneg hx)).trans
  have hu : 0 ≤ ∑ h ∈ Ico 1 (period e), rho X h :=
    sum_nonneg fun h _ => rho_nonneg hx h
  have hp : 0 ≤ ∑ h ∈ Ico 1 (period e), rho X h * f h ^ 4 :=
    sum_nonneg fun h _ => mul_nonneg (rho_nonneg hx h) (by positivity)
  refine mul_le_mul (pow_le_pow_left₀ hu (sum_rho hx _) 3) ?_ hp
    (pow_nonneg (hu.trans (sum_rho hx _)) _)
  exact le_of_eq (sum_congr rfl fun h _ => by rw [show f h = _ from rfl,div_pow,quart_four (by positivity)])
end ArcSieve
end

-- Transpose the sum to apply the maximal fourth moment separately at each frequency.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

lemma transposeSum (he : ∀ e ∈ V, allowed N e) (f : Pair → ℕ → ℝ) :
    ∑ e ∈ V, ∑ h ∈ Ico 1 (period e), f e h =
      ∑ h ∈ Ico 1 (2*N), ∑ e ∈ V.filter (fun e => h < period e), f e h := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s:=Ico 1 (2*N))]
  apply sum_congr rfl
  intro e hV
  rw [← Finset.sum_filter]
  have hu := (periodBound (he e hV)).2
  apply sum_congr _ fun _ _ => rfl
  ext h
  simp only [mem_filter,mem_Ico]
  omega

lemma sumModes (hn : 8 ≤ N) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 2)
    (he : ∀ e ∈ V, allowed N e) (hx : 0 < X)
    (l r : Pair → ℕ) :
    ∑ e ∈ V, modes (segment (sample N) (l e) (r e)) w e X ^ 4 ≤
      16^4 * X * (400000000000 * (N:ℝ)^2 * ((sample N).card:ℝ)^2) := by
  let A := 400000000000 * (N:ℝ)^2 * ((sample N).card:ℝ)^2
  let J := fun e => segment (sample N) (l e) (r e)
  let F := fun e h => rho X h * (‖transformR (J e) w e h‖^4 / h)
  have hA : 0 ≤ A := by unfold A;positivity
  have hv : ∀ q ∈ sample N, ‖(w q:ℂ)‖ ≤ 2 := by
    intro q _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw q).1]; exact (hw q).2
  have hF (h : ℕ) (hh : 0 < h) :
      ∑ e ∈ V.filter (fun e => h < period e), F e h ≤ rho X h * A := by
    let T := V.filter (fun e => h < period e)
    have he' : ∀ e ∈ T, allowed N e := fun e hT => he e (mem_filter.mp hT).1
    have ht : ∀ e ∈ T, h < period e := fun _ hT => (mem_filter.mp hT).2
    have H := intervalFourth hn (Subset.refl (sample N)) (v:=fun q => (w q:ℂ)) hv hh he' ht l r
    unfold F
    rw [← Finset.mul_sum,← Finset.sum_div]
    apply mul_le_mul_of_nonneg_left _ (rho_nonneg hx h)
    rw [div_le_iff₀ (by positivity)]
    apply H.trans
    unfold A; exact le_of_eq (by ring)
  apply (sum_le_sum fun e (_ : e ∈ V) => modeFourth hx (J e) e w).trans
  rw [← Finset.mul_sum,transposeSum he F]
  have hq := quart_pos hx
  calc
    _ ≤ (16 * quart X)^3 * ∑ h ∈ Ico 1 (2*N), rho X h * A :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => hF h (mem_Ico.mp hh).1) (by positivity)
    _ ≤ (16 * quart X)^3 * (16 * quart X * A) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_rho hx _) hA) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← pow_succ,mul_pow,quart_four hx.le]
end ArcSieve
end

-- Choose the smoothing scale proportional to the sample size divided by the threshold.

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

def exceeds (N : ℕ) (Y : ℝ) (e : Pair) (l r : ℕ) :=
  let S := segment (sample N) l r
  S.Nonempty ∧ ∃ a b : ℝ, 0 < b ∧ b ≤ 2*Real.pi ∧
    Y ≤ |∑ q ∈ S.filter (fun q => Arc a b (val e q)), (li (N-q)-mean N S)|

lemma onePair {l r : ℕ} (hY : 0 < Y) (he : allowed N e) (hex : exceeds N Y e l r)
    (hX : X = 8*(sample N).card/Y) :
    let S := segment (sample N) l r
    Y^4 ≤ 12^4 * (modes S (plus N) e X ^ 4 + modes S ones e X ^ 4) := by
  let J := segment (sample N) l r
  have hs : J ⊆ sample N := segment_sub
  obtain ⟨hj,a,b,hb,hu,hy⟩ := hex
  have hm : 0 < ((sample N).card:ℝ) := Nat.cast_pos.mpr (hj.mono hs).card_pos
  have hx : 0 < X := by rw [hX];positivity
  have h := hy.trans (centered hs hj he hx hb hu)
  have hd : 4*(J.card:ℝ)/X ≤ Y/2 := by
    rw [div_le_iff₀ hx,hX]
    have hc : (J.card:ℝ) ≤ (sample N).card := by exact_mod_cast card_le_card hs
    field_simp
    linarith
  let A := modes J (plus N) e X
  let B := modes J ones e X
  change Y ≤ 4*(J.card:ℝ)/X + 2*A + 4*B at h
  change Y^4 ≤ 12^4 * (A^4 + B^4)
  have hh : Y ≤ 12 * max A B := by linarith [le_max_left A B,le_max_right A B]
  apply (pow_le_pow_left₀ hY.le hh 4).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total A B with hab|hab
  · rw [max_eq_right hab]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hab]; exact le_add_of_nonneg_right (by positivity)

def C0 : ℝ := 12^4 * 2 * 16^4 * 8 * 400000000000

lemma total (hn : 8 ≤ N) (hY : 0 < Y) (he : ∀ e ∈ V, allowed N e)
    (l r : Pair → ℕ) (hex : ∀ e ∈ V, exceeds N Y e (l e) (r e)) :
    (V.card:ℝ) * Y^5 ≤ C0 * (N:ℝ)^2 * ((sample N).card:ℝ)^3 := by
  rcases V.eq_empty_or_nonempty with hV|⟨e₀,h₀⟩
  · rw [hV,card_empty,Nat.cast_zero,zero_mul];unfold C0;positivity
  have hm : 0 < ((sample N).card:ℝ) :=
    Nat.cast_pos.mpr ((hex e₀ h₀).1.mono segment_sub).card_pos
  let X := 8*((sample N).card:ℝ)/Y
  have hx : 0 < X := by unfold X; positivity
  have h1 := sumModes hn (pbound N) he hx l r
  have h2 := sumModes hn (w:=ones) (by intro q;unfold ones;norm_num) he hx l r
  have hp := sum_le_sum fun e (h : e ∈ V) => onePair hY (he e h) (hex e h) (X:=X) rfl
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum, Finset.sum_add_distrib] at hp
  have hi := hp.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
  rw [show Y^5=Y^4*Y by ring,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hi hY.le).trans
  unfold X C0
  field_simp
  exact le_of_eq (by ring)
end ArcSieve
end

noncomputable section
namespace ArcSieve
open Finset Filter LixiangAnalyticNumberTheory.SieveMethods
open scoped Real Topology Classical ComplexConjugate
variable {N D m n a b p q h : ℕ} {X Y : ℝ}
variable {S : Finset ℕ} {V : Finset Pair} {v : ℕ → ℂ}
variable {c : ℤ} {k d : ℕ} {z : ℂ}
variable {w : ℕ → ℝ} {e : Pair}

lemma finish (hn : 8 ≤ N) (he : Even N) {t : ℝ} (ht : 0 < t) (V : Finset Pair)
    (hv : ∀ e ∈ V, allowed N e ∧ ∃ l r, exceeds N (t * scale N) e l r) :
    (V.card:ℝ) ≤ (C0*72^3) * rat N ^ 3 * (Real.log N)^4 / t^5 := by
  have hy := mul_pos ht (scale_pos hn)
  have ha : ∀ e ∈ V, allowed N e := fun e h => (hv e h).1
  have hb : ∀ e ∈ V, ∃ l r, exceeds N (t * scale N) e l r := fun e h => (hv e h).2
  choose! l r hs using hb
  have hm := total hn hy ha l r hs
  apply le_of_mul_le_mul_right _ (pow_pos hy 5)
  apply hm.trans
  have hc : 0 < C0 := by unfold C0; positivity
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (sample_bound hn he) 3)
    (show 0 ≤ C0 * (N:ℝ)^2 by positivity)).trans
  have hL := log_pos hn
  unfold scale
  exact le_of_eq (by field_simp)
end ArcSieve
end

theorem Conjectures.TriangleLogSaving.Us01 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let sample := fun N : ℕ => (Finset.range N).filter fun q =>
 N < 2*q ∧ 4*q ≤ 3*N ∧ Nat.Prime q ∧ rough N (N-q)
let Pair := Σ l : ℕ, ZMod l → ℂ
let mem := fun (N : ℕ) (e : Pair) =>
 let l := e.1
 let χ := e.2
 N < l ∧ l < 2*N ∧ Nat.Prime l ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
 (∀ x y, χ (x*y) = χ x * χ y) ∧ (∀ x, x ≠ 0 → ‖χ x‖ = 1) ∧
 (∃ x, x ≠ 0 ∧ χ x ≠ 1)
let val := fun (e : Pair) (q : ℕ) => e.2 (q : ZMod e.1)
let li := fun n : ℕ => (-1:ℝ)^n.primeFactorsList.length
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N → Even N →
let Q := sample N
let T := (N:ℝ)/(Real.log N)^2
let R := (N:ℝ)/Nat.totient N
∀ t : ℝ, 0 < t → ∀ V : Finset Pair,
 (∀ e ∈ V, mem N e ∧ ∃ l r : ℕ,
   let J := Q.filter (fun q => l ≤ q ∧ q ≤ r)
   let u := (∑ q ∈ J, li (N-q)) / J.card
   J.Nonempty ∧ ∃ a b : ℝ, 0 < b ∧ b ≤ 2*Real.pi ∧
    let A := fun q => ∃ y ∈ Set.Ico a (a+b), val e q = Complex.exp (Complex.I*y)
    t*T ≤ |∑ q ∈ J.filter A, (li (N-q)-u)|) →
 (V.card:ℝ) ≤ C*R^3*(Real.log N)^4/t^5) := by
  classical
  exact ⟨ArcSieve.C0 * 72^3, by unfold ArcSieve.C0; positivity,
    fun N hn he t ht V hv => ArcSieve.finish hn he ht V (by
      have hs : ArcSieve.sample N = (Finset.range N).filter (fun q =>
          N < 2*q ∧ 4*q ≤ 3*N ∧ Nat.Prime q ∧
          (∀ p ∈ Finset.Icc 2 N, Nat.Prime p → p^3 ≤ N → ¬ p ∣ (N-q))) := by
        ext i
        rw [ArcSieve.sample,Finset.mem_filter,Finset.mem_filter]
        rfl
      unfold ArcSieve.exceeds
      rw [hs]
      exact hv)⟩
