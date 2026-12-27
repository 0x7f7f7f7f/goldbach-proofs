import Mathlib

import Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitive
import Conjectures.TriangleLogSaving.Nz04

namespace TsLarge
open Finset Filter
open scoped Classical
noncomputable section

def pool (N : ℕ) : Finset ℕ := (range N).filter fun q =>
   N < 2*q ∧ 4*q ≤ 3*N ∧ Nat.Prime q ∧ MovingFactor.rough N (N-q)

/-- The unit progression of the affine upper sieve suffices. -/
lemma pool_bound : ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 8 ≤ N → Even N →
    ((pool N).card:ℝ) * (Real.log N)^2 ≤ D * ((N:ℝ)/N.totient) * N := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp MovingFactor.uniform
  let D := 2066 + (Real.log X)^2
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro N hN he
  have hn : 0 < N := by omega
  have ht : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  by_cases hx : X ≤ N
  · obtain ⟨y,hy,hyn,hu⟩ := hX N hx
    have hs : pool N ⊆ MovingFactor.fiber N 1 := by
      intro q hq
      obtain ⟨hq,a,b,c,d⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨hq,a,b⟩,c⟩,d⟩,one_dvd _⟩
    have hcnt := (card_le_card hs).trans (MovingFactor.fiber_le N 1 y hy hyn)
    rw [Nat.div_one] at hcnt
    have hu' := hu N 0 1 1 hn (even_iff_two_dvd.mp he) (Nat.coprime_one_left _)
      (by intro k hk; simp only [mem_Ico] at hk; omega)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) (sq_nonneg _)).trans
      (hu'.trans ?_)
    have hl : 2066 ≤ D := le_add_of_nonneg_right (sq_nonneg _)
    gcongr
  · have hq : ((pool N).card:ℝ) ≤ N := by
      exact_mod_cast (card_filter_le (range N) _).trans_eq (card_range N)
    have h₁ : (1:ℝ) ≤ (N:ℝ)/N.totient := (one_le_div ht).mpr (by exact_mod_cast Nat.totient_le N)
    have h₂ : Real.log N ≤ Real.log X :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_not_ge hx)
    have h₃ : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn)
    have hb : (Real.log N)^2 ≤ D * ((N:ℝ)/N.totient) := by
      refine (pow_le_pow_left₀ h₃ h₂ 2).trans ?_
      exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2066)).trans
        (le_mul_of_one_le_right (by positivity) h₁)
    rw [mul_comm]
    gcongr

def times (z : ℕ × ℕ) := z.1 * z.2
def pairs (Q : Finset ℕ) (n : ℕ) :=
  (Q ×ˢ Q).filter fun z => times z = n

lemma pairs_small {Q : Finset ℕ} (hp : ∀ u ∈ Q, Nat.Prime u) (n : ℕ) :
    (pairs Q n).card ≤ 2 := by
  by_cases h : (pairs Q n).Nonempty
  · obtain ⟨⟨u,v⟩,huv⟩ := h
    have ⟨h1,h2⟩ := mem_filter.mp huv
    have ⟨hu,hv⟩ := mem_product.mp h1
    have pu := hp u hu
    have sub : pairs Q n ⊆ {(u,v),(v,u)} := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨h3,h4⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp h3
      have he : u*v = x*y := h2.trans h4.symm
      have hd : u ∣ x*y := ⟨v,he.symm⟩
      rcases pu.dvd_mul.mp hd with hd|hd
      · have e := ((Nat.dvd_prime (hp x hx)).mp hd).resolve_left pu.ne_one
        subst x
        have := Nat.mul_left_cancel pu.pos he
        simp [this]
      · have e := ((Nat.dvd_prime (hp y hy)).mp hd).resolve_left pu.ne_one
        subst y
        have := Nat.mul_left_cancel pu.pos (he.trans (mul_comm x u))
        simp [this]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp h]

def conv (Q : Finset ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  ∑ z ∈ pairs Q n, b z.1 * b z.2

lemma in_box {Q : Finset ℕ} {N : ℕ} (hQ : ∀ u ∈ Q, Nat.Prime u ∧ u < N)
    (z : ℕ × ℕ) (hz : z ∈ Q ×ˢ Q) : times z ∈ Icc 1 (N^2) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  have ⟨h3,h4⟩ := hQ z.1 h1
  have ⟨h5,h6⟩ := hQ z.2 h2
  exact mem_Icc.mpr ⟨Nat.mul_pos h3.pos h5.pos, by
    rw [times,sq]; exact Nat.mul_le_mul h4.le h6.le⟩

lemma conv_l2 {N : ℕ} {Q : Finset ℕ} {b : ℕ → ℂ}
    (hQ : ∀ u ∈ Q, Nat.Prime u ∧ u < N) (hb : ∀ u ∈ Q, ‖b u‖ ≤ 1) :
    ∑ n ∈ Icc 1 (N^2), ‖conv Q b n‖^2 ≤ 2 * (Q.card:ℝ)^2 := by
  have one (n : ℕ) : ‖conv Q b n‖^2 ≤ 2 * ((pairs Q n).card:ℝ) := by
    have hcnt : ((pairs Q n).card:ℝ) ≤ 2 := by
      exact_mod_cast pairs_small (fun u hu => (hQ u hu).1) n
    have hl : ‖conv Q b n‖ ≤ (pairs Q n).card := by
      calc
        _ ≤ ∑ _z ∈ pairs Q n, (1:ℝ) := by
          refine norm_sum_le_of_le _ fun z hz => ?_
          obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hz).1
          rw [norm_mul]
          exact mul_le_one₀ (hb _ h1) (norm_nonneg _) (hb _ h2)
        _ = _ := by simp
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by
      rw [sq]; exact mul_le_mul_of_nonneg_right hcnt (by positivity))
  have hc : (Q ×ˢ Q).card = ∑ n ∈ Icc 1 (N^2), (pairs Q n).card :=
    card_eq_sum_card_fiberwise (f := times) (fun z hz => in_box hQ z hz)
  refine (sum_le_sum fun n _ => one n).trans_eq ?_
  rw [← mul_sum, ← Nat.cast_sum, ← hc, card_product, Nat.cast_mul, sq]

lemma conv_eval {N : ℕ} {Q : Finset ℕ} (hQ : ∀ u ∈ Q, Nat.Prime u ∧ u < N)
    (b g : ℕ → ℂ) (hg : ∀ u v, g (u*v) = g u * g v) :
    (∑ n ∈ Icc 1 (N^2), conv Q b n * g n) = (∑ q ∈ Q, b q * g q)^2 := by
  rw [sq (∑ q ∈ Q, b q * g q), sum_mul_sum, ← sum_product' Q Q,
    ← sum_fiberwise_of_maps_to (in_box hQ)]
  refine sum_congr rfl fun n _ => ?_
  rw [conv, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  have he : times z = n := (mem_filter.mp hz).2
  rw [← he, times, hg]
  ring

abbrev Entry := Σ l : ℕ, ZMod l → ℂ
def val (x : Entry) (n : ℕ) := x.2 (n : ZMod x.1)
def slice (E : Finset Entry) (q : ℕ) := E.filter fun x => x.1 = q
def atIdx (E : Finset Entry) (q : ℕ) := (slice E q).equivFin.symm

lemma entry_ext {x y : Entry} (hp : x.1.Prime) (hq : x.1 = y.1)
    (h : ∀ n, val x n = val y n) : x = y := by
  rcases x with ⟨p,f⟩
  rcases y with ⟨q,g⟩
  change p = q at hq
  subst q
  change Nat.Prime p at hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  have he : f = g := by
    funext x
    have hh := h x.val
    simpa only [val,ZMod.natCast_zmod_val] using hh
  rw [he]

def prim (q : ℕ) (g : ℕ → ℂ) : Prop :=
  g 1 = 1 ∧
  (∀ m n : ℕ, g (m*n) = g m * g n) ∧
  (∀ n : ℕ, g (n+q) = g n) ∧
  (∀ n : ℕ, Nat.Coprime n q → ‖g n‖ = 1) ∧
  (∀ n : ℕ, ¬ Nat.Coprime n q → g n = 0) ∧
  (∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
    ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ g a ≠ 1)

lemma is_prim (l : ℕ) (χ : ZMod l → ℂ) (hl : Nat.Prime l)
    (h0 : χ 0 = 0) (h1 : χ 1 = 1) (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (hu : ∀ x, x ≠ 0 → ‖χ x‖ = 1) (hn : ∃ x, x ≠ 0 ∧ χ x ≠ 1) :
    prim l (fun n : ℕ => χ n) := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  have iff (n : ℕ) : n.Coprime l ↔ (n : ZMod l) ≠ 0 := by
    rw [Nat.coprime_comm, hl.coprime_iff_not_dvd,Ne,ZMod.natCast_eq_zero_iff]
  refine ⟨by simpa, fun x y => by simp [hm], fun n => by simp, ?_, ?_, ?_⟩
  · exact fun n h => hu _ ((iff n).mp h)
  · intro n h
    have he : (n : ZMod l) = 0 := not_not.mp (mt (iff n).mpr h)
    simpa only [he] using h0
  · intro d _ hd hd'
    have hd1 := ((Nat.dvd_prime hl).mp hd).resolve_right hd'.ne
    obtain ⟨x,hx,hne⟩ := hn
    exact ⟨x.val,(iff _).mpr (by simpa using hx),by rw [hd1, Nat.mod_one, Nat.mod_one],by simpa using hne⟩

/-- Group the actual exceptional set by its modulus. There is no multiplicity
loss since every residue class is represented by a natural number. -/
lemma exceptional_bound (N : ℕ) (hN : 8 ≤ N)
    (E : Finset Entry) (Q : Finset ℕ) (b : ℕ → ℂ) (u : ℝ) (hu : 0 ≤ u)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p < N)
    (hb : ∀ p ∈ Q, ‖b p‖ ≤ 1)
    (hE : ∀ x ∈ E, x.1 ∈ Icc 1 (2*N) ∧ Nat.Prime x.1 ∧ prim x.1 (val x) ∧
      u ≤ ‖∑ p ∈ Q, b p * val x p‖) :
    (E.card:ℝ) * u^4 ≤ 10 * (N:ℝ)^2 * (Q.card:ℝ)^2 := by
  let k (q : ℕ) := (slice E q).card
  let g (q : ℕ) (i : Fin (k q)) := val (atIdx E q i).val
  have dat (q : ℕ) (i : Fin (k q)) :
      (atIdx E q i).val.1 = q ∧ Nat.Prime (atIdx E q i).val.1 ∧ prim q (g q i) ∧
      u ≤ ‖∑ p ∈ Q, b p * g q i p‖ := by
    obtain ⟨hm,he⟩ := mem_filter.mp (atIdx E q i).property
    have h := hE _ hm
    have hg := h.2.2.1
    rw [he] at hg
    exact ⟨he,h.2.1,hg,h.2.2.2⟩
  have diff (q : ℕ) (i j : Fin (k q)) (hne : i ≠ j) : ∃ n, g q i n ≠ g q j n := by
    by_contra! hc
    apply hne
    apply (atIdx E q).injective
    exact Subtype.ext (entry_ext (dat q i).2.1 ((dat q i).1.trans (dat q j).1.symm) hc)
  let a := conv Q b
  have ls := Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitive
    (N^2) (2*N) (by nlinarith) (by omega) k g
    (fun q _ _ => ⟨diff q,fun i => (dat q i).2.2.1⟩) a
  have hc : (E.card:ℝ) = ∑ q ∈ Icc 1 (2*N), (k q : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℝ) (card_eq_sum_card_fiberwise (f := Sigma.fst)
      (fun x hx => (hE x hx).1))
  have hh (q : ℕ) (i : Fin (k q)) :
      u^4 ≤ ‖∑ n ∈ Icc 1 (N^2), a n * g q i n‖^2 := by
    rw [show a = conv Q b from rfl, conv_eval hQ b _ (dat q i).2.2.1.2.1,
      norm_pow, ← pow_mul]
    exact pow_le_pow_left₀ hu (dat q i).2.2.2 4
  rw [hc,sum_mul]
  refine le_trans ?_ (ls.trans ?_)
  · refine sum_le_sum fun q hq => ?_
    have hq1 := (mem_Icc.mp hq).1
    have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hr : 1 ≤ (q:ℝ) / q.totient :=
      (one_le_div ht).mpr (by exact_mod_cast Nat.totient_le q)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hr)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => hh q i)
  · have hb' : ((N^2 - 1 + (2*N)^2:ℕ):ℝ) ≤ 5*(N:ℝ)^2 := by
      exact_mod_cast (show N^2 - 1 + (2*N)^2 ≤ 5*N^2 by nlinarith [Nat.sub_le (N^2) 1])
    calc
      _ ≤ 5 * (N:ℝ)^2 * (2 * (Q.card:ℝ)^2) := mul_le_mul hb' (conv_l2 hQ hb)
        (by positivity) (by positivity)
      _ = _ := by ring

lemma simplify_bound (x q t n l R D : ℝ) (ht : 0 < t) (hn : 0 < n) (hl : 0 < l)
    (hq : 0 ≤ q) (h1 : q*l^2 ≤ D*R*n)
    (h2 : x * (t*(n/l^2))^4 ≤ 10*n^2*q^2) :
    x ≤ 10*D^2 * R^2 * l^4 / t^4 := by
  have h3 := (le_div_iff₀ (by positivity : 0 < l^2)).mpr h1
  have hz := h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h3 2)
    (by positivity))
  apply (mul_le_mul_iff_left₀ (show 0 < (t*(n/l^2))^4 by positivity)).mp
  exact hz.trans_eq (by field_simp)

end
end TsLarge
open TsLarge


/- TS01. We use the verified affine upper sieve of Nz04 on the unit progression, then the verified primitive large sieve of Bombieri on the product coefficients. -/
theorem Conjectures.TriangleLogSaving.Ts01 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N → Even N →
 let T := (N:ℝ)/(Real.log N)^2
 let R := (N:ℝ)/Nat.totient N
 let Q := (Finset.range N).filter fun q =>
   N < 2*q ∧ 4*q ≤ 3*N ∧ Nat.Prime q ∧ rough N (N-q)
 ∀ b : ℕ → ℂ, (∀ q ∈ Q, ‖b q‖ ≤ 1) → ∀ t : ℝ, 0 < t →
 ∀ E : Finset (Σ l : ℕ, ZMod l → ℂ),
  (∀ e ∈ E, let l := e.1
             let χ := e.2
             N < l ∧ l < 2*N ∧ Nat.Prime l ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
             (∀ x y, χ (x*y) = χ x * χ y) ∧
             (∀ x, x ≠ 0 → ‖χ x‖ = 1) ∧ (∃ x, x ≠ 0 ∧ χ x ≠ 1) ∧
             t*T ≤ ‖∑ q ∈ Q, b q * χ (q : ZMod l)‖) →
  (E.card:ℝ) ≤ C * R^2 * (Real.log N)^4 / t^4) := by
  classical
  obtain ⟨D,hd,hpool⟩ := pool_bound
  refine ⟨10*D^2,by positivity,?_⟩
  intro N hN he T R Q b hb t ht E hE
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp (u : ℕ) (hu : u ∈ Q) : Nat.Prime u ∧ u < N := by
    obtain ⟨hu,_,_,h,_⟩ := Finset.mem_filter.mp hu
    exact ⟨h,Finset.mem_range.mp hu⟩
  have eq : Q = pool N := by
    ext u
    unfold Q pool
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  refine simplify_bound E.card Q.card t N (Real.log N) R D ht (by positivity) hl
    (by positivity) (by rw [eq]; exact hpool N hN he) ?_
  have hu : 0 ≤ t*T := by unfold T; positivity
  refine exceptional_bound N hN E Q b (t*T) hu hp hb ?_
  rintro ⟨q,χ⟩ h
  obtain ⟨hn,hq,p,h0,h1,hm,hχ,hne,hs⟩ := hE ⟨q,χ⟩ h
  exact ⟨Finset.mem_Icc.mpr ⟨p.one_lt.le,hq.le⟩,p,is_prim q χ p h0 h1 hm hχ hne,hs⟩
