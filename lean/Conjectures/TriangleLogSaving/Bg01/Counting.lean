import Mathlib

open Finset
open scoped Classical

noncomputable section
namespace TLS01


def smooth (L : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, x => f x
  | k+1, x => (∑ i ∈ range L, smooth L f k (x+i)) / L

lemma smooth_shift (L : ℕ) (f : ℕ → ℝ) (a k x : ℕ) :
    smooth L (fun t => f (t+a)) k x = smooth L f k (x+a) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [smooth, smooth]
    congr 1
    exact sum_congr rfl fun i _ => by rw [ih, Nat.add_right_comm x i a]

lemma smooth_nn (L k : ℕ) {f : ℕ → ℝ} (hn : ∀ i, 0 ≤ f i) (x : ℕ) :
    0 ≤ smooth L f k x := by
  induction k generalizing x with
  | zero => exact hn x
  | succ k ih =>
    rw [smooth]
    exact div_nonneg (sum_nonneg fun i _ => ih _) (by positivity)

lemma smooth_cover {L : ℕ} (hL : 0 < L) (k N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ x ∈ range N, f (x+k*L) ≤ ∑ x ∈ range (N+k*L), smooth L f k x := by
  induction k generalizing f with
  | zero => simp [smooth]
  | succ k ih =>
    have ha (j : ℕ) (hj : j ∈ range L) :
        ∑ x ∈ range (N+k*L), smooth L f k (x+L) ≤
        ∑ x ∈ range (N+(k+1)*L), smooth L f k (x+j) := by
      have hj' := mem_range.mp hj
      let S := (range (N+k*L)).image (fun x => x+(L-j))
      have hs : S ⊆ range (N+(k+1)*L) := by
        intro u hu
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        rw [mem_range] at hx ⊢
        rw [Nat.succ_mul]
        omega
      have hle := sum_le_sum_of_subset_of_nonneg hs (f := fun x => smooth L f k (x+j))
        (fun _ _ _ => smooth_nn L k hf _)
      unfold S at hle
      rw [sum_image (by intro x _ y _ h; exact Nat.add_right_cancel h)] at hle
      convert hle using 1
      exact sum_congr rfl fun x _ => by congr 1; omega
    specialize ih (fun i => f (i+L)) (fun i => hf _)
    simp only [smooth_shift] at ih
    calc
      _ = ∑ x ∈ range N, f (x+k*L+L) := by simp [Nat.succ_mul, Nat.add_assoc]
      _ ≤ _ := ih
      _ ≤ _ := by
        simp only [smooth, ← sum_div]
        rw [le_div_iff₀ (by positivity : (0:ℝ) < L), sum_comm (s := range (N+(k+1)*L))]
        simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm (L:ℝ)] using
          (sum_le_sum ha)

lemma periodic_eq_mod {f : ℕ → ℝ} {p : ℕ} (hp : ∀ x, f (x+p) = f x) (x : ℕ) :
    f x = f (x % p) := by
  have hd (k : ℕ) : f (x % p + k*p) = f (x % p) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  simpa [Nat.mul_comm (x / p) p, Nat.mod_add_div] using hd (x / p)

lemma cycle_sum {f : ℕ → ℝ} {p : ℕ} (hp : ∀ x, f (x+p) = f x) (x : ℕ) :
    ∑ i ∈ range p, f (x+i) = ∑ i ∈ range p, f i := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h := sum_range_succ' (fun i => f (x+i)) p
    rw [sum_range_succ, ih, hp] at h
    simpa only [Nat.succ_add, Nat.add_succ, Nat.add_zero] using
      (add_right_cancel (show (∑ i ∈ range p, f (x+(i+1))) + f (x+0) =
        (∑ i ∈ range p, f i) + f (x+0) by simpa using h.symm))

lemma partial_cycle {f : ℕ → ℝ} {p : ℕ} (hp : ∀ x, f (x+p) = f x) (N : ℕ) :
    ∑ i ∈ range N, f i =
      (N / p : ℕ) * (∑ i ∈ range p, f i) + ∑ i ∈ range (N % p), f i := by
  have h (k : ℕ) : ∑ i ∈ range (k*p+N % p), f i =
      (k:ℝ) * (∑ i ∈ range p, f i) + ∑ i ∈ range (N % p), f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, sum_range_add, ih, cycle_sum hp]
      push_cast
      ring
  simpa [Nat.mul_comm (N / p) p, Nat.div_add_mod] using h (N / p)

lemma smooth_period {f : ℕ → ℝ} {p : ℕ} (hp : ∀ x, f (x+p) = f x) {L : ℕ} (hL : 0 < L) (k : ℕ) :
    (∀ x, smooth L f k (x+p) = smooth L f k x) ∧
    ∑ x ∈ range p, smooth L f k x = ∑ x ∈ range p, f x := by
  induction k with
  | zero => exact ⟨hp,rfl⟩
  | succ k ih =>
    constructor
    · intro x
      rw [smooth, smooth]
      congr 1
      exact sum_congr rfl fun i _ => by rw [Nat.add_right_comm, ih.1]
    · simp only [smooth, ← sum_div]
      rw [sum_comm]
      simp_rw [show ∀ i, ∑ x ∈ range p, smooth L f k (x+i) = ∑ x ∈ range p, f x from
        fun i => by simpa only [Nat.add_comm i] using (cycle_sum ih.1 i).trans ih.2]
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

lemma smooth_zero {f : ℕ → ℝ} {p L : ℕ} (hp : ∀ x, f (x+p) = f x)
    (hL : 0 < L) (hp' : 0 < p) (hz : ∑ x ∈ range p, f x = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) (k x : ℕ) :
    |smooth L f k x| ≤ ((p:ℝ)/L)^k * B := by
  induction k generalizing x with
  | zero => simpa [smooth] using hb x
  | succ k ih =>
    obtain ⟨hper, hsum⟩ := smooth_period hp hL k
    have hpx (i : ℕ) : smooth L f k (x+(i+p)) = smooth L f k (x+i) := by
      rw [← Nat.add_assoc, hper]
    have hcy := (cycle_sum hper x).trans (hsum.trans hz)
    rw [smooth, abs_div, Nat.abs_cast, partial_cycle hpx, hcy, mul_zero, zero_add]
    apply (div_le_div_of_nonneg_right
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ih (x+i)))) (by positivity)).trans
    rw [sum_const, card_range, nsmul_eq_mul]
    have hle : ((L % p : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt L hp').le
    calc
      _ ≤ (p:ℝ) * (((p:ℝ)/L)^k * B) / L := by gcongr
      _ = _ := by rw [pow_succ]; ring



lemma smooth_sum {ι : Type*} (L k x : ℕ) (s : Finset ι) (g : ι → ℕ → ℝ) :
    smooth L (fun t => ∑ i ∈ s, g i t) k x = ∑ i ∈ s, smooth L (g i) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [smooth, ih, ← sum_div]
    rw [sum_comm]

lemma smooth_sq {p L : ℕ} {f : ℕ → ℝ} (hp : ∀ x, f (x+p) = f x)
    (hp0 : 0 < p) (hpL : p ≤ L) (k x : ℕ) :
    smooth L (fun t => f t ^ 2) (k+1) x ≤ 2 * (∑ i ∈ range p, f i ^ 2) / p := by
  let F := smooth L (fun t => f t ^ 2) k
  have hnn (t : ℕ) : 0 ≤ F t := smooth_nn _ _ (fun _ => sq_nonneg _) t
  have hL := hp0.trans_le hpL
  obtain ⟨hper,hsum⟩ := smooth_period (f := fun t => f t ^ 2) (p := p)
    (show ∀ t, f (t+p)^2 = f t^2 by intro t; rw [hp]) hL k
  have hpx (i : ℕ) : F (x+(i+p)) = F (x+i) := by rw [← Nat.add_assoc]; exact hper _
  have hcy : ∑ i ∈ range p, F (x+i) = ∑ i ∈ range p, f i ^ 2 :=
    (cycle_sum hper x).trans hsum
  change (∑ i ∈ range L, F (x+i)) / L ≤ _
  rw [partial_cycle hpx, hcy, div_le_div_iff₀ (by positivity) (by positivity)]
  have hlast := (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mod_lt L hp0).le) (f := fun i => F (x+i))
      (fun _ _ _ => hnn _)).trans_eq hcy
  have hn : 0 ≤ ∑ i ∈ range p, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hmul : ((L / p : ℕ) : ℝ)*p + p ≤ 2*L :=
    by exact_mod_cast (show L/p*p+p ≤ 2*L by have := Nat.div_mul_le_self L p; omega)
  calc
    _ ≤ (((L / p : ℕ) : ℝ)*(∑ i ∈ range p, f i ^ 2) + (∑ i ∈ range p, f i ^ 2))*p :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hlast) (by positivity)
    _ = (((L / p : ℕ) : ℝ)*p+p) * (∑ i ∈ range p, f i ^ 2) := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hmul hn]

lemma cycle_orthogonal {p q : ℕ} {f g : ℕ → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (hf : ∀ x, f (x+p) = f x) (hg : ∀ x, g (x+q) = g x)
    (hz : ∑ i ∈ range p, f i = 0) :
    ∑ x ∈ range (p*q), f x * g x = 0 := by
  let S := range p ×ˢ range q
  let r (x : ℕ) := (x % p, x % q)
  have hsub : (range (p*q)).image r ⊆ S := by
    intro z hz'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz'
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ hq)⟩
  have hinj : Set.InjOn r (range (p*q) : Set ℕ) := by
    intro x hx y hy heq
    have h1 : x ≡ y [MOD p] := congrArg Prod.fst heq
    have h2 : x ≡ y [MOD q] := congrArg Prod.snd heq
    have h3 : x % (p*q) = y % (p*q) := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at h3
  have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj]; simp [S])
  calc
    _ = ∑ z ∈ S, f z.1 * g z.2 := by
      rw [← heq, sum_image hinj]
      exact sum_congr rfl fun x _ => congrArg₂ (· * ·) (periodic_eq_mod hf x) (periodic_eq_mod hg x)
    _ = _ := by rw [sum_product]; simp only [← mul_sum, ← sum_mul, hz, zero_mul]



def discrepancy (S : Finset ℕ) (w : ℕ → ℝ) (a p z : ℕ) : ℝ :=
  ∑ x ∈ S, w x * ((if (x+a) % p = z % p then (1:ℝ) else 0) - 1 / p)

lemma disc_period (S : Finset ℕ) (w : ℕ → ℝ) (a p z : ℕ) :
    discrepancy S w a p (z+p) = discrepancy S w a p z := by
  simp [discrepancy, Nat.add_mod_right]

lemma disc_zero (S : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ z ∈ range p, discrepancy S w a p z = 0 := by
  unfold discrepancy
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [← mul_sum, sum_sub_distrib]
  have heq : ∑ z ∈ range p, (if (x+a) % p = z % p then (1:ℝ) else 0) = 1 := by
    convert sum_ite_eq_of_mem (range p) ((x+a) % p) (fun _ => (1:ℝ))
      (mem_range.mpr (Nat.mod_lt _ hp)) using 1
    exact sum_congr rfl fun z hz => by rw [Nat.mod_eq_of_lt (mem_range.mp hz)]
  rw [heq, sum_const, card_range, nsmul_eq_mul, mul_one_div, div_self (by positivity),
    sub_self, mul_zero]

lemma disc_dot (S : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) {p : ℕ} (hp : 0 < p)
    {f : ℕ → ℝ} (hf : ∀ z, f (z+p) = f z) (hz : ∑ z ∈ range p, f z = 0) :
    ∑ z ∈ range p, discrepancy S w a p z * f z = ∑ x ∈ S, w x * f (x+a) := by
  simp only [discrepancy, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, hz, mul_zero, sub_zero]
  rw [periodic_eq_mod hf (x+a)]
  congr 1
  convert sum_ite_eq_of_mem (range p) ((x+a) % p) f (mem_range.mpr (Nat.mod_lt _ hp)) using 1
  exact sum_congr rfl fun z hz' => by rw [Nat.mod_eq_of_lt (mem_range.mp hz'), ite_mul, one_mul, zero_mul]

lemma disc_bound {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ x ∈ S, |w x| ≤ 1)
    (a : ℕ) {p : ℕ} (hp : 0 < p) (z : ℕ) :
    |discrepancy S w a p z| ≤ S.card := by
  have h : (1:ℝ) / p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hp)
  have hn : 0 ≤ (1:ℝ)/p := by positivity
  unfold discrepancy
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ S, (1:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _)).trans ?_
      rw [one_mul]
      rw [abs_le]
      split <;> constructor <;> linarith
    _ = _ := by simp

lemma periodic_mul_period {p : ℕ} {f : ℕ → ℝ} (hp : ∀ x, f (x+p) = f x) (k x : ℕ) :
    f (x+p*k) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]

def Band (T : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ T^215 ≤ p ∧ p < T^232

lemma smooth_orth {T : ℕ} (hT : 100 ≤ T) {P : Finset ℕ} (hP : Band T P)
    {g : ℕ → ℕ → ℝ} (hp : ∀ p ∈ P, ∀ x, g p (x+p) = g p x)
    (hz : ∀ p ∈ P, ∑ x ∈ range p, g p x = 0)
    (hb : ∀ p ∈ P, ∀ x, |g p x| ≤ (T:ℝ)^325)
    {p q : ℕ} (h1 : p ∈ P) (h2 : q ∈ P) (hne : p ≠ q) (x : ℕ) :
    smooth (T^500) (fun z => g p z * g q z) 40 x ≤ 1 / (T:ℝ)^464 := by
  obtain ⟨hpp,_,hp'⟩ := hP p h1
  obtain ⟨hqp,_,hq'⟩ := hP q h2
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have ht' : (0:ℝ) < T := by linarith
  have hL : 0 < T^500 := by positivity
  have hpq : (p:ℝ)*q ≤ (T:ℝ)^464 := by
    rw [show (T:ℝ)^464 = (T:ℝ)^232 * (T:ℝ)^232 from pow_add (T:ℝ) 232 232]
    exact_mod_cast Nat.mul_le_mul hp'.le hq'.le
  have hper : ∀ z, g p (z+p*q) * g q (z+p*q) = g p z * g q z := by
    intro z
    rw [periodic_mul_period (hp _ h1), Nat.mul_comm p, periodic_mul_period (hp _ h2)]
  have hzero := cycle_orthogonal hpp.pos hqp.pos
    ((Nat.coprime_primes hpp hqp).mpr hne) (hp _ h1) (hp _ h2) (hz _ h1)
  have hbb : ∀ z, |g p z * g q z| ≤ (T:ℝ)^325 * T^325 := fun z => by
    rw [abs_mul]
    exact mul_le_mul (hb _ h1 z) (hb _ h2 z) (abs_nonneg _) (by positivity)
  apply (le_abs_self _).trans
  refine (smooth_zero (f := fun z => g p z * g q z) hper hL (Nat.mul_pos hpp.pos hqp.pos) hzero (by positivity) hbb 40 x).trans ?_
  push_cast
  calc
    _ ≤ ((T:ℝ)^464 / (T:ℝ)^500)^40 * (T^325 * (T:ℝ)^325) := by gcongr
    _ ≤ _ := by
      rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ ht (by decide)



lemma power_le {T : ℕ} (ht : 0 < T) {a b : ℕ} (h : a ≤ b) : T^a ≤ T^b :=
  Nat.pow_le_pow_right ht h

lemma power_lt {T : ℕ} (ht : 1 < T) {a b : ℕ} (h : a < b) : T^a < T^b :=
  Nat.pow_lt_pow_right ht h

lemma power_product (T a b c : ℕ) (h : a+b = c) : T^c = T^a * T^b := by
  subst c; exact pow_add T a b

lemma power_iterate (T a b c : ℕ) (h : a*b = c) : T^c = (T^a)^b := by
  subst c; exact pow_mul T a b

lemma power_step (T a b : ℕ) (h : a+1 = b) : T^b = T * T^a := by
  subst b; exact pow_succ' T a




def energy (P : Finset ℕ) (g : ℕ → ℕ → ℝ) := ∑ p ∈ P, ∑ i ∈ range p, g p i ^ 2

set_option maxHeartbeats 900000 in
lemma mean_square {T : ℕ} (hT : 100 ≤ T) {P : Finset ℕ} (hP : Band T P)
    {g : ℕ → ℕ → ℝ} (hp : ∀ p ∈ P, ∀ x, g p (x+p) = g p x)
    (hz : ∀ p ∈ P, ∑ x ∈ range p, g p x = 0)
    (hb : ∀ p ∈ P, ∀ x, |g p x| ≤ (T:ℝ)^325) (x : ℕ) :
    smooth (T^500) (fun z => (∑ p ∈ P, g p z)^2) 40 x ≤
      1 + 2 * energy P g / (T:ℝ)^215 := by
  have htn : 1 ≤ T := by omega
  have ht : (1:ℝ) ≤ T := by exact_mod_cast htn
  have hpos : (0:ℝ) < T := by linarith
  let U := 1 / (T:ℝ)^464
  let D (p : ℕ) := 2 * (∑ i ∈ range p, g p i ^ 2) / (T:ℝ)^215
  have hcard : (P.card:ℝ) ≤ (T:ℝ)^232 := by
    have hs : P ⊆ range (T^232) := fun p h => mem_range.mpr (hP _ h).2.2
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have hpair (p : ℕ) (h1 : p ∈ P) (q : ℕ) (h2 : q ∈ P) :
      smooth (T^500) (fun z => g p z * g q z) 40 x ≤ U + if p = q then D p else 0 := by
    by_cases he : p = q
    · subst q
      simp only [↓reduceIte]
      have hposp := (hP _ h1).1.pos
      have htP := power_le htn (by decide : 232 ≤ 500)
      have hle : p ≤ T^500 := le_trans (hP _ h1).2.2.le htP
      simp only [← sq]
      have hsq := smooth_sq (L := T^500) (f := g p) (hp _ h1) hposp hle 39 x
      rw [show (39:ℕ)+1 = 40 by decide] at hsq
      refine hsq.trans (le_add_of_nonneg_of_le (by unfold U; positivity) ?_)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (hP _ h1).2.1)
    · simp only [he,↓reduceIte,add_zero]
      exact smooth_orth hT hP hp hz hb h1 h2 he x
  have hsum : smooth (T^500) (fun z => (∑ p ∈ P, g p z)^2) 40 x =
      ∑ p ∈ P, ∑ q ∈ P, smooth (T^500) (fun z => g p z * g q z) 40 x := by
    simp only [sq, sum_mul]
    simp only [mul_sum]
    rw [smooth_sum (g := fun p z => ∑ q ∈ P, g p z * g q z)]
    exact sum_congr rfl fun p _ => smooth_sum _ _ _ _ (fun q z => g p z * g q z)
  rw [hsum]
  refine (sum_le_sum fun p h1 => sum_le_sum (hpair p h1)).trans ?_
  have hdiag : ∀ p ∈ P, (∑ q ∈ P, (U + if p = q then D p else 0)) =
      (P.card:ℝ) * U + D p := fun p hp' => by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq_of_mem _ _ _ hp']
  rw [sum_congr rfl hdiag, sum_add_distrib, sum_const, nsmul_eq_mul]
  have h1 : (P.card:ℝ) * ((P.card:ℝ)*U) ≤ 1 := by
    rw [← mul_assoc, ← sq]
    unfold U
    rw [mul_one_div, div_le_one (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) hcard 2).trans_eq (pow_mul (T:ℝ) 232 2).symm
  exact add_le_add h1 (by unfold D energy; rw [← sum_div, ← mul_sum])

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 65536 in
lemma variance_numeric {X V : ℝ} (hX : 100 ≤ X)
    (h : V ^ 2 ≤ X^325 * (X^501 * (1 + 2 * V / X^215))) : V ≤ X^615 := by
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  by_contra! hV
  have hi : X^215 ≤ V := (pow_le_pow_right₀ hx1 (by decide : 215 ≤ 615)).trans hV.le
  have hv : 0 < V := lt_of_lt_of_le (pow_pos hx 215) hi
  have hv' : V^2 ≤ (3*X^611)*V := by
    calc
      _ ≤ _ := h
      _ ≤ X^325 * (X^501 * (3*V / X^215)) := by
        gcongr
        field_simp
        linarith
      _ = _ := by field_simp
  rw [sq] at hv'
  have h3 : 3 ≤ X^4 := by linarith [show X ≤ X^4 by simpa using
    (pow_le_pow_right₀ hx1 (by decide : 1 ≤ 4))]
  apply hV.not_ge
  calc
    _ ≤ 3 * X^611 := le_of_mul_le_mul_right hv' hv
    _ ≤ X^4 * X^611 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := (pow_add _ 4 611).symm

set_option maxHeartbeats 850000 in
set_option maxRecDepth 65536 in
lemma energy_le {T : ℕ} (hT : 100 ≤ T) {P : Finset ℕ} (hP : Band T P)
    {S : Finset ℕ} (hS : S ⊆ range (T^325))
    {w : ℕ → ℝ} (hw : ∀ x ∈ S, |w x| ≤ 1) :
    energy P (discrepancy S w (40*T^500)) ≤ (T:ℝ)^615 := by
  let a := 40*T^500
  let g := discrepancy S w a
  let G (x : ℕ) := ∑ p ∈ P, g p x
  have ht : (100:ℝ) ≤ T := by exact_mod_cast hT
  have hpos : (0:ℝ) < T := by linarith
  have hcard : (S.card : ℝ) ≤ (T:ℝ)^325 :=
    by exact_mod_cast (card_le_card hS).trans_eq (card_range _)
  have hper : ∀ p ∈ P, ∀ x, g p (x+p) = g p x := fun p _ => disc_period S w a p
  have hz : ∀ p ∈ P, ∑ z ∈ range p, g p z = 0 :=
    fun p hp => disc_zero S w a (hP _ hp).1.pos
  have hb : ∀ p ∈ P, ∀ x, |g p x| ≤ (T:ℝ)^325 := fun p hp x =>
    (disc_bound hw a (hP _ hp).1.pos x).trans hcard
  have heq : energy P g = ∑ x ∈ S, w x * G (x+a) := by
    unfold energy G
    simp only [sq, mul_sum]
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun p hp => disc_dot S w a (hP _ hp).1.pos (hper p hp) (hz p hp)
  have hs : ∑ x ∈ S, w x ^ 2 ≤ (T:ℝ)^325 := by
    refine le_trans ?_ hcard
    have hle : ∀ x ∈ S, w x ^ 2 ≤ (1:ℝ) :=
      fun x hx => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hw x hx) 2
    simpa using sum_le_sum hle
  have hg : ∑ x ∈ S, G (x+a) ^ 2 ≤ (T:ℝ)^501 * (1+2*energy P g / (T:ℝ)^215) := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans ?_
    refine (smooth_cover (show 0 < T^500 by positivity) 40 (T^325)
      (fun i => G i ^ 2) (fun _ => sq_nonneg _)).trans ?_
    refine (sum_le_sum fun i _ => mean_square hT hP hper hz hb i).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hv : 0 ≤ energy P g := by unfold energy; positivity
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    calc
      _ ≤ (T:ℝ)^500 + 40*(T:ℝ)^500 := add_le_add (pow_le_pow_right₀ (by linarith : 1 ≤ (T:ℝ)) (by decide : 325 ≤ 500)) le_rfl
      _ ≤ (T:ℝ)^500 * T := by
        have hh := mul_le_mul_of_nonneg_left (show (41:ℝ) ≤ T by linarith)
          (show 0 ≤ (T:ℝ)^500 by positivity)
        linarith only [hh]
      _ = _ := (pow_succ _ 500).symm
  apply variance_numeric ht
  change energy P g ^ 2 ≤ _
  calc
    _ = (∑ x ∈ S, w x * G (x+a))^2 := by rw [heq]
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq S w (fun x => G (x+a))
    _ ≤ _ := mul_le_mul hs hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)



def hit (P : Finset ℕ) (a b : ℕ) :=
  ∑ p ∈ P, ((if a % p = b % p then (1:ℝ) else 0) - 1/p)

lemma energy_pair {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (S U : Finset ℕ) (w v : ℕ → ℝ) (a : ℕ) :
    ∑ x ∈ S, ∑ y ∈ U, w x * v y * hit P x y =
    ∑ p ∈ P, ∑ i ∈ range p, discrepancy S w a p i * discrepancy U v a p i := by
  have heq (p x y : ℕ) : (x+a) % p = (y+a) % p ↔ x % p = y % p := by
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel' a h
    · exact fun h => Nat.ModEq.add_right a h
  symm
  calc
    _ = ∑ p ∈ P, ∑ x ∈ S, w x * discrepancy U v a p (x+a) := by
      refine sum_congr rfl fun p hp' => ?_
      exact disc_dot S w a (hp p hp') (disc_period U v a p) (disc_zero U v a (hp p hp'))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only [discrepancy, hit, mul_sum, heq, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun p _ => by simp only [eq_comm]

lemma bilinear {T : ℕ} (hT : 100 ≤ T) {P : Finset ℕ} (hP : Band T P)
    {S U : Finset ℕ} (hS : S ⊆ range (T^325)) (hU : U ⊆ range (T^325))
    {w v : ℕ → ℝ} (hw : ∀ x ∈ S, |w x| ≤ 1) (hv : ∀ x ∈ U, |v x| ≤ 1) :
    |∑ x ∈ S, ∑ y ∈ U, w x * v y * hit P x y| ≤ (T:ℝ)^615 := by
  let a := 40*T^500
  rw [energy_pair (fun p h => (hP p h).1.pos) S U w v a]
  have haux (f g : ℕ → ℕ → ℝ) :
      |∑ p ∈ P, ∑ i ∈ range p, f p i * g p i| ≤ (energy P f + energy P g) / 2 := by
    calc
      _ ≤ ∑ p ∈ P, ∑ i ∈ range p, (f p i ^ 2 + g p i ^ 2) / 2 := by
        apply (abs_sum_le_sum_abs _ _).trans
        refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (f p i + g p i), sq_nonneg (f p i - g p i)]
      _ = _ := by simp only [energy, ← sum_div, sum_add_distrib]
  refine (haux _ _).trans ?_
  have h1 := energy_le hT hP hS hw
  have h2 := energy_le hT hP hU hv
  unfold a
  linarith



def density (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ)/p

def err (P : Finset ℕ) (z : ℕ) := hit P z 0

lemma err_eq (P : Finset ℕ) (z : ℕ) :
    err P z = ((P.filter (fun p => p ∣ z)).card:ℝ) - density P := by
  simp only [err, hit, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero, sum_sub_distrib, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one, density]

lemma err_bound {T z : ℕ} (hT : 100 ≤ T) {P : Finset ℕ}
    (hP : Band T P) (hr : density P ≤ 1) (hz : 0 < z) (hl : z < T^325) : |err P z| ≤ 1 := by
  have h1 : 1 ≤ T := by omega
  have hc : (P.filter (fun p => p ∣ z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hdp⟩ := mem_filter.mp hp
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    by_contra h
    have hc := (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr h
    have hd := hc.mul_dvd_of_dvd_of_dvd hdp hdq
    have hmul : T^430 ≤ p*q := by
      exact (power_product T 215 215 430 rfl).trans_le (Nat.mul_le_mul (hP _ hp).2.1 (hP _ hq).2.1)
    exact hl.not_ge ((power_le h1 (by decide : 325 ≤ 430)).trans
      (hmul.trans (Nat.le_of_dvd hz hd)))
  have hnonneg : 0 ≤ density P := by unfold density; positivity
  rw [err_eq, abs_le]
  have hc' : ((P.filter (fun p => p ∣ z)).card:ℝ) ≤ 1 := by exact_mod_cast hc
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (P.filter (fun p => p ∣ z)).card]

lemma hit_eq {T : ℕ} {P : Finset ℕ} (hP : Band T P) {l z a b : ℕ}
    (hl : 0 < l) (hl' : l < T^215) (he : a = l*z+b) :
    hit P a b = err P z := by
  unfold hit err
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpp,ht,_⟩ := hP _ hp
  have hn : ¬ p ∣ l := fun h => hl'.not_ge (ht.trans (Nat.le_of_dvd hl h))
  have hiff : a % p = b % p ↔ z % p = 0 % p := by
    rw [he, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
    change l*z+b ≡ b [MOD p] ↔ _
    rw [Nat.add_modEq_right_iff, hpp.dvd_mul, or_iff_right hn]
  simp only [hiff]

lemma bilinear_maps {T : ℕ} (hT : 100 ≤ T) {P : Finset ℕ} (hP : Band T P)
    (S U : Finset ℕ) (A B : ℕ → ℕ) (w : ℕ → ℝ)
    (hA : Set.InjOn A S) (hB : Set.InjOn B U)
    (has : ∀ x ∈ S, A x < T^325) (hbu : ∀ y ∈ U, B y < T^325)
    (hw : ∀ x ∈ S, |w x| ≤ 1) :
    |∑ x ∈ S, ∑ y ∈ U, w x * hit P (A x) (B y)| ≤ (T:ℝ)^615 := by
  let f (z : ℕ) := w (Function.invFunOn A S z)
  have hfw (x : ℕ) (hx : x ∈ S) : f (A x) = w x :=
    congrArg w (hA.leftInvOn_invFunOn hx)
  have hs : S.image A ⊆ range (T^325) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (has x hx)
  have hu : U.image B ⊆ range (T^325) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (hbu y hy)
  have hh := bilinear hT hP hs hu (w := f) (v := fun _ => 1)
    (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [hfw x hx]; exact hw x hx) (by simp)
  rw [sum_image hA] at hh
  simp only [sum_image hB, mul_one] at hh
  refine le_trans (le_of_eq (congrArg (fun r : ℝ => |r|) ?_)) hh
  exact sum_congr rfl fun x hx => by rw [hfw x hx]

def window (N Y l : ℕ) : Finset ℕ := Icc (3*(Y+N)-l*(39*N)) (3*Y-l*(8*N))

def signal (N Y : ℕ) (P : Finset ℕ) (l x y : ℕ) :=
  if 3*y-l*x ∈ window N Y l then err P (3*y-l*x) else 0

lemma window_iff {N Y l z : ℕ} (hy : l*(40*N) ≤ Y) :
    z ∈ window N Y l ↔ 3*(Y+N) ≤ z+l*(39*N) ∧ z+l*(8*N) ≤ 3*Y := by
  have h8 : l*(8*N) ≤ Y := (Nat.mul_le_mul_left l (by omega : 8*N ≤ 40*N)).trans hy
  simp only [window, mem_Icc]
  omega

lemma in_window {N Y l x y : ℕ} (hl : 0 < l) (hy : l*(40*N) ≤ Y)
    (hx : x ∈ Icc (16*N) (32*N)) (hy' : y ∈ Icc Y (Y+N)) :
    3*y-l*x ∈ window N Y l := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hx
  obtain ⟨h3,h4⟩ := mem_Icc.mp hy'
  have h1' := Nat.mul_le_mul_left l h1
  have h2' := Nat.mul_le_mul_left l h2
  have hz := Nat.le_mul_of_pos_left N hl
  rw [window_iff hy]
  have he : l*x ≤ 3*y :=
    (Nat.mul_le_mul_left l (by omega : x ≤ 40*N)).trans (by omega)
  constructor <;> nlinarith only [Nat.sub_add_cancel he,h1',h2',h3,h4,hz,Nat.zero_le N]

lemma window_imp {N Y l m x y : ℕ} (hl : 0 < l) (hlm : l < m) (hY : m*(40*N) ≤ Y)
    (hy : y ∈ Icc Y (Y+N)) (hx : x < 40*N) (hw : 3*y-l*x ∈ window N Y l) :
    3*y-m*x ∈ window N Y m ∧ m*(3*y-l*x) = l*(3*y-m*x) + 3*(m-l)*y := by
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  have hly := (Nat.mul_le_mul_right (40*N) hlm.le).trans hY
  have hx1 := (Nat.mul_le_mul_left l hx.le).trans hly
  have hx2 := (Nat.mul_le_mul_left m hx.le).trans hY
  obtain ⟨h1,h2⟩ := (window_iff hly).mp hw
  have h3 : 3*y-l*x + l*x = 3*y := Nat.sub_add_cancel (by omega)
  have h4 : 3*y-m*x + m*x = 3*y := Nat.sub_add_cancel (by omega)
  have hlo : 8*N ≤ x := le_of_mul_le_mul_left (by omega : l*(8*N) ≤ l*x) hl
  have hhi : x ≤ 39*N := le_of_mul_le_mul_left (by omega : l*x ≤ l*(39*N)) hl
  refine ⟨(window_iff hY).mpr ?_,?_⟩
  · constructor
    · nlinarith only [h1,h3,h4,mul_le_mul_of_nonneg_left hhi (Nat.zero_le (m-l)),
        congrArg (fun u => u*x) (Nat.sub_add_cancel hlm.le),
        congrArg (fun u => u*N) (Nat.sub_add_cancel hlm.le)]
    · nlinarith only [h2,h3,h4, mul_le_mul_of_nonneg_left hlo (Nat.zero_le (m-l)),
        congrArg (fun u => u*x) (Nat.sub_add_cancel hlm.le),
        congrArg (fun u => u*N) (Nat.sub_add_cancel hlm.le)]
  · nlinarith only [congrArg (fun u => m*u) h3, congrArg (fun u => l*u) h4,
      congrArg (fun u => u*y) (Nat.sub_add_cancel hlm.le)]



def ap (N D a : ℕ) : Finset ℕ :=
  (range (40*N)).filter fun x => x ≡ a [MOD D]

def slice (N Y l D a y : ℕ) :=
  (window N Y l).filter fun z => z+l*a ≡ 3*y [MOD l*D]

lemma sliced {N Y l D a y : ℕ} (hn : 0 < N) (hl : 0 < l) (hY : l*(40*N) ≤ Y)
    (hy : y ∈ Icc Y (Y+N)) :
    ((ap N D a).filter fun x => 3*y-l*x ∈ window N Y l).image (fun x => 3*y-l*x)
      = slice N Y l D a y := by
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hle := (Nat.mul_le_mul_left l (mem_range.mp hx).le).trans hY
    refine mem_filter.mpr ⟨hz, ?_⟩
    exact ((Nat.ModEq.mul_left' l hx'.symm).add_left (3*y-l*x)).trans
      (by rw [Nat.sub_add_cancel (by omega : l*x ≤ 3*y)])
  · intro hz
    obtain ⟨hz, hc⟩ := mem_filter.mp hz
    obtain ⟨hz1,hz2⟩ := (window_iff hY).mp hz
    have hz3 : z ≤ 3*y := by omega
    have hd : l ∣ 3*y-z := by
      have hm : z ≡ 3*y [MOD l] :=
        (Nat.left_modEq_add_iff.mpr (dvd_mul_right l a)).trans (hc.of_mul_right D)
      exact (Nat.modEq_iff_dvd' hz3).mp hm
    obtain ⟨x,hx⟩ := hd
    have hh : z + l*x = 3*y := by omega
    have hx39 : x ≤ 39*N := le_of_mul_le_mul_left (by omega : l*x ≤ l*(39*N)) hl
    have hm : x ≡ a [MOD D] := by
      rw [← hh] at hc
      exact Nat.ModEq.mul_left_cancel' hl.ne' (Nat.ModEq.add_left_cancel' z hc.symm)
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,
      ?_⟩,by omega⟩
    rwa [show 3*y-l*x=z by omega]

lemma cross_one {T N Y l m D a y : ℕ} {P : Finset ℕ}
    (hP : Band T P) (hN : 0 < N) (hl : 0 < l) (hl' : l < T^215)
    (hlm : l < m) (hY : m*(40*N) ≤ Y) (hy : y ∈ Icc Y (Y+N)) :
    ∑ x ∈ ap N D a, signal N Y P l x y * signal N Y P m x y =
    ∑ z ∈ slice N Y l D a y, err P z * hit P (m*z) (3*(m-l)*y) := by
  have hy1 := (mem_Icc.mp hy).1
  have hly := (Nat.mul_le_mul_right _ hlm.le).trans hY
  let S := (ap N D a).filter fun x => 3*y-l*x ∈ window N Y l
  have hlow (x : ℕ) (hx : x ∈ S) : l*x ≤ 3*y :=
    (Nat.mul_le_mul_left l (mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1).le).trans
      (hly.trans (by omega))
  have h_inj : Set.InjOn (fun x => 3*y-l*x) S := by
    intro x hx z hz he
    have h1 := hlow x hx
    have h2 := hlow z hz
    dsimp only at he
    exact Nat.eq_of_mul_eq_mul_left hl (by omega)
  rw [← sliced hN hl hly hy, sum_image h_inj]
  calc
    _ = ∑ x ∈ S, signal N Y P l x y * signal N Y P m x y := by
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : 3*y-l*x ∈ window N Y l <;> simp [signal,h]
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hax,hw⟩ := mem_filter.mp hx
      obtain ⟨hw',he⟩ := window_imp hl hlm hY hy (mem_range.mp (mem_filter.mp hax).1) hw
      rw [hit_eq hP hl hl' he]
      simp [signal,hw,hw']

lemma cross_class {T N Y l m D a : ℕ} {P U : Finset ℕ}
    (hT : 100 ≤ T) (hP : Band T P) (hr : density P ≤ 1)
    (hN : N = T^320) (hl : 0 < l) (hlm : l < m) (hm : m ≤ T)
    (hY : m*(40*N) ≤ Y) (hY' : Y+N ≤ T^321)
    (hU : U ⊆ Icc Y (Y+N)) (r : ℕ) (hu : ∀ y ∈ U, y % (l*D) = r) :
    |∑ y ∈ U, ∑ x ∈ ap N D a, signal N Y P l x y * signal N Y P m x y| ≤ (T:ℝ)^615 := by
  have ht : 1 < T := by omega
  have hN' : 0 < N := by rw [hN]; positivity
  have hly := (Nat.mul_le_mul_right _ hlm.le).trans hY
  have hlt : l < T^215 := (hlm.trans_le hm).trans_le (by simpa using (Nat.pow_le_pow_right ht.le (by decide : 1 ≤ 215)))
  let S := slice N Y l D a r
  have hs (y : ℕ) (hy : y ∈ U) : slice N Y l D a y = S := by
    have he : y ≡ r [MOD l*D] := (Nat.mod_modEq _ _).symm.trans (by rw [hu y hy])
    ext z
    simp only [S, slice, mem_filter]
    exact and_congr_right fun _ => ⟨fun h => h.trans (he.mul_left _), fun h =>
      h.trans (he.mul_left _).symm⟩
  have hmz (z : ℕ) (hz : z ∈ S) : 0 < z ∧ z ≤ 3*Y := by
    obtain ⟨hlo,hhi⟩ := (window_iff hly).mp (mem_filter.mp hz).1
    have hx := (Nat.mul_le_mul_left l (by omega : 39*N ≤ 40*N)).trans hly
    omega
  have ht' : 3*T*T^321 < T^325 := by
    have h3 : 3 ≤ T := by omega
    calc
      _ ≤ T*T*T^321 := by gcongr
      _ = T^323 := by rw [← sq, ← pow_add]
      _ < _ := power_lt ht (by decide)
  have hA : ∀ z ∈ S, m*z < T^325 := by
    intro z hz
    apply lt_of_le_of_lt _ ht'
    calc
      _ ≤ T*(3*T^321) := Nat.mul_le_mul hm ((hmz z hz).2.trans
        (Nat.mul_le_mul_left 3 (by omega)))
      _ = _ := by ring
  have hB : ∀ y ∈ U, 3*(m-l)*y < T^325 := by
    intro y hy
    apply lt_of_le_of_lt _ ht'
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) ((mem_Icc.mp (hU hy)).2.trans hY')
  have heq : ∑ y ∈ U, ∑ x ∈ ap N D a, signal N Y P l x y * signal N Y P m x y =
      ∑ z ∈ S, ∑ y ∈ U, err P z * hit P (m*z) (3*(m-l)*y) := by
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun y hy => by
      rw [cross_one hP hN' hl hlt hlm hY (hU hy), hs y hy]
  rw [heq]
  exact bilinear_maps hT hP S U (fun z => m*z) (fun y => 3*(m-l)*y) (err P)
    (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) he)
    (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3*(m-l)) he)
    hA hB (fun z hz => err_bound hT hP hr (hmz z hz).1
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left z (by omega : 0 < m)) (hA z hz)))



open ArithmeticFunction

def indices (T : ℕ) := (Icc 1 T).filter fun j => Squarefree j ∧ ¬ 2 ∣ j

def harmonicOdd (T : ℕ) := ∑ j ∈ indices T, (j:ℝ)⁻¹

lemma carves (j d : ℕ) (hj : 0 < j) :
    ∑ a ∈ j.divisors, (if d ∣ a then (moebius (j/a) : ℝ) else 0) =
    if d=j then 1 else 0 := by
  by_cases hd : d ∣ j
  · have he : ∑ a ∈ j.divisors, (if d ∣ a then (moebius (j/a) : ℝ) else 0) =
        ∑ a ∈ (j/d).divisors, (moebius a : ℝ) := by
      rw [← Nat.sum_div_divisors (n := j)
        (f := fun a => if d ∣ a then (moebius (j/a) : ℝ) else 0)]
      rw [← Nat.divisors_filter_dvd_of_dvd hj.ne' (Nat.div_dvd_of_dvd hd), sum_filter]
      refine sum_congr rfl fun a ha => ?_
      have ha' := Nat.dvd_of_mem_divisors ha
      have hiff : d ∣ j/a ↔ a ∣ j/d := by
        rw [Nat.dvd_div_iff_mul_dvd ha', Nat.dvd_div_iff_mul_dvd hd, mul_comm]
      have he : j / (j/a) = a := by apply Nat.div_div_self <;> first | assumption | omega
      simp only [hiff,he]
    rw [he]
    split
    · subst d; simp [Nat.div_self hj]
    · rename_i h
      have h1 : j/d ≠ 1 := fun ht => h (by simpa [ht] using Nat.mul_div_cancel' hd)
      have ht : ∑ a ∈ (j/d).divisors, moebius a = 0 := by
        rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne h1]
      exact_mod_cast ht
  · rw [ite_eq_right (show d ≠ j by rintro rfl; exact hd dvd_rfl)]
    exact sum_eq_zero fun a ha => ite_eq_right fun had => hd (had.trans (Nat.dvd_of_mem_divisors ha))

lemma gcd_sum {T a b : ℕ} (ha : 0 < a) (haT : a ≤ T) :
    (Nat.gcd a b : ℝ) = ∑ d ∈ Icc 1 T,
      if d ∣ a ∧ d ∣ b then (Nat.totient d:ℝ) else 0 := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have he : (Icc 1 T).filter (fun d => d ∣ a ∧ d ∣ b) = (Nat.gcd a b).divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2,hg.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 ha,
      (Nat.le_of_dvd ha h.1.1).trans haT⟩, h.1⟩⟩
  rw [← sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]

lemma diagonal {T j k : ℕ} (hj : 0 < j) (hk : 0 < k) (hT : j ≤ T) :
    ∑ a ∈ j.divisors, ∑ b ∈ k.divisors,
      (moebius (j/a):ℝ) * moebius (k/b) * (Nat.gcd a b:ℝ) =
      if j=k then (Nat.totient j:ℝ) else 0 := by
  let term (d a b : ℕ) :=
    (if d ∣ a then (moebius (j/a):ℝ) else 0) *
    (if d ∣ b then (moebius (k/b):ℝ) else 0) * (Nat.totient d:ℝ)
  calc
    _ = ∑ a ∈ j.divisors, ∑ b ∈ k.divisors, ∑ d ∈ Icc 1 T, term d a b := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
      rw [gcd_sum (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha) hj)
        ((Nat.divisor_le ha).trans hT), mul_sum]
      exact sum_congr rfl fun d _ => by
        unfold term
        by_cases h1 : d ∣ a <;> by_cases h2 : d ∣ b <;> simp [h1,h2]
    _ = ∑ d ∈ Icc 1 T, ∑ a ∈ j.divisors, ∑ b ∈ k.divisors, term d a b := by
      rw [sum_comm (s := Icc 1 T)]
      exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ d ∈ Icc 1 T, if j=d then (if j=k then (Nat.totient j:ℝ) else 0) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      simp only [term, ← sum_mul, ← mul_sum, carves _ _ hj, carves _ _ hk]
      by_cases h : d = j
      · subst d; simp [ite_mul]
      · simp [h, Ne.symm h]
    _ = _ := sum_ite_eq_of_mem _ _ (fun _ => if j = k then (Nat.totient j : ℝ) else 0) (mem_Icc.mpr ⟨hj,hT⟩)

def coeff (j a : ℕ) : ℝ := (moebius j:ℝ) / j * moebius (j/a) * a

def majorant (T x : ℕ) := ∑ j ∈ indices T, ∑ a ∈ j.divisors, if a ∣ x then coeff j a else 0

lemma index_bounds {T j : ℕ} (hj : j ∈ indices T) :
    (1 ≤ j ∧ j ≤ T) ∧ Squarefree j ∧ ¬ 2 ∣ j := by simpa only [indices, mem_filter, mem_Icc] using hj

lemma coeff_le {j a : ℕ} (ha : a ∈ j.divisors) : |coeff j a| ≤ 1 := by
  have hj : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)
  have hmu (d : ℕ) : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (show |moebius d| ≤ 1 from abs_moebius_le_one)
  unfold coeff
  rw [abs_mul,abs_mul,abs_div,Nat.abs_cast,Nat.abs_cast]
  calc
    _ ≤ 1/(j:ℝ)*1*j := by
      have hle : (a:ℝ) ≤ j := by exact_mod_cast Nat.divisor_le ha
      gcongr <;> apply hmu
    _ = 1 := by field_simp

def Rough (T x : ℕ) := ∀ a : ℕ, 0 < a → a ≤ T → a ∣ x → a = 1

lemma majorant_rough {T x : ℕ} (hx : Rough T x) : majorant T x = harmonicOdd T := by
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨⟨hj0,hjT⟩,hs,_⟩ := index_bounds hj
  rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (by omega : j ≠ 0)), ite_eq_left (one_dvd x)]
  · have hmu : (moebius j:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    unfold coeff
    rw [Nat.div_one, Nat.cast_one, mul_one, div_mul_eq_mul_div, ← sq, hmu, one_div]
  · intro a ha hn
    exact ite_eq_right fun h => hn (hx a (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha) hj0)
      ((Nat.divisor_le ha).trans hjT) h)

lemma main_term {T j k : ℕ} (hj : j ∈ indices T) (hk : k ∈ indices T) (M : ℝ) :
    ∑ a ∈ j.divisors, ∑ b ∈ k.divisors, coeff j a * coeff k b * (M / Nat.lcm a b) =
      if j=k then M * Nat.totient j / (j:ℝ)^2 else 0 := by
  obtain ⟨⟨hj0,hjT⟩,hs,_⟩ := index_bounds hj
  have hk0 := (index_bounds hk).1.1
  let c := M * ((moebius j:ℝ)/j) * ((moebius k:ℝ)/k)
  calc
    _ = c * (∑ a ∈ j.divisors, ∑ b ∈ k.divisors, (moebius (j/a):ℝ) * moebius (k/b) *
        (Nat.gcd a b:ℝ)) := by
      simp only [mul_sum]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have ha' := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha) hj0
      have hb' := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hb) hk0
      have hl : (0:ℝ) < Nat.lcm a b := by exact_mod_cast Nat.lcm_pos ha' hb'
      have hmul : (Nat.gcd a b:ℝ) * Nat.lcm a b = (a:ℝ)*b := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      unfold coeff c
      rw [← mul_div_assoc, div_eq_iff hl.ne']
      linear_combination -(M * ((moebius j:ℝ)/j) * ((moebius k:ℝ)/k) * moebius (j/a) *
        moebius (k/b)) * hmul
    _ = _ := by
      rw [diagonal hj0 hk0 hjT]
      unfold c
      split
      · subst k
        have hmu : (moebius j:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
        field_simp
        rw [hmu]
        ring
      · rw [mul_zero]



lemma bound_error {ι : Type*} (S : Finset ι) {f g : ι → ℝ} {E : ℝ}
    (h : ∀ x ∈ S, |f x - g x| ≤ E) :
    |∑ x ∈ S, f x - ∑ x ∈ S, g x| ≤ S.card * E := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by simp))

lemma sieve_sum {T : ℕ} (S : Finset ℕ) (f : ℕ → ℝ) {M R : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ R)
    (hd : ∀ d : ℕ, 0 < d → d ≤ T^2 → ¬ 2 ∣ d →
      |(∑ x ∈ S, if d ∣ x then f x else 0) - M / d| ≤ R) :
    ∑ x ∈ S, majorant T x ^ 2 * f x ≤ M * harmonicOdd T + T^4 * R := by
  let V := indices T
  let y (d : ℕ) := ∑ x ∈ S, if d ∣ x then f x else 0
  let K (j k : ℕ) := ∑ a ∈ j.divisors, ∑ b ∈ k.divisors,
    coeff j a * coeff k b * y (Nat.lcm a b)
  have hrewrite : ∑ x ∈ S, majorant T x ^ 2 * f x = ∑ j ∈ V, ∑ k ∈ V, K j k := by
    let L (j x : ℕ) := ∑ a ∈ j.divisors, if a ∣ x then coeff j a else 0
    have hprod (x : ℕ) : majorant T x ^ 2 * f x =
        ∑ j ∈ V, ∑ k ∈ V, L j x * L k x * f x := by
      simp only [← sum_mul, ← mul_sum, sq, majorant, V, L]
    simp_rw [hprod]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    unfold L K y
    simp only [sum_mul]
    simp only [mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
    simp only [Nat.lcm_dvd_iff]
    by_cases h1 : a ∣ x <;> by_cases h2 : b ∣ x <;> simp [h1,h2]
  have hcV : (V.card:ℝ) ≤ T := by
    exact_mod_cast (card_le_card (filter_subset _ (Icc 1 T))).trans (by simp : (Icc 1 T).card ≤ T)
  have hb (j : ℕ) (hj : j ∈ V) (k : ℕ) (hk : k ∈ V) :
      |K j k - (if j = k then M * Nat.totient j / (j:ℝ)^2 else 0)| ≤
        (T:ℝ)*(T*R) := by
    have h1 := index_bounds hj
    have h2 := index_bounds hk
    have hcj : (j.divisors.card : ℝ) ≤ T := by
      exact_mod_cast (Nat.card_divisors_le_self j).trans h1.1.2
    have hck : (k.divisors.card : ℝ) ≤ T := by
      exact_mod_cast (Nat.card_divisors_le_self k).trans h2.1.2
    rw [← main_term hj hk]
    unfold K
    refine le_trans (bound_error _ ?_) (mul_le_mul_of_nonneg_right hcj (by positivity))
    intro a ha
    refine le_trans (bound_error _ ?_) (mul_le_mul_of_nonneg_right hck hr)
    intro b hb'
    rw [← mul_sub, abs_mul]
    have hda := Nat.dvd_of_mem_divisors ha
    have hdb := Nat.dvd_of_mem_divisors hb'
    have hle := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    have hap := Nat.pos_of_dvd_of_pos hda h1.1.1
    have hbp := Nat.pos_of_dvd_of_pos hdb h2.1.1
    have hlT : Nat.lcm a b ≤ T^2 :=
      (Nat.le_of_dvd (mul_pos hap hbp) hle).trans (by
        rw [sq]; exact Nat.mul_le_mul ((Nat.divisor_le ha).trans h1.1.2)
          ((Nat.divisor_le hb').trans h2.1.2))
    have hodd : ¬ 2 ∣ Nat.lcm a b := fun h =>
      (Nat.prime_two.dvd_mul.mp (h.trans hle)).elim (fun h => h1.2.2 (h.trans hda))
        (fun h => h2.2.2 (h.trans hdb))
    have hc : |coeff j a * coeff k b| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (coeff_le ha) (coeff_le hb') (abs_nonneg _) zero_le_one
    exact (mul_le_mul hc (hd _ (Nat.lcm_pos hap hbp) hlT hodd)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hmain (j : ℕ) (hj : j ∈ V) :
      ∑ k ∈ V, (if j=k then M * Nat.totient j / (j:ℝ)^2 else 0) ≤ M*(j:ℝ)⁻¹ := by
    have hjp := (index_bounds hj).1.1
    have hj' : (0:ℝ) < j := by exact_mod_cast hjp
    rw [sum_ite_eq_of_mem _ _ _ hj, ← div_eq_mul_inv]
    have hle : (Nat.totient j:ℝ) ≤ j := by exact_mod_cast Nat.totient_le j
    calc
      _ ≤ M * j / (j:ℝ)^2 := by gcongr
      _ = _ := by field_simp
  rw [hrewrite]
  have hh := bound_error V (fun j hj => bound_error V (hb j hj))
  have hh' : (V.card:ℝ) * (V.card * ((T:ℝ)*(T*R))) ≤ (T:ℝ)^4 * R := by
    rw [show (T:ℝ)^4 * R = (T:ℝ)*(T*(T*(T*R))) by ring]
    gcongr
  have hms : ∑ j ∈ V, ∑ k ∈ V, (if j=k then M * Nat.totient j / (j:ℝ)^2 else 0)
      ≤ M * harmonicOdd T := by
    unfold harmonicOdd
    rw [mul_sum]
    exact sum_le_sum hmain
  linarith only [(abs_le.mp hh).2,hh',hms]



lemma sq_recip_sum (T : ℕ) : ∑ j ∈ Icc 1 T, ((j:ℝ)^2)⁻¹ ≤ 2 := by
  suffices ∑ j ∈ Icc 1 T, ((j:ℝ)^2)⁻¹ ≤ 2 - 2/(T+1:ℝ) by
    exact this.trans (sub_le_self _ (by positivity))
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [show Icc 1 (T+1) = insert (T+1) (Icc 1 T) by
          ext j; simp only [mem_Icc,mem_insert]; omega, sum_insert (by simp)]
    push_cast
    refine (add_le_add le_rfl ih).trans ?_
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) T]

lemma harmonicOdd_ge {T : ℕ} (_hT : 0 < T) :
    Real.log T ≤ 4 * harmonicOdd T := by
  let B := (Icc 1 T) ×ˢ indices T
  let F : ℕ × ℕ → ℕ := fun z => z.1^2*z.2
  let W (n : ℕ) := (n:ℝ)⁻¹
  have hs : Icc 1 T ⊆ (B.image F) ∪ B.image (fun z => 2 * F z) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,hab,hsa⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have haT : a ≤ T := (Nat.le_of_dvd hn1 (by rw [← hab]; exact dvd_mul_left _ _)).trans hn2
    have hbT : b ≤ T := (Nat.le_of_dvd hn1 (by rw [← hab, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hn2
    by_cases he : 2 ∣ a
    · obtain ⟨d, rfl⟩ := he
      have hfd : ¬ 2 ∣ d := fun hd => Nat.prime_two.not_isUnit
        (hsa 2 (Nat.mul_dvd_mul_left 2 hd))
      refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(b,d),mem_product.mpr
        ⟨mem_Icc.mpr ⟨hb,hbT⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
          hsa.of_mul_right, hfd⟩⟩, ?_⟩))
      change 2*(b^2*d) = n
      rw [← hab]; ring
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(b,a), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hb,hbT⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,haT⟩, hsa, he⟩⟩, hab⟩))
  have hw : ∀ n, 0 ≤ W n := fun _ => by unfold W; positivity
  have hprod : ∑ z ∈ B, W (F z) ≤ 2 * harmonicOdd T := by
    rw [sum_product]
    simp only [W,F,Nat.cast_mul,mul_inv, Nat.cast_pow, ← mul_sum, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (sq_recip_sum _) (by positivity)
  have h2 : ∑ z ∈ B, W (2*F z) ≤ ∑ z ∈ B, W (F z) := by
    apply sum_le_sum
    intro z _
    unfold W
    rw [Nat.cast_mul, mul_inv, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hm : Real.log T ≤ ∑ j ∈ Icc 1 T, W j := by
    have hh := log_le_harmonic_floor T (Nat.cast_nonneg T)
    simpa only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, W] using hh
  apply hm.trans
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i)).trans ?_
  have hsum : ∑ x ∈ B.image F ∪ B.image (fun z => 2 * F z), W x +
      ∑ x ∈ B.image F ∩ B.image (fun z => 2 * F z), W x =
      (∑ x ∈ B.image F, W x) + ∑ x ∈ B.image (fun z => 2 * F z), W x := sum_union_inter
  have hinter : 0 ≤ ∑ x ∈ B.image F ∩ B.image (fun z => 2 * F z), W x :=
    sum_nonneg (fun i _ => hw i)
  have hle (g : ℕ × ℕ → ℕ) : ∑ x ∈ B.image g, W x ≤ ∑ z ∈ B, W (g z) :=
    sum_image_le_of_nonneg (fun i _ => hw i)
  linarith only [hsum,hinter,hprod,h2,hle F,hle (fun z => 2*F z)]



lemma class_card (X a : ℕ) {D : ℕ} (hD : 0 < D) :
    |(((range X).filter fun x => x ≡ a [MOD D]).card:ℝ) - (X:ℝ)/D| ≤ 1 := by
  let f : ℕ → ℝ := fun x => if x ≡ a [MOD D] then 1 else 0
  have hp : ∀ i, f (i+D) = f i := by
    intro i
    unfold f
    split <;> split <;> first | rfl | (rename_i h h'; simp only [Nat.ModEq,Nat.add_mod_right] at h h'; contradiction)
  have hone : ∑ x ∈ range D, f x = 1 := by
    have h : ∑ x ∈ range D, (if x = a % D then (1:ℝ) else 0) = 1 := by
      simp [mem_range.mpr (Nat.mod_lt a hD)]
    refine Eq.trans (sum_congr rfl fun x hx => ?_) h
    simp only [f, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hx)]
  have hnn : ∀ i, 0 ≤ f i := by intro i; unfold f; split <;> norm_num
  have he : 0 ≤ ∑ i ∈ range (X % D), f i := sum_nonneg fun i _ => hnn i
  have he' : ∑ i ∈ range (X % D), f i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt X hD).le)
      (fun _ _ _ => hnn _)).trans_eq hone
  have hcount : (((range X).filter fun x => x ≡ a [MOD D]).card:ℝ) =
      ∑ x ∈ range X, f x := by simp [f]
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hl : ((X / D:ℕ):ℝ) ≤ (X:ℝ)/D :=
    (le_div_iff₀ hd).mpr (by exact_mod_cast Nat.div_mul_le_self X D)
  have hu : (X:ℝ)/D ≤ ((X / D:ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hd]
    exact_mod_cast (show X ≤ (X / D + 1)*D by
      rw [Nat.succ_mul]; have := Nat.mod_lt X hD
      have h := Nat.div_add_mod X D
      rw [mul_comm D] at h; omega)
  rw [hcount, partial_cycle hp, hone, mul_one, abs_le]
  constructor <;> linarith

lemma ap_mod {D d : ℕ} (hco : D.Coprime d) (N a : ℕ) :
    (ap N D a).filter (fun x => d ∣ x) = ap N (D*d) (Nat.chineseRemainder hco a 0) := by
  ext x
  let r := Nat.chineseRemainder hco a 0
  simp only [ap, mem_filter]
  constructor
  · rintro ⟨⟨hx, hm⟩, hd⟩
    exact ⟨hx, Nat.chineseRemainder_modEq_unique hco hm (Nat.modEq_zero_iff_dvd.mpr hd)⟩
  · rintro ⟨hx, hm⟩
    exact ⟨⟨hx,(hm.of_mul_right _).trans r.property.1⟩,
      Nat.modEq_zero_iff_dvd.mp ((hm.of_mul_left _).trans r.property.2)⟩

lemma majorant_sum {T N D : ℕ} (a : ℕ) (hD : 0 < D)
    (hd : ∀ d : ℕ, ¬ 2 ∣ d → D.Coprime d) :
    ∑ x ∈ ap N D a, majorant T x ^ 2 ≤ 40*N/(D:ℝ)*harmonicOdd T + (T:ℝ)^4 := by
  have hh := sieve_sum (T := T) (ap N D a) (fun _ => 1)
    (show (0:ℝ) ≤ 40*N/(D:ℝ) by positivity) zero_le_one
  simp only [mul_one] at hh
  apply hh
  intro d h1 _ h2
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ap_mod (hd d h2) N a, div_div]
  simpa [ap] using class_card (40*N)
    (Nat.chineseRemainder (hd d h2) a 0) (Nat.mul_pos hD h1)

lemma cross_sum {T N Y l m D a : ℕ} {P U : Finset ℕ}
    (hT : 100 ≤ T) (hP : Band T P) (hr : density P ≤ 1)
    (hN : N = T^320) (hl : 0 < l) (hlm : l < m) (hm : m ≤ T)
    (hY : m*(40*N) ≤ Y) (hY' : Y+N ≤ T^321)
    (hU : U ⊆ Icc Y (Y+N)) (hD : 0 < D) (hD' : D ≤ T^3) :
    |∑ x ∈ ap N D a, ∑ y ∈ U, signal N Y P l x y * signal N Y P m x y| ≤ (T:ℝ)^619 := by
  let f (y : ℕ) := ∑ x ∈ ap N D a, signal N Y P l x y * signal N Y P m x y
  have hmod : ∀ y ∈ U, y % (l*D) ∈ range (l*D) :=
    fun y _ => mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hl hD))
  rw [sum_comm, ← sum_fiberwise_of_maps_to hmod f]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (l*D), (T:ℝ)^615 := by
      refine sum_le_sum fun i _ => cross_class (a := a) hT hP hr hN hl hlm hm hY hY'
        (Subset.trans (filter_subset _ _) hU) i (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,show (T:ℝ)^619 = (T:ℝ)^4*(T:ℝ)^615 from
        pow_add (T:ℝ) 4 615]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.mul_le_mul (hlm.le.trans hm) hD').trans_eq (by ring : T*T^3=T^4)

lemma cross_sieved {T N Y l m D a : ℕ} {P U : Finset ℕ}
    (hT : 100 ≤ T) (hP : Band T P) (hr : density P ≤ 1)
    (hN : N = T^320) (hl : 0 < l) (hlm : l < m) (hm : m ≤ T)
    (hY : m*(40*N) ≤ Y) (hY' : Y+N ≤ T^321)
    (hU : U ⊆ Icc Y (Y+N)) (hD : 0 < D) (hD' : D ≤ T)
    (hd : ∀ d : ℕ, ¬ 2 ∣ d → D.Coprime d) :
    ∑ x ∈ ap N D a, majorant T x ^ 2 *
      (∑ y ∈ U, signal N Y P l x y * signal N Y P m x y) ≤ (T:ℝ)^623 := by
  let f (x : ℕ) := ∑ y ∈ U, signal N Y P l x y * signal N Y P m x y
  have hh := sieve_sum (T := T) (ap N D a) f (le_refl (0:ℝ))
    (show 0 ≤ (T:ℝ)^619 by positivity)
  rw [zero_mul, zero_add, ← pow_add] at hh
  apply hh
  intro d h1 h2 h3
  rw [zero_div,sub_zero, ← sum_filter, ap_mod (hd d h3)]
  exact cross_sum hT hP hr hN hl hlm hm hY hY' hU (Nat.mul_pos hD h1)
    ((Nat.mul_le_mul hD' h2).trans_eq (by ring))



def fluct (N Y : ℕ) (P K : Finset ℕ) (x y : ℕ) :=
  ∑ l ∈ K, signal N Y P l x y

lemma signal_bound {T N Y l x y : ℕ} {P : Finset ℕ} (hT : 100 ≤ T) (hP : Band T P)
    (hr : density P ≤ 1) (hN : N = T^320) (_hl : 0 < l)
    (hY : l*(40*N) ≤ Y) (hY' : Y+N ≤ T^321) :
    |signal N Y P l x y| ≤ 1 := by
  unfold signal
  split
  · rename_i h
    obtain ⟨h1,h2⟩ := (window_iff hY).mp h
    have h3 := (Nat.mul_le_mul_left l (by omega : 39*N ≤ 40*N)).trans hY
    have hn : 0 < N := by rw [hN]; positivity
    have hle : 3*Y < T^325 := by
      calc
        _ ≤ T*T^321 := Nat.mul_le_mul (by omega) (by omega)
        _ = T^322 := (power_step T 321 322 rfl).symm
        _ < _ := power_lt (by omega) (by decide)
    exact err_bound hT hP hr (by omega) (by omega)
  · norm_num

set_option maxHeartbeats 1100000 in
lemma fluctuation_bound {T N Y D a : ℕ} {P U X K : Finset ℕ}
    (hT : 100 ≤ T) (hP : Band T P) (hr : density P ≤ 1)
    (hN : N = T^320) (hK : ∀ l ∈ K, 0 < l ∧ l ≤ T ∧ l*(40*N) ≤ Y)
    (hY' : Y+N ≤ T^321) (hU : U ⊆ Icc Y (Y+N)) (hD : 0 < D) (hD' : D ≤ T)
    (hd : ∀ d : ℕ, ¬ 2 ∣ d → D.Coprime d)
    (hX : X ⊆ ap N D a) (hx : ∀ x ∈ X, Rough T x) :
    (harmonicOdd T)^2 * (∑ x ∈ X, ∑ y ∈ U, fluct N Y P K x y ^ 2) ≤
      K.card * ((U.card:ℝ) * (40*N/(D:ℝ)*harmonicOdd T + (T:ℝ)^4) + K.card * (T:ℝ)^623) := by
  let E (l m : ℕ) := ∑ x ∈ ap N D a, majorant T x ^ 2 *
    (∑ y ∈ U, signal N Y P l x y * signal N Y P m x y)
  let M := (U.card:ℝ) * (40*N/(D:ℝ)*harmonicOdd T + (T:ℝ)^4)
  have hdiag (l : ℕ) (hl : l ∈ K) : E l l ≤ M := by
    calc
      _ ≤ ∑ x ∈ ap N D a, majorant T x ^ 2 * U.card := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have hh (y : ℕ) (_ : y ∈ U) :
            signal N Y P l x y * signal N Y P l x y ≤ (1:ℝ) := by
          have hs := signal_bound (x := x) (y := y) hT hP hr hN (hK _ hl).1 (hK _ hl).2.2 hY'
          simpa [← sq] using pow_le_pow_left₀ (abs_nonneg _) hs 2
        simpa using sum_le_sum hh
      _ ≤ M := by
        rw [← sum_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (majorant_sum a hD hd) (by positivity)
  have hcross (l : ℕ) (hl : l ∈ K) (m : ℕ) (hm : m ∈ K) (he : l < m) :
      E l m ≤ (T:ℝ)^623 :=
    cross_sieved hT hP hr hN (hK l hl).1 he (hK m hm).2.1 (hK m hm).2.2 hY' hU hD hD' hd
  have hsum : (∑ x ∈ ap N D a, majorant T x ^ 2 * (∑ y ∈ U, fluct N Y P K x y ^ 2)) =
      ∑ l ∈ K, ∑ m ∈ K, E l m := by
    unfold E fluct
    simp only [sq, sum_mul]
    simp only [mul_sum]
    simp_rw [sum_comm (s := K) (t := ap N D a)]
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s := U)]
    exact sum_congr rfl fun l _ => sum_comm
  calc
    _ = ∑ x ∈ X, majorant T x ^ 2 * (∑ y ∈ U, fluct N Y P K x y ^ 2) := by
      rw [mul_sum]
      exact sum_congr rfl fun x h => by rw [majorant_rough (hx _ h)]
    _ ≤ ∑ x ∈ ap N D a, majorant T x ^ 2 * (∑ y ∈ U, fluct N Y P K x y ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => by positivity)
    _ = _ := hsum
    _ ≤ ∑ _l ∈ K, (M + K.card * (T:ℝ)^623) := by
      refine sum_le_sum fun l hl => ?_
      calc
        _ ≤ ∑ m ∈ K, ((if l = m then M else 0) + (T:ℝ)^623) := by
          refine sum_le_sum fun m hm => ?_
          rcases lt_trichotomy l m with he|he|he
          · simpa [he.ne] using hcross l hl m hm he
          · subst m
            simpa only [↓reduceIte] using (hdiag l hl).trans
              (le_add_of_nonneg_right (show 0 ≤ (T:ℝ)^623 by positivity))
          · have heq : E l m = E m l := by
              unfold E
              exact sum_congr rfl fun x _ => congrArg (majorant T x ^ 2 * ·)
                (sum_congr rfl fun y _ => mul_comm _ _)
            simpa [he.ne',heq] using hcross m hm l hl he
        _ = _ := by rw [sum_add_distrib,sum_ite_eq_of_mem _ _ _ hl,sum_const,nsmul_eq_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul]



lemma lin_root {d c : ℕ} (hd : 0 < d) (hc : d.Coprime c) (u : ℕ) :
    ∃ b : ℕ, ∀ x : ℕ, d ∣ u+c*x ↔ x ≡ b [MOD d] := by
  let f : Fin d → Fin d := fun x => ⟨(u+c*x.val) % d, Nat.mod_lt _ hd⟩
  have hi : Function.Injective f := by
    intro x y he
    have hh : u+c*x.val ≡ u+c*y.val [MOD d] := congrArg Fin.val he
    have he' := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' _ hh)
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] using he')
  obtain ⟨z,hz⟩ := (Finite.surjective_of_injective hi) (⟨0,hd⟩ : Fin d)
  have h0 : d ∣ u+c*z.val := Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val hz)
  refine ⟨z.val, fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · have he := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr h0).symm
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' u he)
  · exact Nat.modEq_zero_iff_dvd.mp (((hx.mul_left c).add_left u).trans
      (Nat.modEq_zero_iff_dvd.mpr h0))

lemma both_card {d j : ℕ} (hd : 0 < d) (hj : 0 < j) (X y : ℕ) :
    |(∑ x ∈ range X, if j ∣ x ∧ d ∣ y+x then (1:ℝ) else 0) -
      (if Nat.gcd j d ∣ y then (X:ℝ)/Nat.lcm j d else 0)| ≤ 1 := by
  by_cases hg : Nat.gcd j d ∣ y
  · obtain ⟨b,hb⟩ := lin_root hd (Nat.coprime_one_right d) y
    simp only [one_mul] at hb
    have hdb := (hb b).mpr Nat.ModEq.rfl
    have hgb := (Nat.dvd_add_right hg).mp ((Nat.gcd_dvd_right j d).trans hdb)
    obtain ⟨a,ha,hb'⟩ := Nat.chineseRemainder' (n := j) (m := d)
      (Nat.modEq_zero_iff_dvd.mpr hgb).symm
    have he (x : ℕ) : j ∣ x ∧ d ∣ y+x ↔ x ≡ a [MOD Nat.lcm j d] := by
      rw [hb,← Nat.modEq_zero_iff_dvd,← Nat.modEq_and_modEq_iff_modEq_lcm]
      exact and_congr ⟨fun h => h.trans ha.symm,fun h => h.trans ha⟩
        ⟨fun h => h.trans hb'.symm,fun h => h.trans hb'⟩
    simp only [hg,↓reduceIte,he, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact class_card _ _ (Nat.lcm_pos hj hd)
  · have hnone (x : ℕ) : ¬ (j ∣ x ∧ d ∣ y+x) := fun h => hg
      ((Nat.dvd_add_left ((Nat.gcd_dvd_left j d).trans h.1)).mp
        ((Nat.gcd_dvd_right j d).trans h.2))
    simp [hnone,hg]

def divcount (d A B E x : ℕ) : ℝ :=
  ∑ i ∈ range E, if d ∣ A+B*i+x then (1:ℝ) else 0

set_option maxHeartbeats 1600000 in
lemma divcount_mod {d j B : ℕ} (hd : 0 < d) (hj : 0 < j) (hb : d.Coprime B) (X A E : ℕ) :
    |(∑ x ∈ range X, if j ∣ x then divcount d A B E x else 0) -
      (X:ℝ)*E/d/j| ≤ (E:ℝ) + (X:ℝ)/d := by
  let g := Nat.gcd j d
  let l := Nat.lcm j d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hj
  have hl : 0 < l := Nat.lcm_pos hj hd
  have hd' : d ≤ l := Nat.le_of_dvd hl (Nat.dvd_lcm_right _ _)
  obtain ⟨b,hb'⟩ := lin_root hg (hb.of_dvd_left (Nat.gcd_dvd_right j d)) A
  have hsplit : (∑ x ∈ range X, if j ∣ x then divcount d A B E x else 0) =
      ∑ i ∈ range E, ∑ x ∈ range X, if j ∣ x ∧ d ∣ A+B*i+x then (1:ℝ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : j ∣ x <;> simp [h,divcount]
  have he := bound_error (range E) (fun i _ => both_card hd hj X (A+B*i))
  change |(_ : ℝ) - (∑ i ∈ range E, if g ∣ A+B*i then (X:ℝ)/l else 0)| ≤ _ at he
  have hy : (∑ i ∈ range E, if g ∣ A+B*i then (X:ℝ)/l else 0) =
      (((range E).filter fun i => i ≡ b [MOD g]).card:ℝ) * ((X:ℝ)/l) := by
    simp only [hb', ← sum_filter, sum_const, nsmul_eq_mul]
  rw [hy, card_range, mul_one] at he
  rw [hsplit]
  have heq : (X:ℝ)*E/d/j = (E:ℝ)/g*((X:ℝ)/l) := by
    have hmul : (g:ℝ)*l = (j:ℝ)*d := by exact_mod_cast Nat.gcd_mul_lcm j d
    rw [div_div,div_mul_div_comm,hmul,mul_comm (d:ℝ),mul_comm (E:ℝ)]
  rw [heq]
  refine (abs_sub_le _ _ _).trans (add_le_add he ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (X:ℝ)/l)]
  exact (mul_le_mul_of_nonneg_right (class_card E b hg) (by positivity)).trans
    (by rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd'))

lemma divcount_upper {T d B X : ℕ} {S : Finset ℕ}
    (hs : S ⊆ range X) (hx : ∀ x ∈ S, Rough T x)
    (hd : 0 < d) (hb : d.Coprime B) (A E : ℕ) :
    harmonicOdd T ^ 2 * (∑ x ∈ S, divcount d A B E x) ≤
      ((X:ℝ)*E/d) * harmonicOdd T + (T:ℝ)^4 * (E + (X:ℝ)/d) := by
  have h1 (x : ℕ) : 0 ≤ divcount d A B E x := by
    unfold divcount
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have h2 := sieve_sum (T := T) (range X) (divcount d A B E)
    (show 0 ≤ (X:ℝ)*E/d by positivity) (show 0 ≤ E + (X:ℝ)/d by positivity)
    (fun _ hj _ _ => divcount_mod hd hj hb X A E)
  rw [mul_sum]
  refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun x _ _ => mul_nonneg (sq_nonneg _) (h1 x))).trans h2)
  intro x h
  rw [majorant_rough (hx x h)]



lemma divcount_small {T d B E : ℕ} {S : Finset ℕ} (hT : 100 ≤ T)
    (hl : 4 ≤ Real.log T) (hE : T^16 ≤ E)
    (hs : S ⊆ range (40*T^320)) (hx : ∀ x ∈ S, Rough T x)
    (hd : T^20 ≤ d) (hb : d.Coprime B) (A : ℕ) :
    Real.log T * (∑ x ∈ S, divcount d A B E x) ≤ 200 * (T:ℝ)^300 * E := by
  have ht : (100:ℝ) ≤ T := by exact_mod_cast hT
  have ht1 : (1:ℝ) ≤ T := by linarith
  have ht0 : (0:ℝ) < T := by linarith
  have hd' : (T:ℝ)^20 ≤ d := by exact_mod_cast hd
  have he : (T:ℝ)^16 ≤ E := by exact_mod_cast hE
  have hh := harmonicOdd_ge (show 0 < T by omega)
  have hh1 : 1 ≤ harmonicOdd T := by linarith
  have hh0 : 0 < harmonicOdd T := by linarith
  have hq := divcount_upper hs hx (lt_of_lt_of_le (by positivity) hd) hb A E
  push_cast at hq
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd'
  have hle : 40*(T:ℝ)^320/d ≤ 40*(T:ℝ)^300 := by
    rw [div_le_iff₀ hd0]
    exact le_trans (by ring_nf; exact le_rfl : 40*(T:ℝ)^320 ≤ 40*(T:ℝ)^300 * T^20)
      (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hmain : 40*(T:ℝ)^320 * E / d ≤ 40*(T:ℝ)^300 * E := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsmall : (T:ℝ)^4*40 ≤ E := by
    calc
      _ ≤ (T:ℝ)^4 * T := by gcongr; linarith
      _ = (T:ℝ)^5 := (pow_succ _ 4).symm
      _ ≤ _ := (pow_le_pow_right₀ ht1 (by decide : 5 ≤ 16)).trans he
  have herr : (T:ℝ)^4 * (E+40*(T:ℝ)^320/d) ≤ 2*(T:ℝ)^300*E*harmonicOdd T := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hh1)
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht1 (by decide : 4 ≤ 300)) (Nat.cast_nonneg (α := ℝ) E)
    have h2 := mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ (T:ℝ)^300 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hle (show 0 ≤ (T:ℝ)^4 by positivity)
    linarith only [h1,h2,h3]
  have h0 : 0 ≤ ∑ x ∈ S, divcount d A B E x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  refine (mul_le_mul_of_nonneg_right hh h0).trans ?_
  apply le_of_mul_le_mul_right _ hh0
  linarith only [hq,herr,mul_le_mul_of_nonneg_right hmain hh0.le,
    show (0:ℝ) ≤ (T:ℝ)^300*E*harmonicOdd T by positivity]

lemma small_density (R : ℝ) : ∃ P : ℕ, 0 < P ∧ P.Coprime 6 ∧ Squarefree P ∧
    R * P.totient ≤ P := by
  have hlarge (n k : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ k ≤ p) ∧
      (n:ℝ)/2 ≤ ∑ p ∈ S, (1:ℝ)/p := by
    induction n generalizing k with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      let t := (4 ^ (k.primesBelow.card+1)).succ
      let U := t.primesBelow \ k.primesBelow
      obtain ⟨S,hS,hc⟩ := ih (max k t)
      have hh : ∀ p ∈ U, p.Prime ∧ k ≤ p ∧ p < t := by
        intro p hp
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
        simp only [Nat.mem_primesBelow] at h1 h2
        grind
      have hdis : Disjoint S U := disjoint_left.mpr fun p hp hu =>
        (hh p hu).2.2.not_ge ((le_max_right k t).trans (hS p hp).2)
      refine ⟨S ∪ U, ?_, ?_⟩
      · intro p hp
        rcases mem_union.mp hp with hs | hu
        · exact ⟨(hS p hs).1, (le_max_left k t).trans (hS p hs).2⟩
        · exact ⟨(hh p hu).1,(hh p hu).2.1⟩
      · have hl : 1/2 ≤ ∑ p ∈ U, (1:ℝ)/p := one_half_le_sum_primes_ge_one_div k
        rw [sum_union hdis, Nat.cast_succ]
        linarith
  have hprod (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 7 ≤ p) :
      let b := ∏ p ∈ S, p
      0 < b ∧ b.Coprime 6 ∧ Squarefree b ∧
      (1 + ∑ p ∈ S, (1:ℝ)/p) * b.totient ≤ b := by
    induction S using Finset.induction_on with
    | empty => norm_num
    | @insert p S hp ih =>
      obtain ⟨hpp,hpl⟩ := hs p (mem_insert_self _ _)
      have hs' := fun q (hq : q ∈ S) => hs q (mem_insert_of_mem hq)
      specialize ih hs'
      let b := ∏ q ∈ S, q
      obtain ⟨h1,h2,h3,h4⟩ := ih
      have hc : p.Coprime b := by
        apply hpp.coprime_iff_not_dvd.mpr
        intro hd
        obtain ⟨q,hq,hdq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
        exact hp (((Nat.prime_dvd_prime_iff_eq hpp (hs' q hq).1).mp hdq).symm ▸ hq)
      have hcp : p.Coprime 6 := hpp.coprime_iff_not_dvd.mpr fun h =>
        (by have := Nat.le_of_dvd (by decide : 0 < 6) h; omega)
      rw [prod_insert hp, sum_insert hp]
      refine ⟨mul_pos hpp.pos h1,hcp.mul_left h2,(Nat.squarefree_mul hc).mpr
        ⟨hpp.squarefree,h3⟩,?_⟩
      change (1 + (1/(p:ℝ) + ∑ q ∈ S, (1:ℝ)/q)) * (Nat.totient (p*b):ℝ) ≤ (↑(p*b):ℝ)
      rw [Nat.totient_mul hc, Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one, Nat.cast_mul]
      let L := ∑ q ∈ S, (1:ℝ)/q
      have hL : 0 ≤ L := by unfold L; positivity
      have ht : (0:ℝ) < p := by positivity
      have hle : (1 + (1/(p:ℝ)+L)) * (p-1:ℝ) ≤ p*(1+L) := by
        field_simp
        nlinarith
      calc
        _ = (1+(1/(p:ℝ)+L)) * (p-1:ℝ) * b.totient := by unfold L; ring
        _ ≤ (p:ℝ)*(1+L)*b.totient := mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 ht.le
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R)
  obtain ⟨S,hs,hc⟩ := hlarge n 7
  obtain ⟨h1,h2,h3,h4⟩ := hprod S hs
  exact ⟨_,h1,h2,h3,(mul_le_mul_of_nonneg_right (by linarith : R ≤ 1+∑ p ∈ S, (1:ℝ)/p)
    (by positivity)).trans h4⟩



lemma reciprocal_tail (K : ℕ) :
    ∑ j ∈ Icc 2 K, (1:ℝ)/(j:ℝ)^2 ≤ 3/4 := by
  have h (k : ℕ) (hk : 2 ≤ k) :
      ∑ j ∈ Icc 2 k, (1:ℝ)/(j:ℝ)^2 ≤ 3/4 - 1/(k:ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show Icc 2 (k+1) = insert (k+1) (Icc 2 k) by
        ext j; simp only [mem_insert,mem_Icc]; omega, sum_insert (by simp)]
      push_cast
      refine (add_le_add le_rfl ih).trans ?_
      have ht : (0:ℝ) < k := by positivity
      field_simp
      nlinarith
  by_cases hk : 2 ≤ K
  · exact (h K hk).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty_of_lt (by omega : K < 2),sum_empty]; norm_num

lemma many_squarefree {E A B K : ℕ} (hA : A.Coprime B)
    (hpos : 0 < A) (hmax : A+B*E ≤ K^2) (hK : 8*K ≤ E) :
    E ≤ 8 * ((range E).filter fun i => Squarefree (A+B*i)).card := by
  let W := fun d : ℕ => (range E).filter fun i => d*d ∣ A+B*i
  have hc : ∀ d ∈ Icc 2 K, ((W d).card:ℝ) ≤ E*(1/(d:ℝ)^2) + 1 := by
    intro d hd
    have hd' := (mem_Icc.mp hd).1
    by_cases h : (W d).Nonempty
    · obtain ⟨i,hi⟩ := h
      have hc' : (d*d).Coprime B := by
        have hcop : (A+B*i).Coprime B := by
          rw [Nat.coprime_add_mul_left_left]; exact hA
        exact hcop.of_dvd_left (mem_filter.mp hi).2
      obtain ⟨b,hb⟩ := lin_root (by positivity : 0 < d*d) hc' A
      have heq : W d = (range E).filter fun i => i ≡ b [MOD d*d] := by
        exact filter_congr fun i _ => hb i
      rw [heq]
      have h' := (abs_le.mp (class_card E b (show 0 < d*d by positivity))).2
      push_cast at h'
      rw [mul_one_div,sq]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]; positivity
  have hbad : ((range E).filter fun i => ¬ Squarefree (A+B*i)) ⊆ (Icc 2 K).biUnion W := by
    intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hpd⟩ := hs
    have hpp : p*p ≤ K^2 := (Nat.le_of_dvd (by positivity) hpd).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_left B (mem_range.mp hi).le) A).trans hmax)
    exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le,by nlinarith⟩, mem_filter.mpr ⟨hi,hpd⟩⟩
  have hbad' : (((range E).filter fun i => ¬ Squarefree (A+B*i)).card:ℝ) ≤
      (E:ℝ) * (3/4) + K := by
    calc
      _ ≤ ((∑ d ∈ Icc 2 K, (W d).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hbad).trans card_biUnion_le
      _ ≤ ∑ d ∈ Icc 2 K, (E*(1/(d:ℝ)^2) + 1) := by rw [Nat.cast_sum]; exact sum_le_sum hc
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_left (reciprocal_tail K) (by positivity))
          (by exact_mod_cast (show (Icc 2 K).card ≤ K by simp))
  have ht := card_filter_add_card_filter_not (s := range E) (fun i => Squarefree (A+B*i))
  rw [card_range] at ht
  have hb : 8*((range E).filter fun i => ¬ Squarefree (A+B*i)).card ≤ 7*E := by
    have hK' : 8*(K:ℝ) ≤ E := by exact_mod_cast hK
    exact_mod_cast (show 8*(((range E).filter fun i => ¬ Squarefree (A+B*i)).card:ℝ) ≤
      7*E by linarith only [hK',hbad'])
  omega



open Filter Topology

def primesAP (d a : ℕ) (x y : ℝ) :=
  (Ioc ⌊x⌋₊ ⌊y⌋₊).filter fun p => p.Prime ∧ p ≡ a [MOD d]

lemma mem_primesAP {d a p : ℕ} {x y : ℝ} (hx : 0 ≤ x) :
    p ∈ primesAP d a x y ↔ (x < p ∧ (p:ℝ) ≤ y) ∧ p.Prime ∧ p ≡ a [MOD d] := by
  rw [primesAP,mem_filter,mem_Ioc,Nat.floor_lt hx]
  by_cases hp : p = 0
  · subst p; simp [hx.not_gt]
  · rw [Nat.le_floor_iff' hp]

def thetaAP (d a : ℕ) (x : ℝ) :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD d], Real.log p

lemma primesAP_lower {d a : ℕ} (hd : 0 < d) (ha : a.Coprime d)
    {b c : ℝ} (hb : 0 < b) (hc : b < c) :
    ∀ᶠ X : ℝ in atTop, (c-b) / (2 * d.totient) * X ≤
      (primesAP d a (b*X) (c*X)).card * Real.log (c*X) := by
  have : NeZero d := ⟨hd.ne'⟩
  have ht (r : ℝ) (hr : 0 < r) :
      Tendsto (fun X => thetaAP d a (r*X) / X) atTop (𝓝 ((d.totient:ℝ)⁻¹*r)) := by
    have h := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp
      (tendsto_id.const_mul_atTop hr)
    refine (h.mul_const r).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    change thetaAP d a (r*X) / (r*X) * r = thetaAP d a (r*X) / X
    field_simp
  have hd' : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlt : (c-b) / (2 * d.totient) < (d.totient:ℝ)⁻¹*c - (d.totient:ℝ)⁻¹*b := by
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((ht c (hb.trans hc)).sub (ht b hb)).eventually (Ioi_mem_nhds hlt)] with X hX h
  have hle : (c-b)/(2*d.totient) < thetaAP d a (c*X)/X - thetaAP d a (b*X)/X := h
  rw [← sub_div, lt_div_iff₀ hX] at hle
  apply hle.le.trans
  let P := fun p : ℕ => p.Prime ∧ p ≡ a [MOD d]
  have hbc : ⌊b*X⌋₊ ≤ ⌊c*X⌋₊ := Nat.floor_mono (by gcongr)
  have heq : (Ioc 0 ⌊c*X⌋₊).filter P = (Ioc 0 ⌊b*X⌋₊).filter P ∪
      primesAP d a (b*X) (c*X) := by
    ext p
    simp only [primesAP, P, mem_filter, mem_Ioc, mem_union]
    grind
  have hdis : Disjoint ((Ioc 0 ⌊b*X⌋₊).filter P) (primesAP d a (b*X) (c*X)) := by
    apply disjoint_left.mpr
    intro p h1 h2
    exact (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h1).1).2
  unfold thetaAP
  rw [heq, sum_union hdis, add_sub_cancel_left]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨⟨_,hle'⟩,hpp,_⟩ := (mem_primesAP (mul_pos hb hX).le).mp hp
  exact Real.log_le_log (by exact_mod_cast hpp.pos) hle'



def band (T a d r : ℕ) := primesAP d r ((T:ℝ)^a) ((T:ℝ)^(a+1))

lemma band_mem {T a d r p : ℕ} :
    p ∈ band T a d r ↔ (T^a < p ∧ p ≤ T^(a+1)) ∧ p.Prime ∧ p ≡ r [MOD d] := by
  rw [band,mem_primesAP (by positivity)]
  norm_cast

lemma band_density {a d r : ℕ} (ha : 1 ≤ a) (hd : 0 < d) (hr : r.Coprime d) :
    ∀ᶠ T : ℕ in atTop, 1 / (8 * d.totient * ((a:ℝ)+1)) ≤ density (band T a d r) := by
  obtain ⟨X0,hX⟩ := eventually_atTop.1 (primesAP_lower hd hr (b := 1) (c := 2)
    (by norm_num) (by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X0),
    eventually_ge_atTop 2] with T hT ht
  have ht1 : 1 < T := ht
  have ht2 : (1:ℝ) < T := by exact_mod_cast ht1
  have ht0 : (0:ℝ) < T := by linarith
  let m := Nat.log 2 T
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by simpa using ht)
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log T ≤ 2*(m:ℝ) := by
    have hu : (T:ℝ) < (2:ℝ)^(m+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    have hl := Real.log_le_log ht0 hu.le
    rw [Real.log_pow] at hl
    push_cast at hl
    have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hphi : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  let X (i : ℕ) := (T:ℝ)^a * 2^i
  let U (i : ℕ) := primesAP d r (X i) (2*X i)
  have h0 (i : ℕ) : 0 < X i := by unfold X; positivity
  have h1 (i : ℕ) : (T:ℝ)^a ≤ X i := by
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h2 (i : ℕ) (hi : i ∈ range m) : 2 * X i ≤ (T:ℝ)^(a+1) := by
    have he : (2:ℝ)^(i+1) ≤ T := by
      exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i+1 ≤ m from mem_range.mp hi)).trans (Nat.pow_log_le_self _ (by omega : T ≠ 0)))
    unfold X
    rw [pow_succ (T:ℝ), ← mul_assoc, mul_comm 2, mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hsub : (range m).biUnion U ⊆ band T a d r := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨⟨hl,hu⟩,hp⟩ := (mem_primesAP (h0 i).le).mp hp
    exact (mem_primesAP (by positivity : 0 ≤ (T:ℝ)^a)).mpr
      ⟨⟨(h1 i).trans_lt hl,hu.trans (h2 i hi)⟩,hp⟩
  have hdis : Set.PairwiseDisjoint (↑(range m) : Set ℕ) U := by
    have aux {i j : ℕ} (h : i < j) : Disjoint (U i) (U j) := by
      apply disjoint_left.mpr
      intro p hp hq
      have hpi := ((mem_primesAP (h0 i).le).mp hp).1.2
      have hpj := ((mem_primesAP (h0 j).le).mp hq).1.1
      have hc : 2*X i ≤ X j := by
        unfold X
        rw [← mul_assoc, mul_comm 2, mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
      exact hpj.not_ge (hpi.trans hc)
    exact fun i _ j _ hij => (lt_or_gt_of_ne hij).elim aux (fun h => (aux h).symm)
  have hsmall (i : ℕ) (hi : i ∈ range m) :
      1 / (8 * d.totient * ((a:ℝ)+1) * m) ≤ density (U i) := by
    have htle : (T:ℝ) ≤ (T:ℝ)^a := by simpa using pow_le_pow_right₀ ht2.le ha
    have hl := hX (X i) (le_trans hT (htle.trans (h1 i)))
    rw [one_mul] at hl
    have he : Real.log (2*X i) ≤ ((a:ℝ)+1)*(2*m) := by
      have he' := Real.log_le_log (mul_pos (by norm_num) (h0 i)) (h2 i hi)
      rw [Real.log_pow] at he'
      push_cast at he'
      exact he'.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have hx := hl.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    have hx0 := h0 i
    change _ ≤ ((U i).card:ℝ) * _ at hx
    calc
      _ ≤ ((U i).card:ℝ) * (1/(2*X i)) := by
        field_simp at hx ⊢
        linarith
      _ = ∑ _p ∈ U i, (1:ℝ)/(2*X i) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ density (U i) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨⟨_,hu⟩,hpp,_⟩ := (mem_primesAP hx0.le).mp hp
        exact one_div_le_one_div_of_le (by exact_mod_cast hpp.pos) hu
  have hle := sum_le_sum hsmall
  unfold density at hle ⊢
  rw [← sum_biUnion hdis,sum_const,card_range,nsmul_eq_mul] at hle
  have ht' := hle.trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  exact le_trans (le_of_eq (by field_simp)) ht'

lemma band_select {a : ℕ} (ha : 215 ≤ a) (ha' : a ≤ 230) :
    ∀ᶠ T : ℕ in atTop, ∃ P ⊆ band T a 1 0, Band T P ∧
      1 / 4096 ≤ density P ∧ density P ≤ 1 := by
  filter_upwards [band_density (a := a) (by omega) (by decide : 0 < 1)
    (by decide : Nat.Coprime 0 1),eventually_ge_atTop 100] with T h ht
  let S := band T a 1 0
  have hS : 1/4096 ≤ density S := by
    apply le_trans _ h
    rw [Nat.totient_one, Nat.cast_one]
    have h' : (a:ℝ) ≤ 230 := by exact_mod_cast ha'
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hb : Band T S := by
    intro p hp
    obtain ⟨⟨hl,hu⟩,hpp,_⟩ := band_mem.mp hp
    exact ⟨hpp,(Nat.pow_le_pow_right (by omega : 0 < T) ha).trans hl.le,
      hu.trans_lt (Nat.pow_lt_pow_right (by omega : 1 < T) (by omega))⟩
  let V := S.powerset.filter (fun s => 1/4096 ≤ density s)
  have hv : S ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hS⟩
  obtain ⟨P,hp,hm⟩ := exists_min_image V Finset.card ⟨S,hv⟩
  obtain ⟨hps,hlo⟩ := mem_filter.mp hp
  have hs := mem_powerset.mp hps
  refine ⟨P,hs,fun p h => hb p (hs h),hlo,?_⟩
  by_contra! hhi
  have hne : P.Nonempty := by
    by_contra! he
    norm_num [density,he] at hhi
  obtain ⟨p,hp'⟩ := hne
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hb p (hs hp')).1.two_le
  have hcost : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  apply (card_erase_lt_of_mem hp').not_ge
  apply hm
  refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) hs),?_⟩
  unfold density at hhi ⊢
  linarith only [hhi,hcost,(add_sum_erase P (fun p => (1:ℝ)/p) hp')]



lemma many_products {d r a M l u : ℕ} (hd : 0 < d) (hr : r.Coprime d)
    (ha : 1 ≤ a) (hal : a+1 < l) (hl : l+a+1 = M) (hu : M+1 = a+u)
    {b c : ℝ} (hb : 1 ≤ b) (hc : b < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℕ in atTop, ∃ S : Finset ℕ,
      η * (T:ℝ)^M ≤ (S.card:ℝ)*Real.log T ∧
      ∀ x ∈ S, b*(T:ℝ)^M < x ∧ (x:ℝ) ≤ c*(T:ℝ)^M ∧ x ≡ r [MOD d] ∧
        ∃ w q : ℕ, w.Prime ∧ q.Prime ∧ T^a < w ∧ w ≤ T^(a+1) ∧
          T^l < q ∧ q ≤ T^u ∧ x = w*q := by
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := hb'.trans hc
  let F := (c-b)/(2*d.totient)
  let H := 1 / (8 * d.totient * ((a:ℝ)+1))
  have hf : 0 < F := div_pos (by linarith) (by positivity)
  have hh : 0 < H := by unfold H; positivity
  have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  refine ⟨F * H / u, by positivity, ?_⟩
  obtain ⟨X0,hX⟩ := eventually_atTop.mp (primesAP_lower hd hr hb' hc)
  filter_upwards [band_density ha hd (Nat.coprime_one_left d),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max X0 c)),
    eventually_ge_atTop 2] with T hT ht ht2
  have h1 : 1 < T := ht2
  have ht1 : (1:ℝ) < T := by exact_mod_cast h1
  have ht0 : (0:ℝ) < T := by linarith
  have htc := (le_max_right X0 c).trans ht
  have hlog := Real.log_pos ht1
  let W := band T a d 1
  let R (w : ℕ) := (T:ℝ)^M / w
  let Q (w : ℕ) := primesAP d r (b*R w) (c*R w)
  have hbounds (w : ℕ) (hw : w ∈ W) :
      (T:ℝ)^l ≤ R w ∧ c * R w ≤ (T:ℝ)^u := by
    obtain ⟨⟨hlw,huw⟩,hp,_⟩ := band_mem.mp hw
    have hw0 : (0:ℝ) < w := by exact_mod_cast hp.pos
    have hwa : (T:ℝ)^a ≤ w := by exact_mod_cast hlw.le
    have hwb : (w:ℝ) ≤ (T:ℝ)^(a+1) := by exact_mod_cast huw
    unfold R
    constructor
    · rw [le_div_iff₀ hw0]
      apply (mul_le_mul_of_nonneg_left hwb (by positivity : 0 ≤ (T:ℝ)^l)).trans
      rw [← pow_add, ← hl, Nat.add_assoc]
    · rw [← mul_div_assoc,div_le_iff₀ hw0]
      calc
        _ ≤ (T:ℝ)*(T:ℝ)^M := by gcongr
        _ = (T:ℝ)^u * (T:ℝ)^a := by rw [← pow_succ',hu,pow_add,mul_comm]
        _ ≤ _ := by gcongr
  have hq (w : ℕ) (hw : w ∈ W) (q : ℕ) (hq : q ∈ Q w) :
      q.Prime ∧ T^l < q ∧ q ≤ T^u ∧ q ≡ r [MOD d] ∧
      b*(T:ℝ)^M < (↑(w*q):ℝ) ∧ (↑(w*q):ℝ) ≤ c*(T:ℝ)^M := by
    have hw0 : (0:ℝ) < w := by exact_mod_cast (band_mem.mp hw).2.1.pos
    have hrw : 0 < R w := by unfold R; positivity
    obtain ⟨⟨hlo,hhi⟩,hp,hmod⟩ := (mem_primesAP (mul_pos hb' hrw).le).mp hq
    have hqlo := ((hbounds w hw).1.trans (le_mul_of_one_le_left hrw.le hb)).trans_lt hlo
    have hqhi := hhi.trans (hbounds w hw).2
    refine ⟨hp,by exact_mod_cast hqlo,by exact_mod_cast hqhi,hmod,?_⟩
    unfold R at hlo hhi
    rw [← mul_div_assoc,div_lt_iff₀ hw0] at hlo
    rw [← mul_div_assoc,le_div_iff₀ hw0] at hhi
    rw [Nat.cast_mul,mul_comm (w:ℝ)]
    exact ⟨hlo,hhi⟩
  let S := W.biUnion fun w => (Q w).image (fun q => w*q)
  have hdis : Set.PairwiseDisjoint (W : Set ℕ)
      (fun w => (Q w).image (fun q => w*q)) := by
    intro w hw w' hw' hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨q,hqm,rfl⟩ := mem_image.mp hz
    obtain ⟨t,htm,he⟩ := mem_image.mp hz'
    obtain ⟨⟨_,hwle⟩,hwp,_⟩ := band_mem.mp hw
    have hw'p := (band_mem.mp hw').2.1
    have hwt : w < t := (hwle.trans (Nat.pow_le_pow_right h1.le hal.le)).trans_lt
      (hq w' hw' t htm).2.1
    have hdiv : w ∣ w'*t := by rw [he]; exact dvd_mul_right _ _
    rcases hwp.dvd_mul.mp hdiv with hdiv | hdiv
    · exact hne ((Nat.prime_dvd_prime_iff_eq hwp hw'p).mp hdiv)
    · exact hwt.ne ((Nat.prime_dvd_prime_iff_eq hwp (hq w' hw' t htm).1).mp hdiv)
  refine ⟨S,?_,?_⟩
  · have hcard : S.card = ∑ w ∈ W, (Q w).card := by
      unfold S
      rw [card_biUnion hdis]
      refine sum_congr rfl fun w hw => card_image_of_injOn ?_
      exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (band_mem.mp hw).2.1.pos he
    have hlow (w : ℕ) (hw : w ∈ W) :
        F*(T:ℝ)^M * (1/w) ≤ (Q w).card * (u * Real.log T) := by
      have htR : (T:ℝ) ≤ R w := le_trans (by simpa using
        (pow_le_pow_right₀ ht1.le (by omega : 1 ≤ l))) (hbounds w hw).1
      have htR' : 0 < R w := ht0.trans_le htR
      have he := Real.log_le_log (mul_pos hc' htR') (hbounds w hw).2
      rw [Real.log_pow] at he
      have hx := hX (R w) (((le_max_left X0 c).trans ht).trans htR)
      rw [show F*(T:ℝ)^M * (1/w) = F*R w by unfold R; ring]
      exact hx.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    have hsum := sum_le_sum hlow
    rw [← mul_sum, ← sum_mul, ← Nat.cast_sum, ← hcard] at hsum
    have hH : H ≤ ∑ w ∈ W, (1:ℝ)/w := hT
    rw [div_mul_eq_mul_div,div_le_iff₀ hu']
    linarith only [hsum, mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ F*(T:ℝ)^M)]
  · intro x hx
    obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
    obtain ⟨q,hqm,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨hw1,hw2⟩,hp,hm⟩ := band_mem.mp hw
    obtain ⟨hp',hq1,hq2,hq3,hq4,hq5⟩ := hq w hw q hqm
    exact ⟨hq4,hq5,by simpa only [one_mul] using hm.mul hq3,w,q,hp,hp',hw1,hw2,hq1,hq2,rfl⟩



lemma largest {α β : Type*} [DecidableEq β] {S : Finset α} {U : Finset β} (f : α → β)
    (h : ∀ x ∈ S, f x ∈ U) (hu : U.Nonempty) :
    ∃ b ∈ U, S.card ≤ U.card * (S.filter fun x => f x = b).card := by
  obtain ⟨b,hb,hmax⟩ := exists_max_image U (fun b => (S.filter fun x => f x = b).card) hu
  refine ⟨b,hb,?_⟩
  calc
    _ = ∑ y ∈ U, (S.filter fun x => f x = y).card := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _y ∈ U, (S.filter fun x => f x = b).card := sum_le_sum hmax
    _ = _ := by simp

def Row (T x : ℕ) : Prop :=
  x ∈ Icc (16*T^320) (32*T^320) ∧ Rough T x ∧
    ∃ a p : ℕ, a.Prime ∧ p.Prime ∧ T^84 < a ∧ T^235 < p ∧ p ≤ T^237 ∧ x = a*p

set_option maxRecDepth 65536 in
lemma rows : ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 0 < D → ∀ᶠ T : ℕ in atTop,
    ∃ (a : ℕ) (X : Finset ℕ), a < D ∧
      c * (T:ℝ)^320 ≤ D * X.card * Real.log T ∧
      X.Nonempty ∧ ∀ x ∈ X, Row T x ∧ x ≡ a [MOD D] := by
  obtain ⟨c,hc,h⟩ := many_products (d := 1) (r := 0) (a := 84) (l := 235)
    (u := 237) (M := 320) (b := 16) (c := 32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  refine ⟨c,hc,fun D hD => ?_⟩
  filter_upwards [h,eventually_ge_atTop 100] with T hT ht
  obtain ⟨S,hcS,hS⟩ := hT
  have h1 : 1 < T := by omega
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast h1)
  obtain ⟨r,hr,hmax⟩ := largest (S := S) (U := range D) (fun x => x % D)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ hD)) ⟨0,mem_range.mpr hD⟩
  rw [card_range] at hmax
  let X := S.filter (fun x => x % D = r)
  have hle : c * (T:ℝ)^320 ≤ D * X.card * Real.log T :=
    hcS.trans (mul_le_mul_of_nonneg_right (by unfold X; exact_mod_cast hmax) hlog.le)
  refine ⟨r,X,mem_range.mp hr,hle,?_,?_⟩
  · by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hle
    exact (show 0 < c*(T:ℝ)^320 by positivity).not_ge hle
  intro x hx
  obtain ⟨hx,hrx⟩ := mem_filter.mp hx
  obtain ⟨hl,hu,_,w,p,hw,hp,hw1,_,hp1,hp2,he⟩ := hS _ hx
  refine ⟨⟨mem_Icc.mpr ⟨by exact_mod_cast hl.le,by exact_mod_cast hu⟩,?_,
    w,p,hw,hp,hw1,hp1,hp2,he⟩,?_⟩
  · intro a ha hat had
    have htw : T < w := lt_of_le_of_lt (by simpa using
      (Nat.pow_le_pow_right h1.le (by decide : 1 ≤ 84))) hw1
    have htp : T < p := lt_of_le_of_lt (by simpa using
      (Nat.pow_le_pow_right h1.le (by decide : 1 ≤ 235))) hp1
    rw [he] at had
    have hco := hw.coprime_iff_not_dvd.mpr (fun hd => htw.not_ge ((Nat.le_of_dvd ha hd).trans hat))
    exact (Nat.dvd_prime hp).mp (hco.symm.dvd_of_dvd_mul_left had) |>.resolve_right
      (fun heq => htp.not_ge (heq ▸ hat))
  · exact hrx.trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm

def Site (D T y : ℕ) : Prop :=
  ∃ v w q : ℕ, Squarefree (3*v) ∧ w.Prime ∧ q.Prime ∧
    405*D*T^20 ≤ v ∧ v ≤ 410*D*T^20 ∧ T^76 < w ∧ T^223 < q ∧ q ≤ T^225 ∧ y=v*w*q

def gridY (D T : ℕ) := (900*D)^16*T^320

def fault (T D P : ℕ) :=
  (Icc (T^20) (1800*D*T^20)).filter fun d => P.Coprime d

def debit (T D P x y : ℕ) :=
  ∑ d ∈ fault T D P, if d ∣ y+x then (1:ℝ) else 0

lemma faults_le {T P D : ℕ} (hD : 0 < D) (hp : 0 < P) (hP : P ≤ T) :
    ((fault T D P).card:ℝ) ≤ 2000*D*(T:ℝ)^20 * P.totient/P := by
  have ht := hp.trans_le hP
  let Z := 1800*D*T^20
  have hsub : fault T D P ⊆ (Ico 1 (1+Z)).filter (fun i => P.Coprime i) := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    change i ≤ Z at hi2
    have : 0 < T^20 := by positivity
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hc⟩
  have hle := (card_le_card hsub).trans (Nat.Ico_filter_coprime_le 1 Z hp.ne')
  have hh : (fault T D P).card * P ≤ 2000*D*T^20 * P.totient := by
    have h1 : P ≤ D*T^20 := hP.trans (le_trans (by simpa using
      (Nat.pow_le_pow_right ht (by decide : 1 ≤ 20))) (Nat.le_mul_of_pos_left _ hD))
    calc
      _ ≤ P.totient * (Z/P+1) * P := Nat.mul_le_mul_right _ hle
      _ = ((Z/P)*P + P) * P.totient := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self Z P; unfold Z at *; nlinarith)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hh



def qt (D : ℕ) := 2000*D*(900*D)^14

lemma q_id (D : ℕ) : 405*D*qt D = (900*D)^16 := by
  unfold qt
  rw [show (900*D)^16 = (900*D)^2*(900*D)^14 from pow_add _ 2 14]
  ring

lemma residue_start {D P T a : ℕ} (hd : 0 < D) (hp : 0 < P)
    (hD2 : 2 ∣ D) (hco : D.Coprime (3*P)) (ha : a.Coprime D) :
    ∃ A : ℕ, 405*D*T^20 ≤ P*A ∧ P*A ≤ 405*D*T^20 + 2*(6*P*D)*P ∧
    A.Coprime (6*P*D) ∧ D ∣ a+P*A := by
  have hdP : D.Coprime P := hco.of_dvd_right (dvd_mul_left P 3)
  obtain ⟨r,hr⟩ := lin_root hd hdP a
  have hrc : r.Coprime D := by
    have hdiv := (hr r).mpr Nat.ModEq.rfl
    have hu : Nat.gcd r D ∣ a+P*r := (Nat.gcd_dvd_right _ _).trans hdiv
    have hu' := (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left r D) P)).mp hu
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ((Nat.dvd_gcd hu'
      (Nat.gcd_dvd_right _ _)).trans (by rw [ha.gcd_eq_one])))
  let L := 405*D*T^20
  let B := 6*P*D
  have hb : 0 < B := by unfold B; positivity
  let z := Nat.chineseRemainder hco r 1
  have hz : z.val < B := (Nat.chineseRemainder_lt_mul hco r 1 hd.ne'
    (by positivity)).trans_le (by unfold B; nlinarith)
  have hz1 : z.val.Coprime D := by
    exact z.property.1.gcd_eq.trans hrc.gcd_eq_one
  have hz2 : z.val.Coprime (3*P) := by
    exact z.property.2.gcd_eq.trans (Nat.gcd_one_left _)
  let A := z.val+B*(L/(P*B)+1)
  have ha1 : A.Coprime B := by
    have hz2' : z.val.Coprime 2 := hz1.of_dvd_right hD2
    unfold A
    rw [Nat.coprime_add_mul_left_left,show B = 2*(3*P)*D by unfold B; ring]
    exact (hz2'.mul_right hz2).mul_right hz1
  have hf : P*A = P*z.val + P*B*(L/(P*B)) + P*B := by unfold A; ring
  have h1 := Nat.mod_lt L (show 0 < P*B by positivity)
  have h2 := Nat.div_add_mod L (P*B)
  have h3 := Nat.mul_le_mul_left P hz.le
  refine ⟨A,?_,?_,ha1,(hr A).mpr ?_⟩
  · change L ≤ P*A
    omega
  · change P*A ≤ L+2*B*P
    rw [show 2*B*P = 2*(P*B) by ring]; omega
  · exact (Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_left (show D ∣ B from dvd_mul_left _ _) _)).trans z.property.1

def thick (D P : ℕ) := 100*(6*P*D)*P*(qt D+1)

lemma v_bounds {D P T A : ℕ} (hD : 0 < D) (hp : 0 < P) (hT : 100 ≤ T)
    (hc : thick D P ≤ T) (hlo : 405*D*T^20 ≤ P*A)
    (hhi : P*A ≤ 405*D*T^20 + 2*(6*P*D)*P) :
    let E := T^20 / thick D P
    T^16 ≤ E ∧ T^20 ≤ 2*thick D P*E ∧
    ∀ i ≤ E, 405*D*T^20 ≤ P*(A+6*P*D*i) ∧
      P*(A+6*P*D*i) ≤ 410*D*T^20 ∧
      4*qt D * (P*(A+6*P*D*i)) ≤ 4*qt D*(405*D*T^20) + T^20 := by
  intro E
  have ht : 0 < T := by omega
  have hq : 0 < qt D := by unfold qt; positivity
  have hb : 0 < thick D P := by unfold thick; positivity
  have hE : T^16 ≤ E := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    calc
      _ ≤ T^16*T := Nat.mul_le_mul_left _ hc
      _ = T^17 := (pow_succ T 16).symm
      _ ≤ _ := Nat.pow_le_pow_right ht (by decide)
  have hE' : 1 ≤ E := (show 0 < T^16 by positivity).trans_le hE
  have hd := Nat.div_add_mod (T^20) (thick D P)
  have hu := Nat.mod_lt (T^20) hb
  have he : thick D P * E ≤ T^20 := by unfold E; omega
  refine ⟨hE,?_,?_⟩
  · have hm := Nat.le_mul_of_pos_right (thick D P) hE'
    change thick D P*E + T^20 % thick D P = T^20 at hd
    rw [mul_assoc]
    omega
  intro i hi
  let B := 6*P*D*P
  have h1 : P*(A+6*P*D*i) ≤ 405*D*T^20 + 3*B*E := by
    have heq : P*(A+6*P*D*i) = P*A+B*i := by unfold B;ring
    rw [heq]
    change P*A ≤ 405*D*T^20 + 2*(6*P*D)*P at hhi
    have h2 := Nat.mul_le_mul_left B hi
    have h3 := Nat.le_mul_of_pos_right B hE'
    rw [show 2*(6*P*D)*P = 2*B by unfold B;ring] at hhi
    nlinarith
  have he' : 100*(qt D+1)*(B*E) ≤ T^20 := by
    apply le_trans _ he
    unfold thick B
    exact le_of_eq (by ring)
  have hx := Nat.le_mul_of_pos_left (T^20) hD
  refine ⟨hlo.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),?_,?_⟩
  · have := Nat.le_mul_of_pos_left (B*E) (show 0 < qt D+1 by omega)
    nlinarith only [he',this,h1,hx]
  · nlinarith only [Nat.mul_le_mul_left (4*qt D) h1,he', Nat.zero_le (qt D*(B*E)),Nat.zero_le (B*E)]



def Carrier (D T z : ℕ) : Prop :=
    (qt D:ℝ)*(T:ℝ)^300 < z ∧
    (z:ℝ) ≤ (qt D+1/(4*(405*(D:ℝ))))*(T:ℝ)^300 ∧ z ≡ 1 [MOD D] ∧
    ∃ w q : ℕ, w.Prime ∧ q.Prime ∧ T^76 < w ∧ w ≤ T^77 ∧
      T^223 < q ∧ q ≤ T^225 ∧ z = w*q

lemma carriers {D : ℕ} (hd : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, ∃ Z : Finset ℕ,
      c * (T:ℝ)^300 ≤ (Z.card:ℝ)*Real.log T ∧ ∀ z ∈ Z, Carrier D T z := by
  have hq : 0 < qt D := by unfold qt; positivity
  exact many_products hd (Nat.coprime_one_left D) (a := 76) (l := 223)
    (u := 225) (M := 300) (b := qt D) (c := qt D+1/(4*(405*(D:ℝ))))
    (by decide) (by decide) (by decide) (by decide)
    (by exact_mod_cast hq) (by exact lt_add_of_pos_right _ (by positivity))

set_option maxRecDepth 65536 in
lemma site_bounds {T D v z : ℕ} (hD : 0 < D) (ht : 0 < T)
    (hv : 405*D*T^20 ≤ v) (hv' : v ≤ 410*D*T^20)
    (hu : 4*qt D * v ≤ 4*qt D*(405*D*T^20) + T^20) (hz : Carrier D T z) :
    v*z ∈ Icc (gridY D T) (gridY D T+T^320) := by
  have h1 : qt D*T^300 < z := by exact_mod_cast hz.1
  have hm : 405*D*T^20 * (qt D*T^300) = gridY D T := by
    unfold gridY
    rw [← q_id]
    ring
  have hzz : 4*(405*D)*z ≤ (4*(405*D)*qt D+1)*T^300 := by
    have h := hz.2.1
    have hd' : (0:ℝ) < D := by exact_mod_cast hD
    have he : 4*(405*(D:ℝ))*z ≤ (4*(405*(D:ℝ))*qt D+1)*(T:ℝ)^300 := by
      calc
        _ ≤ 4*(405*(D:ℝ))*((qt D+1/(4*(405*(D:ℝ))))*(T:ℝ)^300) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by field_simp
    exact_mod_cast he
  refine mem_Icc.mpr ⟨hm.symm.trans_le (Nat.mul_le_mul hv h1.le),?_⟩
  have hq : 4*(v*qt D) ≤ 4*(405*D*qt D)*T^20 + T^20 := by nlinarith only [hu]
  rw [← hm]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(405*D) by positivity)
  have h1' := Nat.mul_le_mul_left v hzz
  have h2' := Nat.mul_le_mul_right (405*D*T^300) hq
  have h3' := Nat.mul_le_mul_right (T^300) hv'
  nlinarith only [h1',h2',h3',show 0 ≤ D*T^320 from Nat.zero_le _]

set_option maxRecDepth 65536 in
lemma carriers_inj {T D : ℕ} (hT : 1000 ≤ T) (hD : D ≤ T)
    {z z' v v' : ℕ} (hz : Carrier D T z) (hz' : Carrier D T z')
    (hv : 0 < v) (hv' : v' ≤ 410*D*T^20)
    (he : v*z = v'*z') : z = z' ∧ v = v' := by
  have ht : 1 < T := by omega
  have hsmall : v' ≤ T^76 := by
    calc
      _ ≤ 410*D*T^20 := hv'
      _ ≤ T*T*T^20 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hD)
      _ = T^22 := by ring
      _ ≤ _ := Nat.pow_le_pow_right ht.le (by decide)
  have hzpos : 0 < z := by
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ (qt D:ℝ)*(T:ℝ)^300) hz.1
  have hvp : 0 < v' := by
    have := (mul_pos hv hzpos).trans_eq he
    exact Nat.pos_of_ne_zero (by intro h; simp [h] at this)
  obtain ⟨_,_,_,w,q,hw,hq,h1,h2,h3,_,hzq⟩ := hz
  obtain ⟨_,_,_,r,s,hr,hs,h4,h5,h6,_,hzr⟩ := hz'
  have hlt : T^77 ≤ T^223 := Nat.pow_le_pow_right ht.le (by decide)
  have hdiv (p : ℕ) (hp : p.Prime) (h : T^76 < p) (hd : p ∣ z) :
      p = r ∨ p = s := by
    have he' : p ∣ v'*z' := he ▸ dvd_mul_of_dvd_right hd v
    have hd' := (hp.dvd_mul.mp he').resolve_left (fun h' => h.not_ge
      ((Nat.le_of_dvd hvp h').trans hsmall))
    rw [hzr, hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hr,Nat.prime_dvd_prime_iff_eq hp hs] at hd'
    exact hd'
  have hwr := (hdiv w hw h1 (by rw [hzq]; exact dvd_mul_right _ _)).resolve_right
    (h2.trans_lt (hlt.trans_lt h6)).ne
  have hqs := (hdiv q hq ((Nat.pow_le_pow_right ht.le (by decide : 76 ≤ 223)).trans_lt h3)
    (by rw [hzq]; exact dvd_mul_left _ _)).resolve_left (h5.trans_lt (hlt.trans_lt h3)).ne'
  have hzz : z=z' := by rw [hzq,hzr,hwr,hqs]
  exact ⟨hzz,Nat.eq_of_mul_eq_mul_right hzpos (by rwa [← hzz] at he)⟩



def valY (P D A z i : ℕ) := P*(A+6*P*D*i)*z

lemma sites_for_z {T D P a A : ℕ} (hd : 0 < D) (hp : 0 < P) (ht : 1000 ≤ T)
    (hc : thick D P ≤ T) (hd' : D ≤ T)
    (ha : 405*D*T^20 ≤ P*A) (ha' : P*A ≤ 405*D*T^20+2*(6*P*D)*P)
    (hco : A.Coprime (6*P*D)) (hP : P.Coprime 6) (hs : Squarefree P)
    (hmod : D ∣ a+P*A) :
    let E := T^20 / thick D P
    let I := (range E).filter fun i => Squarefree (A+6*P*D*i)
    E ≤ 8*I.card ∧ ∀ i ∈ I, ∀ z, Carrier D T z →
      let y := valY P D A z i
      y ∈ Icc (gridY D T) (gridY D T + T^320) ∧ D ∣ a+y ∧ P ∣ y ∧ Site D T y := by
  intro E I
  have ht' : 0 < T := by omega
  obtain ⟨hE,_,hv⟩ := v_bounds hd hp (by omega) hc ha ha'
  constructor
  · refine many_squarefree (K := T^12) hco ?_ ?_ ?_
    · by_contra! h
      rw [show A = 0 by omega, mul_zero] at ha
      exact (show 0 < 405*D*T^20 by positivity).not_ge ha
    · calc
        _ ≤ P*(A+6*P*D*E) := Nat.le_mul_of_pos_left _ hp
        _ ≤ _ := (hv E le_rfl).2.1
        _ ≤ T*T*T^20 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hd')
        _ = T^22 := by ring
        _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right ht' (by decide)
    · calc
        _ ≤ T*T^12 := Nat.mul_le_mul_right _ (by omega)
        _ = T^13 := (pow_succ' _ 12).symm
        _ ≤ _ := (Nat.pow_le_pow_right ht' (by decide : 13 ≤ 16)).trans hE
  intro i hi z hz
  obtain ⟨hi,hsq⟩ := mem_filter.mp hi
  obtain ⟨hl,hu,hub⟩ := hv i (mem_range.mp hi).le
  have hcopy := (Nat.coprime_add_mul_left_left _ _ i).mpr hco
  have hpc : (A+6*P*D*i).Coprime (3*P) :=
    hcopy.of_dvd_right (by refine ⟨2*D,?_⟩;ring)
  have h3 : Nat.Coprime 3 P := (hP.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hsp := (Nat.squarefree_mul h3).mpr ⟨Nat.prime_three.squarefree,hs⟩
  have hsv : Squarefree (3 * (P * (A+6*P*D*i))) := by
    rw [← mul_assoc]
    exact (Nat.squarefree_mul hpc.symm).mpr ⟨hsp,hsq⟩
  refine ⟨site_bounds hd ht' hl hu hub hz,?_,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_⟩
  · have hi' : A+6*P*D*i ≡ A [MOD D] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left D _) _)
    have he := ((hi'.mul_left P).mul hz.2.2.1).add_left a
    rw [mul_one] at he
    exact (he.dvd_iff dvd_rfl).mpr hmod
  · obtain ⟨w,q,hw,hq,hw1,_,hq1,hq2,rfl⟩ := hz.2.2.2
    exact ⟨_,w,q,hsv,hw,hq,hl,hu,hw1,hq1,hq2,by unfold valY; ring⟩

set_option maxRecDepth 65536 in
lemma debit_block {T D P A z E : ℕ} {X I : Finset ℕ}
    (ht : 1000 ≤ T) (hl : 4 ≤ Real.log T) (hE : T^16 ≤ E)
    (hd : 0 < D) (hd' : D ≤ T) (hZ : Carrier D T z)
    (hI : I ⊆ range E) (hX : X ⊆ range (40*T^320)) (hx : ∀ x ∈ X, Rough T x) :
    Real.log T * (∑ x ∈ X, ∑ i ∈ I, debit T D P x (valY P D A z i)) ≤
      (fault T D P).card * (200*(T:ℝ)^300*(6*D*E)) := by
  let B := P^2*z
  let L := 6*D*E
  let W := P*A*z
  have heq (i : ℕ) : valY P D A z i = W+B*(6*D*i) := by unfold valY B W; ring
  have ht0 : 0 < T := by omega
  have hs (d : ℕ) (hh : d ∈ fault T D P) : d.Coprime B := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hh
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp h1
    have hd0 := lt_of_lt_of_le (show 0 < T^20 by positivity) hd1
    obtain ⟨w,q,hw,hq,hw1,_,hq1,_,hz⟩ := hZ.2.2.2
    have hu : d ≤ T^76 := by
      calc
        _ ≤ _ := hd2
        _ ≤ T^2*T*T^20 := by gcongr; nlinarith
        _ = T^23 := by ring
        _ ≤ _ := Nat.pow_le_pow_right ht0 (by decide)
    have hcw := hw.coprime_iff_not_dvd.mpr (fun h => hw1.not_ge
      ((Nat.le_of_dvd hd0 h).trans hu))
    have hcq := hq.coprime_iff_not_dvd.mpr (fun h => hq1.not_ge
      ((Nat.le_of_dvd hd0 h).trans (hu.trans (Nat.pow_le_pow_right ht0 (by decide)))))
    unfold B
    rw [hz]
    exact (h2.symm.pow_right _).mul_right (hcw.symm.mul_right hcq.symm)
  have hsub : I.image (fun i => 6*D*i) ⊆ range L := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp (hI hi)) (by positivity))
  have hsub' (x d : ℕ) :
      (∑ i ∈ I, if d ∣ valY P D A z i+x then (1:ℝ) else 0) ≤ divcount d W B L x := by
    have hh := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i => if d ∣ W+B*i+x then (1:ℝ) else 0)
      (by intro i _ _; split <;> norm_num)
    rw [sum_image (by intro i _ j _ he; exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 6*D) he)] at hh
    simpa only [heq,divcount] using hh
  have heq' : ∑ x ∈ X, ∑ i ∈ I, debit T D P x (valY P D A z i) =
      ∑ d ∈ fault T D P, ∑ x ∈ X, ∑ i ∈ I, if d ∣ valY P D A z i+x then (1:ℝ) else 0 := by
    rw [sum_comm (s := fault T D P)]
    exact sum_congr rfl fun x _ => sum_comm
  rw [heq',mul_sum]
  have hL : T^16 ≤ L := hE.trans (Nat.le_mul_of_pos_left E (by positivity : 0 < 6*D))
  have hle (d : ℕ) (hh : d ∈ fault T D P) :
      Real.log T * (∑ x ∈ X, ∑ i ∈ I, if d ∣ valY P D A z i+x then (1:ℝ) else 0) ≤
      200*(T:ℝ)^300*L :=
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => hsub' x d)) (by linarith : 0 ≤ Real.log T)).trans
      (divcount_small (by omega) hl hL hX hx (mem_Icc.mp (mem_filter.mp hh).1).1 (hs d hh) W)
  simpa [L] using sum_le_sum hle



def Sources (T D P : ℕ) (c : ℝ) (a : ℕ) (X U : Finset ℕ) : Prop :=
  c * (T:ℝ)^320 ≤ (U.card:ℝ) * Real.log T ∧
  (∀ y ∈ U, y ∈ Icc (gridY D T) (gridY D T + T^320) ∧ D ∣ a+y ∧ P ∣ y ∧ Site D T y) ∧
  Real.log T * (∑ x ∈ X, ∑ y ∈ U, debit T D P x y) * P ≤
      20000000*(D:ℝ)^2*P.totient*T^320*U.card

set_option maxHeartbeats 1500000 in
lemma sources {D P : ℕ} (hd : 0 < D) (hD2 : 2 ∣ D) (hp : 0 < P)
    (hco : D.Coprime (3*P)) (hP : P.Coprime 6) (hs : Squarefree P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, 4 ≤ Real.log T →
      ∀ a : ℕ, a.Coprime D → ∀ X : Finset ℕ, (∀ x ∈ X, Row T x) →
      ∃ U, Sources T D P c a X U := by
  obtain ⟨η,hη,hz⟩ := carriers hd
  let H := thick D P
  have hH : 0 < H := by unfold H thick; positivity
  refine ⟨η / (16*H),by positivity,?_⟩
  filter_upwards [hz, eventually_ge_atTop 1000, eventually_ge_atTop D, eventually_ge_atTop P,
    eventually_ge_atTop H] with T hZ ht hd' hp' hH'
  intro hl a ha X hX
  have ht0 : 0 < T := by omega
  obtain ⟨Z,hcZ,hz⟩ := hZ
  obtain ⟨A,ha1,ha2,hcop,hmod⟩ := residue_start (T := T) hd hp hD2 hco ha
  let E := T^20 / H
  let I := (range E).filter fun i => Squarefree (A+6*P*D*i)
  obtain ⟨hcI,hi⟩ := sites_for_z hd hp ht hH' hd' ha1 ha2 hcop hP hs hmod
  obtain ⟨hE,hET,hv⟩ := v_bounds hd hp (by omega) hH' ha1 ha2
  change E ≤ 8*I.card at hcI
  change T^20 ≤ 2*H*E at hET
  let F (t : ℕ × ℕ) := valY P D A t.1 t.2
  let U := (Z ×ˢ I).image F
  have hu : Set.InjOn F (Z ×ˢ I : Finset _) := by
    rintro ⟨z,i⟩ hi' ⟨z',j⟩ hj' he
    obtain ⟨h1,h2⟩ := mem_product.mp hi'
    obtain ⟨h3,h4⟩ := mem_product.mp hj'
    have hvi := hv i (mem_range.mp (mem_filter.mp h2).1).le
    have hvj := hv j (mem_range.mp (mem_filter.mp h4).1).le
    have hpos := lt_of_lt_of_le (by positivity : 0 < 405*D*T^20) hvi.1
    obtain ⟨he1,he2⟩ := carriers_inj ht hd' (hz z h1) (hz z' h3) hpos hvj.2.1 he
    have he3 := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp he2)
    exact Prod.ext he1 (Nat.eq_of_mul_eq_mul_left (show 0 < 6*P*D by positivity) he3)
  have hcu : U.card = Z.card*I.card := (card_image_of_injOn hu).trans (card_product _ _)
  refine ⟨U,?_,?_,?_⟩
  · have h16 : (T:ℝ)^20 ≤ 16*H*I.card := by
      exact_mod_cast (show T^20 ≤ 16*H*I.card by
        exact hET.trans ((Nat.mul_le_mul_left _ hcI).trans_eq (by ring)))
    rw [hcu, Nat.cast_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ = (η*(T:ℝ)^300)*(T:ℝ)^20 := by rw [mul_assoc,← pow_add]
      _ ≤ ((Z.card:ℝ)*Real.log T)*(16*H*I.card) :=
        mul_le_mul hcZ h16 (by positivity) (by linarith [show 0 ≤ η*(T:ℝ)^300 by positivity])
      _ = _ := by ring
  · intro y hy
    obtain ⟨⟨z,i⟩,ht',rfl⟩ := mem_image.mp hy
    exact hi i (mem_product.mp ht').2 z (hz _ (mem_product.mp ht').1)
  · have hx : X ⊆ range (40*T^320) := by
      intro x h
      have := (mem_Icc.mp (hX x h).1).2
      have : 0 < T^320 := by positivity
      exact mem_range.mpr (by omega)
    have hrow : ∀ x ∈ X, Rough T x := fun x h => (hX x h).2.1
    have heq : ∑ x ∈ X, ∑ y ∈ U, debit T D P x y =
        ∑ z ∈ Z, ∑ x ∈ X, ∑ i ∈ I, debit T D P x (valY P D A z i) := by
      rw [sum_comm (s := Z)]
      exact sum_congr rfl fun x _ => by unfold U; rw [sum_image hu,sum_product]
    rw [heq,mul_sum,hcu,Nat.cast_mul]
    have he := sum_le_sum (s := Z) fun z h => debit_block (P := P) (A := A) ht hl hE hd hd'
      (hz z h) (show I ⊆ range E from filter_subset _ _) hx hrow
    rw [sum_const,nsmul_eq_mul] at he
    have hf := faults_le hd hp hp'
    have hf' := (le_div_iff₀ (by positivity : (0:ℝ)<P)).mp hf
    have hi' : (E:ℝ) ≤ 8*I.card := by exact_mod_cast hcI
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) P)
      _ = 1200 * (Z.card:ℝ)*D*T^300 * ((fault T D P).card*(P:ℝ)) * E := by ring
      _ ≤ 1200*(Z.card:ℝ)*D*T^300 * (2000*D*(T:ℝ)^20 * P.totient) * (8*I.card) := by
        gcongr
      _ = 19200000 * (D:ℝ)^2 * P.totient*T^320 * ((Z.card:ℝ)*I.card) := by ring
      _ ≤ _ := by gcongr; norm_num



def success (T D P : ℕ) (R S : Finset ℕ) (l x y : ℕ) : Prop :=
  (∃ r ∈ R, r ∣ x+y) ∧ (∃ s ∈ S, s ∣ 3*y-l*x) ∧
    ∀ d ∈ fault T D P, ¬ d ∣ y+x

def result (T D P : ℕ) (R S X U : Finset ℕ) (l : ℕ) :=
  (X ×ˢ U).filter fun z => success T D P R S l z.1 z.2

lemma pair_le {T N Y D P x y : ℕ} {S R K : Finset ℕ}
    (hK : ∀ l ∈ K, 0 < l ∧ l*(40*N) ≤ Y)
    (hk : 0 < K.card) (hS : 1 / 4096 ≤ density S)
    (hR : ((R.filter fun r => r ∣ x+y).card:ℝ) ≤ 1)
    (hx : x ∈ Icc (16*N) (32*N)) (hy : y ∈ Icc Y (Y+N)) :
    err R (x+y) + density R ≤
      (∑ l ∈ K, if success T D P R S l x y then (1:ℝ) else 0) + debit T D P x y +
      4096^2/(K.card:ℝ)^2 * (fluct N Y S K x y)^2 := by
  rw [err_eq,sub_add_cancel]
  have hg : 0 ≤ ∑ l ∈ K, if success T D P R S l x y then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => by split <;> norm_num
  have hd : 0 ≤ debit T D P x y := sum_nonneg fun _ _ => by split <;> norm_num
  have hv : 0 ≤ 4096^2/(K.card:ℝ)^2 * (fluct N Y S K x y)^2 := by positivity
  by_cases hr : ∃ r ∈ R, r ∣ x+y
  · apply hR.trans
    by_cases hf : ∀ d ∈ fault T D P, ¬ d ∣ y+x
    · by_cases hs : ∃ l ∈ K, ∃ s ∈ S, s ∣ 3*y-l*x
      · obtain ⟨l,hl,hs⟩ := hs
        have hh : success T D P R S l x y := ⟨hr,hs,hf⟩
        have hle := single_le_sum (s := K)
          (f := fun l => if success T D P R S l x y then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) hl
        rw [ite_eq_left hh] at hle
        exact le_trans hle (le_trans (le_add_of_nonneg_right hd) (le_add_of_nonneg_right hv))
      push Not at hs
      have he : fluct N Y S K x y = K.card * (-density S) := by
        unfold fluct
        have hz (l : ℕ) (hl : l ∈ K) : signal N Y S l x y = -density S := by
          have hw := in_window (hK _ hl).1 (hK _ hl).2 hx hy
          unfold signal
          rw [ite_eq_left hw,err_eq,filter_eq_empty_iff.mpr (hs l hl),card_empty,
            Nat.cast_zero, zero_sub]
        rw [sum_congr rfl hz,sum_const,nsmul_eq_mul]
      apply le_add_of_nonneg_of_le (add_nonneg hg hd)
      rw [he,mul_pow,neg_sq]
      have hq : 1 ≤ (4096:ℝ)^2 * density S^2 := by
        have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4096) hS 2
        linarith
      exact hq.trans_eq (by field_simp)
    push Not at hf
    obtain ⟨d,hf,hd'⟩ := hf
    have hle := single_le_sum (s := fault T D P)
      (f := fun d => if d ∣ y+x then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hf
    rw [ite_eq_left hd'] at hle
    exact le_trans hle (le_trans (le_add_of_nonneg_left hg) (le_add_of_nonneg_right hv))
  · push Not at hr
    rw [filter_eq_empty_iff.mpr hr,card_empty,Nat.cast_zero]
    exact add_nonneg (add_nonneg hg hd) hv

lemma hit_mean {T N Y : ℕ} {R X U : Finset ℕ}
    (ht : 1000 ≤ T) (hR : Band T R) (hN : N = T^320) (hY : Y+N ≤ T^321)
    (hx : ∀ x ∈ X, x ∈ Icc (16*N) (32*N)) (hy : U ⊆ Icc Y (Y+N)) :
    |∑ x ∈ X, ∑ y ∈ U, err R (x+y)| ≤ (T:ℝ)^615 := by
  let F (x : ℕ) := x+(Y+N)
  let G (y : ℕ) := Y+N-y
  have ht1 : 1 < T := by omega
  have h1 : 1 < T^215 := one_lt_pow₀ ht1 (by decide)
  have h2 : T^321 < T^325 := power_lt ht1 (by decide)
  have hfx : ∀ x ∈ X, F x < T^325 := by
    intro x h
    have hb := (mem_Icc.mp (hx x h)).2
    have hn : 32*N ≤ T^321 := by
      rw [hN,pow_succ' T 320]
      exact Nat.mul_le_mul_right _ (by omega)
    have hhi : 2*T^321 < T^325 :=
      (Nat.mul_le_mul_right (T^321) (by omega : 2 ≤ T)).trans_lt
        ((power_step T 321 322 rfl).symm.trans_lt (power_lt ht1 (by decide : 322 < 325)))
    unfold F
    omega
  have hgy : ∀ y ∈ U, G y < T^325 := fun y _ => lt_of_le_of_lt (Nat.sub_le _ _) (hY.trans_lt h2)
  have hf : Set.InjOn F X := fun _ _ _ _ h => Nat.add_right_cancel h
  have hg : Set.InjOn G U := by
    intro y h y' h' he
    have h1' := (mem_Icc.mp (hy h)).2
    have h2' := (mem_Icc.mp (hy h')).2
    unfold G at he
    omega
  have h := bilinear_maps (by omega : 100 ≤ T) hR X U F G (fun _ => 1) hf hg hfx hgy (by simp)
  refine le_trans (le_of_eq (congrArg (fun r : ℝ => |r|) ?_)) h
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y h
  rw [one_mul, hit_eq hR (by decide : 0 < 1) h1 (show F x = 1*(x+y)+G y by
    unfold F G;have := (mem_Icc.mp (hy h)).2;omega)]



lemma point_mass {T z : ℕ} {P : Finset ℕ} (ht : 1000 ≤ T) (hP : Band T P)
    (hz : 0 < z) (hl : z < T^325) : ((P.filter (fun p => p ∣ z)).card:ℝ) ≤ 1 := by
  suffices (P.filter (fun p => p ∣ z)).card ≤ 1 by exact_mod_cast this
  refine card_le_one.mpr fun p hp q hq => ?_
  obtain ⟨hp,h1⟩ := mem_filter.mp hp
  obtain ⟨hq,h2⟩ := mem_filter.mp hq
  by_contra h
  have hd := ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr h).mul_dvd_of_dvd_of_dvd h1 h2
  have hh : T^430 ≤ p*q :=
    (power_product T 215 215 430 rfl).trans_le (Nat.mul_le_mul (hP _ hp).2.1 (hP _ hq).2.1)
  exact hl.not_ge ((power_le (by omega : 0 < T) (by decide : 325 ≤ 430)).trans
    (hh.trans (Nat.le_of_dvd hz hd)))

lemma combine_pairs {T Y D P : ℕ} {S R X U K : Finset ℕ}
    (ht : 1000 ≤ T) (hR : Band T R) (hR' : 1/4096 ≤ density R)
    (hS : 1/4096 ≤ density S) (hk : 0 < K.card)
    (hK : ∀ l ∈ K, 0 < l ∧ l*(40*T^320) ≤ Y)
    (hY : Y+T^320 ≤ T^321)
    (hx : ∀ x ∈ X, x ∈ Icc (16*T^320) (32*T^320))
    (hy : U ⊆ Icc Y (Y+T^320))
    (hA : 65536*(T:ℝ)^615 ≤ (X.card:ℝ)*U.card)
    (hB : 65536*(∑ x ∈ X, ∑ y ∈ U, debit T D P x y) ≤ (X.card:ℝ)*U.card)
    (hC : 65536*(4096^2/(K.card:ℝ)^2) *
      (∑ x ∈ X, ∑ y ∈ U, fluct (T^320) Y S K x y ^ 2) ≤ (X.card:ℝ)*U.card) :
    ∃ l ∈ K, (X.card:ℝ)*U.card ≤ 65536*K.card*(result T D P R S X U l).card := by
  let A (x y : ℕ) := ∑ l ∈ K, if success T D P R S l x y then (1:ℝ) else 0
  let C := 4096^2/(K.card:ℝ)^2
  have hh (x : ℕ) (h : x ∈ X) (y : ℕ) (h' : y ∈ U) :
      err R (x+y) + density R ≤ A x y + debit T D P x y +
        C * fluct (T^320) Y S K x y ^ 2 := by
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp (hx x h)
    have hy1 := (mem_Icc.mp (hy h')).2
    have ht1 : 1 < T := by omega
    have hh' : 2*T^321 < T^325 :=
      (Nat.mul_le_mul_right (T^321) (by omega : 2 ≤ T)).trans_lt
        ((power_step T 321 322 rfl).symm.trans_lt (power_lt ht1 (by decide : 322 < 325)))
    have h33 : 32*T^320 ≤ T^321 := (Nat.mul_le_mul_right (T^320) (by omega : 32 ≤ T)).trans_eq (power_step T 320 321 rfl).symm
    have hn : 0 < T^320 := by positivity
    exact pair_le hK hk hS (point_mass ht hR (by omega) (by omega)) (hx _ h) (hy h')
  have hsum := sum_le_sum fun x h => sum_le_sum (hh x h)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hlow := (abs_le.mp (hit_mean ht hR rfl hY hx hy)).1
  have hmain := mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ (X.card:ℝ)*U.card)
  have hcount : ∑ x ∈ X, ∑ y ∈ U, A x y =
      ∑ l ∈ K, ((result T D P R S X U l).card:ℝ) := by
    rw [← sum_product' X U A]
    unfold A
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by simp [result]
  obtain ⟨l,hl,hm⟩ := exists_max_image K (fun l => (result T D P R S X U l).card)
    (card_pos.mp hk)
  refine ⟨l,hl,?_⟩
  have hs : ∑ x ∈ X, ∑ y ∈ U, A x y ≤ (K.card:ℝ)*(result T D P R S X U l).card := by
    rw [hcount]
    exact (sum_le_sum (fun i hi => Nat.cast_le.mpr (hm i hi))).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  unfold C at hsum
  linarith only [hA,hB,hC,hs,hlow,hmain,hsum,show (0:ℝ) ≤ (X.card:ℝ)*U.card by positivity]



set_option maxHeartbeats 1000000 in
lemma rates {T : ℕ} {U X H L D J V c : ℝ}
    (ht : 1000 ≤ T) (hc : 0 < c) (hx : 0 ≤ X) (hX : c*(T:ℝ)^320 ≤ D*X*L)
    (hU : (T:ℝ)^317 ≤ U) (hD : 0 < D) (hd : D ≤ T)
    (hJ : 0 < J) (hj : J ≤ T) (hcj : 1000000000000000 ≤ c*J)
    (hl : 4 ≤ L) (hh : L ≤ 4*H) (hv : 0 ≤ V)
    (he : H^2*V ≤ J*(U*(40*(T:ℝ)^320/D*H+(T:ℝ)^4)+J*(T:ℝ)^623)) :
    65536*(4096^2/J^2)*V ≤ X*U := by
  have ht' : (1000:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0:ℝ) < T := by linarith
  have ht1 : (1:ℝ) ≤ T := by linarith
  have hH : 1 ≤ H := by linarith
  have hH' : 0 < H := by linarith
  have hl' : 0 < L := by linarith
  have hu : 0 ≤ U := le_trans (by positivity) hU
  have h1 : D*(T:ℝ)^4 ≤ (T:ℝ)^320*H := by
    calc
      _ ≤ (T:ℝ)*(T:ℝ)^4 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (T:ℝ)^5 := (pow_succ' _ 4).symm
      _ ≤ _ := (pow_le_pow_right₀ ht1 (by decide : 5 ≤ 320)).trans
        (le_mul_of_one_le_right (by positivity) hH)
  have h2 : D*J*(T:ℝ)^623 ≤ U*(T:ℝ)^320*H := by
    calc
      _ ≤ (T:ℝ)*T*(T:ℝ)^623 := by gcongr
      _ = (T:ℝ)^625 := by ring
      _ ≤ (T:ℝ)^637 := pow_le_pow_right₀ ht1 (by decide)
      _ = (T:ℝ)^317*(T:ℝ)^320 := pow_add _ 317 320
      _ ≤ _ := (mul_le_mul_of_nonneg_right hU (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hH)
  have h3 : D*H^2*V ≤ 42*J*U*(T:ℝ)^320*H := by
    have eq : D*(40*(T:ℝ)^320/D*H)=40*(T:ℝ)^320*H := by field_simp
    linarith only [mul_le_mul_of_nonneg_left he hD.le,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ J*U by positivity),
      mul_le_mul_of_nonneg_left h2 hJ.le, congrArg (fun z => J*U*z) eq]
  have h4 : D*L*V ≤ 168*J*U*(T:ℝ)^320 := by
    apply le_of_mul_le_mul_right _ hH'
    linarith only [h3,mul_le_mul_of_nonneg_right hh (show 0 ≤ D*V*H by positivity)]
  have h5 : c*V ≤ 168*J*U*X := by
    apply le_of_mul_le_mul_right _ (show 0 < D*L by positivity)
    linarith only [mul_le_mul_of_nonneg_left h4 hc.le,
      mul_le_mul_of_nonneg_left hX (show 0 ≤ 168*J*U by positivity)]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hc
  have h6 : 65536 * (4096:ℝ)^2 * 168 ≤ c*J := by linarith
  linarith only [h5,mul_le_mul_of_nonneg_right h6 (show 0 ≤ J*U*X by positivity)]



lemma rate_debit {T P D : ℕ} {c C : ℝ} {X U : Finset ℕ} {a : ℕ}
    (ht : 1000 ≤ T) (hD : 0 < D) (hp : 0 < P) (hl : 4 ≤ Real.log T)
    (hc : 0 < c) (hpc : 2000000000000*(D:ℝ)^3*P.totient ≤ c*P)
    (hX : c*(T:ℝ)^320 ≤ (D:ℝ)*X.card*Real.log T) (hu : Sources T D P C a X U) :
    65536*(∑ x ∈ X, ∑ y ∈ U, debit T D P x y) ≤ (X.card:ℝ)*U.card := by
  have ht' : (0:ℝ) < T := by positivity
  have hl' : 0 < Real.log T := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (D:ℝ)*Real.log T*P*c by positivity)
  have hh : 65536 * 20000000 * (D:ℝ)^3 * P.totient ≤ c*P := by
    linarith only [hpc,show (0:ℝ) ≤ (D:ℝ)^3*P.totient by positivity]
  linarith only [
    mul_le_mul_of_nonneg_left hu.2.2 (show 0 ≤ 65536*(D:ℝ)*c by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ (T:ℝ)^320*U.card*c by positivity),
    mul_le_mul_of_nonneg_right hX (show 0 ≤ (U.card:ℝ)*P*c by positivity)]

lemma size_rate {T : ℕ} (ht : 1000 ≤ T) {B c D : ℝ} (hb : 0 ≤ B)
    (hc : 1 ≤ c*T) (hd : D ≤ T) (h : c*(T:ℝ)^320 ≤ D*B*Real.log T) :
    (T:ℝ)^317 ≤ B := by
  have ht0 : (0:ℝ) < T := by positivity
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hl := Real.log_nonneg ht1
  have hlt := (Real.log_le_sub_one_of_pos ht0).trans (by linarith : (T:ℝ)-1 ≤ T)
  apply le_of_mul_le_mul_right _ (show 0 < (T:ℝ)^3 by positivity)
  calc
    _ = (T:ℝ)^320 := (pow_add (T:ℝ) 317 3).symm
    _ ≤ (T:ℝ)^320*(c*T) := le_mul_of_one_le_right (by positivity) hc
    _ = c*(T:ℝ)^320*T := by ring
    _ ≤ D*B*Real.log T*T := mul_le_mul_of_nonneg_right h ht0.le
    _ ≤ (T:ℝ)*B*T*T := by
      apply mul_le_mul_of_nonneg_right _ ht0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right hd hb) hlt hl (by positivity)
    _ = _ := by ring

set_option maxRecDepth 65536 in
lemma sizes {T : ℕ} (ht : 1000 ≤ T) {X U : ℝ}
    (hx : (T:ℝ)^317 ≤ X) (hu : (T:ℝ)^317 ≤ U) :
    65536*(T:ℝ)^615 ≤ X*U := by
  have ht' : (1000:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0:ℝ) < T := by linarith
  have ht1 : (1:ℝ) ≤ T := by linarith
  have ht2 : 65536 ≤ (T:ℝ)^2 := by nlinarith
  calc
    _ ≤ (T:ℝ)^2 * (T:ℝ)^615 := mul_le_mul_of_nonneg_right ht2 (by positivity)
    _ = (T:ℝ)^617 := (pow_add _ 2 615).symm
    _ ≤ (T:ℝ)^634 := pow_le_pow_right₀ ht1 (by decide)
    _ = (T:ℝ)^317 * (T:ℝ)^317 := pow_add _ 317 317
    _ ≤ _ := mul_le_mul hx hu (by positivity) (le_trans (by positivity) hx)

end TLS01
end
