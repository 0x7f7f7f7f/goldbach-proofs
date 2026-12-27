import Conjectures.GaussianBeal.FiveFivePrime.TwinFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Erdos.Oai14Beal.CyclicPart01

noncomputable section

namespace TwinDepth
open GaussianBealOdd Zsqrtd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def FullG (a : G) : Prop := ∀ p : G, Prime p → p ∣ a → p^4 ∣ a

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem estimate_sum (s t : G) : N (s+t) ≤ 2*(N s + N t) := by
  have h : (N (s+t) : ℤ) + N (s-t) = 2*((N s:ℤ)+N t) := by
    rw [N_cast, N_cast, N_cast, N_cast, re_add, im_add, re_sub, im_sub]
    ring
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem sq_parity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem even_ram {a : G} (ha : N a % 2 = 0) : ram ∣ a := by
  have he := N_cast a
  have h1 := sq_parity a.re
  have h2 := sq_parity a.im
  refine ⟨⟨(a.re+a.im)/2,(a.im-a.re)/2⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [ram] <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem parity_add (a b : G) :
    N (a+b) % 2 = (N a + N b) % 2 := by
  have ht : (N (a+b) : ℤ) = N a + (N b : ℤ) + 2*(a.re*b.re + a.im*b.im) := by
    rw [N_cast,N_cast,N_cast,re_add,im_add]
    ring
  omega

end TwinDepth

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem norm_prod (z : G) : z * star z = (N z : G) := by
  rw [← Zsqrtd.norm_eq_mul_conj, ← Int.cast_natCast]
  congr 1
  exact (GaussianInt.abs_natCast_norm z).symm

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem norm_ne {z : G} (hz : z ≠ 0) : N z ≠ 0 := by
  simpa [N, GaussianInt.norm_eq_zero] using hz

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem emb_ne {K : Type*} [Field K] [CharZero K] (f : G →+* K) {z : G}
    (hz : z ≠ 0) : f z ≠ 0 := by
  apply left_ne_zero_of_mul (b := f (star z))
  rw [← map_mul, norm_prod, map_natCast]
  exact Nat.cast_ne_zero.mpr (norm_ne hz)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def ii : G := ⟨0,1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem expansion {K : Type*} [Field K] (f : G →+* K) (z : G) :
    f z = z.re + f ii * z.im := by
  have he : z = (z.re : G) + ii * (z.im : G) := by
    exact Zsqrtd.decompose
  conv => lhs; rw [he,map_add,map_mul,map_intCast,map_intCast]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sq_i {K : Type*} [Field K] (f : G →+* K) : f ii ^ 2 = -1 := by
  rw [← map_pow,show ii^2 = -1 by decide,map_neg,map_one]

section Local
variable {p : ℕ} [Fact p.Prime] (f : G →+* PadicAlgCl p)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def wild (p : ℕ) : ℝ := if p = 2 then 1 else 0

omit [Fact p.Prime] in
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem wild_zero (hp : p ≠ 2) : wild p = 0 := by simp [wild,hp]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem wild_range (p : ℕ) : 0 ≤ wild p ∧ wild p ≤ 1 := by
  unfold wild
  split <;> norm_num

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem jet_i : JExact (f ii) 0 (0-wild p) := by
  have h : JExact (f ii ^ 2) 0 (0 - 0) := by
    rw [sq_i,sub_zero]
    exact JExact.one.neg
  have hw : VExact p ((2:ℕ) : PadicAlgCl p) (wild p) := by
    rw [Nat.cast_ofNat]
    exact VExact.two
  simpa using h.of_pow hw

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem integral (z : G) : JBound (f z) 0 (0-wild p) := by
  rw [expansion f z]
  have hj (n : ℤ) : JBound (n : PadicAlgCl p) 0 (0-wild p) :=
    (JBound.intCast n).mono le_rfl (by linarith [(wild_range p).1])
  have h := (jet_i f).bound.mul_loss (hj z.im)
  rw [add_zero] at h
  exact (hj z.re).add h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem value (z : G) (hz : z ≠ 0) : VExact p (f z) (padVal (f z)) :=
  vExact_padVal (emb_ne f hz)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem nonneg (z : G) (hz : z ≠ 0) : 0 ≤ padVal (f z) :=
  (value f z hz).bound_iff.mp (integral f z).val

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sum_val (z : G) (hz : z ≠ 0) :
    padVal (f z) + padVal (f (star z)) = ((N z).factorization p : ℝ) := by
  have h := (value f z hz).mul (value f (star z) (by simpa using hz))
  rw [← map_mul,norm_prod,map_natCast] at h
  rw [Nat.factorization_def _ (Fact.out : p.Prime)]
  exact h.unique (.natCast (norm_ne hz))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem axis {u : PadicAlgCl p} (hu : JExact u 0 (0-1))
    (n : ℤ) {t : ℝ} (h : VBound p (u * (n : PadicAlgCl p)) t) :
    JBound (u * (n : PadicAlgCl p)) t (t-1) ∧ (0 < t → VBound p (u * (n : PadicAlgCl p)) 1) := by
  by_cases hn : n = 0
  · rw [hn,Int.cast_zero,mul_zero]
    exact ⟨JBound.zero,fun _ => VBound.zero⟩
  have hj := hu.mul_loss (JExact.intCast hn)
  rw [zero_add] at hj
  have ht := hj.val.bound_iff.mp h
  refine ⟨hj.bound.mono ht (by linarith),fun ht' => hj.val.bound_iff.mpr ?_⟩
  have hp' : 0 < (padicValInt p n : ℝ) := ht'.trans_le ht
  exact_mod_cast (show 1 ≤ padicValInt p n by exact_mod_cast hp')

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem coords {z : G} {t : ℝ} (h : VBound p (f z) t)
    (hc : VBound p (f (star z)) t) :
    JBound (f z) t (t-(1+wild p)) ∧ (0<t → VBound p (f z) (1-wild p)) := by
  have hs : f z + f (star z) = 1 * (((2*z.re : ℤ)) : PadicAlgCl p) := by
    rw [expansion f z,expansion f (star z)]
    simp
    ring
  have hd : f z - f (star z) = f ii * (((2*z.im : ℤ)) : PadicAlgCl p) := by
    rw [expansion f z,expansion f (star z)]
    simp
    ring
  have h1 := h.add hc
  have h2 := h.sub hc
  rw [hs] at h1
  rw [hd] at h2
  have r := axis (JExact.one.mono (by norm_num)) _ h1
  have s := axis ((jet_i f).mono (by linarith [(wild_range p).2])) _ h2
  rw [← hs] at r
  rw [← hd] at s
  have he : (f z + f (star z) + (f z - f (star z))) / 2 = f z := by ring
  have hw : VExact p (2 : PadicAlgCl p) (wild p) := VExact.two
  have hj := (r.1.add s.1).div_loss (JExact.two_of hw)
  rw [he] at hj
  refine ⟨(hj.tighten h).mono le_rfl (by linarith),fun ht => ?_⟩
  have hh := ((r.2 ht).add (s.2 ht)).div hw
  rwa [he] at hh

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem jet (z : G) (hz : z ≠ 0) :
    JExact (f z) (padVal (f z)) (padVal (f z) - (1 + wild p)) := by
  have hx := value f z hz
  have hy := value f (star z) (by simpa using hz)
  rcases le_total (padVal (f z)) (padVal (f (star z))) with h|h
  · exact (coords f hx.bound (hy.bound.mono h)).1.exact hx
  have hd := (coords f (z:=star z) hy.bound (by rw [star_star]; exact hx.bound.mono h)).1.exact hy
  have hn : JExact (f z * f (star z)) (padVal (f z) + padVal (f (star z)))
      (padVal (f z) + padVal (f (star z)) - 1) := by
    rw [← map_mul,norm_prod,map_natCast,sum_val f z hz,
      Nat.factorization_def _ (Fact.out : p.Prime)]
    exact JExact.natCast (norm_ne hz)
  have hh := (hn.mono (by linarith [(wild_range p).1] :
    _ - (1 + wild p) ≤ _ - 1)).div_loss hd
  rwa [mul_div_cancel_right₀ _ hy.ne, add_sub_cancel_right] at hh

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem gap (hp : p ≠ 2) (z : G) (hz : z ≠ 0) :
    padVal (f z) = 0 ∨ 1 ≤ padVal (f z) := by
  have hx := value f z hz
  have hy := value f (star z) (by simpa using hz)
  have h0 := nonneg f z hz
  by_cases h : padVal (f z) = 0
  · exact Or.inl h
  right
  have hzpos := lt_of_le_of_ne h0 (Ne.symm h)
  by_cases hc : padVal (f (star z)) = 0
  · have he := sum_val f z hz
    rw [hc, add_zero] at he
    have ht : 0 < ((N z).factorization p : ℝ) := by linarith
    rw [he]
    exact_mod_cast (show 1 ≤ (N z).factorization p by exact_mod_cast ht)
  have hpos := nonneg f (star z) (by simpa using hz)
  have hm := coords f (hx.bound.mono (min_le_left _ (padVal (f (star z)))))
    (hy.bound.mono (min_le_right _ _))
  have hh := hm.2 (lt_min hzpos (lt_of_le_of_ne hpos (Ne.symm hc)))
  rw [wild_zero hp, sub_zero] at hh
  exact hx.bound_iff.mp hh

end Local
end TwinDepth

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} (f : G →+* PadicAlgCl p.val)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem coprime_min {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsCoprime x y) :
    min (padVal (f x)) (padVal (f y)) = 0 := by
  obtain ⟨r,s,he⟩ := h
  have hr := (integral f r).val.mul (value f x hx).bound
  have hs := (integral f s).val.mul (value f y hy).bound
  have ht := hr.add_min hs
  rw [zero_add,zero_add,← map_mul,← map_mul,← map_add,he,map_one] at ht
  exact le_antisymm (VExact.one.bound_iff.mp ht) (le_min (nonneg f x hx) (nonneg f y hy))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem unit_val {z : G} (hz : z ≠ 0)
    (h : ∀ t : G, Prime t → t ∣ z → padVal (f t) = 0) : padVal (f z) = 0 := by
  induction z using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    have he := sum_val f u hz
    have ht : N u = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [ht] at he
    simp at he
    linarith [nonneg f u hz, nonneg f (star u) (by simpa using hz)]
  | mul a i ha hi ih =>
    have e := (value f i hi.ne_zero).mul (value f a ha)
    rw [← map_mul, h i hi.prime (dvd_mul_right ..),
      ih ha (fun t hp hd => h t hp (dvd_mul_of_dvd_right hd _)), add_zero] at e
    exact e.padVal

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem full_gap (hp : p.val ≠ 2) {z : G} (hz : z ≠ 0) (h : FullG z) :
    padVal (f z) = 0 ∨ 4 ≤ padVal (f z) := by
  by_cases hzero : ∀ t : G, Prime t → t ∣ z → padVal (f t) = 0
  · exact Or.inl (unit_val f hz hzero)
  push Not at hzero
  obtain ⟨t,ht,hd,hn⟩ := hzero
  have hv := (gap f hp t ht.ne_zero).resolve_left hn
  obtain ⟨b,hb⟩ := h t ht hd
  have he := (value f t ht.ne_zero).pow 4
  have hs := he.bound.mul (integral f b).val
  rw [← map_pow,← map_mul,← hb] at hs
  have := (value f z hz).bound_iff.mp hs
  push_cast at this
  right
  linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem pays (hp : p.val ≠ 2) {x : G} (hx : x ≠ 0) (h : FullG x) :
    Fiber.four.Pays (f x) (padVal (f x)) 0 := by
  have hj := jet f x hx
  rw [wild_zero hp,add_zero] at hj
  refine ⟨nonneg f _ hx,hj,?_⟩
  rw [Fiber.d_four]
  rcases full_gap f hp hx h with h0|h4
  · have ht := (integral f x).exact (value f x hx)
    exact ht.mono (by rw [wild_zero hp,h0]; norm_num)
  · exact hj.mono (by linarith)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ram_prime : Prime ram := by
  apply Irreducible.prime
  refine ⟨((nontrivial_iff _).mp (by decide : 2 ≤ N ram)).2, ?_⟩
  intro a b h
  have h2 : N a * N b = 2 := by rw [← N_mul,← h]; decide
  have hd : N a ∣ 2 := ⟨N b,h2.symm⟩
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with ht|ht
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ht)
  · rw [ht] at h2
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (show N b = 1 by omega))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem val_ram (hp : p.val = 2) : VExact p.val (f ram) (1/2) := by
  have hw := VExact.two (p:=p.val)
  rw [ite_eq_left hp] at hw
  have hv := hw.mul (jet_i f).val
  rw [add_zero,← show f ram ^ 2 = 2*f ii by
    rw [← map_pow,show ram^2 = 2*ii by decide,map_mul,map_ofNat]] at hv
  simpa using hv.of_pow (by decide : (2:ℕ) ≠ 0)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem dyadic_jet (hp : p.val = 2) {z : G} (hz : z ≠ 0) :
    JExact (f z) (padVal (f z)) (padVal (f z) - 3/2) := by
  by_cases h : ram ∣ z
  · obtain ⟨b,rfl⟩ := h
    have hb := right_ne_zero_of_mul hz
    have hb' : N b < N (ram*b) := by
      rw [N_mul,show N ram=2 by decide]
      have := norm_ne hb
      omega
    have h1 := dyadic_jet hp hb
    have h2 : JExact (f ram) (1/2) (1/2 - 3/2) :=
      ((integral f ram).exact (val_ram f hp)).mono (by unfold wild; rw [ite_eq_left hp]; norm_num)
    have he := h2.mul_loss h1
    rw [← map_mul] at he
    rw [he.padVal]
    exact he
  have ho : ¬p.val ∣ N z := by
    rw [hp]
    exact fun hd => h (even_ram (by omega))
  have he := sum_val f z hz
  rw [Nat.factorization_eq_zero_of_not_dvd ho,Nat.cast_zero] at he
  have hn := nonneg f (star z) (by simpa using hz)
  exact ((integral f z).exact (value f z hz)).mono (by linarith [(wild_range p.val).2])
termination_by N z

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem dyadic_full (hp : p.val = 2) {z : G} (hz : z ≠ 0) (hf : FullG z)
    (he : 2 ∣ N z) : 2 ≤ padVal (f z) := by
  obtain ⟨t,ht⟩ := hf ram ram_prime (even_ram (by omega))
  have hv := ((val_ram f hp).pow 4).bound.mul (integral f t).val
  rw [← map_pow,← map_mul,← ht] at hv
  have := (value f z hz).bound_iff.mp hv
  norm_num at this
  exact this

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem unramified_value (hp : p.val = 2) {z : G} (hz : z ≠ 0)
    (h : ¬2 ∣ N z) : padVal (f z) = 0 := by
  have he := sum_val f z hz
  rw [Nat.factorization_eq_zero_of_not_dvd (by rwa [hp]),Nat.cast_zero] at he
  linarith [nonneg f _ hz,nonneg f (star z) (by simpa using hz)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem discounted (hp : p.val = 2) {z : G} (hz : z ≠ 0) (hf : FullG z)
    {D : ℝ} (hd : 1 ≤ D) (hd' : 7/8 + padVal (f z)/4 ≤ D) :
    JExact (f z) (padVal (f z)) (padVal (f z)-D) := by
  by_cases hlarge : 5/2 ≤ padVal (f z)
  · exact (dyadic_jet f hp hz).mono (by linarith)
  by_cases he : 2 ∣ N z
  · obtain ⟨t,ht⟩ := hf ram ram_prime (even_ram (by omega))
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hz : ram^4*t ≠ 0)
    have hw := VExact.two (p:=p.val)
    rw [ite_eq_left hp] at hw
    have hj : JExact (f (ram^4)) 2 (2-1) := by
      rw [show ram^4 = -(2^2) by decide,map_neg,map_pow,map_ofNat]
      simpa using ((JExact.two_of hw).pow_loss 2).neg
    have hn : ¬2 ∣ N t := by
      intro ht'
      obtain ⟨r,hr⟩ := even_ram (a:=t) (by omega)
      have hv := hj.val.bound.mul ((val_ram f hp).bound.mul (integral f r).val)
      rw [← map_mul,← hr,← map_mul,← ht] at hv
      have := (value f _ hz).bound_iff.mp hv
      linarith
    have hu := (integral f t).exact (value f t ht0)
    rw [unramified_value f hp ht0 hn] at hu
    have hh := hj.mul_loss (hu.mono (by linarith [(wild_range p.val).2] : 0-1 ≤ 0-wild p.val))
    rw [← map_mul,← ht] at hh
    rw [hh.padVal]
    exact hh.mono (by linarith)
  exact ((integral f z).exact (value f z hz)).mono
    (by rw [unramified_value f hp hz he]; linarith [(wild_range p.val).2])

end TwinDepth

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
variable {F : Fiber} {M j : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma sum_loss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.Input M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Flexible (F : Fiber) (M j : ℝ) {p : Nat.Primes}
    (x y : PadicAlgCl p.val) (g : ℝ) : Prop :=
  F.Input M j x y g ∨
  ∀ a b : PadicAlgCl p.val, a^F.k = x → b^F.k = y →
    F.s.Local p F.q (a / b) (g - F.loss p.val) ∧ F.s.padMin a b = 0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma flexPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.Flexible (p:=p) M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  rcases inp with hi | hi
  · exact localPair h p σ rt hi
  refine ⟨fun _ => g - F.loss p.val, fun i => hi _ _ ?_ ?_, ?_⟩
  · rw [← map_pow, rt.ha]
  · rw [← map_pow, rt.hb]
  · rw [Fintype.sum_bool,two_mul]

end OAI.NumberTheory.Beal.Cyclic.Fiber

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Deep (n : ℕ) (z : G) : Prop := ∀ t : G, Prime t → t ∣ z → t^n ∣ z

variable {n : ℕ} {j τ : ℝ} {z : G}
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem Deep.neg (h : Deep n z) : Deep n (-z) :=
  fun p hp hd => dvd_neg.mpr (h p hp (dvd_neg.mp hd))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem Deep.full (h : Deep n z) (hn : 4 ≤ n) : FullG z :=
  fun p hp hd => (pow_dvd_pow p hn).trans (h p hp hd)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem deep_pow (a : G) {x : ℕ} (h : n ≤ x) : Deep n (a^x) :=
  fun _p hp hd => (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) n).trans (pow_dvd_pow a h)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Admissible (n : ℕ) (j τ : ℝ) : Prop where
  lower : 4 ≤ n
  valid : Fiber.four.Valid n j
  nonneg : 0 ≤ τ
  sufficient : τ = 7/8 ∨ 3/2 ≤ τ + n/8

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def saving (j τ : ℝ) (p : Nat.Primes) (v : ℝ) := j*v - if p.val = 2 then τ else 0

variable {p : Nat.Primes} (f : G →+* PadicAlgCl p.val)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem deep_gap (hp : p.val ≠ 2) {z : G} (hz : z ≠ 0) (h : Deep n z) :
    padVal (f z) = 0 ∨ (n:ℝ) ≤ padVal (f z) := by
  by_cases hzero : ∀ t : G, Prime t → t ∣ z → padVal (f t) = 0
  · exact Or.inl (unit_val f hz hzero)
  push Not at hzero
  obtain ⟨t,ht,hd,hn⟩ := hzero
  have hv := (gap f hp t ht.ne_zero).resolve_left hn
  obtain ⟨b,hb⟩ := h t ht hd
  have he := (value f t ht.ne_zero).pow n
  have hs := he.bound.mul (integral f b).val
  rw [← map_pow,← map_mul,← hb] at hs
  have := (value f z hz).bound_iff.mp hs
  right
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem dyadic_deep (hp : p.val = 2) {z : G} (hz : z ≠ 0) (hf : Deep n z)
    (he : 2 ∣ N z) : (n:ℝ)/2 ≤ padVal (f z) := by
  obtain ⟨t,ht⟩ := hf ram ram_prime (even_ram (by omega))
  have hv := ((val_ram f hp).pow n).bound.mul (integral f t).val
  rw [← map_pow,← map_mul,← ht] at hv
  have := (value f z hz).bound_iff.mp hv
  linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem deep_two (P : Admissible n j τ) (hp : p.val = 2) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (fx : Deep n x) (fy : Deep n y) (odd : ¬2 ∣ N (x-y)) :
    Fiber.four.Flexible (p:=p) n j (f x) (f y) (-τ) := by
  right
  intro a b ha hb
  have hn : (4:ℝ) ≤ n := by exact_mod_cast P.lower
  have d : (n:ℝ)/2 ≤ |padVal (f x) - padVal (f y)| := by
    have hm := coprime_min f hx hy hc
    have hxy : 2 ∣ N x ∨ 2 ∣ N y := by
      have hh := parity_add x (-y)
      rw [← sub_eq_add_neg,N_neg] at hh
      omega
    rcases hxy with h|h
    · have := dyadic_deep f hp hx fx h
      have : padVal (f y) = 0 := by
        rcases le_total (padVal (f x)) (padVal (f y)) with hle|hle
        · rw [min_eq_left hle] at hm; linarith
        · rwa [min_eq_right hle] at hm
      exact le_trans (by linarith) (le_abs_self _)
    · have := dyadic_deep f hp hy fy h
      have : padVal (f x) = 0 := by
        rcases le_total (padVal (f x)) (padVal (f y)) with hle|hle
        · rwa [min_eq_left hle] at hm
        · rw [min_eq_right hle] at hm; linarith
      exact le_trans (by linarith) (neg_le_abs _)
  let D : ℝ := τ + |padVal (f x)-padVal (f y)|/4
  have hD : 1 ≤ D := by
    unfold D
    rcases P.sufficient with h|h <;> linarith
  have eq : |padVal (f x)-padVal (f y)| = padVal (f x) + padVal (f y) := by
    have hm := coprime_min f hx hy hc
    rcases le_total (padVal (f x)) (padVal (f y)) with h|h
    · rw [min_eq_left h] at hm
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h] at hm
      rw [abs_of_nonneg (by linarith)]
      linarith
  have aux (z : G) (hz : z ≠ 0) (fz : Deep n z) (le : padVal (f z) ≤ padVal (f x)+padVal (f y)) :
      JExact (f z) (padVal (f z)) (padVal (f z)-D) := by
    rcases P.sufficient with h|h
    · exact discounted f hp hz (fz.full P.lower) hD (by unfold D; rw [eq]; linarith)
    · exact (dyadic_jet f hp hz).mono (by unfold D; linarith)
  have jx := aux x hx fx (by linarith [nonneg f _ hy])
  have jy := aux y hy fy (by linarith [nonneg f _ hx])
  have htwo : VExact p.val ((Fiber.four.k : ℕ) : PadicAlgCl p.val) 1 := by
    have h := VExact.two (p:=p.val)
    rw [ite_eq_left hp] at h
    simpa [Fiber.k] using h
  have hxy := jx.div_loss jy
  rw [← ha,← hb,← div_pow] at hxy
  have hj := hxy.of_pow htwo
  rw [sub_sub _ D 1,ha,hb] at hj
  constructor
  · refine .inactive hj (by linarith) ?_
    have hv : Fiber.four.s.vd p.val = 1 := by
      simp [Fiber.s,Shape.vd,Shape.wild,Shape.n,hp]
    have hw' : Fiber.four.s.wild p.val = 1 := by
      simp [Fiber.s,Shape.wild,Shape.n,hp]
    have hl : Fiber.four.loss p.val = 1 := by simp [Fiber.loss,hv]
    rw [hl,hv,hw']
    apply le_min (by linarith [P.nonneg])
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg Fiber.four.k : (0:ℝ) ≤ _)]
    norm_num [Fiber.k,Fiber.s,Shape.n]
    unfold D
    linarith
  · have va := (value f x hx)
    have vb := (value f y hy)
    rw [← ha] at va
    rw [← hb] at vb
    have hk := Fiber.four.k_pos.ne'
    rw [Shape.padMin, (va.of_pow hk).padVal,(vb.of_pow hk).padVal,
      min_div_div_right (Nat.cast_nonneg _),ha,hb,coprime_min f hx hy hc,zero_div,mul_zero]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem deep_input (P : Admissible n j τ) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (ht : x-y ≠ 0)
    (hc : IsCoprime x y) (fx : Deep n x) (fy : Deep n y) (ft : Deep n (x-y))
    (odd : ¬2 ∣ N (x-y)) :
    Fiber.four.Flexible (p:=p) n j (f x) (f y) (saving j τ p (padVal (f (x-y)))) := by
  by_cases hp : p.val = 2
  · have hh := unramified_value f hp ht odd
    rw [saving,hh,mul_zero,ite_eq_left hp,zero_sub]
    exact deep_two f P hp hx hy hc fx fy odd
  left
  have hj := jet f _ ht
  rw [wild_zero hp,add_zero] at hj
  have he : JExact (f x - f y) (padVal (f (x-y))) (padVal (f (x-y)) - 1) := by
    rwa [← map_sub]
  exact .mk (pays f hp hx (fx.full P.lower)) (pays f hp hy (fy.full P.lower)) (coprime_min f hx hy hc) he
    (deep_gap f hp ht ft) le_rfl (by simp [saving,hp])

end TwinDepth

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open scoped ComplexConjugate

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def emb : G →+* Qbar :=
  let w := (Shape.square.exists_root Qbar).choose
  have hw : Shape.square.Root w := (Shape.square.exists_root Qbar).choose_spec
  Zsqrtd.lift (d := -1) ⟨w, by
    simp [Shape.Root,Shape.e] at hw
    push_cast
    linear_combination hw⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def pair : Bool → G →+* Qbar
  | true => emb
  | false => emb.comp (starRingEnd G)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem square_norm (f : G →+* ℂ) (z : G) : ‖f z‖^2 = N z := by
  have hbar : conj (f ii) = -f ii := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_i f).trans Complex.I_sq.symm) with e | e <;> simp [e]
  have h : f (star z) = conj (f z) := by
    rw [expansion f (star z),expansion f z]
    simp [hbar]
  have he := congrArg (fun t => ‖f t‖) (norm_prod z)
  simp only [map_mul,h,norm_mul,Complex.norm_conj,map_natCast] at he
  simpa [sq] using he

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem arch_bound (f : G →+* ℂ) {x y : G} {L : ℕ} (hl : 0 < L) (hx0 : x ≠ 0)
    (hx : N x ≤ L) (hy : N y ≤ 4*L) :
    Fiber.four.arch (f x) (f y) ≤ 0.882 + log L / 4 := by
  have pos : 0 < (L:ℝ) := by exact_mod_cast hl
  have single (z : G) : ‖f z‖ ^ (2/Fiber.four.d) = (N z:ℝ)^(1/4:ℝ) := by
    rw [← square_norm f z,← rpow_natCast_mul (norm_nonneg _),Fiber.d_four]
    norm_num
  have ht : log (1 + √2) ≤ 0.882 := by
    have hb : √(2:ℝ) ≤ 1.414214 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have z := log_le_sub_one_of_pos (show 0 < (1+√(2:ℝ))/(2^6/3^3) by positivity)
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_pow, log_pow] at z
    push_cast at z
    linarith only [z,hb,log_two_lt_d9,log_three_gt_d9]
  refine le_trans ?_ (add_le_add ht (le_refl _))
  unfold Fiber.arch
  rw [show log (L:ℝ) / 4 = log ((L:ℝ) ^ (1/4:ℝ)) by rw [log_rpow pos]; ring,
    ← log_mul (by positivity) (by positivity),add_mul,one_mul]
  apply log_le_log
  · have hp := norm_pos_iff.mpr (emb_ne f hx0)
    positivity
  rw [single,single]
  apply add_le_add
  · exact rpow_le_rpow (by positivity) (by exact_mod_cast hx) (by norm_num)
  have he : (4:ℝ)^(1/4:ℝ) = √2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_eq_rpow]
    norm_num
  rw [← he,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) pos.le]
  exact rpow_le_rpow (by positivity) (by exact_mod_cast hy) (by norm_num)

end TwinDepth

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def turn (x y : G) : Bool → Qbar
  | true => pair true x
  | false => pair false y

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem turn_frame {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (ht : x-y ≠ 0) :
    ∃ R : Finset Qbar, R.card ≤ 4 ∧ inverseStable (emb ii) R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i r, r^2 = turn x y i / turn y x i → r ∈ R := by
  classical
  let ratio (i : Bool) := turn x y i / turn y x i
  let R := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset 2 (ratio i)
  have card : R.card ≤ Fintype.card Bool * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ R ↔ ∃ i, r^2 = ratio i := by
    simp [R,Polynomial.mem_nthRootsFinset (by decide : 0 < 2),or_comm]
  have tn (i : Bool) : turn x y i ≠ 0 ∧ turn y x i ≠ 0 ∧ turn x y i ≠ turn y x i := by
    have hn := sub_ne_zero.mp ht
    cases i
    · exact ⟨emb_ne _ hy,emb_ne _ hx,by simpa only [turn,map_sub,sub_ne_zero] using emb_ne (pair false) (sub_ne_zero.mpr hn.symm)⟩
    · exact ⟨emb_ne _ hx,emb_ne _ hy,by simpa only [turn,map_sub,sub_ne_zero] using emb_ne (pair true) ht⟩
  refine ⟨R,by simpa using card,?_,?_,fun i r h => (mem r).mpr ⟨i,h⟩⟩
  · intro t hit σ
    obtain ⟨i,hi⟩ := (mem t).mp hit
    have e : pair false ii = -emb ii := by
      change emb (star ii) = -emb ii
      rw [show star ii = -ii by decide,map_neg]
    constructor
    · intro fixw
      have A : σ.comp (pair true) = pair true := Zsqrtd.hom_ext _ _ fixw
      have B : σ.comp (pair false) = pair false := Zsqrtd.hom_ext _ _ (by
        change σ (pair false ii) = pair false ii
        rw [e,map_neg,fixw])
      refine (mem _).mpr ⟨i,?_⟩
      rw [← map_pow,hi]
      cases i <;> simp only [ratio,turn,map_div₀,← RingHom.comp_apply,A,B]
    · intro swap
      have eq : σ (emb ii) = -emb ii := (sq_eq_sq_iff_eq_or_eq_neg.mp (by
        rw [← map_pow,sq_i,map_neg,map_one])).resolve_left swap
      have A : σ.comp (pair true) = pair false := Zsqrtd.hom_ext _ _ (eq.trans e.symm)
      have B : σ.comp (pair false) = pair true := Zsqrtd.hom_ext _ _ (by
        change σ (pair false ii) = emb ii
        rw [e,map_neg,eq,neg_neg])
      refine (mem _).mpr ⟨!i,?_⟩
      rw [inv_pow,← map_pow,hi]
      cases i <;> simp only [ratio,turn,map_div₀,← RingHom.comp_apply,A,B,inv_div,
        Bool.not_true,Bool.not_false]
  · intro t hit
    obtain ⟨i,hi⟩ := (mem t).mp hit
    obtain ⟨a,b,c⟩ := tn i
    have h := (div_eq_iff b).mp hi.symm
    refine ⟨?_,?_,?_⟩ <;> rintro rfl
    · exact a (by simpa using h)
    · exact c (by simpa using h)
    · exact c (by simpa using h)

end TwinDepth

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
variable {M j : ℝ} {X Y : Bool → Qbar}
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem boundSmallFrame {F : Fiber}
    (global : Global Shape.Local) (h : F.Valid M j) {w : Qbar} (hw : F.s.Root w)
    {R : Finset Qbar} (card : R.card ≤ 2 * F.k)
    (stable : inverseStable w R)
    (avoid : ∀ r ∈ R, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1)
    (mem : ∀ i r, r^F.k = X i / Y i → r ∈ R)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : Bool → ℝ, (∀ i, F.Flexible (p:=p) M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card Bool * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense 1 := by
  let t (i : Bool) := (roots F (X i) (Y i)).some
  let a (i : Bool × Bool) := (t i.1).a i.2
  let b (i : Bool × Bool) := (t i.1).b i.2
  have ab (i : Bool × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => flexPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : Bool × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at ge ⊢
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (F.k : ℝ) := by exact_mod_cast card
    push_cast
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end OAI.NumberTheory.Beal.Cyclic.Fiber
