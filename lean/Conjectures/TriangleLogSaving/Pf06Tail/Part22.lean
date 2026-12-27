import Conjectures.TriangleLogSaving.Pf06Tail.Part21
import Conjectures.TriangleLogSaving.Pf06Tail.Part15
import Conjectures.TriangleLogSaving.Pf06Tail.Part19

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open Matrix

def BoundedGram (H : Masks) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℝ) :=
  ∀ c : H → ℝ, c ⬝ᵥ gram w A (fun U : H => U.val) *ᵥ c ≤ K*(c ⬝ᵥ c)

variable {H : Masks} {A T U : Finset ℕ} {w : ℕ → ℝ} {K : ℝ}

theorem sum_form_le {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ}
    (s : M.IsHermitian) (y : ∀ i, ∑ j, |M i j| ≤ K) (c : ι → ℝ) :
    c ⬝ᵥ M *ᵥ c ≤ K*(c ⬝ᵥ c) := by
  let g (i j : ι) := |M i j| * (c i * c i)
  have p (i j : ι) : 2*(c i * (M i j * c j)) ≤ g i j + g j i := by
    unfold g
    have a : M j i = M i j := (star_trivial _).symm.trans (s.apply i j)
    rw [a]
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [abs_mul,abs_mul]
    have u := mul_nonneg (abs_nonneg (M i j)) (sq_nonneg (|c i| - |c j|))
    rw [sub_sq,sq_abs,sq_abs] at u
    linarith only [u]
  have b : ∑ i, ∑ j, g i j ≤ K*(c ⬝ᵥ c) := by
    rw [dotProduct,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (y i) (mul_self_nonneg _)
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => p i j
  simp only [sum_add_distrib,← mul_sum] at t
  rw [sum_comm (f := fun i j => g j i)] at t
  simp only [dotProduct,mulVec] at b ⊢
  linarith only [t,b]

theorem gram_from_rows
    (y : ∀ U ∈ H, ∑ V ∈ H, |read w A (U ∆ V)| ≤ K) : BoundedGram H A w K := by
  refine sum_form_le gram_hermitian (fun i => ?_)
  change ∑ V ∈ H.attach, |read w A (i.val ∆ V.val)| ≤ K
  rw [sum_attach H (fun V => |read w A (i.val ∆ V)|)]
  exact y _ i.property

theorem BoundedGram.squares (g : BoundedGram H A (fun _ => 1) K) (i : Bool) :
    (∑ x ∈ A, (synthesis (fun U : H => U.val) (fun U => twistCoeff i U.val) x)^2) ≤ K*H.card := by
  have y := g (fun U => twistCoeff i U.val)
  rw [gram_eq] at y
  have t (U : H) : twistCoeff i U.val * twistCoeff i U.val = 1 := by
    rw [← sq,← sq_abs,twistCoeff_abs,one_pow]
  simpa only [one_mul,dotProduct,t,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using y

theorem BoundedGram.spectral (g : BoundedGram H A w K) (p : ∀ x ∈ A, 0 ≤ w x)
    (m : 0 ≤ K) {X : ℕ} (s : primes X ⊆ A) (h : ∀ q ∈ primes X, 1 ≤ w q) (z : ℕ) (i : Bool) :
    ∑ U ∈ H, read (alter (side z) i) (primes X) U ^ 2 ≤ K*size X := by
  have t := gram_bessel p s h m g (alter (side z) i)
  rw [norm_alter] at t
  rw [← sum_attach H (fun U => read (alter (side z) i) (primes X) U ^ 2)]
  exact t

theorem BoundedGram.layers {X k j : ℕ} (g : BoundedGram (sections T j) A w K)
    (p : ∀ x ∈ A, 0 ≤ w x) (m : 0 ≤ K) (s : primes X ⊆ A)
    (h : ∀ q ∈ primes X, 1 ≤ w q) (x : 2 ≤ X) (o : Valid X k)
    (a : T ⊆ testPrimes k 8) (z : ℕ) :
    totalLayer columns T (primes X) (side z) j ≤ 2*K*size X := by
  have e (U : Finset ℕ) (u : U ∈ sections T j) :
      coefficient columns (primes X) (side z) U ^ 2 ≤
      read (alter (side z) true) (primes X) U ^ 2 +
      read (alter (side z) false) (primes X) U ^ 2 := by
    rw [coefficient_columns x o ((mem_sections.mp u).1.trans a)]
    cases shade U
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  apply (sum_le_sum e).trans
  rw [sum_add_distrib]
  linarith only [g.spectral p m s h z true,g.spectral p m s h z false]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X Y k j : ℕ} {T : Finset ℕ} {K : ℝ}

theorem products_nonneg (v : 4*X^2 < Y) (f : ℕ → ℝ) (p : ∀ x, 0 ≤ f x) :
    (∑ q ∈ primes X, ∑ r ∈ primes X, f (q*r)) ≤ 2 * ∑ x ∈ range Y, f x := by
  let B := (primes X) ×ˢ (primes X)
  let g (z : ℕ × ℕ) := (decide (z.1 ≤ z.2),z.1*z.2)
  have i : Set.InjOn g (B : Set (ℕ × ℕ)) := by
    rintro ⟨q,r⟩ hz ⟨t,u⟩ hw eq
    obtain ⟨a,_⟩ := mem_product.mp hz
    obtain ⟨b,c⟩ := mem_product.mp hw
    have w := pair_product_eq (mem_filter.mp a).2 (mem_filter.mp b).2 (mem_filter.mp c).2
      (congrArg Prod.snd eq) (congrArg Prod.fst eq)
    exact Prod.ext w.1 w.2
  have s : B.image g ⊆ (univ : Finset Bool) ×ˢ (range Y) := by
    rw [image_subset_iff]
    intro z h
    obtain ⟨a,b⟩ := mem_product.mp h
    have y := (mem_Ioc.mp (mem_filter.mp a).1).2
    have u := (mem_Ioc.mp (mem_filter.mp b).1).2
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr ((Nat.mul_le_mul y u).trans_lt
      (by rw [show 2*X*(2*X) = 4*X^2 by ring];exact v))⟩
  have t := sum_le_sum_of_subset_of_nonneg (f := fun z : Bool × ℕ => f z.2) s (fun z _ _ => p z.2)
  rw [sum_image i] at t
  simpa only [g,B,sum_product,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] using t

theorem BoundedGram.pair_layers
    (g : BoundedGram (T.powersetCard j) (range Y) (fun _ => 1) K)
    (x : 2 ≤ X) (o : Valid X k) (s : T ⊆ testPrimes k 8) (v : 4*X^2 < Y) :
    (∑ q ∈ primes X, ∑ r ∈ primes X, layer T (corr columns q r) j ^ 2) ≤
      4*K*(T.card.choose j:ℝ) := by
  let f (i : Bool) (z : ℕ) :=
    (synthesis (fun u : ↥(T.powersetCard j) => u.val) (fun u => twistCoeff i u.val) z)^2
  have y (q : ℕ) (u : q ∈ primes X) (r : ℕ) (w : r ∈ primes X) :
      layer T (corr columns q r) j ^ 2 ≤ f true (q*r) + f false (q*r) := by
    rw [layer_prime_pair x o u w s]
    cases decide (q*r % 4 = 3)
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  have z (i : Bool) : ∑ t ∈ range Y, f i t ≤ K*(T.card.choose j:ℝ) := by
    simpa only [card_powersetCard] using g.squares i
  apply (sum_le_sum fun q u => sum_le_sum fun r w => y q u r w).trans
  apply (products_nonneg v (fun t => f true t + f false t)
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
  rw [sum_add_distrib]
  linarith only [z true,z false]

theorem BoundedGram.pair_moment
    (g : BoundedGram (T.powersetCard j) (range Y) (fun _ => 1) K)
    (x : 2 ≤ X) (o : Valid X k) (s : T ⊆ testPrimes k 8) (v : 4*X^2 < Y) (m : j ≤ T.card) :
    momentPair columns T (primes X) j * (T.card.choose j:ℝ) ≤ 4*K := by
  have y := g.pair_layers x o s v
  have p : 0 < (T.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos m
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,← sq,momentPair,sum_mul]
  apply le_trans _ y
  refine sum_le_sum fun q _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun r _ => by rw [← mul_pow,mul_comm,kraw_to_layer m]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {Y j : ℕ} {T U : Finset ℕ} {H : Masks} {R F G : ℝ}

theorem delta_mass (s : U ⊆ T) (h : ∀ V ∈ H, V ⊆ T) :
    ∑ V ∈ H, inverseProduct (U ∆ V) ≤ exp (harmonicMass T) := by
  have i : Function.Injective (fun V : Finset ℕ => U ∆ V) :=
    Function.LeftInverse.injective (g := fun V => U ∆ V) (fun V => symmDiff_symmDiff_cancel_left U V)
  have v : H.image (fun V : Finset ℕ => U ∆ V) ⊆ T.powerset := by
    intro W w
    obtain ⟨Z,z,rfl⟩ := mem_image.mp w
    exact mem_powerset.mpr (symmDiff_subset_union.trans (union_subset s (h Z z)))
  rw [← sum_image (f := inverseProduct) i.injOn]
  apply (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => prod_nonneg fun _ _ => by positivity)).trans
  rw [harmonicMass,Real.exp_sum]
  unfold inverseProduct
  rw [← prod_one_add]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by
    rw [add_comm];exact Real.add_one_le_exp _)

theorem tame_mass (z : Altitude R F) (w : Tame F T) :
    exp (harmonicMass T) ≤ R^2 := by
  have a : 0 < F+log F+5 := by linarith [z.high,z.positive]
  let n := ⌊exp (F+log F+5)⌋₊
  have i : 1 ≤ (n:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ exp (F+log F+5) by
      rw [Nat.cast_one];exact one_le_exp a.le))
  have g : T ⊆ Icc 1 n := fun p e => mem_Icc.mpr ⟨(w p e).1.pos,Nat.le_floor (w p e).2.2⟩
  have h : log n ≤ F+log F+5 := (log_le_iff_le_exp (by linarith : 0 < (n:ℝ))).mpr
    (Nat.floor_le (exp_pos _).le)
  have d := z.lp
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_pow,log_exp,z.exact_log]
  push_cast
  linarith [harmonic_bound g,z.short,z.high]

theorem integral_gram (z : Height (log Y) F G) (y : 0 < Y)
    (t : Tame F T) (s : ∀ U ∈ H, U ⊆ T ∧ U.card ≤ degree (log Y) F G)
    (c : 50 * (H.card:ℝ) ≤ exp (precision (log Y) F G)) :
    BoundedGram H (range Y) (fun _ => 1) (Y*((log Y)^2+1)) := by
  let E := 50 * (exp (-precision (log Y) F G) * Y)
  have e : H.card * E ≤ (Y:ℝ) := by
    have p := (mul_inv_le_iff₀ (exp_pos (precision (log Y) F G))).mpr
      (show 50 * (H.card:ℝ) ≤ 1 * exp (precision (log Y) F G) by simpa using c)
    rw [show E = 50 * ((exp (precision (log Y) F G))⁻¹ * Y) by unfold E;rw [exp_neg]]
    linarith only [mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α := ℝ) Y)]
  apply gram_from_rows
  intro U u
  have i := s U u
  have v (V : Finset ℕ) (b : V ∈ H) :
      |read (fun _ => 1) (range Y) (U ∆ V)| ≤ Y*inverseProduct (U ∆ V) + E := by
    have m := s V b
    simpa only [read,one_mul,signAt,E] using delta_estimate z.amp_schedule t y i.1 m.1 (by omega)
  apply (sum_le_sum v).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have m := (delta_mass i.1 (fun V b => (s V b).1)).trans (tame_mass z.toAltitude t)
  linarith only [e,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) Y)]

theorem section_size (T : Finset ℕ) (j : ℕ) (p : 1 ≤ R) :
    ((sections T j).card:ℝ) ≤ exp (T.card/R) * R^j := by
  have r := zero_lt_one.trans_le p
  have a (U : Finset ℕ) (e : U ∈ sections T j) :
      (1:ℝ) ≤ (∏ _u ∈ U, R⁻¹) * R^j := by
    rw [prod_const,inv_pow,one_le_inv_mul₀ (by positivity)]
    exact pow_le_pow_right₀ p (mem_sections.mp e).2
  have h := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have b : sections T j ⊆ T.powerset := filter_subset _ _
  apply (sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => prod_nonneg fun _ _ => by positivity)).trans
  rw [← prod_one_add (f := fun _ => R⁻¹),prod_const,div_eq_mul_inv,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _

theorem integral_budget (z : Height R F G) (w : (T.card:ℝ) ≤ 4*R)
    (a : H ⊆ sections T (degree R F G)) : 50*(H.card:ℝ) ≤ exp (precision R F G) := by
  have f := z.fp
  have g := z.gp
  have u := z.lp
  have n := (Nat.cast_le (α := ℝ)).mpr (card_le_card a)
  apply (mul_le_mul_of_nonneg_left (n.trans (section_size T _ (by linarith [z.high] : 1 ≤ F)))
    (by norm_num : (0:ℝ) ≤ 50)).trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_exp,log_pow,z.next_log,precision,
    le_div_iff₀ f]
  have m : 8 ≤ G^2 := by nlinarith [z.large]
  have t := mul_le_mul_of_nonneg_left m u.le
  have d := mul_le_mul_of_nonneg_right z.degree_size g.le
  have y := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<50)) f.le
  linarith only [d,w,t,y,z.roomy,f,div_mul_cancel₀ (T.card:ℝ) f.ne']

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def pool (k : ℕ) := testPrimes k 8
def triple (X : ℕ) := log (F X)
def cutoff (Y : ℕ) := degree (L Y) (F Y) (triple Y)
def lowerCut (X : ℕ) := ⌈8*F X⌉₊
def upperCut (X : ℕ) := cutoff (3*X)
def pairCut (X : ℕ) := cutoff (8*X^2)
def highAt (Y : ℕ) := Height (L Y) (F Y) (triple Y)

theorem pool_eq (k : ℕ) : pool k = ((range k).image primeCol).erase 2 := by
  apply Subset.antisymm _ (odd_sub (Subset.rfl))
  intro p h
  obtain ⟨u,v⟩ := mem_filter.mp h
  exact mem_erase.mpr ⟨fun e => v (e.symm ▸ (show 2 ∣ 8 by decide)),u⟩

theorem pool_card (k : ℕ) : k ≤ (pool k).card + 1 := by
  rw [pool_eq]
  have i : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  have y : ((range k).image primeCol).card = k := by rw [card_image_of_injective _ i,card_range]
  by_cases h : 2 ∈ (range k).image primeCol
  · rw [card_erase_of_mem h,y];omega
  rw [erase_eq_of_notMem h,y]
  omega

structure Samples (X k : ℕ) : Prop where
  high : highAt X
  single : highAt (3*X)
  double : highAt (8*X^2)
  start : 16 ≤ X
  count : (X:ℝ) ≤ 8*size X*L X
  left : L X/2 ≤ (pool k).card
  right : (k:ℝ) ≤ 4 * L X
  valid : Valid X k
  tame : Tame (F X) (pool k)

theorem samples : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 → Samples X (cols X t) := by
  obtain ⟨N,n⟩ := eventually_atTop.1 height_eventually
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 16,eventually_size,
    critical_size,critical_width,tame_critical] with X x a b d e v
  have y : N ≤ 8*X^2 := x.trans (by nlinarith)
  have h : highAt X := n X x
  have z : 100000*F X ≤ L X := h.roomy
  have f : 1000000000000 ≤ F X := h.high
  intro t ti tj
  have j := v t tj
  refine ⟨h,n _ (by omega),n _ y,a,?_,?_,?_,j.1,j.2⟩
  · change (X:ℝ) ≤ 8*size X*log X
    linarith [b.2.2.1]
  · have w := Nat.cast_le (α := ℝ) |>.mpr (pool_card (cols X t))
    rw [Nat.cast_add,Nat.cast_one] at w
    change log X / 2 ≤ _
    unfold L at z
    linarith [d t ti]
  · linarith [e t ti tj,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (cols X t))]

namespace Samples
variable {X k Y : ℕ} (s : Samples X k)
include s

theorem lp : 1 ≤ L X := by
  have a : 100000*F X ≤ L X := s.high.roomy
  have b : 1000000000000 ≤ F X := s.high.high
  linarith

theorem poolSize : 0 < (pool k).card ∧ ((pool k).card:ℝ) ≤ 4*L X := by
  exact ⟨by exact_mod_cast (show (0:ℝ) < (pool k).card by linarith [s.left,s.lp]),
    (Nat.cast_le.mpr (test_size k 8)).trans s.right⟩

theorem small : 2 ≤ X := by linarith [s.start]

theorem lengths :
    (L X ≤ L (3*X) ∧ L (3*X) ≤ 4*L X) ∧
    (L X ≤ L (8*X^2) ∧ L (8*X^2) ≤ 4*L X) := by
  have a : 0 < X := by linarith [s.start]
  have b := s.lp
  unfold L at *
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),log_pow,
    show (8:ℝ) = 2^3 by norm_num,log_pow]
  push_cast
  have d := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have f : 2 ≤ log X := by change 2 ≤ L X; linarith [s.high.roomy,s.high.high]
  constructor <;> constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem gram {H : Masks} (y : highAt Y) (a : L X ≤ L Y)
    (v : H ⊆ sections (pool k) (cutoff Y)) :
    BoundedGram H (range Y) (fun _ => 1) (Y*((L Y)^2+1)) := by
  have b := s.high
  have d : F X ≤ F Y := log_le_log b.lp a
  have t : Tame (F Y) (pool k) := by
    intro p u
    obtain ⟨j,l,m⟩ := s.tame p u
    exact ⟨j,l,m.trans (exp_le_exp.mpr (by linarith [log_le_log b.fp d]))⟩
  have p : 0 < Y := by
    by_contra! h
    have e : 1 ≤ L Y := s.lp.trans a
    norm_num [Nat.eq_zero_of_le_zero h,L] at e
  exact integral_gram y p t (fun _ j => mem_sections.mp (v j))
    (integral_budget y (by change ((pool k).card:ℝ) ≤ 4*L Y; linarith [s.poolSize.2]) v)

theorem pair_space : exp (exponentAt (8*X^2)) ≤
    ((pool k).card.choose (pairCut X):ℝ) := by
  have j : breadth (L (8*X^2)) ≤ (pool k).card := by
    have h : (breadth (L (8*X^2)):ℝ)*8 ≤ L (8*X^2) := s.double.breadth_range.2
    exact_mod_cast (show (breadth (L (8*X^2)):ℝ) ≤ (pool k).card by
      linarith [s.left,s.lengths.2.2])
  apply s.double.amp_profit.trans
  exact_mod_cast choose_lower s.double.fan_pos s.double.degree_pos (s.double.amp_space.2.trans j)

end Samples

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Samples
variable {X k Y : ℕ} (s : Samples X k)
include s

theorem length_cost (a : L X ≤ L Y ∧ L Y ≤ 4*L X) :
    (L Y)^2+1 ≤ 17*(L X)^2 := by
  nlinarith [s.lp,a.1,a.2]

theorem mid_bound (z : ℕ) :
    totalLayer columns (pool k) (primes X) (side z) (upperCut X) ≤
      1000*(L X)^3*(size X:ℝ)^2 := by
  have b := s.gram s.single s.lengths.1.1
    (Subset.rfl : sections (pool k) (upperCut X) ⊆ sections (pool k) (cutoff (3*X)))
  have y : primes X ⊆ range (3*X) := by
    intro q h
    exact mem_range.mpr (lt_of_lt_of_le (row_lt_twice s.small h) (by omega))
  apply (b.layers (fun _ _ => zero_le_one) (by positivity) y (fun _ _ => le_rfl)
    s.small s.valid (Subset.rfl) z).trans
  push_cast
  have a := mul_le_mul s.count (s.length_cost s.lengths.1) (by positivity) (by have := s.lp;positivity)
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (size X)),
    show 0 ≤ (L X)^3*(size X:ℝ)^2 by have := s.lp;positivity]

theorem moment_bound (m : pairCut X ≤ (pool k).card) :
    momentPair columns (pool k) (primes X) (pairCut X) * exp (exponentAt (8*X^2)) ≤
      40000*(L X)^4*(size X:ℝ)^2 := by
  have b := s.gram (H := (pool k).powersetCard (pairCut X)) s.double s.lengths.2.1
    (fun _ i => mem_sections.mpr ⟨(mem_powersetCard.mp i).1,(mem_powersetCard.mp i).2.le⟩)
  apply (mul_le_mul_of_nonneg_left s.pair_space (moment_nonneg _ _ _ _)).trans
  apply (b.pair_moment s.small s.valid (Subset.rfl) (by nlinarith [s.start]) m).trans
  push_cast
  have a := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) s.count 2)
    (s.length_cost s.lengths.2) (by positivity) (by positivity)
  linarith only [a,show 0 ≤ (L X)^4*(size X:ℝ)^2 by positivity]

end Samples

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Samples
variable {X k : ℕ} {C : ℝ} {w : ℕ → ℝ} (s : Samples X k)
include s

theorem low_size : 2*(lowerCut X:ℝ) ≤ 1/2*(k:ℝ) ∧ (lowerCut X:ℝ) ≤ 9*F X := by
  have h := s.high
  have f : 0 < F X := h.fp
  have a : (lowerCut X:ℝ) < 8*F X + 1 := Nat.ceil_lt_add_one (by positivity)
  have t := (Nat.cast_le (α := ℝ)).mpr (show (pool k).card ≤ k from test_size k 8)
  constructor <;> linarith only [a,t,h.roomy,h.high,s.left]

theorem low_error : ((sections (pool k) (lowerCut X)).card:ℝ)*tiny (1/4) X ≤ 1 := by
  have p := s.lp
  have v := zero_lt_one.trans_le p
  have h := s.high
  have f : 0 < F X := h.fp
  have u := (div_le_iff₀ v).mpr s.poolSize.2
  have y : 52*(F X)^2 ≤ saving (1/4) X := by
    rw [saving,← log_le_log_iff (by positivity) (by positivity),log_exp,
      log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [h.short,h.high,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 52)]
  apply (mul_le_mul_of_nonneg_right (section_size (pool k) (lowerCut X) p)
    (show 0 ≤ tiny (1/4) X from (exp_pos _).le)).trans
  rw [tiny,← log_le_log_iff (by positivity) (by positivity),log_one,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_exp,log_pow,show log (L X) = F X from rfl]
  have t : 1 ≤ (F X)^2 := by nlinarith [h.high]
  linarith only [u,y,t,mul_le_mul_of_nonneg_right s.low_size.2 f.le]

set_option maxHeartbeats 500000 in
theorem low_gram (a : 0 < C) (g : Control X k (1/2) (1/4) C w) :
    BoundedGram (sections (pool k) (lowerCut X)) (Ico 0 (2*X)) w
      ((16*C+2)*size X) := by
  let H := sections (pool k) (lowerCut X)
  let E := base X*tiny (1/4) X
  have p := s.lp
  have l := zero_lt_one.trans_le p
  have t : 0 ≤ E := mul_nonneg (div_nonneg (Nat.cast_nonneg _) l.le) (exp_pos _).le
  have d (i : H) : |read w (Ico 0 (2*X)) (i.val ∆ i.val)| ≤ topMass X C := by
    rw [symmDiff_self,bot_eq_empty,read_empty,abs_of_nonneg (sum_nonneg fun x _ => g.pos x)]
    exact g.total a p s.count
  have e (i j : H) (ne : i ≠ j) : |read w (Ico 0 (2*X)) (i.val ∆ j.val)| ≤ E := by
    obtain ⟨iu,iv⟩ := mem_sections.mp i.property
    obtain ⟨ju,jv⟩ := mem_sections.mp j.property
    apply g.small _ (symmDiff_subset_union.trans (union_subset iu ju))
      (nonempty_iff_ne_empty.mpr fun q => ne (Subtype.ext (Finset.symmDiff_eq_empty.mp q))) _ 0 _ le_rfl
    have y : (i.val ∆ j.val).card ≤ lowerCut X + lowerCut X :=
      (card_le_card symmDiff_subset_union).trans
        ((card_union_le _ _).trans (Nat.add_le_add iv jv))
    have o := (Nat.cast_le (α := ℝ)).mpr y
    rw [Nat.cast_add] at o
    linarith only [o,s.low_size.1]
  intro c
  apply (small_entries (G := Balance.gram w (Ico 0 (2*X)) (fun i : H => i.val)) t d e c).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [Fintype.card_coe,topMass,show E = _ from (rfl : E = base X*tiny (1/4) X)]
  have b : base X ≤ size X := div_le_self (Nat.cast_nonneg _) p
  have r := mul_le_mul_of_nonneg_left s.low_error (show 0 ≤ base X from div_nonneg
    (Nat.cast_nonneg _) l.le)
  unfold H
  linarith only [r,b]

theorem low_bound (a : 0 < C) (g : Control X k (1/2) (1/4) C w) (z : ℕ) :
    totalLayer columns (pool k) (primes X) (side z) (lowerCut X) ≤
      (32*C+4)*(size X:ℝ)^2 := by
  have b : primes X ⊆ Ico 0 (2*X) := fun _ i => mem_Ico.mpr ⟨Nat.zero_le _,row_lt_twice s.small i⟩
  apply ((s.low_gram a g).layers (fun x _ => g.pos x) (by positivity)
    b g.cover s.small s.valid (Subset.rfl) z).trans
  exact le_of_eq (by ring)

end Samples

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def spread (X : ℕ) := (triple X)^2/F X
def radius (X : ℕ) := 1/(triple X)^2

theorem triple_top : Tendsto triple atTop atTop := Real.tendsto_log_atTop.comp F_top

theorem triple_power (j : ℕ) {e : ℝ} (p : 0 < e) :
    ∀ᶠ X : ℕ in atTop, (triple X)^j ≤ e * F X := by
  have b := (isLittleO_log_rpow_rpow_atTop (↑j) (by norm_num : (0:ℝ)<1)).bound p
  filter_upwards [F_top.eventually b,F_top.eventually (eventually_ge_atTop 0)] with X s u
  rw [rpow_natCast,rpow_one,Real.norm_of_nonneg u] at s
  exact (Real.le_norm_self _).trans s

theorem spread_small {e : ℝ} (p : 0 < e) :
    ∀ᶠ X : ℕ in atTop, spread X ≤ e := by
  filter_upwards [triple_power 2 p,good_logs] with X b v
  exact (div_le_iff₀ v.2.2).mpr b

theorem sixth_small : ∀ᶠ X : ℕ in atTop, 100*(triple X)^6 ≤ F X := by
  filter_upwards [triple_power 6 (by norm_num : (0:ℝ) < 1/100)] with X a
  linarith

theorem value_eq (X : ℕ) : unitAt X = L X * spread X := by
  change L X*(triple X)^2/F X = _
  rw [spread,mul_div_assoc]

theorem width_three {c : ℝ} (h : c < 1/(log 2)^2) : c ≤ 3 := by
  have p : 0 < log 2 := log_pos (by norm_num)
  apply h.le.trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.log_two_gt_d9]

namespace Samples
variable {X k d : ℕ} {c : ℝ} (s : Samples X k)
include s

theorem wide_range : 0 < radius X ∧ radius X ≤ 1 := by
  have j : 10000 ≤ triple X := s.high.large
  have l : 0 < triple X := by linarith
  exact ⟨by unfold radius; positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

theorem ratio_pos : 0 < spread X := by
  have l : 0 < triple X := s.high.gp
  exact div_pos (by positivity) s.high.fp

theorem ratio : (3*unitAt X)/(pool k).card ≤ 6*spread X := by
  rw [div_le_iff₀ (by exact_mod_cast s.poolSize.1 : 0 < ((pool k).card:ℝ)),value_eq]
  linarith only [mul_le_mul_of_nonneg_left s.left s.ratio_pos.le]

theorem pair_range : (pairCut X:ℝ)*F X ≤ 8*L X*triple X := by
  obtain ⟨a,_,_,u⟩ := s.high.length_logs s.lengths.2.1 s.lengths.2.2
  have b : (pairCut X:ℝ)*F (8*X^2) ≤ L (8*X^2)*triple (8*X^2) := s.double.degree_size
  have p : triple (8*X^2) ≤ 2*triple X := u
  have q : F X ≤ F (8*X^2) := a
  apply (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (pairCut X))).trans
  apply b.trans
  have w : 0 ≤ L X := s.high.lp.le
  linarith only [mul_le_mul s.lengths.2.2 p s.double.gp.le (by positivity)]

theorem pair_short : (pairCut X:ℝ) ≤ 3*unitAt X := by
  have h : 10000 ≤ triple X := s.high.large
  rw [value_eq,spread,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ s.high.fp]
  linarith only [s.pair_range,mul_le_mul_of_nonneg_left
    (show 8*triple X ≤ 3*(triple X)^2 by nlinarith) s.high.lp.le]

theorem short (g : 100*(triple X)^6 ≤ F X) (h : (d:ℝ) ≤ 3*unitAt X) :
    4*(d:ℝ) ≤ radius X^2*(pool k).card ∧ d ≤ (pool k).card := by
  have t : 0 < triple X := s.high.gp
  have f : 0 < F X := s.high.fp
  have l : 0 < L X := s.high.lp
  have y : 4*(d:ℝ) ≤ radius X^2*(pool k).card := by
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [value_eq,radius,spread]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left g l.le,mul_le_mul_of_nonneg_right s.left f.le,
      mul_pos l f]
  have w := pow_le_one₀ s.wide_range.1.le s.wide_range.2 (n := 2)
  refine ⟨y,?_⟩
  exact_mod_cast (show (d:ℝ) ≤ (pool k).card by
    linarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) (pool k).card)])

end Samples

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Samples
variable {X k d : ℕ} (s : Samples X k)
include s

theorem kraw_range (g : 100*(triple X)^6 ≤ F X) (h : (d:ℝ) ≤ 3*unitAt X) :
    (d:ℝ)/(pool k).card ≤ 1/2 := by
  have w := (s.short g h).1
  have t := pow_le_one₀ s.wide_range.1.le s.wide_range.2 (n := 2)
  rw [div_le_iff₀ (by exact_mod_cast s.poolSize.1 : 0 < ((pool k).card:ℝ))]
  linarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) (pool k).card)]

theorem mid_decay (g : 100*(triple X)^6 ≤ F X) (h : (d:ℝ) ≤ 3*unitAt X) :
    ((d:ℝ)/(pool k).card)^lowerCut X*(L X)^4 ≤ 1 := by
  have l : 0 < L X := s.high.lp
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (s.kraw_range g h) (lowerCut X)) (by positivity : 0 ≤ (L X)^4)).trans
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one,
    ← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,show log (L X) = F X from rfl]
  push_cast
  have c : 8*F X ≤ (lowerCut X:ℝ) := Nat.le_ceil _
  linarith only [c,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (lowerCut X)),Nat.cast_nonneg (α := ℝ) (lowerCut X)]

theorem upper_margin : 30*L X ≤ (upperCut X:ℝ)*F X := by
  have j := s.single
  have a : 10000 ≤ triple (3*X) := j.large
  have b : log (triple (3*X)) ≤ triple (3*X)/100 := j.slow
  have t : 150 ≤ headroom (triple (3*X))-1 := by unfold headroom;linarith
  have u : L (3*X) * (headroom (triple (3*X))-1) ≤
      (upperCut X:ℝ) * (2*F (3*X)*log 2) := j.degree_range.1
  have w : F (3*X) ≤ F X+2 := (s.high.length_logs s.lengths.1.1 s.lengths.1.2).2.1
  have e : F (3*X) ≤ 2*F X := by linarith [s.high.high]
  have l := mul_le_mul (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) e j.fp.le zero_le_one
  linarith only [u,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (upperCut X)),
    mul_le_mul_of_nonneg_left t j.lp.le,s.lengths.1.1,s.lp]

theorem upper_decay (h : (d:ℝ) ≤ 3*unitAt X) :
    (1+4*radius X)^d*L X ≤ (2:ℝ)^upperCut X := by
  have p := s.wide_range.1
  have l : 0 < L X := s.high.lp
  have f : 0 < F X := s.high.fp
  have t : 0 < triple X := s.high.gp
  have i : 4*radius X*(3*unitAt X)*F X = 12*L X := by
    rw [value_eq,spread,radius]
    field_simp
    ring
  have u := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*radius X*F X by positivity)
  have m : (F X)^2 ≤ L X := by
    have y := pow_le_pow_right₀ (by linarith [s.high.high] : 1 ≤ F X) (by decide : 2 ≤ 4)
    linarith [s.high.fourth,sq_nonneg (F X)]
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) l.ne',
    log_pow,log_pow,show log (L X) = F X from rfl]
  apply le_of_mul_le_mul_right _ f
  have a := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos
    (show 0 < 1+4*radius X by positivity)) (show 0 ≤ d * F X by positivity)
  linarith only [i,u,a,m,s.upper_margin,l,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (show 0 ≤ (upperCut X:ℝ)*F X by positivity)]

end Samples

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def fee (X : ℕ) := log 2 + 2*log (triple X)
def price (X d : ℕ) := (2:ℝ)^d * ((2/radius X)^pairCut X)^2

variable {ρ c : ℝ} {X k d : ℕ}
theorem fee_small (p : 0 < ρ) :
    ∀ᶠ X : ℕ in atTop, 16*fee X ≤ ρ*triple X := by
  have y := triple_top.const_mul_atTop p
  have v := triple_top.eventually (Real.isLittleO_log_id_atTop.bound
    (show (0:ℝ)<ρ/64 by positivity))
  filter_upwards [v,y.eventually (eventually_ge_atTop 32),triple_top.eventually
    (eventually_ge_atTop 1)] with X a b h
  change 32 ≤ ρ*triple X at b
  simp only [id_eq,Real.norm_of_nonneg (Real.log_nonneg h),Real.norm_of_nonneg
    (show 0 ≤ triple X by linarith)] at a
  unfold fee
  linarith only [Real.log_two_lt_d9,b,a]

namespace Samples
variable (s : Samples X k)
include s

theorem pair_spend (u : 16*fee X ≤ ρ*triple X) :
    2*(pairCut X:ℝ)*log (2/radius X) ≤ ρ*unitAt X := by
  have g : 0 < triple X := s.high.gp
  have f : 0 < F X := s.high.fp
  have l : 0 < L X := s.high.lp
  have y : log (2/radius X) = fee X := by
    rw [radius,one_div,div_inv_eq_mul,log_mul (by norm_num) (by positivity),log_pow,fee]
    norm_num
  have t : 0 ≤ fee X := by
    rw [← y]
    exact log_nonneg ((one_le_div s.wide_range.1).mpr (by linarith [s.wide_range.2]))
  rw [y,value_eq,spread,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ f]
  linarith only [mul_le_mul_of_nonneg_right s.pair_range t,
    mul_le_mul_of_nonneg_left u (mul_pos l g).le]

theorem pair_decay (p : 0 < ρ) (u : 16*fee X ≤ ρ*triple X)
    (a : (c * log 2 + 3*ρ)*unitAt X ≤ 2*rateAt X) (h : (d:ℝ) ≤ c*unitAt X) :
    price X d*(L X)^5 ≤ exp (exponentAt (8*X^2)) := by
  have i := s.wide_range.1
  have l : 0 < L X := s.high.lp
  have f : 0 < F X := s.high.fp
  have q : 0 < unitAt X := by rw [value_eq];exact mul_pos l s.ratio_pos
  rw [price,← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,show log (L X) = F X from rfl]
  push_cast
  have z : 2 * (rateAt X + 1000 * F X) ≤ exponentAt (8*X^2) :=
    (scale_exp X s.high s.start).2
  linarith only [z,f,s.pair_spend u,mul_pos p q,a,
    mul_le_mul_of_nonneg_right h (log_pos (by norm_num : (1:ℝ)<2)).le]

end Samples

end
end GoldbachResearchTail.PF06.Balance
