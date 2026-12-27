import Conjectures.TriangleLogSaving.Pf06Tail.Part34
import Conjectures.TriangleLogSaving.Pf06Tail.Part21
import Conjectures.TriangleLogSaving.Pf06Tail.Part25

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def PrimePool (y : ℕ) (T : Finset ℕ) :=
  ∀ p ∈ T, p.Prime ∧ 2 < p ∧ p ≤ y

def supportAt (T : Finset ℕ) (j : ℕ) := (T.powersetCard j).image PF.modP

def probeCoeff (T : Finset ℕ) (w : Pattern) (j n : ℕ) : ℂ :=
  if n ∈ supportAt T j then ((∏ p ∈ n.primeFactors, w p : ℝ):ℂ) else 0

variable {X y j : ℕ} {T U : Finset ℕ} {w : Pattern} {e : Edge}

theorem PrimePool.prime (a : PrimePool y T) (p : ℕ) (u : p ∈ T) : p.Prime := (a p u).1

theorem PrimePool.mono (a : PrimePool y T) (s : U ⊆ T) : PrimePool y U :=
  fun _ i => a _ (s i)

theorem PrimePool.modulus (a : PrimePool y U) :
    Odd (PF.modP U) ∧ Squarefree (PF.modP U) := by
  induction U using Finset.induction_on with
  | empty => simp [PF.modP]
  | @insert p U u ih =>
    obtain ⟨b,c,_⟩ := a p (mem_insert_self _ _)
    have t := a.mono (subset_insert p U)
    obtain ⟨v,w⟩ := ih t
    rw [show PF.modP (insert p U) = p * PF.modP U by unfold PF.modP; rw [prod_insert u]]
    exact ⟨(b.odd_of_ne_two c.ne').mul v,
      (Nat.squarefree_mul (modP_coprime b t.prime u)).mpr ⟨b.squarefree,w⟩⟩

theorem PrimePool.support (a : PrimePool y T) (n : y^j ≤ X^2) :
    supportAt T j ⊆ oddSupport (X^2) := by
  intro b o
  obtain ⟨U,r,rfl⟩ := mem_image.mp o
  obtain ⟨s,h⟩ := mem_powersetCard.mp r
  have v := a.mono s
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨modP_pos v.prime,?_⟩,v.modulus⟩
  calc
    _ ≤ ∏ _p ∈ U, y := prod_le_prod fun p i => (v p i).2.2
    _ ≤ _ := by rwa [prod_const,h]

theorem PrimePool.inject (a : PrimePool y T) (j : ℕ) :
    Set.InjOn PF.modP (T.powersetCard j) :=
  fun _ u _ v => modP_inj a.prime (mem_powersetCard.mp u).1 (mem_powersetCard.mp v).1

theorem PrimePool.coeff (a : PrimePool y T) (w : Pattern) (i : U ∈ T.powersetCard j) :
    probeCoeff T w j (PF.modP U) = ((∏ p ∈ U, w p:ℝ):ℂ) := by
  have h : PF.modP U ∈ supportAt T j := mem_image_of_mem _ i
  have v : (PF.modP U).primeFactors = U :=
    Nat.primeFactors_prod (a.mono (mem_powersetCard.mp i).1).prime
  rw [probeCoeff,ite_eq_left h,v]

theorem PrimePool.energy (a : PrimePool y T) (n : y^j ≤ X^2) (h : signedOn T w) :
    ∑ b ∈ oddSupport (X^2), ‖probeCoeff T w j b‖^2 = (T.card.choose j:ℝ) := by
  rw [← sum_subset (a.support n) (fun b _ v => by simp [probeCoeff,v]),supportAt,sum_image (a.inject j)]
  calc
    _ = ∑ _U ∈ T.powersetCard j, (1:ℝ) := by
      refine sum_congr rfl fun U i => ?_
      rw [a.coeff _ i,Complex.norm_real,Real.norm_eq_abs,sq_abs,← prod_pow]
      exact prod_eq_one fun p u => h _ ((mem_powersetCard.mp i).1 u)
    _ = _ := by simp [card_powersetCard]

theorem pattern_term (a : PrimePool y U) (z : y ≤ X) (e' : e ∈ links (primes X)) :
    jac (modulusOf e) (PF.modP U) = ∏ p ∈ U, signsOf e p := by
  obtain ⟨l,r,_⟩ := mem_links.mp e'
  induction U using Finset.induction_on with
  | empty => simp [jac,PF.modP,jacobiSym.one_left]
  | @insert p U u ih =>
    have v := ih (a.mono (subset_insert p _))
    have b := a p (mem_insert_self _ _)
    rw [show PF.modP (insert p U) = p * PF.modP U by unfold PF.modP; rw [prod_insert u],
      prod_insert u,← v]
    unfold jac modulusOf signsOf corr
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_right' _ (mem_filter.mp l).2.ne_zero
      (mem_filter.mp r).2.ne_zero,columns_eq l b.1 (b.2.2.trans z),
      columns_eq r b.1 (b.2.2.trans z),Int.cast_mul,Int.cast_mul]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def probeLayer (T : Finset ℕ) (w : Pattern) (j : ℕ) (e : Edge) :=
  layer T (fun p => w p * signsOf e p) j

def probeMass (P T : Finset ℕ) (w : Pattern) (j : ℕ) :=
  ∑ e ∈ links P, kraw T (fun p => w p * signsOf e p) j ^ 2

def largeAmplitude (X : ℕ) (c : ℕ → ℂ) (d : ℕ) :=
  ‖∑ n ∈ oddSupport (X^2), c n * (jacobiSym (n:ℤ) d:ℂ)‖^2

variable {X y j : ℕ} {T U P : Finset ℕ} {w : Pattern} {e : Edge}

theorem PrimePool.layer_identity (a : PrimePool y T) (z : y ≤ X) (n : y^j ≤ X^2)
    (v : e ∈ links (primes X)) (w : Pattern) :
    largeAmplitude X (probeCoeff T w j) (modulusOf e) = (probeLayer T w j e)^2 := by
  have r : (∑ b ∈ oddSupport (X^2), probeCoeff T w j b *
      (jacobiSym (b:ℤ) (modulusOf e):ℂ)) = (probeLayer T w j e:ℂ) := by
    rw [← sum_subset (a.support n) (fun b _ u => by simp [probeCoeff,u]),
      supportAt,sum_image (a.inject j),probeLayer,layer,Complex.ofReal_sum]
    refine sum_congr rfl fun U i => ?_
    have t := pattern_term (a.mono (mem_powersetCard.mp i).1) z v
    rw [a.coeff _ i,prod_mul_distrib,← t,jac,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [largeAmplitude,r,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem mass_from_layer {B : ℝ} (m : j ≤ T.card)
    (h : (∑ e ∈ links P, probeLayer T w j e ^ 2) ≤ B * (T.card.choose j:ℝ)) :
    probeMass P T w j * T.card.choose j ≤ B := by
  have p : (0:ℝ) < T.card.choose j := by exact_mod_cast Nat.choose_pos m
  apply le_of_mul_le_mul_right _ p
  apply le_trans _ h
  rw [mul_assoc,← sq,probeMass,sum_mul]
  exact sum_le_sum fun _ _ => by rw [← mul_pow,mul_comm,kraw_to_layer m];exact le_rfl

theorem high_layer {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X y j : ℕ} {T : Finset ℕ} {w : Pattern},
      2 ≤ X → PrimePool y T → y ≤ X → y^j ≤ X^2 → j ≤ T.card → signedOn T w →
      probeMass (primes X) T w j * T.card.choose j ≤ C * (X:ℝ)^(2+ε) := by
  obtain ⟨C,c,s⟩ := square_sieve (ε/6) (by positivity)
  refine ⟨10*C,by positivity,?_⟩
  intro X y j T w a t z n m h
  have y' : 2 ≤ (X:ℝ) := by exact_mod_cast a
  have x : 0 < (X:ℝ) := by linarith
  have i := s (4*X^2) (X^2) (by nlinarith) (by nlinarith) (probeCoeff T w j)
  rw [t.energy n h] at i
  push_cast at i
  apply mass_from_layer m
  calc
    _ = ∑ e ∈ links (primes X), largeAmplitude X (probeCoeff T w j) (modulusOf e) :=
        sum_congr rfl fun _ u => (t.layer_identity z n u w).symm
    _ ≤ 2 * ∑ d ∈ oddSupport (4*X^2), largeAmplitude X (probeCoeff T w j) d :=
      link_sum a _ (fun _ => sq_nonneg _)
    _ ≤ 2 * (C * (4*(X:ℝ)^2*X^2)^(ε/6) * (4*(X:ℝ)^2 + X^2) * T.card.choose j) :=
      mul_le_mul_of_nonneg_left i (by norm_num)
    _ ≤ 2 * (C * (X:ℝ)^ε * (4*(X:ℝ)^2 + X^2) * T.card.choose j) := by
      gcongr
      exact sieve_loss y' p
    _ = _ := by rw [Real.rpow_add x,Real.rpow_two];ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X Y k j : ℕ} {T U P : Finset ℕ} {w : Pattern} {K : ℝ}

theorem layer_as_sum (T : Finset ℕ) (w : Pattern) (j q r : ℕ) :
    probeLayer T w j (q,r) = ∑ U ∈ T.powersetCard j,
      (∏ p ∈ U, w p) * (signal columns U q * signal columns U r) := by
  simp only [probeLayer,layer,signsOf,corr,prod_mul_distrib,signal]

theorem layer_gram (P T : Finset ℕ) (w : Pattern) (j : ℕ) :
    (∑ q ∈ P, ∑ r ∈ P, probeLayer T w j (q,r)^2) =
      ∑ U ∈ T.powersetCard j, ∑ V ∈ T.powersetCard j, (∏ p ∈ U, w p) * (∏ p ∈ V, w p) *
        (∑ q ∈ P, signal columns U q * signal columns V q)^2 := by
  simp only [layer_as_sum,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sums_order]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ =>
    sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  ring

theorem signedOn.product (h : signedOn T w) (s : U ⊆ T) : |∏ p ∈ U, w p| = 1 := by
  rw [abs_prod]
  apply prod_eq_one
  intro p i
  rcases sq_eq_one_iff.mp (h p (s i)) with u|u <;> simp [u]

theorem direction_gram (P : Finset ℕ) (j : ℕ) (h : signedOn T w) :
    (∑ e ∈ links P, probeLayer T w j e ^ 2) ≤
      ∑ q ∈ P, ∑ r ∈ P, layer T (corr columns q r) j ^ 2 := by
  have one (q r : ℕ) : layer T (corr columns q r) j = probeLayer T 1 j (q,r) := by
    simp only [probeLayer,signsOf,Pi.one_apply,one_mul]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun e => probeLayer T w j e ^ 2)
    (show links P ⊆ P ×ˢ P from filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  simp_rw [one]
  rw [sum_product,layer_gram,layer_gram]
  refine sum_le_sum fun U u => sum_le_sum fun V v => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (le_abs_self _).trans ?_
  simp [abs_mul,h.product (mem_powersetCard.mp u).1,h.product (mem_powersetCard.mp v).1]

theorem low_from_gram
    (g : BoundedGram (T.powersetCard j) (range Y) (fun _ => 1) K)
    (x : 2 ≤ X) (o : Valid X k) (s : T ⊆ testPrimes k 8) (v : 4*X^2 < Y) (m : j ≤ T.card)
    (h : signedOn T w) :
    probeMass (primes X) T w j * T.card.choose j ≤ 4*K :=
  mass_from_layer m ((direction_gram _ _ h).trans (g.pair_layers x o s v))

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X y k j : ℕ} {T U V : Finset ℕ} {w : Pattern}

theorem PrimePool.tame (a : PrimePool y T) (p : 1 ≤ y) : Tame y T := by
  intro q i
  obtain ⟨v,f,h⟩ := a q i
  have z : 1 ≤ (y:ℝ) := by exact_mod_cast p
  refine ⟨v,f,(Nat.cast_le.mpr h).trans ?_⟩
  exact le_trans (by linarith [Real.log_nonneg z]) (Real.add_one_le_exp _)

theorem PrimePool.norm_le (a : PrimePool y U) : PF.modP U ≤ y^U.card :=
  (prod_le_prod (g := fun _ => y) (fun q i => (a q i).2.2)).trans_eq (prod_const _)

theorem PrimePool.choose_le (a : PrimePool y T) (j : ℕ) : (T.powersetCard j).card ≤ y^j := by
  have h : supportAt T j ⊆ Icc 1 (y^j) := by
    intro n i
    obtain ⟨U,u,rfl⟩ := mem_image.mp i
    obtain ⟨s,t⟩ := mem_powersetCard.mp u
    exact mem_Icc.mpr ⟨modP_pos (a.mono s).prime,(a.mono s).norm_le.trans_eq (by rw [t])⟩
  rw [← card_image_of_injOn (a.inject j)]
  exact (card_le_card h).trans (by rw [Nat.card_Icc];omega)

theorem PrimePool.mass (a : PrimePool y T) (p : 1 ≤ y) :
    exp (harmonicMass T) ≤ 3*y := by
  have h : T ⊆ Icc 1 y := fun q i => mem_Icc.mpr ⟨(a q i).1.pos,(a q i).2.2⟩
  apply (exp_le_exp.mpr (harmonic_bound h)).trans
  rw [exp_add,exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (Nat.cast_nonneg _)

theorem PrimePool.short_sum (a : PrimePool y T) (p : 1 ≤ y)
    (u : U ∈ T.powersetCard j) (v : V ∈ T.powersetCard j) (N : ℕ) :
    |read (fun _ => 1) (range N) (U ∆ V)| ≤ N*inverseProduct (U ∆ V) + 2*(y:ℝ)^(2*j) := by
  obtain ⟨s,t⟩ := mem_powersetCard.mp u
  obtain ⟨g,l⟩ := mem_powersetCard.mp v
  have h := a.mono (symmDiff_subset_union.trans (union_subset s g))
  have k : (U ∆ V).card ≤ 2*j :=
    (card_le_card symmDiff_subset_union).trans ((card_union_le U V).trans (by omega))
  have b : (PF.modP (U ∆ V):ℝ) ≤ (y:ℝ)^(2*j) :=
    by exact_mod_cast h.norm_le.trans (Nat.pow_le_pow_right p k)
  have e := periodic_prefix (modP_pos h.prime) (field_period 0 (U ∆ V))
    (sign_norm _) (signal_sum (h.tame p) 0) N
  have w : (N:ℝ)/PF.modP (U ∆ V) = N * inverseProduct (U ∆ V) := by
    rw [inverseProduct,prod_inv_distrib,PF.modP,Nat.cast_prod,div_eq_mul_inv]
  simp only [read,one_mul,signAt,← w]
  exact (abs_le.mp e).elim (fun a' b' => abs_le.mpr
    ⟨by linarith [show (0:ℝ) ≤ N / (PF.modP (U ∆ V):ℝ) by positivity],by linarith⟩)

theorem PrimePool.gram (a : PrimePool y T) (p : 1 ≤ y) (v : y^(3*j) ≤ X^2) :
    BoundedGram (T.powersetCard j) (range (5*X^2)) (fun _ => 1) (17*y*(X:ℝ)^2) := by
  apply gram_from_rows
  intro U u
  refine (sum_le_sum (fun V i => a.short_sum p u i (5*X^2))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have h := (delta_mass (H := T.powersetCard j) (mem_powersetCard.mp u).1
    (fun _ i => (mem_powersetCard.mp i).1)).trans (a.mass p)
  have o : ((T.powersetCard j).card:ℝ) ≤ (y:ℝ)^j := by exact_mod_cast a.choose_le j
  have z : (y:ℝ)^j * (y:ℝ)^(2*j) ≤ (X:ℝ)^2 := by
    rw [← pow_add,show j+2*j = 3*j by omega]
    exact_mod_cast v
  have q : (X:ℝ)^2 ≤ y*(X:ℝ)^2 := le_mul_of_one_le_left (by positivity) (by exact_mod_cast p)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (X:ℝ)),
    mul_le_mul_of_nonneg_right o (by positivity : (0:ℝ) ≤ (y:ℝ)^(2*j)),z,q]

theorem low_layer (x : 2 ≤ X) (o : Valid X k) (s : T ⊆ testPrimes k 8)
    (a : PrimePool y T) (p : 1 ≤ y) (v : y^(3*j) ≤ X^2) (m : j ≤ T.card)
    (h : signedOn T w) :
    probeMass (primes X) T w j * T.card.choose j ≤ 68*y*(X:ℝ)^2 :=
  (low_from_gram (a.gram p v) x o s (by nlinarith) m h).trans_eq (by ring)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X y j : ℕ} {T P : Finset ℕ} {w : Pattern} {e : Edge} {t W : ℝ}

def biasMass (T : Finset ℕ) (w : Pattern) (j : ℕ) (e : Edge) :=
  kraw T (fun p => w p*signsOf e p) j ^ 2 * (T.card.choose j:ℝ)

theorem biasMass_nonneg (T : Finset ℕ) (w : Pattern) (j : ℕ) (e : Edge) :
    0 ≤ biasMass T w j e := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem biasMass_sum (P T : Finset ℕ) (w : Pattern) (j : ℕ) :
    (∑ e ∈ links P, biasMass T w j e) = probeMass P T w j * T.card.choose j :=
  (sum_mul _ _ _).symm

theorem biasMass_lower (h : signedOn T w) (s : j ≤ T.card) (p : 0 < t)
    (u : 4*(j:ℝ) ≤ t^2*T.card) (v : t ≤ |sync T w e|) :
    ((t/2)^j)^2 * T.card.choose j ≤ biasMass T w j e := by
  have n : 0 < (T.card:ℝ) := by
    by_contra! a
    have c : T.card = 0 := by exact_mod_cast le_antisymm a (Nat.cast_nonneg _)
    simp [sync,c] at v
    linarith
  rw [sync,abs_div,abs_of_pos n,le_div_iff₀ n] at v
  have y := pow_le_pow_left₀ (by positivity) (kraw_large (h.mul e) s p u v) 2
  rw [sq_abs] at y
  exact mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _)

theorem biasMass_exp (h : signedOn T w) (r : 0 < j) (o : 1 ≤ W) (p : 0 < t)
    (u : 32*W*j ≤ t^2*T.card) (v : t ≤ |sync T w e|) :
    (3*W)^j ≤ biasMass T w j e := by
  have m := v.trans (sync_abs h e)
  have z : 0 < W := zero_lt_one.trans_le o
  have c : 4*(j:ℝ) ≤ t^2*T.card := by
    linarith only [u,mul_le_mul_of_nonneg_right o (Nat.cast_nonneg (α := ℝ) j),
      Nat.cast_nonneg (α := ℝ) j]
  have y : t^2 ≤ 1 := by nlinarith
  have s : j ≤ T.card := by
    have i := mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) T.card)
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) j] : (j:ℝ) ≤ T.card)
  let b := ⌈12*W/t^2⌉₊
  have bp : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have bl : 12*W ≤ b*t^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have bh : b*t^2 ≤ 16*W := by
    have z' := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*W/t^2))
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at z'
    unfold b
    linarith only [z',y,o]
  have enough : 2*b*j ≤ T.card := by
    have v' : 2*(b:ℝ)*j ≤ T.card := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
      linarith only [mul_le_mul_of_nonneg_right bh (Nat.cast_nonneg (α := ℝ) j),u]
    exact_mod_cast v'
  have l : 3*W ≤ (t/2)^2*b := by linarith only [bl]
  apply le_trans _ (biasMass_lower h s p c v)
  calc
    _ ≤ ((t/2)^2*b)^j := pow_le_pow_left₀ (by positivity) l _
    _ = ((t/2)^j)^2 * b^j := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 j]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast choose_lower bp r enough) (by positivity)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def stopLayer (l W : ℝ) := ⌊26*l/W⌋₊

structure BiasRoom (l W : ℝ) (m : ℕ) : Prop where
  high : 100 ≤ l
  wide : 100 ≤ W
  slow : W^2 ≤ l
  tall : 1000 * log l ≤ W
  many : l^2 * W^6 ≤ m

variable {l W t : ℝ} {j m : ℕ}

theorem BiasRoom.lp (u : BiasRoom l W m) : 0 < l := by linarith [u.high]
theorem BiasRoom.wp (u : BiasRoom l W m) : 0 < W := by linarith [u.wide]
theorem BiasRoom.le (u : BiasRoom l W m) : W ≤ l := by nlinarith [u.wide,u.slow]

theorem BiasRoom.layer_le (u : BiasRoom l W m) (c : j ≤ stopLayer l W) :
    (j:ℝ)*W ≤ 26*l := by
  have a := u.lp
  have b := u.wp
  exact (le_div_iff₀ b).mp ((Nat.cast_le.mpr c).trans (Nat.floor_le (by positivity)))

theorem BiasRoom.stop_le (u : BiasRoom l W m) : (stopLayer l W:ℝ) ≤ l := by
  have h := mul_le_mul_of_nonneg_left u.wide (Nat.cast_nonneg (α := ℝ) (stopLayer l W))
  linarith only [h,u.layer_le le_rfl,u.high]

theorem BiasRoom.enough (u : BiasRoom l W m) : stopLayer l W ≤ m := by
  have v : 1 ≤ W^6 := one_le_pow₀ (by linarith [u.wide])
  have t := mul_le_mul_of_nonneg_left v (sq_nonneg l)
  exact_mod_cast (show (stopLayer l W:ℝ) ≤ m by nlinarith [u.high,u.stop_le,u.many])

theorem BiasRoom.order (u : BiasRoom l W m) (p : 1 ≤ l*t*W) (s : t*W ≤ 1) :
    ∃ j : ℕ, 0 < j ∧ j ≤ stopLayer l W ∧ 32*W*j ≤ t^2*m ∧
      exp (24*l*t) * l^20 ≤ (3*W)^j := by
  let j := ⌈24*l*t+W⌉₊
  have a := u.lp
  have b := u.wp
  have n : 0 < t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a.le h) b.le
    linarith
  have c : 24*l*t+W ≤ j := Nat.le_ceil _
  have r : (j:ℝ) ≤ 24*l*t+2*W := by
    linarith only [u.wide,show (j:ℝ) < 24*l*t+W+1 from Nat.ceil_lt_add_one (by positivity)]
  refine ⟨j,Nat.ceil_pos.mpr (by positivity),Nat.le_floor ?_,?_,?_⟩
  · rw [le_div_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_right r b.le,u.slow,mul_le_mul_of_nonneg_left s a.le]
  · have base : l*t ≤ l*t*W^2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by linarith [u.wide] : 1 ≤ W) (n := 2)) (by positivity : 0 ≤ l*t)
    have v : W ≤ l*t*W^2 := by linarith only [mul_le_mul_of_nonneg_right p b.le]
    have low : (j:ℝ) ≤ 26 * (l*t*W^2) := by linarith only [base,v,r]
    have g : 832 ≤ l*t*W^3 := by
      have i : 10000 ≤ W^2 := by nlinarith [u.wide]
      linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg W),i]
    linarith only [mul_le_mul_of_nonneg_left low b.le,
      mul_le_mul_of_nonneg_right g (show 0 ≤ l*t*W^3 by positivity),
      mul_le_mul_of_nonneg_left u.many (sq_nonneg t)]
  · have a' : exp (24*l*t) ≤ (3:ℝ)^j := calc
      _ ≤ exp (j:ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = (exp 1)^j := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    have b' : l^20 ≤ W^j := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      have v : 1 ≤ log W := (Real.le_log_iff_exp_le b).mpr (by linarith [u.wide,exp_one_lt_d9])
      push_cast
      linarith only [u.tall,c,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) j),
        u.wp,show 0 < l*t by positivity]
    rw [mul_pow]
    exact mul_le_mul a' b' (by positivity) (by positivity)

theorem BiasRoom.within {X y : ℕ} (u : BiasRoom (L X) W m) (p : 2 ≤ X) (b : 1 ≤ y)
    (v : (y:ℝ) ≤ L X^4) (i : j ≤ stopLayer (L X) W) : y^(3*j) ≤ X^2 := by
  have a := u.lp
  have w := u.wp
  have z := Real.log_le_log (show (0:ℝ) < y by positivity) v
  rw [Real.log_pow] at z
  have x : 0 < X := by omega
  suffices t : (y:ℝ)^(3*j) ≤ (X:ℝ)^2 by exact_mod_cast t
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,show log X = L X from rfl]
  push_cast at z ⊢
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left u.tall (Nat.cast_nonneg (α := ℝ) j),u.layer_le i,a]

def biasCost (l W t : ℝ) := if |t| *W ≤ 1 then exp (24*l*|t|)-1 else 0

theorem biasCost_nonneg (p : 0 ≤ l) (W t : ℝ) : 0 ≤ biasCost l W t := by
  unfold biasCost
  split
  · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  · exact le_rfl

theorem BiasRoom.small (u : BiasRoom l W m) (a : l*|t| *W ≤ 1) :
    exp (24*l*|t|)-1 ≤ 72/W := by
  let r := 24*l*|t|
  have b := u.wp
  have c : 0 ≤ r := by have := u.lp; unfold r; positivity
  have h : r*W ≤ 24 := by unfold r;linarith
  have i : exp r ≤ 3 := (Real.exp_le_exp.mpr (show r ≤ 1 by nlinarith [u.wide])).trans
    (by linarith [exp_one_lt_d9])
  have z := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) (exp_pos r).le
  rw [← exp_add,neg_add_cancel,exp_zero] at z
  have y : exp r - 1 ≤ 3*r := by linarith only [z,mul_le_mul_of_nonneg_right i c]
  exact y.trans ((le_div_iff₀ b).mpr (by linarith))

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X y k : ℕ} {T : Finset ℕ} {w : Pattern} {e : Edge} {l W : ℝ}

theorem BiasRoom.pointwise (u : BiasRoom l W T.card) (h : signedOn T w) (e : Edge) :
    biasCost l W (sync T w e) ≤ 72/W +
      (∑ j ∈ range (stopLayer l W + 1), biasMass T w j e) / l^20 := by
  have a := u.lp
  have b := u.wp
  have z : 0 ≤ (∑ j ∈ range (stopLayer l W + 1), biasMass T w j e) / l^20 :=
    div_nonneg (sum_nonneg fun j _ => biasMass_nonneg _ _ _ _) (by positivity)
  unfold biasCost
  split
  · rename_i r
    rcases le_total (l*|sync T w e| *W) 1 with i|i
    · exact (u.small i).trans (le_add_of_nonneg_right z)
    obtain ⟨j,t,v,m,n⟩ := u.order i r
    have g : 0 < |sync T w e| := by
      by_contra! c
      linarith only [i,mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a.le c) b.le]
    have s := biasMass_exp h t (by linarith [u.wide] : 1 ≤ W) g m le_rfl
    refine (sub_le_self _ zero_le_one).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    apply (le_div_iff₀ (by positivity)).mpr
    exact (n.trans s).trans (single_le_sum (f := fun j => biasMass T w j e)
      (fun _ _ => biasMass_nonneg _ _ _ _) (mem_range.mpr (Nat.lt_succ_of_le v)))
  · exact add_nonneg (by positivity) z

theorem BiasRoom.expense {x n t : ℝ} {m : ℕ} (u : BiasRoom l W m)
    (p : 0 ≤ x) (q : 0 ≤ t) (a : x ≤ 8*n*l) (r : t ≤ l^4) :
    ((stopLayer l W:ℝ)+1) * (68*t*x^2) / l^20 ≤ n^2/W := by
  have s := u.lp
  have w := u.wp
  rw [div_le_div_iff₀ (by positivity) w]
  have b : (stopLayer l W:ℝ)+1 ≤ 2*l := by linarith [u.stop_le,u.high]
  have m : 8704 ≤ l^12 := by
    have g : (100:ℝ)^12 ≤ l^12 := pow_le_pow_left₀ (by norm_num) u.high _
    linarith
  calc
    _ ≤ (2*l)*(68*l^4*(8*n*l)^2)*l := by
      have := u.le
      gcongr
    _ = 8704 * (n^2*l^8) := by ring
    _ ≤ l^12 * (n^2*l^8) := mul_le_mul_of_nonneg_right m (by positivity)
    _ = _ := by ring

theorem moderate_sum (x : 2 ≤ X) (o : Valid X k) (s : T ⊆ testPrimes k 8)
    (a : PrimePool y T) (p : 1 ≤ y) (v : (y:ℝ) ≤ L X^4) (g : (X:ℝ) ≤ 8*size X*L X)
    (u : BiasRoom (L X) W T.card) (h : signedOn T w) :
    (∑ e ∈ links (primes X), biasCost (L X) W (sync T w e)) ≤ 73*(size X:ℝ)^2/W := by
  have b := u.wp
  have c := u.lp
  let J := range (stopLayer (L X) W + 1)
  have t : (∑ j ∈ J, ∑ e ∈ links (primes X), biasMass T w j e) ≤
      ((stopLayer (L X) W:ℝ)+1) * (68*y*(X:ℝ)^2) := by
    apply le_trans (b := ∑ _j ∈ J, 68*y*(X:ℝ)^2)
    · refine sum_le_sum fun j i => ?_
      have d := Nat.le_of_lt_succ (mem_range.mp i)
      rw [biasMass_sum]
      exact low_layer x o s a p (u.within x p v d) (d.trans u.enough) h
    · rw [sum_const,nsmul_eq_mul,show J.card = _ from card_range _,Nat.cast_add,Nat.cast_one]
  apply (sum_le_sum fun e _ => u.pointwise h e).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,sum_comm]
  have m : ((links (primes X)).card:ℝ) ≤ (size X:ℝ)^2 := by exact_mod_cast links_le (primes X)
  have f := (div_le_div_of_nonneg_right t (pow_nonneg c.le _)).trans
    (u.expense (Nat.cast_nonneg _) (Nat.cast_nonneg _) g v)
  apply (add_le_add (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ 72/W)) f).trans
  exact le_of_eq (by ring)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def rareLinks (P T : Finset ℕ) (W : ℝ) (w : Pattern) :=
  (links P).filter fun e => 1 < |sync T w e| *W

variable {X j y : ℕ} {P T : Finset ℕ} {w : Pattern} {W b : ℝ}

theorem rare_count (h : signedOn T w) (p : 0 < W) (u : j ≤ T.card)
    (v : 4*(j:ℝ)*W^2 ≤ T.card) :
    (rareLinks P T W w).card * (T.card.choose j:ℝ) ≤
      (2*W)^(2*j) * (probeMass P T w j * T.card.choose j) := by
  let A := rareLinks P T W w
  have t (e : Edge) (i : e ∈ A) :
      (T.card.choose j:ℝ) ≤ (2*W)^(2*j) * biasMass T w j e := by
    have z : 1/W ≤ |sync T w e| := (div_le_iff₀ p).mpr (mem_filter.mp i).2.le
    have l : 4*(j:ℝ) ≤ (1/W)^2*T.card := by
      rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      exact v
    have s := biasMass_lower h u (by positivity : 0 < 1/W) l z
    apply le_trans _ (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (2*W)^(2*j)))
    rw [← mul_assoc,mul_comm 2 j,pow_mul,← mul_pow,← mul_pow,
      show 2*W*(1/W/2) = 1 by field_simp,one_pow,one_pow,one_mul]
  rw [← biasMass_sum,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum t).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => biasMass_nonneg _ _ _ _)) (by positivity)

theorem direction_loss (x : 0 < X) (p : 0 < W) (z : 0 < b)
    (u : (j:ℝ)*F X ≤ 2*L X) (v : log (2*W) ≤ 2*b*F X) :
    (2*W)^(2*j) ≤ (X:ℝ)^(8*b) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,Real.log_rpow (by positivity),show log X = L X from rfl]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left u z.le]

theorem rare_power (p : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ {T : Finset ℕ} {w : Pattern} {y j : ℕ} {W : ℝ},
      PrimePool y T → y ≤ X → y^j ≤ X^2 → j ≤ T.card → signedOn T w →
      (X:ℝ)^(1+64*b) ≤ T.card.choose j → 0 < W → 4*(j:ℝ)*W^2 ≤ T.card →
      (j:ℝ)*F X ≤ 2*L X → log (2*W) ≤ 2*b*F X →
      ((rareLinks (primes X) T W w).card:ℝ) ≤ (X:ℝ)^(1-b) := by
  obtain ⟨C,c,h⟩ := high_layer p
  have r := (tendsto_rpow_atTop (show 0 < 54*b by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [good_logs,r.eventually (eventually_ge_atTop C)] with X g a
  intro T w y j W t e u i f m z s l q
  have n : 0 < X := by linarith [g.1]
  have cp := direction_loss n z p l q
  have y' := h g.1 t e u i f
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)^(1+64*b))
  calc
    _ ≤ (rareLinks (primes X) T W w).card * (T.card.choose j:ℝ) :=
      mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)
    _ ≤ _ := rare_count f z i s
    _ ≤ (2*W)^(2*j) * (C * (X:ℝ)^(2+b)) := mul_le_mul_of_nonneg_left y' (by positivity)
    _ ≤ (X:ℝ)^(8*b) * ((X:ℝ)^(54*b) * (X:ℝ)^(2+b)) := by
      change C ≤ (X:ℝ)^(54*b) at a
      gcongr
    _ = _ := by
      have hp : (0:ℝ) < X := by positivity
      rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
      congr 1
      ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def columnPower (η : ℝ) := extraPower η / 64

def FullPool (η : ℝ) (X : ℕ) (T : Finset ℕ) :=
  SuperSquare η X T.card ∧ ∃ k y : ℕ, Valid X k ∧ T ⊆ testPrimes k 8 ∧
    PrimePool y T ∧ 1 ≤ y ∧ log y ≤ slope η * F X

variable {η : ℝ} {T : Finset ℕ} {X y j : ℕ}

theorem columnPower_pos (a : 0 < η) : 0 < columnPower η := by
  unfold columnPower
  exact div_pos (extraPower_pos a) (by norm_num)

theorem columnPower_small (a : 0 < η) : 64 * columnPower η ≤ η := by
  unfold columnPower extraPower slope
  rw [mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)]
  exact div_le_self a.le (by linarith)

theorem pool_order (a : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ m y : ℕ, SuperSquare η X m → 1 ≤ y → log y ≤ slope η * F X →
      ∃ j : ℕ, y ≤ X ∧ y^j ≤ X^2 ∧ j ≤ m ∧ (j:ℝ)*F X ≤ 2*L X ∧
        (X:ℝ)^(1 + 64*columnPower η) ≤ m.choose j := by
  filter_upwards [slope_room a] with X g
  intro m y w v r
  obtain ⟨x,l,b,c,u⟩ := g
  obtain ⟨h,z,i,d,f,t,hh,e,s⟩ := slope_base a l b
  let Y := max z y
  have py : 7 ≤ Y := d.trans (le_max_left _ _)
  have yp : 0 < Y := by omega
  have f' : 16*h*log X ≤ Y := f.trans (Nat.cast_le.mpr (le_max_left _ _))
  have low : F X ≤ log Y := e.trans
    (log_le_log (by positivity) (Nat.cast_le.mpr (le_max_left _ _)))
  have up : log Y ≤ slope η*F X := by
    unfold Y
    rcases max_choice z y with i|i
    · rw [i];exact s
    · rw [i];exact r
  have xp : 0 < X := by omega
  have yx : Y ≤ X := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp (up.trans c)
  let j := Nat.log Y (X^2)
  have jp : 0 < j := Nat.le_log_of_pow_le (by omega) (by rw [pow_one];nlinarith)
  have un : Y^j ≤ X^2 := Nat.pow_log_le_self _ (by positivity)
  have lo := log_le_log (by positivity : 0 < (Y:ℝ)^j)
    (by exact_mod_cast un : (Y:ℝ)^j ≤ (X:ℝ)^2)
  have hi := log_lt_log (by positivity : 0 < (X:ℝ)^2)
    (by exact_mod_cast (show X^2 < Y^(j+1) from Nat.lt_pow_succ_log_self (by omega) _)
      : (X:ℝ)^2 < (Y:ℝ)^(j+1))
  rw [log_pow,log_pow] at lo hi
  push_cast at lo hi
  have p : 0 < F X := log_pos (by unfold L;linarith)
  have z' := (slope_count l p i py f' t low (up.trans c) lo w).2
  refine ⟨j,(le_max_right _ _).trans yx,(Nat.pow_le_pow_left (le_max_right _ _) j).trans un,
    ?_,(mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans lo,?_⟩
  · exact (Nat.le_mul_of_pos_left j (show 0 < 2*h by omega)).trans (by omega)
  rw [show 64*columnPower η = extraPower η by unfold columnPower;ring]
  exact (slope_volume a x i u hh up hi.le).trans
    (by exact_mod_cast choose_lower i jp (show 2*h*j ≤ m by omega))

theorem size_of_saving {b : ℝ} (p : 0 < b) :
    ∀ᶠ X : ℕ in atTop, 1000*F X ≤ saving b X := by
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℕ) p).bound
    (by norm_num : (0:ℝ) < 1/1000)
  filter_upwards [good_logs,L_top.eventually h] with X g v
  have l := g.2.1
  have f : 0 < log (L X) := g.2.2
  rw [Real.rpow_natCast,pow_one,Real.norm_of_nonneg f.le,Real.norm_of_nonneg
    (Real.rpow_pos_of_pos l _).le] at v
  rw [saving_log l]
  unfold F
  linarith

theorem pool_room (a : 0 < η) (t : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, SuperSquare η X m →
      BiasRoom (L X) (saving (columnPower η) X) m := by
  let b := columnPower η
  have p : 0 < b := columnPower_pos a
  have q : 64*b ≤ η := columnPower_small a
  filter_upwards [good_logs,size_of_saving p,(saving_large p).eventually (eventually_ge_atTop 100),
    L_top.eventually (eventually_ge_atTop 100)] with X g u v z
  intro m h
  have l : 1 ≤ L X := by linarith
  have w : 0 < saving b X := exp_pos _
  have f : F X ≤ saving b X := by linarith [g.2.2]
  refine ⟨z,v,?_,u,?_⟩
  · rw [saving_log g.2.1,← Real.rpow_mul_natCast g.2.1.le]
    apply Real.rpow_le_self_of_one_le l
    push_cast
    change b*2 ≤ 1
    linarith
  · apply le_of_mul_le_mul_right _ g.2.2
    calc
      _ ≤ L X^2 * saving b X^6 * saving b X :=
        mul_le_mul_of_nonneg_left f (by positivity)
      _ = L X^(2+b*7) := by
        rw [mul_assoc,← pow_succ,saving_log g.2.1,← Real.rpow_mul_natCast g.2.1.le,
          Real.rpow_add g.2.1,Real.rpow_two]
        norm_num
      _ ≤ L X^(2+η) := Real.rpow_le_rpow_of_exponent_le l (by linarith)
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans h

theorem pool_y (a : 0 < F X) (p : 0 < L X) (v : 1 ≤ y) (t : η ≤ 1)
    (h : log y ≤ slope η * F X) : (y:ℝ) ≤ L X^4 := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,show log (L X) = F X from rfl]
  exact h.trans (mul_le_mul_of_nonneg_right (by unfold slope;push_cast;linarith) a.le)

theorem BiasRoom.detection {l W : ℝ} {m : ℕ} (u : BiasRoom l W m) (j : ℕ)
    (r : (j:ℝ) ≤ 2*l) : 4*(j:ℝ)*W^2 ≤ m := by
  have p := u.lp
  have a : 1 ≤ W^4 := one_le_pow₀ (by linarith [u.wide])
  calc
    _ ≤ l^2*W^2 := mul_le_mul_of_nonneg_right (by nlinarith [u.high]) (sq_nonneg _)
    _ ≤ l^2 * W^2 * W^4 := le_mul_of_one_le_right (by positivity) a
    _ = l^2 * W^6 := by ring
    _ ≤ _ := u.many

end
end GoldbachResearchTail.PF06.Balance
