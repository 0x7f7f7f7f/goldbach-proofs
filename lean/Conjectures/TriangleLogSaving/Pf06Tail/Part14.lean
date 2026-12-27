import Conjectures.TriangleLogSaving.Pf06Tail.Part13
import Conjectures.TriangleLogSaving.Pf06Tail.Part03
import Conjectures.TriangleLogSaving.Pf06Tail.Part04

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def centered (p x : ℕ) := (p:ℝ)⁻¹ - hit p x
def wave (U : Finset ℕ) (x : ℕ) := ∏ p ∈ U, centered p x
def weight (z x : ℕ) := (∑ U ∈ divisors z, wave U x)^2
def major (z : ℕ) (S : Finset ℕ) (x : ℕ) := weight z x * clean S x

variable {p q z : ℕ} {S U V : Finset ℕ}

theorem wave_at_prime (a : U ∈ divisors z) (h : q.Prime) (b : z < q) :
    wave U q = (PF.modP U:ℝ)⁻¹ := by
  rw [wave,PF.modP,Nat.cast_prod,← prod_inv_distrib]
  apply prod_congr rfl
  intro p e
  have m := Nat.mem_primesLE.mp ((div_mem.mp a).1 e)
  have u : ¬ p ∣ q := (Nat.prime_dvd_prime_iff_eq m.2 h).not.mpr (m.1.trans_lt b).ne
  simp [centered,hit,u]

theorem major_prime (h : q.Prime) (b : z < q) (s : ∀ p ∈ S, p.Prime ∧ p < q) :
    major z S q = mass z ^ 2 := by
  have u (p : ℕ) (e : p ∈ S) : ¬p ∣ q :=
    (Nat.prime_dvd_prime_iff_eq (s p e).1 h).not.mpr (s p e).2.ne
  rw [major,clean,ite_eq_left u,mul_one,weight,mass]
  exact congrArg (fun a : ℝ => a^2) (sum_congr rfl fun _ a => wave_at_prime a h b)

theorem major_bounds (z : ℕ) (S : Finset ℕ) (x : ℕ) :
    0 ≤ major z S x ∧ major z S x ≤ weight z x := by
  have a : 0 ≤ weight z x := sq_nonneg _
  rcases clean_cases S x with e|e <;> simp [major,e,a]

theorem hit_sum (h : 0 < p) : ∑ x ∈ range p, hit p x = 1 := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h)]
  · simp [hit]
  intro x a b
  have u : ¬p ∣ x := fun w => (mem_range.mp a).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero b) w)
  simp [hit,u]

theorem center_sum (h : 0 < p) : ∑ x ∈ range p, centered p x = 0 := by
  simp only [centered,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,hit_sum h,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne' : (p:ℝ) ≠ 0),sub_self]

theorem center_square (h : 0 < p) :
    ∑ x ∈ range p, centered p x * centered p x = 1 - (p:ℝ)⁻¹ := by
  have t (x : ℕ) : centered p x * centered p x =
      (p:ℝ)⁻¹ * (p:ℝ)⁻¹ + (1-2*(p:ℝ)⁻¹)*hit p x := by
    rcases hit_cases p x with e|e <;> rw [centered,e] <;> ring
  simp only [t,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,hit_sum h]
  field_simp
  ring

theorem center_abs (h : 0 < p) (x : ℕ) : |centered p x| ≤ 1 := by
  have a : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p from h))
  have b : 0 ≤ (p:ℝ)⁻¹ := by positivity
  rw [centered,abs_le]
  rcases hit_cases p x with e|e <;> constructor <;> linarith

theorem center_period (p x : ℕ) : centered p (x+p) = centered p x := by
  simp [centered,hit]

theorem wave_abs (h : ∀ p ∈ U, p.Prime) (x : ℕ) : |wave U x| ≤ 1 := by
  rw [wave,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p e => center_abs (h p e).pos x)

theorem wave_repeat (h : ∀ p ∈ U, p ∣ q) : Function.Periodic (wave U) q := by
  intro x
  exact prod_congr rfl fun p e => by simp [centered,hit,Nat.dvd_add_left (h p e)]

def link (U V : Finset ℕ) (p x : ℕ) :=
  centered p x * (if p ∈ U ∩ V then centered p x else 1)

theorem link_prod (U V : Finset ℕ) (x : ℕ) :
    wave U x * wave V x = ∏ p ∈ U ∪ V, link U V p x := by
  rw [wave,wave,← prod_union_inter]
  simp only [link,prod_mul_distrib,← prod_filter]
  rw [show (U ∪ V).filter (fun p => p ∈ U ∩ V) = U ∩ V from
    filter_mem_eq_inter.trans (inter_eq_right.mpr (inter_subset_left.trans subset_union_left))]

theorem link_orthogonal (h : ∀ p ∈ U ∪ V, p.Prime) :
    ∑ x ∈ range (PF.modP (U ∪ V)), wave U x * wave V x ≤ if U = V then 1 else 0 := by
  simp_rw [link_prod U V]
  rw [PF.crt_sum (U ∪ V) h (link U V) (by intros;simp only [link,center_period])]
  by_cases a : U = V
  · subst V
    rw [ite_eq_left rfl]
    have t (p : ℕ) (e : p ∈ U ∪ U) : ∑ x ∈ range p, link U U p x = 1 - (p:ℝ)⁻¹ := by
      have y : p ∈ U ∩ U := by simpa using e
      simpa only [link,ite_eq_left y] using center_square (h p e).pos
    apply prod_le_one₀
    · intro p e
      rw [t p e]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (h p e).pos))
    · intro p e
      rw [t p e]
      exact sub_le_self _ (by positivity)
  · have u : ¬ U ∪ V ⊆ U ∩ V := by
      intro b
      exact a (Subset.antisymm ((subset_union_left.trans b).trans inter_subset_right)
        ((subset_union_right.trans b).trans inter_subset_left))
    obtain ⟨p,e,f⟩ := not_subset.mp u
    have v : (∑ x ∈ range p, link U V p x) = 0 := by
      simpa only [link,ite_eq_right f,mul_one] using center_sum (h p e).pos
    rw [prod_eq_zero e v,ite_eq_right a]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {z l r d : ℕ} {U V : Finset ℕ}

theorem periodic_piece {f : ℕ → ℝ} (pos : 0 < d) (per : Function.Periodic f d)
    (bound : ∀ x, |f x| ≤ 1) {c : ℝ} (cp : 0 ≤ c) (avg : ∑ x ∈ range d, f x ≤ c)
    (l r : ℕ) :
    ∑ x ∈ Ico l r, f x ≤ (↑(r-l:ℕ):ℝ) / d * c + d := by
  let k := (r-l)/d
  have e : ∑ x ∈ range (d*k), f (l+x) = (k:ℝ)*∑ x ∈ range d, f x := by
    have a := sum_range_add f l (d*k)
    rw [Nat.add_comm l (d*k),sum_range_add,PF.sum_period_mul per] at a
    have t (x : ℕ) : f (d*k+x) = f x := by rw [add_comm,mul_comm d k];exact per.nat_mul k x
    simp_rw [t] at a
    linarith
  have g : (k:ℝ) ≤ (↑(r-l:ℕ):ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (r-l) d
  have s := sum_range_add (fun x => f (l+x)) (d*k) ((r-l) % d)
  rw [show d*k + (r-l) % d = r-l from Nat.div_add_mod _ _,e] at s
  rw [sum_Ico_eq_sum_range,s]
  refine add_le_add (mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_right g cp)) ?_
  apply le_trans (sum_le_card_nsmul _ _ 1 fun i _ => (le_abs_self _).trans (bound _))
  rw [card_range,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (Nat.mod_lt _ pos).le

theorem wave_pair (hu : U ∈ divisors z) (hv : V ∈ divisors z) (l r : ℕ) :
    ∑ x ∈ Ico l r, wave U x * wave V x ≤
      (if V = U then (↑(r-l:ℕ):ℝ) * (PF.modP U:ℝ)⁻¹ else 0) + (z:ℝ)^2 := by
  have h (p : ℕ) (e : p ∈ U ∪ V) : p.Prime :=
    (mem_union.mp e).elim (div_prime hu p) (div_prime hv p)
  have a : Function.Periodic (fun x => wave U x * wave V x) (PF.modP (U ∪ V)) := by
    intro x
    have p := wave_repeat (U := U) (q := PF.modP (U ∪ V))
      (fun p e => dvd_prod_of_mem id (mem_union_left V e))
    have q := wave_repeat (U := V) (q := PF.modP (U ∪ V))
      (fun p e => dvd_prod_of_mem id (mem_union_right U e))
    exact congrArg₂ (· * ·) (p x) (q x)
  have b (x : ℕ) : |wave U x * wave V x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (wave_abs (div_prime hv) x)).trans
      (wave_abs (div_prime hu) x)
  obtain ⟨i,j⟩ := union_divisor hu hv
  apply (periodic_piece i a b (by split <;> norm_num) (link_orthogonal h) l r).trans
  refine add_le_add ?_ (by exact_mod_cast j)
  by_cases e : U = V
  · subst V;simp [div_eq_mul_inv]
  simp [e,Ne.symm e]

theorem weight_sum (z l r : ℕ) :
    ∑ x ∈ Ico l r, weight z x ≤ (↑(r-l:ℕ):ℝ) * mass z + (z:ℝ)^4 := by
  have e : ∑ x ∈ Ico l r, weight z x =
      ∑ U ∈ divisors z, ∑ V ∈ divisors z, ∑ x ∈ Ico l r, wave U x * wave V x := by
    simp only [weight,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e]
  apply le_trans (sum_le_sum fun _ hu => sum_le_sum fun _ hv => wave_pair hu hv l r)
  have a (U : Finset ℕ) (h : U ∈ divisors z) :
      ∑ V ∈ divisors z,
        ((if V = U then (↑(r-l:ℕ):ℝ) * (PF.modP U:ℝ)⁻¹ else 0) + (z:ℝ)^2) =
        (↑(r-l:ℕ):ℝ) * (PF.modP U:ℝ)⁻¹ + (divisors z).card * (z:ℝ)^2 := by
    simp [sum_add_distrib,h]
  rw [sum_congr rfl a,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have v : ((divisors z).card:ℝ) ≤ z := by exact_mod_cast div_count z
  exact (mul_le_mul v (mul_le_mul_of_nonneg_right v (sq_nonneg (z:ℝ)))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem major_sum (z : ℕ) (S : Finset ℕ) (l r : ℕ) :
    ∑ x ∈ Ico l r, major z S x ≤ (↑(r-l:ℕ):ℝ) * mass z + (z:ℝ)^4 :=
  (sum_le_sum fun x _ => (major_bounds z S x).2).trans (weight_sum _ _ _)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def lambda (z : ℕ) (V : Finset ℕ) :=
  ∑ U ∈ (divisors z).filter (V ⊆ ·), (-1:ℝ)^V.card * (PF.modP (U \ V):ℝ)⁻¹

variable {U V : Finset ℕ} {z x : ℕ}

theorem lambda_bound (z : ℕ) (V : Finset ℕ) : |lambda z V| ≤ mass z := by
  let A := (divisors z).filter (V ⊆ ·)
  let t := fun U : Finset ℕ => U \ V
  have a : Set.InjOn t (A : Set (Finset ℕ)) := by
    intro u hu v hv e
    have p := sdiff_union_of_subset (mem_filter.mp (show u ∈ A from hu)).2
    have q := sdiff_union_of_subset (mem_filter.mp (show v ∈ A from hv)).2
    exact p.symm.trans ((congrArg (· ∪ V) e).trans q)
  have b : A.image t ⊆ divisors z := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact div_subset (mem_filter.mp hv).1 sdiff_subset
  unfold lambda
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_inv,Nat.abs_cast]
  change (∑ u ∈ A, (PF.modP (t u):ℝ)⁻¹) ≤ _
  rw [← sum_image (f := fun U => (PF.modP U:ℝ)⁻¹) a]
  exact sum_le_sum_of_subset_of_nonneg b fun _ _ _ => by positivity

theorem wave_expand (a : U ∈ divisors z) (x : ℕ) :
    wave U x =
      ∑ V ∈ divisors z,
        (if V ⊆ U then (-1:ℝ)^V.card * (PF.modP (U \ V):ℝ)⁻¹ else 0) * hit (PF.modP V) x := by
  have e : wave U x = ∏ p ∈ U, ((-1:ℝ)*hit p x + (p:ℝ)⁻¹) := by
    refine prod_congr rfl fun p _ => ?_
    unfold centered
    ring
  rw [e,prod_add]
  simp only [ite_mul,zero_mul,← sum_filter]
  have s : (divisors z).filter (· ⊆ U) = U.powerset := by
    ext v
    simp only [mem_filter,mem_powerset]
    exact ⟨fun b => b.2,fun b => ⟨div_subset a b,b⟩⟩
  rw [s]
  refine sum_congr rfl fun V v => ?_
  rw [prod_mul_distrib,prod_const,prod_hit (div_prime (div_subset a (mem_powerset.mp v))),
    prod_inv_distrib,← Nat.cast_prod]
  unfold PF.modP
  ring

theorem lambda_expand (z x : ℕ) :
    ∑ U ∈ divisors z, wave U x =
      ∑ V ∈ divisors z, lambda z V * hit (PF.modP V) x := by
  rw [sum_congr rfl (fun _ h => wave_expand h x),sum_comm]
  exact sum_congr rfl fun V _ => by rw [← sum_mul,lambda,sum_filter]

theorem square_expand (z x : ℕ) :
    weight z x = ∑ U ∈ divisors z, ∑ V ∈ divisors z,
      (lambda z U * lambda z V) * hit (PF.modP (U ∪ V)) x := by
  rw [weight,lambda_expand,sq,sum_mul]
  refine sum_congr rfl fun U hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun V hv => ?_
  have h (p : ℕ) (e : p ∈ U ∪ V) := (mem_union.mp e).elim (div_prime hu p) (div_prime hv p)
  rw [← union_hit h]
  ring

theorem sieve_transform (z : ℕ) (S T A : Finset ℕ) :
    ∑ x ∈ A, major z S x * signAt T x =
      ∑ U ∈ divisors z, ∑ V ∈ divisors z, lambda z U * lambda z V *
        ∑ x ∈ A, hit (PF.modP (U ∪ V)) x * clean S x * signAt T x := by
  simp only [major,square_expand,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun V _ => sum_congr rfl fun x _ => ?_
  ring

theorem sieve_error (z : ℕ) (S T A : Finset ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ z^2 →
      |∑ x ∈ A, hit d x * clean S x * signAt T x| ≤ B/d) :
    |∑ x ∈ A, major z S x * signAt T x| ≤ B * (mass z)^5 := by
  rw [sieve_transform]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (pair_mass z)
    (mul_nonneg hb (sq_nonneg (mass z)))) (by apply le_of_eq;ring))
  rw [mul_sum]
  refine sum_le_sum fun U a => ?_
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun V b => ?_
  rw [abs_mul,abs_mul]
  obtain ⟨u,v⟩ := union_divisor a b
  apply le_trans (mul_le_mul (mul_le_mul (lambda_bound z U) (lambda_bound z V)
    (abs_nonneg _) (mass_nonneg z)) (h _ u v) (abs_nonneg _)
    (mul_nonneg (mass_nonneg _) (mass_nonneg _)))
  exact le_of_eq (by ring)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def level (b : ℝ) (X : ℕ) := ⌊exp (b*L X)⌋₊
def base (X : ℕ) := (size X:ℝ) / L X
def tiny (γ : ℝ) (X : ℕ) := exp (-(saving γ X)/4)

structure Scale (b γ τ : ℝ) (X : ℕ) : Prop where
  large : 2 ≤ X
  pos : 0 < L X
  cap : 0 < size X
  slope : 0 < b
  width : (↑((level b X)^2:ℕ):ℝ) ≤ (X:ℝ)^τ
  below : level b X ≤ X
  residue : (level b X:ℝ)^4 ≤ base X
  one : 1 ≤ mass (level b X)
  gain : b * L X ≤ 2 * mass (level b X)
  error : X * exp (-((log X)^γ)/2) * (mass (level b X))^5 ≤ base X * tiny γ X

variable {b γ τ : ℝ} {X : ℕ}

theorem size_economy : ∀ᶠ X : ℕ in atTop,
    1 ≤ L X ∧ 0 < size X ∧ exp (L X/2) ≤ base X ∧ (X:ℝ) ≤ base X * (8*(L X)^2) := by
  have v := ((L_top.const_div_atTop (log 8)).add (F_small.const_mul 2))
  rw [mul_zero,zero_add] at v
  filter_upwards [eventually_size,good_logs,v.eventually (gt_mem_nhds
    (show (0:ℝ)<1/2 by norm_num))] with X h q z
  have x : 0 < X := by linarith [q.1]
  have l := q.2.1
  have a : 0 < (size X:ℝ) := by linarith [h.2.1,h.2.2.2]
  have d : (X:ℝ) ≤ base X * (8*(L X)^2) := by
    rw [base,show (size X:ℝ)/L X*(8*(L X)^2) = 8 * size X * L X by field_simp]
    exact h.2.2.1
  have e : exp (L X/2) * (8*(L X)^2) ≤ X := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_mul (by norm_num) (by positivity),log_pow,
      show log X = L X from rfl,show log (L X) = F X from rfl]
    push_cast
    rw [← mul_div_assoc,← add_div,div_lt_iff₀ l] at z
    linarith
  exact ⟨by change 1 ≤ log X;linarith [h.2.1],Nat.cast_pos.mp a,
    le_of_mul_le_mul_right (e.trans d) (by positivity),d⟩

theorem noise_economy (g : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, exp (-(saving γ X)/2) * (8*(L X)^2) * (2*L X)^5 ≤ tiny γ X := by
  have a := ((saving_large g).const_div_atTop (log 8+5*log 2)).add ((decay g).const_mul 7)
  rw [mul_zero,zero_add] at a
  filter_upwards [good_logs,a.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))]
    with X h z
  have l := h.2.1
  have v : 0 < saving γ X := exp_pos _
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ v] at z
  rw [tiny,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_mul (by norm_num) (by positivity),log_pow,log_pow,
    log_mul (by norm_num) l.ne',log_exp,show log (L X) = F X from rfl]
  push_cast
  linarith

theorem scale_exists (t : 0 < τ) (g : 0 < γ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, Scale b γ τ X := by
  let b := min (τ/2) (1/8)
  have p : 0 < b := by unfold b; positivity
  have u : b ≤ τ/2 := min_le_left _ _
  have j : b ≤ 1/8 := min_le_right _ _
  refine ⟨b,p,?_⟩
  filter_upwards [good_logs,size_economy,noise_economy g,
    (L_top.const_mul_atTop p).eventually (eventually_ge_atTop 2)] with X h a e f
  have l := h.2.1
  have x : 0 < X := by linarith [h.1]
  have y : (level b X:ℝ) ≤ exp (b*L X) := Nat.floor_le (exp_pos _).le
  have d : (level b X:ℝ) ≤ X := y.trans
    ((exp_le_exp.mpr (by nlinarith : b*L X ≤ L X)).trans (exp_log (by positivity)).le)
  have c : b*L X ≤ 2*mass (level b X) :=
    ((le_log_iff_exp_le (by positivity : 0 < (level b X:ℝ)+1)).mpr
      (Nat.lt_floor_add_one _).le).trans (mass_lower _)
  change 2 ≤ b*L X at f
  have o : 1 ≤ mass (level b X) := by linarith
  have m : mass (level b X) ≤ 2*L X := by
    have i : 0 < (level b X:ℝ) := by
      by_contra! r
      have q := (Nat.lt_floor_add_one (exp (b*L X)))
      change exp _ < (level b X:ℝ)+1 at q
      linarith [Real.add_one_le_exp (b*L X)]
    have v : log (level b X) ≤ L X := log_le_log i d
    linarith [mass_upper (level b X),a.1]
  refine ⟨h.1,l,a.2.1,p,?_,by exact_mod_cast d,?_,o,c,?_⟩
  · rw [Nat.cast_pow,Real.rpow_def_of_pos (by positivity),show log X = L X from rfl]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) y 2).trans
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  · refine le_trans ?_ a.2.2.1
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) y 4).trans
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  · have q : 0 ≤ base X := by unfold base;positivity
    rw [show log X = L X from rfl,rpow_def_of_pos l,mul_comm _ γ]
    change (X:ℝ) * exp (-saving γ X/2) * (mass (level b X))^5 ≤ _
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right a.2.2.2 (exp_pos _).le)
      (pow_le_pow_left₀ (mass_nonneg _) m 5) (pow_nonneg (mass_nonneg _) 5) (by positivity))
    exact le_trans (by apply le_of_eq;ring) (mul_le_mul_of_nonneg_left e q)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

structure Control (X k : ℕ) (α γ C : ℝ) (w : ℕ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ w x
  cover : ∀ q ∈ primes X, 1 ≤ w q
  full : ∀ l r : ℕ, ∑ x ∈ Ico l r, w x ≤ C*(↑(r-l:ℕ):ℝ)/L X + base X
  small : ∀ T ⊆ testPrimes k 8, T.Nonempty → (T.card:ℝ) ≤ α*k →
    ∀ l r : ℕ, r ≤ 2*X → |∑ x ∈ Ico l r, w x * signAt T x| ≤ base X * tiny γ X

def normWeight (z k x : ℕ) :=
  if 1 ≤ x then major z (testPrimes k 8) x / mass z ^ 2 else 0

variable {α b γ τ C : ℝ} {X k : ℕ} {w : ℕ → ℝ}

theorem norm_bound (z k x : ℕ) :
    0 ≤ normWeight z k x ∧ normWeight z k x ≤ major z (testPrimes k 8) x / mass z ^ 2 := by
  have a := div_nonneg (major_bounds z (testPrimes k 8) x).1 (sq_nonneg (mass z))
  unfold normWeight
  split <;> simp [a]

theorem Scale.prime (s : Scale b γ τ X) (ok : Valid X k) (q : ℕ) (e : q ∈ primes X) :
    1 ≤ normWeight (level b X) k q := by
  have x := (mem_Ioc.mp (mem_filter.mp e).1).1
  have u (p : ℕ) (a : p ∈ testPrimes k 8) : p.Prime ∧ p < q := by
    obtain ⟨p,_,y⟩ := test_info (dvd_refl _) ok a
    exact ⟨p,y.trans_lt x⟩
  have z : 0 < mass (level b X) := zero_lt_one.trans_le s.one
  rw [normWeight,ite_eq_left (by omega),
    major_prime (mem_filter.mp e).2 (s.below.trans_lt x) u,div_self (by positivity)]

theorem Scale.sum (s : Scale b γ τ X) (k l r : ℕ) :
    ∑ x ∈ Ico l r, normWeight (level b X) k x ≤
      (2/b)*(↑(r-l:ℕ):ℝ)/L X + base X := by
  let z := level b X
  have v := s.slope
  have y := s.pos
  have u : 1 ≤ mass z := s.one
  have t := zero_lt_one.trans_le u
  apply (sum_le_sum fun x _ => (norm_bound z k x).2).trans
  rw [← sum_div]
  apply (div_le_div_of_nonneg_right (major_sum _ _ _ _) (sq_nonneg _)).trans
  rw [add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) y]
    apply le_of_mul_le_mul_left _ v
    simp only [← mul_assoc b, mul_div_cancel₀ _ v.ne']
    linarith only [mul_le_mul_of_nonneg_left s.gain
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (r-l)) t.le)]
  · exact (div_le_self (by positivity) (one_le_pow₀ u)).trans s.residue

theorem norm_on_Ico (z k : ℕ) (T : Finset ℕ) (l r : ℕ) :
    ∑ x ∈ Ico l r, normWeight z k x * signAt T x =
      (∑ x ∈ Ico (max l 1) r, major z (testPrimes k 8) x * signAt T x)/mass z^2 := by
  have u : (Ico l r).filter (fun x => 1 ≤ x) = Ico (max l 1) r := by
    ext x;simp [max_le_iff]
  simp only [normWeight,ite_mul,zero_mul,← sum_filter,u,div_mul_eq_mul_div,sum_div]

theorem prime_majorant (a : 0 < α) (g : 0 < γ) (e : α+γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∃ w, Control X (cols X t) α γ C w := by
  obtain ⟨τ,q,h⟩ := unit_sums a g e
  obtain ⟨b,p,v⟩ := scale_exists q g
  refine ⟨2/b,by positivity,?_⟩
  filter_upwards [h,v,eventually_valid] with X u s ok
  intro t ti tj
  let z := level b X
  let k := cols X t
  refine ⟨normWeight z k,fun x => (norm_bound _ _ x).1,s.prime (ok t tj),s.sum k,?_⟩
  intro T sub ne hT l r hr
  rw [norm_on_Ico,abs_div,abs_of_nonneg (sq_nonneg (mass z))]
  apply le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ s.one))
  have y : 0 ≤ base X * tiny γ X :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) s.pos.le) (exp_pos _).le
  by_cases t' : max l 1 ≤ r
  · have c := u t ti tj T sub ne hT
    refine le_trans (sieve_error z (testPrimes k 8) T (Ico (max l 1) r)
      (show 0 ≤ X * exp (-((log X)^γ)/2) by positivity) ?_) s.error
    intro d i j
    exact c d i ((Nat.cast_le.mpr j).trans s.width) _ _ (le_max_right _ _) t' hr
  rw [Ico_eq_empty_of_le (le_of_not_ge t'),sum_empty,abs_zero]
  exact y

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06
open Finset Real
open scoped symmDiff
noncomputable section

def amp (b : Signs) (H : Finset (Finset ℕ)) (y x : ℕ) : ℝ :=
  ∑ U ∈ H, signal b U x * signal b U y

theorem signal_delta {b : Signs} {T U V : Finset ℕ} (hb : Binary b T)
    (hu : U ⊆ T) (_hv : V ⊆ T) (x : ℕ) :
    signal b U x * signal b V x = signal b (U ∆ V) x := by
  have h : U ∩ V ⊆ U ∪ V := inter_subset_left.trans subset_union_left
  have sd : (U ∪ V) \ (U ∩ V) = U ∆ V := by
    ext p
    simp only [mem_sdiff,mem_union,mem_inter,mem_symmDiff]
    tauto
  have sq : signal b (U ∩ V) x * signal b (U ∩ V) x = 1 := by
    rw [← sq,← sq_abs,signal_abs hb (inter_subset_left.trans hu)]
    norm_num
  have e : signal b (U ∪ V) x = signal b (U ∆ V) x * signal b (U ∩ V) x := by
    rw [← sd]
    exact (prod_sdiff h).symm
  have f : signal b U x * signal b V x = signal b (U ∪ V) x * signal b (U ∩ V) x :=
    prod_union_inter.symm
  rw [f,e,mul_assoc,sq,mul_one]

theorem amp_hit {b : Signs} {T A : Finset ℕ} {H : Finset (Finset ℕ)} {y : ℕ}
    (hb : Binary b T) (sub : ∀ U ∈ H, U ⊆ T)
    (matchRow : ∀ x ∈ A, label b T x = label b T y) {N : ℕ} (ha : A ⊆ range N) :
    (A.card:ℝ) * (H.card:ℝ)^2 ≤ ∑ x ∈ range N, (amp b H y x)^2 := by
  have hit (x : ℕ) (hx : x ∈ A) : amp b H y x = H.card := by
    have e := (label_iff hb x y).mp (matchRow x hx)
    rw [amp,← mul_one (H.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun U hu => ?_
    have g : signal b U x = signal b U y :=
      prod_congr rfl fun p hp => e p (sub U hu hp)
    rw [g,← sq,← sq_abs,signal_abs hb (sub U hu)]
    norm_num
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => by rw [hit x hx]

theorem amp_square {b : Signs} {T : Finset ℕ} {H : Finset (Finset ℕ)}
    (hb : Binary b T) (sub : ∀ U ∈ H, U ⊆ T) (y N : ℕ) :
    ∑ x ∈ range N, (amp b H y x)^2 =
      ∑ U ∈ H, ∑ V ∈ H, (∑ x ∈ range N, signal b (U ∆ V) x) * signal b (U ∆ V) y := by
  simp only [amp,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun V hv => ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← signal_delta hb (sub U hu) (sub V hv),← signal_delta hb (sub U hu) (sub V hv)]
  ring

def inverseProduct (U : Finset ℕ) : ℝ := ∏ p ∈ U, (p:ℝ)⁻¹

theorem inverse_delta {T U : Finset ℕ} {H : Finset (Finset ℕ)}
    (hu : U ⊆ T) (sub : ∀ V ∈ H, V ⊆ T)
    (large : ∀ p ∈ T, T.card ≤ p) :
    ∑ V ∈ H, inverseProduct (U ∆ V) ≤ 3 := by
  have inj : Function.Injective (fun V : Finset ℕ => U ∆ V) :=
    Function.LeftInverse.injective (g := fun V => U ∆ V) (fun V => symmDiff_symmDiff_cancel_left U V)
  have s : H.image (fun V => U ∆ V) ⊆ T.powerset := by
    intro W hw
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hw
    exact mem_powerset.mpr (symmDiff_subset_union.trans (union_subset hu (sub V hv)))
  rw [← sum_image (f := inverseProduct) inj.injOn]
  refine le_trans (sum_le_sum_of_subset_of_nonneg s (fun V _ _ => ?_)) ?_
  · exact prod_nonneg fun _ _ => by positivity
  unfold inverseProduct
  rw [← prod_one_add]
  have h : ∑ p ∈ T, (p:ℝ)⁻¹ ≤ 1 := by
    by_cases he : T.card = 0
    · simp [card_eq_zero.mp he]
    have hp : 0 < (T.card:ℝ) := by positivity
    apply le_trans (b := ∑ _p ∈ T, (T.card:ℝ)⁻¹)
    · refine sum_le_sum fun p h => ?_
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le hp (by exact_mod_cast large p h)
    · rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  calc
    _ ≤ ∏ p ∈ T, exp (p:ℝ)⁻¹ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = exp (∑ p ∈ T, (p:ℝ)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ exp 1 := Real.exp_le_exp.mpr h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem amplifier_bound {b : Signs} {T A : Finset ℕ} {H : Finset (Finset ℕ)} {N y : ℕ}
    (hb : Binary b T) (sub : ∀ U ∈ H, U ⊆ T)
    (large : ∀ p ∈ T, T.card ≤ p) (pos : 0 < H.card) (ha : A ⊆ range N)
    (matchRow : ∀ x ∈ A, label b T x = label b T y)
    {E : ℝ} (small : H.card * E ≤ (N:ℝ))
    (est : ∀ U ∈ H, ∀ V ∈ H,
      |∑ x ∈ range N, signal b (U ∆ V) x| ≤ N * inverseProduct (U ∆ V) + E) :
    (A.card:ℝ) * H.card ≤ 4 * N := by
  have h := amp_hit hb sub matchRow ha
  rw [amp_square hb sub] at h
  have rowBound (U : Finset ℕ) (hu : U ∈ H) :
      (∑ V ∈ H, (∑ x ∈ range N, signal b (U ∆ V) x) * signal b (U ∆ V) y) ≤ 4 * N := by
    apply le_trans (b := ∑ V ∈ H, (N * inverseProduct (U ∆ V) + E))
    · refine sum_le_sum fun V hv => ?_
      apply le_trans (le_abs_self _)
      have ss : U ∆ V ⊆ T := symmDiff_subset_union.trans (union_subset (sub U hu) (sub V hv))
      rw [abs_mul,signal_abs hb ss,mul_one]
      exact est U hu V hv
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (inverse_delta (sub U hu) sub large) (Nat.cast_nonneg N)]
  have w := h.trans (sum_le_sum rowBound)
  rw [sum_const,nsmul_eq_mul] at w
  apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : 0 < (H.card:ℝ))
  linarith

theorem amp_family {T : Finset ℕ} {h r : ℕ} (hp : 0 < h) (hr : 0 < r)
    (hk : 2*h*r ≤ T.card) :
    ∃ H : Finset (Finset ℕ), H.card = h^r ∧ ∀ U ∈ H, U ⊆ T ∧ U.card = r := by
  have p : h^r ≤ (T.powersetCard r).card := by
    rw [card_powersetCard]
    exact choose_lower hp hr hk
  obtain ⟨H,sub,e⟩ := exists_subset_card_eq p
  exact ⟨H,e,fun _ hu => mem_powersetCard.mp (sub hu)⟩

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Masks := Finset (Finset ℕ)
abbrev Coeff := Finset ℕ → ℝ

def read (w : ℕ → ℝ) (A U : Finset ℕ) := ∑ x ∈ A, w x * signAt U x
def test (H : Masks) (c : Coeff) (x y : ℕ) := ∑ U ∈ H, c U * signAt U x * signAt U y
def quadratic (w : ℕ → ℝ) (A : Finset ℕ) (H : Masks) (c : Coeff) :=
  ∑ U ∈ H, ∑ V ∈ H, c U * c V * read w A (U ∆ V)^2

theorem sign_diff (U V : Finset ℕ) (x : ℕ) :
    signAt U x * signAt V x = signAt (U ∆ V) x :=
  signal_delta (shifted_binary _ (U ∪ V)) subset_union_left subset_union_right x

theorem sign_norm (U : Finset ℕ) (x : ℕ) : |signAt U x| = 1 :=
  signal_abs (shifted_binary _ U) (Subset.refl _) x

theorem sums_order {α β : Type} (A : Finset α) (H : Finset β) (f : α → α → β → β → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ U ∈ H, ∑ V ∈ H, f x y U V) =
      ∑ U ∈ H, ∑ V ∈ H, ∑ x ∈ A, ∑ y ∈ A, f x y U V := by
  have e : (∑ x ∈ A ×ˢ A, ∑ y ∈ H ×ˢ H, f x.1 x.2 y.1 y.2) =
      ∑ y ∈ H ×ˢ H, ∑ x ∈ A ×ˢ A, f x.1 x.2 y.1 y.2 := sum_comm
  simpa only [sum_product] using e

theorem quadratic_eq (w : ℕ → ℝ) (A : Finset ℕ) (H : Masks) (c : Coeff) :
    quadratic w A H c = ∑ x ∈ A, ∑ y ∈ A, w x * w y * test H c x y ^ 2 := by
  simp only [quadratic,read,test,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sums_order]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  rw [← sign_diff,← sign_diff]
  ring

theorem test_eq (a : ℕ → ℝ) (B : Finset ℕ) (H : Masks) (c : Coeff) :
    ∑ U ∈ H, c U * read a B U ^ 2 =
      ∑ x ∈ B, ∑ y ∈ B, a x * a y * test H c x y := by
  simp only [read,test,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun U _ => by ring

theorem quadratic_nonneg {w : ℕ → ℝ} {A : Finset ℕ}
    (hw : ∀ x ∈ A, 0 ≤ w x) (H : Masks) (c : Coeff) :
    0 ≤ quadratic w A H c := by
  rw [quadratic_eq]
  exact sum_nonneg fun x hx => sum_nonneg fun y hy =>
    mul_nonneg (mul_nonneg (hw _ hx) (hw _ hy)) (sq_nonneg _)

theorem kernel_le {w : ℕ → ℝ} {A B : Finset ℕ}
    (hw : ∀ x ∈ A, 0 ≤ w x) (sub : B ⊆ A) (hb : ∀ x ∈ B, 1 ≤ w x) (H : Masks) (c : Coeff) :
    ∑ x ∈ B, ∑ y ∈ B, test H c x y ^ 2 ≤ quadratic w A H c := by
  rw [quadratic_eq]
  have h (x y : ℕ) (u : x ∈ A) (v : y ∈ A) :
      0 ≤ w x * w y * test H c x y ^ 2 :=
    mul_nonneg (mul_nonneg (hw _ u) (hw _ v)) (sq_nonneg _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun x e _ =>
    sum_nonneg fun y f => h x y e f)
  refine sum_le_sum fun x e => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun y f _ => h x y (sub e) f)
  exact sum_le_sum fun y f => le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (hb _ e) (hb _ f))

theorem test_cauchy {w : ℕ → ℝ} {A B : Finset ℕ}
    (hw : ∀ x ∈ A, 0 ≤ w x) (sub : B ⊆ A) (hb : ∀ x ∈ B, 1 ≤ w x)
    (a : ℕ → ℝ) (H : Masks) (c : Coeff) :
    (∑ U ∈ H, c U * read a B U ^ 2)^2 ≤ (∑ x ∈ B, a x^2)^2 * quadratic w A H c := by
  have v := sum_mul_sq_le_sq_mul_sq (B ×ˢ B)
    (fun q => a q.1 * a q.2) (fun q => test H c q.1 q.2)
  simp only [sum_product,mul_pow] at v
  rw [test_eq]
  refine v.trans ?_
  apply mul_le_mul _ (kernel_le hw sub hb H c)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [sq,sum_mul_sum]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {H : Masks} {S A : Finset ℕ} {w : ℕ → ℝ} {c : Coeff}

theorem flip_delta (p : ℕ) (U V : Finset ℕ) :
    flip p (U ∆ V) = flip p U * flip p V := by
  simp only [flip,mem_symmDiff]
  by_cases h : p ∈ U <;> by_cases g : p ∈ V <;> norm_num [h,g]

theorem sum_flip {U : Finset ℕ} (s : U ⊆ S) :
    ∑ p ∈ S, flip p U = (S.card:ℝ)-2*U.card := by
  have t : S.filter (· ∈ U) = U := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun a => s a))
  have a (p : ℕ) : flip p U = 1-2*(if p ∈ U then (1:ℝ) else 0) := by
    unfold flip
    split <;> norm_num
  simp only [a,sum_sub_distrib,← mul_sum,sum_boole,t,sum_const,nsmul_eq_mul,mul_one]

theorem plotkin (p : ∀ x ∈ A, 0 ≤ w x) (s : ∀ U ∈ H, U ⊆ S) (c : Coeff) :
    0 ≤ ∑ U ∈ H, ∑ V ∈ H, ((S.card:ℝ)-2*(U ∆ V).card) *
      (c U * c V * read w A (U ∆ V)^2) := by
  have z := sum_nonneg (s := S) fun p' _ =>
    quadratic_nonneg p H (fun U => c U * flip p' U)
  apply le_trans z
  unfold quadratic
  rw [sum_comm]
  refine sum_le_sum fun U hu => ?_
  rw [sum_comm]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_flip (symmDiff_subset_union.trans (union_subset (s U hu) (s V hv))),sum_mul]
  exact sum_le_sum fun a _ => by rw [flip_delta];exact le_of_eq (by ring)

def penalty (α : ℝ) := 2*α/(2*α-1)

theorem penalty_pos {α : ℝ} (h : 1/2 < α) : 0 < penalty α :=
  div_pos (by linarith) (by linarith)

theorem restrict_pairs {k : ℕ} {α : ℝ} (a : 1/2 < α) (i : 0 < k)
    (p : ∀ x ∈ A, 0 ≤ w x) (s : ∀ U ∈ H, U ⊆ S) (t : S.card ≤ k)
    (cc : ∀ U ∈ H, 0 ≤ c U)
    {B : Finset ℕ → Finset ℕ → ℝ} (b : ∀ U ∈ H, ∀ V ∈ H, 0 ≤ B U V)
    (near : ∀ U ∈ H, ∀ V ∈ H, ((U ∆ V).card:ℝ) ≤ α*k →
      c U * c V * read w A (U ∆ V)^2 ≤ B U V) :
    quadratic w A H c ≤ penalty α * ∑ U ∈ H, ∑ V ∈ H, B U V := by
  have kp : (0:ℝ) < k := by exact_mod_cast i
  have d : 0 < (2*α-1)*k := mul_pos (by linarith) kp
  have z : (S.card:ℝ) ≤ k := by exact_mod_cast t
  have e : (2*α-1)*k*penalty α = 2*α*k := by
    have f : 0 < 2*α-1 := by linarith
    unfold penalty
    field_simp
  apply le_of_mul_le_mul_left _ d
  apply le_trans (le_add_of_nonneg_right (plotkin p s c))
  rw [← mul_assoc _ (penalty α),e,quadratic,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun U u => ?_
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun V v => ?_
  let y := c U * c V * read w A (U ∆ V)^2
  have n : 0 ≤ y := mul_nonneg (mul_nonneg (cc U u) (cc V v)) (sq_nonneg _)
  have l : 0 ≤ 2*α*k := mul_nonneg (by linarith) kp.le
  change (2*α-1)*k*y + ((S.card:ℝ)-2*(U ∆ V).card)*y ≤ 2*α*k*B U V
  rw [← add_mul]
  rcases le_total ((U ∆ V).card:ℝ) (α*k) with h|h
  · have m : (2*α-1)*k + ((S.card:ℝ)-2*(U ∆ V).card) ≤ 2*α*k := by
      linarith [Nat.cast_nonneg (α := ℝ) (U ∆ V).card]
    exact (mul_le_mul_of_nonneg_right m n).trans (mul_le_mul_of_nonneg_left (near U u V v h) l)
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) n).trans (mul_nonneg l (b U u V v))

end
end GoldbachResearchTail.PF06.Balance
