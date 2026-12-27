import Conjectures.TriangleLogSaving.Pf06Wide.Part28

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def ch (U x : Finset ℕ) := ∏ p ∈ U, flip p x

def point (S : Finset ℕ) (x : ℕ) := label (shifted 0) S x

def eval (S : Finset ℕ) (f : Coeff) (x : Finset ℕ) :=
  ∑ U ∈ S.powerset, f U * ch U x

def average (S : Finset ℕ) (f : Coeff) := (∑ x ∈ S.powerset, f x) / (2:ℝ)^S.card

theorem ch_bin (U x : Finset ℕ) : ch U x = 1 ∨ ch U x = -1 := by
  have a : |ch U x| = 1 := by
    rw [ch,Finset.abs_prod]
    exact prod_eq_one fun _ _ => by unfold flip;split <;> norm_num
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp a

theorem ch_mul (U V x : Finset ℕ) : ch U x * ch V x = ch (U ∆ V) x := by
  let b : Signs := fun p _ => flip p x
  have i : Binary b (U ∪ V) := by intro p _ _;unfold b flip;split <;> simp
  exact signal_delta i subset_union_left subset_union_right 0

theorem ch_eval (a : U ⊆ S) (x : ℕ) : ch U (point S x) = signAt U x := by
  refine prod_congr rfl fun p t => ?_
  have b := shifted_binary 0 S p (a t) x
  rw [flip,point,label]
  rcases b with e|e <;> norm_num [a t,e]

theorem ch_swap (U V : Finset ℕ) : ch U V = ch V U := by
  have b (U V : Finset ℕ) : ch U V = (-1:ℝ)^(U ∩ V).card := by
    rw [ch,show U ∩ V = U.filter (· ∈ V) by ext;simp]
    simp only [flip,← prod_filter,prod_const]
  rw [b,b V,inter_comm]

theorem orthogonal (p : U ∈ S.powerset) (q : V ∈ S.powerset) :
    ∑ x ∈ S.powerset, ch U x * ch V x = if U = V then (2:ℝ)^S.card else 0 := by
  have h (x : Finset ℕ) : ch U x * ch V x = ch x U * ch x V := by rw [ch_swap U,ch_swap V]
  simp only [h]
  simp only [ch,← prod_mul_distrib,← prod_one_add]
  by_cases e : U = V
  · subst V
    rw [ite_eq_left rfl,← prod_const]
    exact prod_congr rfl fun j _ => by unfold flip;split <;> norm_num
  rw [ite_eq_right e]
  have z := nonempty_iff_ne_empty.mpr (show U ∆ V ≠ ∅ from mt symmDiff_eq_empty.mp e)
  obtain ⟨j,hj⟩ := z
  refine prod_eq_zero (union_subset (mem_powerset.mp p) (mem_powerset.mp q)
    (symmDiff_subset_union hj)) ?_
  rcases mem_symmDiff.mp hj with t|t <;> simp [flip,t.1,t.2]

theorem eval_square (S : Finset ℕ) (f : Coeff) :
    average S (fun x => eval S f x ^ 2) = ∑ U ∈ S.powerset, f U ^ 2 := by
  rw [average,div_eq_iff (by positivity)]
  simp only [eval,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U p => ?_
  rw [sum_comm]
  calc
    _ = ∑ V ∈ S.powerset, f U*f V*(if U = V then (2:ℝ)^S.card else 0) := by
      refine sum_congr rfl (fun V q => ?_)
      rw [← orthogonal p q,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [p]

theorem eval_read (S A : Finset ℕ) (w : ℕ → ℝ) (f : Coeff) :
    ∑ x ∈ A, w x * eval S f (point S x) = ∑ U ∈ S.powerset, f U * read w A U := by
  simp only [eval,read,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U i => sum_congr rfl fun x _ => ?_
  rw [ch_eval (mem_powerset.mp i)]
  ring

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def Budget (S : Finset ℕ) (f : Coeff) (B : ℝ) :=
  ∃ g : Coeff, f = eval S g ∧ (∑ U ∈ S.powerset, |g U|) ≤ B

theorem Budget.pos (p : Budget S f B) : 0 ≤ B := by
  obtain ⟨_,_,h⟩ := p
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans h

theorem Budget.mono (p : Budget S f B) (t : B ≤ C) : Budget S f C := by
  obtain ⟨g,r,e⟩ := p
  exact ⟨g,r,e.trans t⟩

theorem Budget.value (p : Budget S f B) (x : Finset ℕ) : |f x| ≤ B := by
  obtain ⟨g,rfl,e⟩ := p
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ e
  exact sum_le_sum fun U _ => by rw [abs_mul];rcases ch_bin U x with i|i <;> simp [i]

theorem Budget.term (p : U ⊆ S) (a : ℝ) : Budget S (fun x => a*ch U x) |a| := by
  have i := mem_powerset.mpr p
  refine ⟨fun V => if V = U then a else 0,?_,?_⟩
  · funext x
    rw [eval,sum_eq_single_of_mem U i]
    · simp
    exact fun V _ h => by simp [h]
  · rw [sum_eq_single_of_mem U i]
    · simp
    exact fun V _ h => by simp [h]

theorem Budget.const (S : Finset ℕ) (a : ℝ) : Budget S (fun _ => a) |a| := by
  simpa only [ch,prod_empty,mul_one] using Budget.term (empty_subset S) a

theorem Budget.add (p : Budget S f B) (q : Budget S g C) :
    Budget S (fun x => f x + g x) (B+C) := by
  obtain ⟨u,rfl,i⟩ := p
  obtain ⟨v,rfl,j⟩ := q
  refine ⟨fun U => u U+v U,?_,?_⟩
  · funext x
    simp only [eval,add_mul,sum_add_distrib]
  · exact (sum_le_sum fun U _ => abs_add_le (u U) (v U)).trans (by rw [sum_add_distrib];exact add_le_add i j)

theorem Budget.scale (p : Budget S f B) (a : ℝ) :
    Budget S (fun x => a*f x) (|a| * B) := by
  obtain ⟨u,rfl,i⟩ := p
  refine ⟨fun U => a*u U,?_,?_⟩
  · funext x
    simp only [eval,mul_sum,mul_assoc]
  · simp only [abs_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left i (abs_nonneg _)

theorem Budget.sub (p : Budget S f B) (q : Budget S g C) :
    Budget S (fun x => f x - g x) (B+C) := by
  simpa only [abs_neg,abs_one,one_mul,neg_mul,sub_eq_add_neg] using p.add (q.scale (-1))

theorem Budget.sum {ι : Type} {I : Finset ι} {F : ι → Coeff} {b : ι → ℝ}
    (h : ∀ i ∈ I, Budget S (F i) (b i)) :
    Budget S (fun x => ∑ i ∈ I, F i x) (∑ i ∈ I, b i) := by
  induction I using Finset.induction_on with
  | empty => simpa using Budget.const S 0
  | @insert a I u ih =>
    have h' := (h a (mem_insert_self _ _)).add (ih fun i m => h i (mem_insert_of_mem m))
    simpa only [sum_insert u] using h'

theorem Budget.mul (p : Budget S f B) (q : Budget S g C) :
    Budget S (fun x => f x * g x) (B*C) := by
  have z := p.pos
  obtain ⟨u,rfl,i⟩ := p
  obtain ⟨v,rfl,j⟩ := q
  let A := S.powerset ×ˢ S.powerset
  let d (t : Finset ℕ × Finset ℕ) := t.1 ∆ t.2
  let c (t : Finset ℕ × Finset ℕ) := u t.1*v t.2
  have w (t) (h : t ∈ A) : d t ∈ S.powerset := by
    obtain ⟨a,b⟩ := mem_product.mp h
    exact mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp a) (mem_powerset.mp b)))
  refine ⟨fun U => ∑ t ∈ A with d t = U, c t,?_,?_⟩
  · funext x
    unfold eval
    rw [sum_mul_sum,← sum_product']
    simp only [sum_mul]
    rw [← sum_fiberwise_of_maps_to w]
    refine sum_congr rfl fun U _ => sum_congr rfl fun t e => ?_
    rw [← (mem_filter.mp e).2]
    unfold d c
    rw [← ch_mul]
    ring
  · apply (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans
    rw [sum_fiberwise_of_maps_to w]
    simp only [c,A,sum_product,abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul i j (sum_nonneg fun _ _ => abs_nonneg _) z

theorem Budget.prod {ι : Type} {I : Finset ι} {F : ι → Coeff} {b : ι → ℝ}
    (h : ∀ i ∈ I, Budget S (F i) (b i)) :
    Budget S (fun x => ∏ i ∈ I, F i x) (∏ i ∈ I, b i) := by
  induction I using Finset.induction_on with
  | empty => simpa using Budget.const S 1
  | @insert a I u ih =>
    have h' := (h a (mem_insert_self _ _)).mul (ih fun i m => h i (mem_insert_of_mem m))
    simpa only [prod_insert u] using h'

theorem Budget.sq (p : Budget S f B) : Budget S (fun x => f x ^ 2) (B^2) := by
  simpa only [pow_two] using p.mul p

theorem Budget.shift (p : Budget S f 1) (q : |a| ≤ 1) :
    Budget S (fun x => (f x - a)/2) 1 := by
  convert ((p.sub ((Budget.const S a).mono q)).scale (1/2)).mono (C:=1) (by norm_num) using 1
  funext x
  ring

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def heavy (S : Finset ℕ) (u : Coeff) (a : ℝ) := S.powerset.filter fun U => a ≤ |u U|

theorem heavy_sum (z : 0 < Z) (u : Coeff) (e : 0 ≤ γ) (p : 0 < a) (q : a ≤ 1)
    (t : 5*γ ≤ a^2)
    (bound : ∀ H ⊆ S.powerset, (H.card:ℝ)*γ ≤ 1 → ∑ U ∈ H, u U ^ 2 ≤ 3*Z^2) :
    ∑ U ∈ heavy S u (Z*a), u U^2 ≤ 3*Z^2 := by
  let H := heavy S u (Z*a)
  let n := ⌈4/a^2⌉₊
  have v : (n:ℝ)*γ ≤ 1 := by
    have i : (n:ℝ) < 4/a^2+1 := Nat.ceil_lt_add_one (by positivity)
    have j : (n:ℝ)*a^2 ≤ 5 := by
      have b := (lt_div_iff₀ (by positivity : 0 < a^2)).mp (show (n:ℝ)-1 < 4/a^2 by linarith)
      nlinarith only [b,p,q]
    linarith only [j,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) n)]
  have y : H ⊆ S.powerset := filter_subset _ _
  by_cases d : n ≤ H.card
  · obtain ⟨D,b,r⟩ := exists_subset_card_eq d
    have j := bound D (b.trans y) (by rw [r];exact v)
    have l : ∑ _ ∈ D, (Z*a)^2 ≤ ∑ U ∈ D, u U ^ 2 :=
      sum_le_sum fun U h => by
        rw [← sq_abs (u U)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp (b h)).2 _
    rw [sum_const,nsmul_eq_mul,r] at l
    have g := (div_le_iff₀ (by positivity : 0 < a^2)).mp (show 4/a^2 ≤ (n:ℝ) from Nat.le_ceil _)
    nlinarith only [l,j,mul_le_mul_of_nonneg_right g (sq_nonneg Z),sq_pos_of_pos z]
  exact bound H y ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge d)) e).trans v)

theorem split_sum (z : 0 < Z) (p : 0 < t) (q : 0 ≤ a)
    (b : (∑ U ∈ S.powerset, |g U|) ≤ B) (d : 4*a*B ≤ t)
    (m : ∑ U ∈ heavy S u (Z*a), u U^2 ≤ 3*Z^2) :
    t * (∑ U ∈ S.powerset, g U * u U) ≤ Z*((∑ U ∈ S.powerset, g U ^ 2) + t^2) := by
  unfold heavy at m
  have w (U : Finset ℕ) (_ : U ∈ S.powerset) :
      4*t*Z*(g U*u U) ≤ 4*Z^2*g U^2 + 4*t*Z^2*a* |g U| +
        t^2*(if Z*a ≤ |u U| then u U^2 else 0) := by
    split
    · nlinarith only [sq_nonneg (2*Z*g U-t*u U),show 0 ≤ 4*t*Z^2*a* |g U| by positivity]
    · rename_i h
      have i := (le_abs_self (g U*u U)).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)))
      nlinarith only [mul_le_mul_of_nonneg_left i (show 0 ≤ 4*t*Z by positivity),
        show 0 ≤ 4*Z^2*g U^2 by positivity]
  have s := sum_le_sum w
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_filter] at s
  apply le_of_mul_le_mul_left _ (show 0 < 4*Z by positivity)
  nlinarith only [s,mul_le_mul_of_nonneg_left m (sq_nonneg t),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 4*t*Z^2*a by positivity),
    mul_le_mul_of_nonneg_left d (show 0 ≤ t*Z^2 by positivity)]

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

theorem transfer (c : Control X k (2/3) γ C w) (sub : S ⊆ testPrimes k 8)
    (q : 0 < L X) (r' : r ≤ 2*X) (z : 0 < Z)
    (m : ∑ x ∈ Ico l r, w x + base X ≤ Z)
    (p : 0 < a) (e : a ≤ 1) (d : 5*tiny γ X ≤ a^2) (v : 0 < t)
    (b : Budget S f B) (h : 4*a*B ≤ t) :
    t * (∑ x ∈ Ico l r, w x * f (point S x)) ≤ Z*(average S (fun x => f x ^ 2)+t^2) := by
  obtain ⟨g,rfl,b⟩ := b
  rw [eval_read,eval_square]
  apply split_sum z v p.le b h
  apply heavy_sum z _ (exp_pos _).le p e d
  intro H i j
  exact Free.weight_total le_rfl c q r' z
    (fun _ y => (mem_powerset.mp (i y)).trans sub) m j

def UnitRange (f : Coeff) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem prime_transfer (c : Control X k (2/3) γ C w) (sub : S ⊆ testPrimes k 8)
    (q : 0 < L X) (r' : r ≤ 2*X) (z : 0 < Z)
    (m : ∑ x ∈ Ico l r, w x + base X ≤ Z)
    (p : 0 < a) (e : a ≤ 1) (d : 5*tiny γ X ≤ a^2) (v : 0 < t)
    (b : Budget S f B) (h : 4*a*B ≤ t) (u : UnitRange f)
    (y : P ⊆ primes X) (o : P ⊆ Ico l r) :
    t * (∑ x ∈ P, f (point S x)) ≤ Z*(average S f+t^2) := by
  refine le_trans ?_ ((transfer c sub q r' z m p e d v b h).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ v.le
    exact (sum_le_sum fun x i => le_mul_of_one_le_left (u _).1 (c.cover x (y i))).trans
      (sum_le_sum_of_subset_of_nonneg o fun x _ _ => mul_nonneg (c.pos x) (u _).1)
  · apply mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) z.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun x _ => by nlinarith only [(u x).1,(u x).2]

theorem average_sum {ι : Type} {I : Finset ι} {F : ι → Coeff}
    (b : ∀ x : Finset ℕ, ∑ i ∈ I, F i x ≤ 1) :
    ∑ i ∈ I, average S (F i) ≤ 1 := by
  simp only [average,← sum_div]
  rw [sum_comm,div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun x (_ : x ∈ S.powerset) => b x).trans
  simp

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def pulse : ℕ → ℝ → ℝ
  | 0, x => x
  | i+1, x => 2*pulse i x*(1-2^i*x*pulse i x)

def ramp : ℕ → ℝ → ℝ
  | 0, x => pulse 0 x
  | i+1, x => ramp i x + pulse (i+1) x

theorem pulse_neg (i : ℕ) (x : ℝ) : pulse i (-x) = -pulse i x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pulse,pulse,ih];ring

theorem ramp_neg (i : ℕ) (x : ℝ) : ramp i (-x) = -ramp i x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ramp,ramp,ih,pulse_neg];ring

theorem pulse_step (q : 0 ≤ y) (p : 0 ≤ x) (s : x ≤ y) (u : y*x ≤ 1)
    (l : y*(1-y^2) ≤ x) :
    let v := 2*x*(1-y*x)
    0 ≤ v ∧ v ≤ 2*y ∧ 2*y*v ≤ 1 ∧ 2*y*(1-(2*y)^2) ≤ v := by
  dsimp
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr u),?_,?_,?_⟩
  · nlinarith only [s,mul_nonneg q (sq_nonneg x)]
  · nlinarith only [sq_nonneg (1-2*y*x)]
  · nlinarith only [l,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p s 2) q,
      show 0 ≤ y^3 by positivity]

theorem pulse_size (i : ℕ) (p : 0 ≤ x) (q : x ≤ 1) :
    let y := 2^i*x
    0 ≤ pulse i x ∧ pulse i x ≤ y ∧ y*pulse i x ≤ 1 ∧
      y*(1-y^2) ≤ pulse i x := by
  induction i with
  | zero =>
    simp only [pulse,pow_zero,one_mul]
    exact ⟨p,le_rfl,by nlinarith,by nlinarith [show 0 ≤ x^3 by positivity]⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [pulse,pow_succ',mul_assoc (2:ℝ) (2^i) x]
    exact pulse_step (by positivity) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

theorem ramp_size (i : ℕ) (p : 0 ≤ x) (q : x ≤ 1) :
    0 ≤ ramp i x ∧ ramp i x ≤ 2*(2^i*x) := by
  induction i with
  | zero => simp only [ramp,pulse,pow_zero]; constructor <;> linarith
  | succ i ih =>
    have h := pulse_size (i+1) p q
    dsimp only at h
    rw [ramp]
    refine ⟨add_nonneg ih.1 h.1,?_⟩
    rw [pow_succ'] at h ⊢
    linarith only [ih.2,h.2.1]

theorem ramp_tail (i : ℕ) (p : 0 ≤ x) (q : x ≤ 1) (h : 1 ≤ 2^i*x) :
    1 ≤ 2^i*x*(4-ramp i x) := by
  induction i with
  | zero =>
    simp only [pow_zero,one_mul,ramp,pulse] at h ⊢
    nlinarith
  | succ i ih =>
    have b := (pulse_size (i+1) p q).2.2.1
    rw [ramp]
    rw [pow_succ'] at h b ⊢
    by_cases a : 1 ≤ 2^i*x
    · linarith only [ih a,b]
    have d : ramp i x ≤ 2 := (ramp_size i p q).2.trans (by linarith only [a])
    nlinarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ 2*2^i*x by positivity),h,b]

theorem ramp_bound (i : ℕ) (p : 0 ≤ x) (q : x ≤ 1) : ramp i x ≤ 4 := by
  by_cases a : 1 ≤ 2^i*x
  · have u := ramp_tail i p q a
    by_contra! h
    linarith only [u,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2^i*x by positivity)
      (show 4-ramp i x ≤ 0 by linarith only [h])]
  linarith only [a,(ramp_size i p q).2]

theorem ramp_margin (i : ℕ) (p : 0 ≤ x) (q : x ≤ 1) (h : 1/4 ≤ 2^i*x) :
    1/8 ≤ ramp i x := by
  induction i with
  | zero =>
    simp only [ramp,pulse,pow_zero] at h ⊢
    linarith
  | succ i ih =>
    rw [ramp]
    by_cases a : 1/4 ≤ 2^i*x
    · exact (ih a).trans (le_add_of_nonneg_right (pulse_size (i+1) p q).1)
    have b : 2^(i+1)*x ≤ 1/2 := by rw [pow_succ'];linarith only [a]
    have d : 1/2 ≤ 1-(2^(i+1)*x)^2 := by nlinarith only [b,h]
    have u := mul_le_mul h d (by norm_num) (by positivity)
    linarith only [u,(pulse_size (i+1) p q).2.2.2,(ramp_size i p q).1]

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def fund (i : ℕ) := exp (32*2^i)/16

theorem fund_one (i : ℕ) : 1 ≤ fund i := by
  have h := add_one_le_exp (32*2^i)
  unfold fund
  linarith only [h,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)]

theorem fund_next (i : ℕ) : fund (i+1) = 16*fund i^2 := by
  unfold fund
  rw [pow_succ,show (32:ℝ)*(2^i*2)=32*2^i+32*2^i by ring,exp_add]
  ring

theorem pulse_scaled (i : ℕ) (p : Budget S f 1) :
    Budget S (fun x => 2^i*pulse i (f x)) (fund i) := by
  induction i with
  | zero =>
    simpa only [pow_zero,one_mul,pulse] using p.mono (fund_one 0)
  | succ i ih =>
    have b := (ih.mul ((Budget.const S 1).sub (p.mul ih))).scale 4
    have q : |(4:ℝ)| * (fund i*(|1|+1*fund i)) ≤ fund (i+1) := by
      rw [fund_next]
      norm_num
      nlinarith only [fund_one i]
    convert b.mono q using 1
    funext x
    rw [pow_succ,pulse]
    ring

theorem pulse_budget (i : ℕ) (p : Budget S f 1) :
    Budget S (fun x => pulse i (f x)) (fund i) := by
  have b := (pulse_scaled i p).scale ((2^i)⁻¹)
  have q : |((2:ℝ)^i)⁻¹| * fund i ≤ fund i :=
    mul_le_of_le_one_left (zero_le_one.trans (fund_one i)) (by
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  convert b.mono q using 1
  funext x
  rw [inv_mul_cancel_left₀ (by positivity)]

theorem ramp_budget (i : ℕ) (p : Budget S f 1) :
    Budget S (fun x => ramp i (f x)) (2*fund i) := by
  induction i with
  | zero =>
    simp only [ramp]
    exact (pulse_budget 0 p).mono (by linarith only [fund_one 0])
  | succ i ih =>
    simp only [ramp]
    exact (ih.add (pulse_budget (i+1) p)).mono (by
      rw [fund_next]
      nlinarith only [fund_one i])

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def boost : ℕ → ℝ → ℝ
  | 0, x => x
  | i+1, x => (1/2)*(boost i x * (3-boost i x ^ 2))

theorem boost_neg (i : ℕ) (x : ℝ) : boost i (-x) = -boost i x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [boost,boost,ih];ring

theorem boost_step (p : 0 ≤ x) (q : x ≤ 1) :
    x ≤ (1/2)*(x*(3-x^2)) ∧ (1/2)*(x*(3-x^2)) ≤ 1 := by
  constructor
  · nlinarith only [mul_nonneg p (show 0 ≤ 1-x^2 by nlinarith only [p,q])]
  · nlinarith only [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 2+x by linarith only [p])]

theorem boost_size (i : ℕ) (p : 0 ≤ x) (q : x ≤ 1) :
    x ≤ boost i x ∧ boost i x ≤ 1 := by
  induction i with
  | zero => exact ⟨le_rfl,q⟩
  | succ i ih =>
    have h := boost_step (p.trans ih.1) ih.2
    exact ⟨ih.1.trans h.1,h.2⟩

theorem boost_error (i : ℕ) (p : 1/32 ≤ x) (q : x ≤ 1) :
    1 - boost i x ≤ (63/64)^i := by
  have z : 0 ≤ x := by linarith only [p]
  induction i with
  | zero =>
    rw [pow_zero,boost]
    linarith only [z]
  | succ i ih =>
    have d := boost_size i z q
    have h : 1/32 ≤ boost i x * (boost i x + 1) :=
      by nlinarith only [p,d.1,sq_nonneg (boost i x)]
    rw [pow_succ,boost]
    nlinarith only [ih,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr d.2)]

theorem boost_budget (i : ℕ) (p : Budget S f B) (z : 2 ≤ B) :
    Budget S (fun x => boost i (f x)) (B^(4^i)) := by
  induction i with
  | zero => simpa only [pow_zero,pow_one,boost] using p
  | succ i ih =>
    have h : 2 ≤ B^(4^i) :=
      z.trans (le_self_pow₀ (by linarith only [z]) (by positivity))
    have d : ∀ y : ℝ, 2 ≤ y → (1/2)*(y*(3+y^2)) ≤ y^4 := by
      intro y g
      have a : 3+y^2 ≤ 2*y^2 := by nlinarith only [g]
      nlinarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ y by linarith),
        mul_nonneg (show 0 ≤ y^3 from pow_nonneg (by linarith) _)
          (show 0 ≤ y-1 by linarith)]
    simp only [boost,pow_succ (4:ℕ) i,pow_mul]
    refine ((ih.mul ((Budget.const S 3).sub ih.sq)).scale (1/2)).mono ?_
    norm_num
    exact d _ h

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def gate (i j : ℕ) (x : ℝ) := (1/2)*(1+boost j ((1/4)*ramp i x))

def cost (i j : ℕ) := exp ((4:ℝ)^j*(32*2^i))

theorem cost_one (i j : ℕ) : 1 ≤ cost i j := one_le_exp_iff.mpr (by positivity)

theorem gate_budget (i j : ℕ) (b : Budget S f 1) :
    Budget S (fun x => gate i j (f x)) (cost i j) := by
  have h : Budget S (fun x => (1/4)*ramp i (f x)) (exp (32*2^i)) := by
    apply ((ramp_budget i b).scale (1/4)).mono
    rw [abs_of_pos (by norm_num)]
    unfold fund
    linarith only [exp_pos (32*2^i)]
  have e : (2:ℝ) ≤ exp (32*2^i) := by
    have z := fund_one i
    unfold fund at z
    linarith only [z]
  have q := boost_budget j h e
  have u : exp (32*2^i) ^ (4^j) = cost i j := by
    rw [← exp_nat_mul,cost,Nat.cast_pow,Nat.cast_ofNat]
  rw [u] at q
  apply (((Budget.const S 1).add q).scale (1/2)).mono
  rw [abs_one,abs_of_pos (by norm_num)]
  linarith only [cost_one i j]

theorem gate_neg (i j : ℕ) (x : ℝ) : gate i j (-x) = 1-gate i j x := by
  rw [gate,gate,ramp_neg,mul_neg,boost_neg]
  ring

theorem gate_pos (i j : ℕ) (p : 0 ≤ x) (q : x ≤ 1) :
    0 ≤ gate i j x ∧ gate i j x ≤ 1 := by
  have z := (ramp_size i p q).1
  have b := boost_size j (show 0 ≤ (1/4)*ramp i x by positivity)
    (by linarith only [ramp_bound i p q])
  unfold gate
  constructor <;> linarith only [z,b.1,b.2]

theorem gate_unit (i j : ℕ) (p : |x| ≤ 1) : 0 ≤ gate i j x ∧ gate i j x ≤ 1 := by
  rcases le_total 0 x with a|a
  · exact gate_pos i j a ((abs_le.mp p).2)
  have h := gate_pos i j (neg_nonneg.mpr a) (by linarith only [(abs_le.mp p).1])
  rw [gate_neg] at h
  constructor <;> linarith only [h.1,h.2]

theorem gate_high (i j : ℕ) (p : |x| ≤ 1) (h : 1/4 ≤ 2^i*x) :
    1-(63/64)^j ≤ gate i j x := by
  have z : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith only [h]) (show 0 < (2:ℝ)^i by positivity)
  have q := (abs_le.mp p).2
  have b := boost_error j (show 1/32 ≤ (1/4)*ramp i x by linarith only [ramp_margin i z q h])
    (by linarith only [ramp_bound i z q])
  unfold gate
  linarith only [b,show 0 ≤ ((63:ℝ)/64)^j by positivity]

theorem gate_low (i j : ℕ) (p : |x| ≤ 1) (h : 2^i*x ≤ -(1/4)) :
    gate i j x ≤ (63/64)^j := by
  have b := gate_high i j (show |-x| ≤ 1 by simpa using p) (by linarith only [h])
  rw [gate_neg] at b
  linarith only [b]

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def code (D : Masks) (x : Finset ℕ) := D.filter fun U => ch U x = -1

def pick (D V : Masks) (x : Finset ℕ) : ℝ := if code D x = V then 1 else 0

theorem code_mem (D : Masks) (x : Finset ℕ) : code D x ∈ D.powerset :=
  mem_powerset.mpr (filter_subset _ _)

theorem code_read {x y : Finset ℕ} (u : U ∈ D) (h : code D x = code D y) :
    ch U x = ch U y := by
  have a : U ∈ code D x ↔ U ∈ code D y := by rw [h]
  simp only [code,mem_filter,u,true_and] at a
  rcases ch_bin U x with s|s <;> rcases ch_bin U y with t|t <;> rw [s,t] at a ⊢ <;> norm_num at a

theorem single_budget (p : U ⊆ S) (e : Prop) [Decidable e] :
    Budget S (fun x => if (ch U x = -1 ↔ e) then 1 else 0) 1 := by
  let a : ℝ := if e then -1 else 1
  have v : |a| = 1 := by unfold a;split <;> norm_num
  have u := ((Budget.const S 1).add (Budget.term p a)).scale (1/2)
  convert u.mono (C:=1) (by rw [v];norm_num) using 1
  funext x
  by_cases t : e <;> rcases ch_bin U x with h|h <;> norm_num [t,h,a]

theorem pick_budget (p : D ⊆ S.powerset) {V : Masks} (q : V ⊆ D) :
    Budget S (pick D V) 1 := by
  let g (U : Finset ℕ) (x : Finset ℕ) : ℝ := if (ch U x = -1 ↔ U ∈ V) then 1 else 0
  have i : Budget S (fun x => ∏ U ∈ D, g U x) 1 := by
    simpa only [prod_const_one] using Budget.prod (F:=g) (b:=fun _ => 1)
      (fun U h => single_budget (mem_powerset.mp (p h)) (U ∈ V))
  convert i using 1
  funext x
  have t : code D x = V ↔ ∀ U ∈ D, (ch U x = -1 ↔ U ∈ V) := by
    constructor
    · intro h U u
      rw [← h,code,mem_filter,and_iff_right u]
    intro h
    ext U
    simp only [code,mem_filter]
    exact ⟨fun e => (h U e.1).mp e.2,fun e => ⟨q e,(h U (q e)).mpr e⟩⟩
  simp only [pick,t]
  split
  · rename_i h
    exact (prod_eq_one fun U a => ite_eq_left (h U a)).symm
  rename_i h
  push Not at h
  obtain ⟨U,a,b⟩ := h
  exact (prod_eq_zero a (show g U x = 0 from ite_eq_right (by tauto))).symm

theorem code_budget (p : D ⊆ S.powerset) {F : Masks → Coeff}
    (b : ∀ V ∈ D.powerset, Budget S (F V) B) :
    Budget S (fun x => F (code D x) x) (2^D.card*B) := by
  have w := Budget.sum (I:=D.powerset) (F:=fun V x => pick D V x * F V x)
    (b:=fun _ => 1*B) (fun V h => (pick_budget p (mem_powerset.mp h)).mul (b V h))
  simp only [sum_const,nsmul_eq_mul,one_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at w
  convert w using 1
  funext x
  rw [sum_eq_single_of_mem _ (code_mem D x)]
  · simp [pick]
  exact fun V _ h => by simp [pick,Ne.symm h]

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def Separates (S P Q : Finset ℕ) (j : ℕ) (g : Coeff) :=
  UnitRange g ∧ (∀ x ∈ P, 1-(63/64)^j ≤ g (point S x)) ∧
    (∀ y ∈ Q, g (point S y) ≤ (63/64)^j)

def Pair (S P Q : Finset ℕ) (D : Masks) (f : Coeff) (i : ℕ) :=
  ∃ x ∈ P, ∃ y ∈ Q, code D (point S x) = code D (point S y) ∧
    2^i*(f (point S x)-f (point S y)) ≤ 1

theorem divide (b : Budget S f 1) (i j : ℕ)
    (h : ∀ x ∈ P, ∀ y ∈ Q, 1 < 2^i*(f (point S x)-f (point S y))) :
    ∃ g, Budget S g (cost i j) ∧ Separates S P Q j g := by
  by_cases d : P.Nonempty
  · by_cases e : Q.Nonempty
    · let u := fun q => f (point S q)
      obtain ⟨x,a,r⟩ := exists_min_image P u d
      obtain ⟨y,c,s⟩ := exists_max_image Q u e
      let t := (u x+u y)/2
      have v : |t| ≤ 1 := by
        have w (q : ℕ) : -1 ≤ u q ∧ u q ≤ 1 := abs_le.mp (b.value _)
        unfold t
        apply abs_le.mpr
        constructor <;> linarith only [(w x).1,(w x).2,(w y).1,(w y).2]
      have k : 1 < 2^i*(u x-u y) := h x a y c
      have p := b.shift v
      refine ⟨_,gate_budget i j p,fun z => gate_unit i j (p.value z),?_,?_⟩
      · intro z m
        refine gate_high i j (p.value _) ?_
        change 1/4 ≤ 2^i*((u z-t)/2)
        unfold t
        linarith only [k,mul_le_mul_of_nonneg_left (r z m) (show 0 ≤ (2:ℝ)^i by positivity)]
      intro z m
      refine gate_low i j (p.value _) ?_
      change 2^i*((u z-t)/2) ≤ -(1/4)
      unfold t
      linarith only [k,mul_le_mul_of_nonneg_left (s z m) (show 0 ≤ (2:ℝ)^i by positivity)]
    exact ⟨_,(Budget.const S 1).mono (by rw [abs_one];exact cost_one i j),
      fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => sub_le_self _ (by positivity),
      fun y m => False.elim (e ⟨y,m⟩)⟩
  exact ⟨_,(Budget.const S 0).mono (by rw [abs_zero];exact zero_le_one.trans (cost_one i j)),
    fun _ => ⟨le_rfl,zero_le_one⟩,fun x m => False.elim (d ⟨x,m⟩),fun _ _ => by positivity⟩

theorem partition (b : Budget S f 1) (u : D ⊆ S.powerset) (i j : ℕ)
    (h : ¬ Pair S P Q D f i) :
    ∃ g, Budget S g (2^D.card*cost i j) ∧ Separates S P Q j g := by
  let part (P : Finset ℕ) (V : Masks) := P.filter fun x => code D (point S x) = V
  have e (V : Masks) :
      ∃ g, Budget S g (cost i j) ∧ Separates S (part P V) (part Q V) j g := by
    apply divide b
    intro x m y n
    obtain ⟨p,d⟩ := mem_filter.mp m
    obtain ⟨q,a⟩ := mem_filter.mp n
    exact lt_of_not_ge fun t => h ⟨x,p,y,q,d.trans a.symm,t⟩
  choose G g r using e
  exact ⟨_,code_budget u (F:=G) (fun V _ => g V),
    fun x => (r _).1 x,fun x p => (r _).2.1 x (mem_filter.mpr ⟨p,rfl⟩),
    fun x p => (r _).2.2 x (mem_filter.mpr ⟨p,rfl⟩)⟩

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

def first (F : ℕ → Coeff) (i : ℕ) (x : Finset ℕ) :=
  F i x * ∏ s ∈ range i, (1-F s x)

variable {F : ℕ → Coeff}

theorem prior_le (h : ∀ i, UnitRange (F i)) (i : ℕ) (x : Finset ℕ) :
    ∏ s ∈ range i, (1-F s x) ≤ 1 := by
  refine le_trans (b := ∏ _s ∈ range i, (1:ℝ)) ?_ (by simp)
  exact prod_le_prod₀ (fun s _ => sub_nonneg.mpr (h s x).2) fun s _ => sub_le_self _ (h s x).1

theorem first_unit (h : ∀ i, UnitRange (F i)) (i : ℕ) : UnitRange (first F i) := by
  intro x
  have t (s : ℕ) (_ : s ∈ range i) : 0 ≤ 1-F s x := sub_nonneg.mpr (h s x).2
  exact ⟨mul_nonneg (h i x).1 (prod_nonneg t),
    (mul_le_of_le_one_left (prod_nonneg t) (h i x).2).trans (prior_le h i x)⟩

theorem first_sum (h : ∀ i, UnitRange (F i)) (J : ℕ) (x : Finset ℕ) :
    ∑ i ∈ range J, first F i x ≤ 1 := by
  have q (r : ℕ) : ∑ i ∈ range r, first F i x + ∏ s ∈ range r, (1-F s x) = 1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,prod_range_succ,first]
      linarith only [ih]
  exact (le_add_of_nonneg_right (prod_nonneg (s:=range J) (f:=fun s => 1-F s x)
    (fun s _ => sub_nonneg.mpr (h s x).2))).trans_eq (q J)

theorem first_budget (b : ∀ i, Budget S (F i) B) (d : i < J) :
    Budget S (first F i) ((1+B)^J) := by
  have p := b i
  have z := p.pos
  have q := Budget.prod (I:=range i) (F:=fun s x => 1-F s x) (b:=fun _ => |(1:ℝ)|+B)
    (fun s _ => (Budget.const S 1).sub (b s))
  rw [prod_const,card_range,abs_one] at q
  apply (p.mul q).mono
  refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ 1+B by linarith) (show i+1 ≤ J from d))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem first_high {x : Finset ℕ} (h : ∀ i, UnitRange (F i)) (d : i < J)
    (e : 0 ≤ a) (m : (J:ℝ)*a ≤ 1/2) (p : 1-a ≤ F i x)
    (q : ∀ s < i, F s x ≤ a) : 1/2 ≤ first F i x := by
  have b (n : ℕ) (c : n ≤ i) : 1-n*a ≤ ∏ s ∈ range n, (1-F s x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have u := ih (by omega)
      have t : ∏ s ∈ range n, (1-F s x) ≤ 1 :=
        prior_le h _ x
      have j := mul_le_mul_of_nonneg_right t (h n x).1
      rw [prod_range_succ,Nat.cast_succ]
      linarith only [u,j,q n c]
  have v : ∏ s ∈ range i, (1-F s x) ≤ 1 :=
    prior_le h _ x
  have y := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (h i x).2)
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d : ((i+1:ℕ):ℝ) ≤ J) e
  rw [Nat.cast_succ] at l
  rw [first]
  linarith only [b i le_rfl,p,y,l,m]

end Decision

end
end GoldbachResearchWide.PF06.Balance
