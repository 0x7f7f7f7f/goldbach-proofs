import Conjectures.TriangleLogSaving.Pf06Tail.Part04
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

def oddSupport (N : ℕ) := (Icc 1 N).filter fun n => Odd n ∧ Squarefree n

theorem atom_squarefree (u : Finset ℕ) : Squarefree (atom u) := by
  induction u using Finset.induction_on with
  | empty => simp [atom]
  | @insert i u e ih =>
    have p : (primeCol i).Prime := Nat.prime_nth_prime _
    have c : (primeCol i).Coprime (atom u) :=
      p.coprime_iff_not_dvd.mpr (fun d => e ((prime_dvd_atom _ _).mp d))
    rw [show atom (insert i u) = primeCol i * atom u by rw [atom,prod_insert e]; rfl]
    exact (Nat.squarefree_mul c).mpr ⟨p.squarefree,ih⟩

theorem atom_odd {u : Finset ℕ} (e : 0 ∉ u) : Odd (atom u) := by
  rw [← Nat.coprime_two_left]
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  rw [← Nat.nth_prime_zero_eq_two]
  exact fun d => e ((prime_dvd_atom 0 u).mp d)

theorem odd_products {j r y N : ℕ} (hk : j+1 ≤ y.primeCounting) (hu : y^r ≤ N) :
    ∃ H ⊆ oddSupport N, H.card = j.choose r ∧
      ∀ d : ℕ, passes (j+1) d → ∀ a ∈ H, jacobiSym (a : ℤ) d = 1 := by
  let blockIndex := (range (j+1)).erase 0
  let H := (blockIndex.powersetCard r).image atom
  have info (v : ℕ) (hv : v ∈ H) :
      ∃ u ⊆ range (j+1), u.card = r ∧ 0 ∉ u ∧ v = atom u := by
    obtain ⟨u,m,rfl⟩ := mem_image.mp hv
    obtain ⟨s,e⟩ := mem_powersetCard.mp m
    exact ⟨u,s.trans (erase_subset _ _),e,fun h => notMem_erase _ _ (s h),rfl⟩
  refine ⟨H,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,h,e,a,rfl⟩ := info v hv
    have upper : atom u ≤ y^r := calc
      _ ≤ ∏ _p ∈ u, y := prod_le_prod fun i hi => valid_count hk i (mem_range.mp (h hi))
      _ = _ := by rw [prod_const,e]
    have positive : 0 < atom u := prod_pos fun i _ =>
      (show (primeCol i).Prime from Nat.prime_nth_prime _).pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨positive,upper.trans hu⟩,atom_odd a,atom_squarefree u⟩
  · unfold H blockIndex
    rw [card_image_of_injective _ atom_inj,card_powersetCard,card_erase_of_mem (by simp),card_range]
    simp
  · intro d p v hv
    obtain ⟨u,h,_,_,rfl⟩ := info v hv
    have e := atom_jac p h
    unfold jac at e
    exact_mod_cast e

theorem odd_moduli {X k : ℕ} (hx : 2 ≤ X) (ok : Valid X k) :
    ∃ S ⊆ oddSupport (4*X^2), S.card = capacity X k ∧ ∀ d ∈ S, passes k d := by
  obtain ⟨z,A,r,ca,_,ha⟩ := max_match X k ok
  let f (q : ℕ) := q*r q
  have inj : Set.InjOn f A := by
    intro q hq t ht h
    obtain ⟨a,_,l,_,_⟩ := ha q hq
    obtain ⟨b,c,_,u,_⟩ := ha t ht
    have p := (mem_filter.mp a).2
    have div : q ∣ t*r t := by
      change q ∣ f t
      rw [← h]
      exact dvd_mul_right _ _
    rcases p.dvd_mul.mp div with e|e
    · exact (Nat.prime_dvd_prime_iff_eq p (mem_filter.mp b).2).mp e
    · have := (Nat.prime_dvd_prime_iff_eq p (mem_filter.mp c).2).mp e
      omega
  refine ⟨A.image f,?_,(card_image_of_injOn inj).trans ca,?_⟩
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨a,b,l,u,_⟩ := ha q hq
    obtain ⟨x,p⟩ := mem_filter.mp a
    obtain ⟨y,t⟩ := mem_filter.mp b
    obtain ⟨x1,x2⟩ := mem_Ioc.mp x
    obtain ⟨y1,y2⟩ := mem_Ioc.mp y
    have bound : q*r q ≤ 4*X^2 := (Nat.mul_le_mul x2 y2).trans (by ring_nf; exact le_rfl)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos p.pos t.pos,bound⟩,
      (p.odd_of_ne_two (by omega)).mul (t.odd_of_ne_two (by omega)),
      (Nat.squarefree_mul ((Nat.coprime_primes p t).mpr (by omega))).mpr
        ⟨p.squarefree,t.squarefree⟩⟩
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact (ha q hq).2.2.2.2

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

theorem log_factorial_bound {r : ℕ} (hr : 0 < r) :
    log (r.factorial:ℝ) ≤ r*(log r-1)+1+log (2*r)/2 := by
  have h : log (Stirling.stirlingSeq r) ≤ log (Stirling.stirlingSeq 1) := by
    cases r with
    | zero => omega
    | succ r => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le r)
  rw [Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula,
    log_div (by positivity) (by positivity),log_exp,Nat.factorial_one,Nat.cast_one,
    log_one,mul_one,log_div one_ne_zero (by positivity),log_one,log_exp] at h
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem factorial_bound {α : ℝ} (hα : α < 1) :
    ∀ᶠ r : ℕ in atTop, (r.factorial:ℝ) ≤ ((r:ℝ)/exp α)^r := by
  have v := sub_pos.mpr hα
  have a : Tendsto (fun r : ℕ => (1-α)*(r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop v
  have b : Tendsto (fun r : ℕ => 2*(r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1,a.eventually (eventually_ge_atTop 2),
      b.eventually (Real.isLittleO_log_id_atTop.bound (half_pos v))] with r hr u w
  have e : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  change ‖log (2*r)‖ ≤ _ * ‖(2:ℝ)*r‖ at w
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at w
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_div e.ne' (exp_pos _).ne',log_exp]
  linarith [log_factorial_bound hr,(le_abs_self _).trans w]

theorem select_lower {q α : ℝ} {h l u r : ℕ} (hq : 0 < q) (hu : 1 ≤ u)
    (hr : 0 < r) (hf : (r.factorial:ℝ) ≤ ((r:ℝ)/exp α)^r)
    (hl : (q*h+1)*r ≤ (l:ℝ)) :
    ((u:ℝ)*h*(q*exp α))^r ≤ ((u*l).choose r:ℝ) := by
  have a : (1:ℝ) ≤ u := by exact_mod_cast hu
  have v : (u:ℝ)*h*q*r ≤ ((u*l+1-r:ℕ):ℝ) := calc
    _ ≤ (u:ℝ)*l+1-r := by
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) u),
        mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) r)]
    _ ≤ _ := by
      have t : ((u*l+1:ℕ):ℝ) ≤ ((u*l+1-r:ℕ):ℝ) + r :=
        by exact_mod_cast (show u*l+1 ≤ u*l+1-r+r by omega)
      push_cast at t
      linarith
  have d := Nat.pow_sub_le_descFactorial (u*l) r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at d
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((r:ℝ)/exp α)^r by positivity)
  calc
    _ = ((u:ℝ)*h*q*r)^r := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ (((u*l+1-r:ℕ):ℝ))^r := pow_le_pow_left₀ (by positivity) v _
    _ ≤ (r.factorial:ℝ) * ((u*l).choose r:ℝ) := by exact_mod_cast d
    _ ≤ _ := by rw [mul_comm]; gcongr

end
end GoldbachResearchTail.PF06.Strata

namespace GoldbachResearchTail.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

def index (a i : ℕ) := a+i+1
def offset (a l j : ℕ) := ∑ i ∈ range j, index a i * l
def reach (a h j : ℕ) := ∏ i ∈ range j, index a i * h
def shelf (a l j : ℕ) := Ico (offset a l j) (offset a l (j+1))
def merge (v : Finset ℕ × Finset ℕ) := v.1 ∪ v.2

theorem offset_next (a l j : ℕ) :
    offset a l (j+1) = offset a l j + index a j * l := sum_range_succ _ _

theorem reach_next (a h j : ℕ) :
    reach a h (j+1) = reach a h j * (index a j * h) := prod_range_succ _ _

theorem reach_eq (a h j : ℕ) : reach a h j = (∏ i ∈ range j, index a i) * h^j := by
  simp [reach,prod_mul_distrib]

theorem shelf_size (a l j : ℕ) : (shelf a l j).card = index a j * l := by
  rw [shelf,Nat.card_Ico,offset_next,Nat.add_sub_cancel_left]

theorem merge_inj {m n r : ℕ} {P : Finset (Finset ℕ)}
    (h : ∀ u ∈ P, u ⊆ range m) :
    Set.InjOn merge (P ×ˢ (Ico m n).powersetCard r : Finset _) := by
  rintro ⟨u,v⟩ hv ⟨w,t⟩ ht e
  obtain ⟨hu,hv⟩ := mem_product.mp hv
  obtain ⟨hw,ht⟩ := mem_product.mp ht
  have a := (mem_powersetCard.mp hv).1
  have b := (mem_powersetCard.mp ht).1
  have both (i : ℕ) : (i ∈ u ∨ i ∈ v) ↔ (i ∈ w ∨ i ∈ t) := by
    change u ∪ v = w ∪ t at e
    simpa only [mem_union] using (show i ∈ u ∪ v ↔ i ∈ w ∪ t by rw [e])
  apply Prod.ext
  · ext i
    have x : i ∈ u → i < m := fun z => mem_range.mp (h _ hu z)
    have y : i ∈ w → i < m := fun z => mem_range.mp (h _ hw z)
    have g : i ∈ v → m ≤ i := fun z => (mem_Ico.mp (a z)).1
    have k : i ∈ t → m ≤ i := fun z => (mem_Ico.mp (b z)).1
    change i ∈ u ↔ i ∈ w
    exact ⟨fun z => ((both i).mp (.inl z)).resolve_right (fun l => (x z).not_ge (k l)),
      fun z => ((both i).mpr (.inl z)).resolve_right (fun l => (y z).not_ge (g l))⟩
  · ext i
    have x : i ∈ u → i < m := fun z => mem_range.mp (h _ hu z)
    have y : i ∈ w → i < m := fun z => mem_range.mp (h _ hw z)
    have g : i ∈ v → m ≤ i := fun z => (mem_Ico.mp (a z)).1
    have k : i ∈ t → m ≤ i := fun z => (mem_Ico.mp (b z)).1
    change i ∈ v ↔ i ∈ t
    exact ⟨fun z => ((both i).mp (.inr z)).resolve_left (fun l => (y l).not_ge (g z)),
      fun z => ((both i).mpr (.inr z)).resolve_left (fun l => (x l).not_ge (k z))⟩

theorem strata_products {a h l r J : ℕ} {s : ℝ} (hs : 0 < s)
    (hv : ∀ i < J, offset a l (i+1) ≤ ((index a i*h)^2).primeCounting)
    (hc : ∀ i < J, ((index a i:ℝ)*h*s)^r ≤ ((index a i*l).choose r:ℝ)) :
    ∃ P : Finset (Finset ℕ),
      (∀ u ∈ P, u ⊆ range (offset a l J) ∧ atom u ≤ (reach a h J ^ r)^2) ∧
      (reach a h J:ℝ)^r * s^(r*J) ≤ (P.card:ℝ) := by
  induction J with
  | zero => exact ⟨{∅},by simp [atom,reach]⟩
  | succ j ih =>
    obtain ⟨P,hP,cP⟩ := ih (fun i hi => hv i (by omega)) (fun i hi => hc i (by omega))
    let W := (shelf a l j).powersetCard r
    refine ⟨(P ×ˢ W).image merge,?_,?_⟩
    · intro u hu
      obtain ⟨⟨x,y⟩,g,rfl⟩ := mem_image.mp hu
      obtain ⟨hx,hy⟩ := mem_product.mp g
      obtain ⟨sx,wx⟩ := hP x hx
      obtain ⟨sy,wy⟩ := mem_powersetCard.mp hy
      have d : Disjoint x y := disjoint_left.mpr fun i hi t =>
        (mem_range.mp (sx hi)).not_ge (mem_Ico.mp (sy t)).1
      have v : atom y ≤ ((index a j*h)^r)^2 := by
        calc
          _ ≤ ∏ _i ∈ y, (index a j*h)^2 := prod_le_prod fun i hi =>
            valid_count (hv j (Nat.lt_succ_self _)) i (mem_Ico.mp (sy hi)).2
          _ = _ := by rw [prod_const,wy,← pow_mul,← pow_mul,mul_comm 2]
      constructor
      · exact union_subset (sx.trans (range_mono (by rw [offset_next];omega)))
          (fun _ h => mem_range.mpr (mem_Ico.mp (sy h)).2)
      · rw [show merge (x,y) = x ∪ y from rfl,
          show atom (x ∪ y) = atom x * atom y from prod_union d,reach_next,mul_pow,mul_pow]
        exact Nat.mul_le_mul wx v
    · have e : Set.InjOn merge (P ×ˢ W : Finset _) := merge_inj (fun x h => (hP x h).1)
      rw [card_image_of_injOn e,card_product,show W.card = (index a j*l).choose r by
        unfold W; rw [card_powersetCard,shelf_size],Nat.cast_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg cP (hc j (Nat.lt_succ_self _))
        (by positivity) (by positivity))
      rw [reach_next,Nat.cast_mul,Nat.cast_mul,Nat.mul_succ,pow_add,mul_pow,mul_pow]
      exact le_of_eq (by ring)

end
end GoldbachResearchTail.PF06.Strata

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

open scoped SchwartzMap FourierTransform

def bell (x : ℝ) := exp (-(π*x^2))

theorem bell_pos (x : ℝ) : 0 < bell x := exp_pos _

theorem bell_le (x : ℝ) : bell x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem bell_deriv (x : ℝ) : HasDerivAt bell (-2*π*x * bell x) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).const_mul π).neg.exp using 1
  · rfl
  · simp [bell]
    ring

theorem bell_polynomial (n : ℕ) :
    ∃ p : Polynomial ℝ, iteratedDeriv n (fun x => (bell x : ℂ)) =
      fun x => ((p.eval x * bell x : ℝ) : ℂ) := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨Polynomial.derivative p + p * (Polynomial.C (-2*π) * Polynomial.X),?_⟩
    rw [iteratedDeriv_succ,hp]
    funext x
    refine ((p.hasDerivAt x).mul (bell_deriv x)).ofReal_comp.deriv.trans ?_
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    congr 1
    ring

theorem bell_moment (k : ℕ) (x : ℝ) : |x|^k * bell x ≤ k.factorial := by
  have hk : (0:ℝ) < k.factorial := by positivity
  rcases le_total |x| 1 with a|a
  · exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) a) (bell_le _) (bell_pos _).le zero_le_one).trans
      (by rw [one_mul]; exact_mod_cast k.factorial_pos)
  have b : |x| ≤ π*x^2 := by
    rw [← sq_abs]
    exact (le_self_pow₀ a (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three]))
  rw [bell,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (k.factorial:ℝ)]
  exact (pow_le_pow_left₀ (abs_nonneg _) b k).trans
    ((div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp _ (by positivity) _))

theorem bell_decay (k : ℕ) (p : Polynomial ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, |x|^k * |p.eval x| * bell x ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨A,hA⟩ := a
    obtain ⟨B,hB⟩ := b
    refine ⟨A+B,fun x => ?_⟩
    rw [Polynomial.eval_add]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_add_le _ _) (by positivity)) (bell_pos x).le)
    rw [mul_add,add_mul]
    exact add_le_add (hA x) (hB x)
  | monomial n a =>
    refine ⟨|a| * (k+n).factorial,fun x => ?_⟩
    rw [Polynomial.eval_monomial,abs_mul,abs_pow,mul_left_comm,mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (bell_moment _ _) (abs_nonneg _)

def bellSchwartz : 𝓢(ℝ, ℂ) where
  toFun x := (bell x : ℂ)
  smooth' := by
    change ContDiff ℝ _ (Complex.ofRealCLM ∘ bell)
    unfold bell
    fun_prop
  decay' k n := by
    obtain ⟨p,hp⟩ := bell_polynomial n
    obtain ⟨C,hC⟩ := bell_decay k p
    refine ⟨C,fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,hp,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (bell_pos _),← mul_assoc]
    exact hC x

theorem bellSchwartz_apply (x : ℝ) : bellSchwartz x = (bell x : ℂ) := rfl

theorem bell_fourier : 𝓕 bellSchwartz = bellSchwartz := by
  have v : ⇑bellSchwartz = fun x : ℝ => Complex.exp (-(π:ℂ) * 1 * (x:ℂ)^2) := by
    funext x
    simp [bellSchwartz_apply,bell,Complex.ofReal_exp]
  ext1 x
  rw [SchwartzMap.fourier_coe,v,fourier_gaussian_pi (b:=1) (by simp)]
  simp

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

theorem bell_exp (x : ℝ) : bell x ≤ 3 * exp (-x) := by
  have b : -(π*x^2) ≤ 1 + -x := by nlinarith [sq_nonneg (x-1/2),pi_gt_three,sq_nonneg x]
  calc
    _ ≤ exp (1 + -x) := exp_le_exp.mpr b
    _ ≤ _ := by rw [exp_add]; gcongr; linarith [exp_one_lt_d9]

def sequence (a : ℝ) (i : ℕ) := bell (a * ((i:ℝ)+1))

theorem sequence_pos (a : ℝ) (i : ℕ) : 0 < sequence a i := bell_pos _

theorem sequence_bound (a : ℝ) (k i : ℕ) :
    sequence a (i+k) ≤ (3 * exp (-(a*k)) * exp (-a)) * exp (-a)^i := by
  rw [sequence,Nat.cast_add]
  apply (bell_exp _).trans_eq
  rw [← exp_nat_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
  ring_nf

theorem sequence_sum {a : ℝ} (ha : 0 < a) : Summable (sequence a) := by
  have g := summable_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  exact Summable.of_nonneg_of_le (fun i => (sequence_pos _ i).le) (sequence_bound a 0)
    (g.mul_left _)

theorem sequence_tail {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∑' i, sequence a (i+k) ≤ 3 * exp (-(a*k)) / a := by
  have a₀ := (exp_pos (-a)).le
  have a₁ := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have g := summable_geometric_of_lt_one a₀ a₁
  apply ((summable_nat_add_iff k |>.mpr (sequence_sum ha)).tsum_le_tsum
    (sequence_bound a k) (g.mul_left _)).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one a₀ a₁,← div_eq_mul_inv]
  have c : exp (-a)*a ≤ 1 - exp (-a) := by
    rw [exp_neg]
    field_simp
    linarith [Real.add_one_le_exp a]
  rw [div_le_div_iff₀ (sub_pos.mpr a₁) ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left c (by positivity)

theorem sequence_total {a : ℝ} (ha : 0 < a) : ∑' i, sequence a i ≤ 3/a := by
  simpa using sequence_tail ha 0

theorem jac_le (q : ℕ) (x : ℤ) : |jac q x| ≤ 1 := by
  rcases jacobiSym.trichotomy x q with h|h|h <;> norm_num [jac,h]

def wave (q : ℕ) (a : ℝ) (i : ℕ) := jac q ((i:ℤ)+1) * sequence a i

theorem wave_le (q : ℕ) (a : ℝ) (i : ℕ) : |wave q a i| ≤ sequence a i := by
  rw [wave,abs_mul,abs_of_pos (sequence_pos _ _)]
  exact mul_le_of_le_one_left (sequence_pos _ _).le (jac_le _ _)

theorem wave_sum (q : ℕ) {a : ℝ} (ha : 0 < a) : Summable (wave q a) := by
  apply Summable.of_norm_bounded (sequence_sum ha)
  intro i
  rw [Real.norm_eq_abs]
  exact wave_le _ _ _

def theta (q : ℕ) (a : ℝ) := ∑' i, wave q a i

theorem theta_le (q : ℕ) {a : ℝ} (ha : 0 < a) : theta q a ≤ 3/a :=
  ((wave_sum q ha).tsum_le_tsum
    (fun i => (le_abs_self _).trans (wave_le _ _ i)) (sequence_sum ha)).trans (sequence_total ha)

def both (q : ℕ) (a : ℝ) (n : ℤ) := jac q n * bell (a*n)

theorem both_sum {q : ℕ} (hq : 1 < q) (ho : Odd q) (hc : q % 4 = 1)
    {a : ℝ} (ha : 0 < a) : ∑' n, both q a n = 2 * theta q a := by
  have b : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod q 4,hc,Nat.cast_one]
  have e (n : ℤ) : both q a (-n) = both q a n := by
    simp [both,jac,jacobiSym.neg n ho,b,bell]
  have z : both q a 0 = 0 := by simp [both,jac,jacobiSym.zero_left hq]
  have v (n : ℕ) : both q a ((n+1:ℕ):ℤ) = wave q a n := by
    simp [both,wave,sequence]
  have s : Summable fun n : ℕ => both q a n := by
    apply (summable_nat_add_iff 1).mp
    exact (wave_sum _ ha).congr fun n => (v n).symm
  have r : Summable (both q a) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨s,s.congr fun n => (e n).symm⟩
  have w := tsum_nat_add_neg r
  simp only [e,z,add_zero,s.tsum_add s] at w
  rw [← w,s.tsum_eq_zero_add]
  simp only [Nat.cast_zero,z,zero_add,v,two_mul,theta]

def Reciprocity : Prop := ∀ q : ℕ, 1 < q → Squarefree q → Odd q → q % 4 = 1 →
  ∀ M : ℝ, 0 < M → theta q (1/M) = (M / Real.sqrt q) * theta q (M/q)

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def weight (c x : ℝ) := exp (-(c * x^4))
def psi (z : ℝ) := (1-4*z) * exp (-z)
def drop (z : ℝ) := 5 * exp (-z) + 4 * ((1+z) * exp (-z))

theorem weight_pos (c x : ℝ) : 0 < weight c x := exp_pos _
theorem weight_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : weight c x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem weight_anti {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : x ≤ y) :
    weight c y ≤ weight c x :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 4) hc))

theorem weight_deriv (c x : ℝ) :
    HasDerivAt (weight c) (-4 * c * x^3 * weight c x) x := by
  have h := (((hasDerivAt_id' x).pow 4).const_mul c).neg.exp
  change HasDerivAt (weight c) (weight c x * -(c * ((↑(4:ℕ):ℝ) * x^3 * 1))) x at h
  convert h using 1
  push_cast
  ring

theorem scaled_deriv (c x : ℝ) :
    HasDerivAt (fun t => t * weight c t) (psi (c*x^4)) x := by
  convert (hasDerivAt_id' x).mul (weight_deriv c x) using 1
  unfold psi weight
  ring

theorem exp_tail_anti {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (1+b) * exp (-b) ≤ (1+a) * exp (-a) := by
  apply le_of_mul_le_mul_right _ (exp_pos b)
  rw [mul_assoc,mul_assoc (1+a),← Real.exp_add,neg_add_cancel,Real.exp_zero,← Real.exp_add]
  nlinarith [Real.add_one_le_exp (-a+b),
    mul_nonneg ha (sub_nonneg.mpr h),mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-a+b)) ha]

theorem psi_change {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    |psi b - psi a| ≤ drop a - drop b := by
  have f := Real.exp_le_exp.mpr (neg_le_neg h)
  have g := exp_tail_anti ha h
  unfold psi drop
  rw [abs_le]
  constructor <;> linarith

theorem drop_anti {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : drop b ≤ drop a :=
  sub_nonneg.mp ((abs_nonneg _).trans (psi_change ha h))

theorem step_error {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    |psi (c*(x+1)^4) - ((x+1)*weight c (x+1) - x*weight c x)| ≤
      drop (c*x^4) - drop (c*(x+1)^4) := by
  have f : Continuous (fun t => t * weight c t) :=
    continuous_iff_continuousAt.mpr fun t => (scaled_deriv c t).continuousAt
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (fun t => t * weight c t)
    (fun t => psi (c*t^4)) (show x < x+1 by linarith) f.continuousOn
      (fun t _ => scaled_deriv c t)
  rw [show x+1-x=1 by ring,div_one] at e
  rw [← e]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hz.1.le 4) hc
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hz.1.le) hz.2.le 4) hc
  exact (psi_change (by positivity) b).trans
    (sub_le_sub (drop_anti (by positivity) a) le_rfl)

theorem psi_sum {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    |(∑ i ∈ range n, psi (c*((i:ℝ)+1)^4)) - n * weight c n| ≤ 9 := by
  let a (i : ℕ) := (i:ℝ) * weight c i
  let b (i : ℕ) := drop (c * (i:ℝ)^4)
  have h : |∑ i ∈ range n, (psi (c*((i:ℝ)+1)^4) - (a (i+1)-a i))| ≤
      ∑ i ∈ range n, (b i - b (i+1)) := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun i _ => ?_
    simp only [a,b,Nat.cast_add,Nat.cast_one]
    exact step_error hc (Nat.cast_nonneg _)
  rw [sum_sub_distrib,sum_range_sub,sum_range_sub'] at h
  have z : 0 ≤ b n := by unfold b drop; positivity
  rw [show a 0 = 0 by simp [a],sub_zero,show b 0 = 9 by norm_num [b,drop]] at h
  exact h.trans (sub_le_self _ z)

def portion (c : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, t * weight c (t * ((i:ℝ)+1))

def slope (c : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range n, psi (c * t^4 * ((i:ℝ)+1)^4)

theorem portion_deriv (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (portion c n) (slope c n t) t := by
  unfold portion slope
  refine HasDerivAt.fun_sum fun i _ => ?_
  have e := scaled_deriv (c * ((i:ℝ)+1)^4) t
  convert e using 1
  · funext x
    unfold weight
    ring_nf
  · congr 1
    ring

theorem slope_le {c a t : ℝ} {n : ℕ} (hc : 0 < c) (ha : 0 < a)
    (ht : a ≤ t) (hn : 1 ≤ n) (h : 1 ≤ c * a^4 * n) : |slope c n t| ≤ 10 := by
  have p := ha.trans_le ht
  have z : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b : (n:ℝ) ≤ c * t^4 * n^4 := calc
    _ ≤ (c*a^4*n)*n := le_mul_of_one_le_left (by positivity) h
    _ = c*a^4*n^2 := by ring
    _ ≤ c*t^4*n^4 := by gcongr; norm_num
  have d := Real.add_one_le_exp (c*t^4*n^4)
  have e : n * weight (c*t^4) n ≤ 1 := by
    rw [weight,Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),one_mul]
    linarith
  have v := psi_sum (by positivity : 0 ≤ c*t^4) n
  rw [abs_le] at v ⊢
  unfold slope
  have s := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (weight_pos (c*t^4) n).le
  constructor <;> linarith

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def kernel (c t : ℝ) := ∑' i : ℕ, t * weight c (t * ((i:ℝ)+1))

theorem weight_power {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Summable (fun i : ℕ => t * weight c (t * ((i:ℝ)+1))) := by
  have a := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4))
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg ht.le (weight_pos _ _).le)
    _ (a.mul_left (t / (c*t^4)))
  intro i
  simp only [Nat.cast_add,Nat.cast_one]
  rw [weight,Real.exp_neg,← div_eq_mul_inv]
  apply le_trans (b := t / (c * (t * ((i:ℝ)+1))^4))
  · apply div_le_div_of_nonneg_left ht.le (by positivity)
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · have q : 0 < (i:ℝ)+1 := by positivity
    apply le_of_eq
    field_simp

theorem portion_tends {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun n => portion c n t) atTop (𝓝 (kernel c t)) :=
  (weight_power hc ht).tendsto_sum_tsum_nat

theorem portion_change {c t u : ℝ} {n : ℕ} (hc : 0 < c) (ht : 0 < t) (hu : t ≤ u)
    (hn : 1 ≤ n) (h : 1 ≤ c*t^4*n) :
    |portion c n u - portion c n t| ≤ 10 * |u-t| := by
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := portion c n) (f' := slope c n) (C := 10)
    (fun x _ => (portion_deriv _ _ x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact slope_le hc ht hx.1 hn h)
    (convex_Icc t u) (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  simpa only [Real.norm_eq_abs] using e

theorem kernel_change_right {c t u : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : t ≤ u) :
    |kernel c u - kernel c t| ≤ 10 * |u-t| := by
  have z : Tendsto (fun n : ℕ => c*t^4*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  apply le_of_tendsto (((portion_tends hc (ht.trans_le hu)).sub (portion_tends hc ht)).abs)
  filter_upwards [eventually_ge_atTop 1,z.eventually (eventually_ge_atTop 1)] with n v w
  exact portion_change hc ht hu v w

theorem kernel_change {c t u : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : 0 < u) :
    |kernel c u - kernel c t| ≤ 10 * |u-t| := by
  rcases le_total t u with h|h
  · exact kernel_change_right hc ht h
  · rw [abs_sub_comm,abs_sub_comm u t]
    exact kernel_change_right hc hu h

theorem portion_multiples {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (j n : ℕ) :
    portion c n (t * j) ≤ portion c (n*j) t := by
  induction n with
  | zero => simp [portion]
  | succ n ih =>
    unfold portion at ih ⊢
    rw [sum_range_succ,Nat.succ_mul,sum_range_add]
    refine add_le_add ih ?_
    calc
      _ = ∑ _i ∈ range j, t * weight c (t * j * ((n:ℝ)+1)) := by
        rw [sum_const,card_range,nsmul_eq_mul]; ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (weight_anti hc.le (by positivity) ?_) ht.le
        rw [mul_assoc t]
        apply mul_le_mul_of_nonneg_left _ ht.le
        have d : (i:ℝ)+1 ≤ j := by exact_mod_cast (mem_range.mp hi)
        push_cast
        linarith

theorem kernel_multiples {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {j : ℕ} (hj : 0 < j) :
    kernel c (t * j) ≤ kernel c t := by
  apply le_of_tendsto (portion_tends hc (by positivity : 0 < t * j))
  filter_upwards with n
  exact (portion_multiples hc ht j n).trans
    ((weight_power hc ht).sum_le_tsum _ (fun i _ => mul_nonneg ht.le (weight_pos _ _).le))

theorem portion_double (c : ℝ) (n : ℕ) :
    portion c (2*n) 1 - portion c n 2 =
      ∑ i ∈ range n, (weight c (2*i+1) - weight c (2*i+2)) := by
  induction n with
  | zero => simp [portion]
  | succ n ih =>
    unfold portion at ih ⊢
    rw [Nat.mul_succ,sum_range_succ _ (_ + 1),sum_range_succ _ (2*n),
      sum_range_succ,sum_range_succ]
    push_cast
    rw [show 2*(n:ℝ)+1+1 = 2*n+2 by ring,show (2:ℝ)*(n+1) = 2*n+2 by ring]
    simp only [one_mul] at ih ⊢
    linarith

end
end GoldbachResearchTail.PF06.Gaussian

namespace GoldbachResearchTail.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

theorem weight_second (c x : ℝ) :
    HasDerivAt (deriv (weight c))
      (4*c*x^2*(4*c*x^4-3) * weight c x) x := by
  rw [show deriv (weight c) = fun y => -4*c*y^3 * weight c y from
    funext fun y => (weight_deriv c y).deriv]
  have b := (((hasDerivAt_id' x).fun_pow 3).const_mul (-4*c)).mul (weight_deriv c x)
  convert b using 1
  norm_num
  ring

theorem convex_tail {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (h : 1 ≤ c*a^4) :
    ConvexOn ℝ (Set.Ici a) (weight c) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici _) ?_ ?_ ?_ ?_
  · exact (show Continuous (weight c) from continuous_iff_continuousAt.mpr
      fun x => (weight_deriv _ x).continuousAt).continuousOn
  · exact fun x _ => (weight_deriv _ x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (weight_second _ x).differentiableAt.differentiableWithinAt
  intro x hx
  have d : a ≤ x := interior_subset hx
  have w := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha d 4) hc.le)
  change 0 ≤ deriv (deriv (weight c)) x
  rw [(weight_second c x).deriv]
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (weight_pos _ _).le

theorem even_step {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (h : 1 ≤ c*x^4) :
    weight c (x+1) - weight c (x+3) ≤ 2 * (weight c x - weight c (x+1)) := by
  have z := (convex_tail hc hx h).secant_mono_aux1 (x := x) (y := x+1) (z := x+3)
    (show x ≤ x from le_rfl) (show x ≤ x+3 by linarith) (by linarith) (by linarith)
  linarith

theorem start_even {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) :
    ∃ m : ℕ, 1 ≤ c*(2*(m:ℝ)+1)^4 ∧ c*(2*(m:ℝ)+2)^4 ≤ 256 := by
  have ex : ∃ m : ℕ, 1 ≤ c*(2*(m:ℝ)+1)^4 := by
    obtain ⟨m,hm⟩ := exists_nat_gt (1/c)
    have a := (div_lt_iff₀ hc).mp hm
    have b : (1:ℝ) ≤ 2*(m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have v : (m:ℝ) ≤ (2*(m:ℝ)+1)^4 := le_trans (by linarith)
      (le_self_pow₀ b (by decide))
    exact ⟨m,by linarith [mul_le_mul_of_nonneg_left v hc.le]⟩
  let m := Nat.find ex
  refine ⟨m,Nat.find_spec ex,?_⟩
  by_cases s : m = 0
  · rw [s,Nat.cast_zero]
    linarith
  · have t : c*(2*((m-1:ℕ):ℝ)+1)^4 < 1 :=
      lt_of_not_ge (Nat.find_min ex (m := m-1) (show m-1 < m by omega))
    have d : 2*(m:ℝ)+2 ≤ 4*(2*((m-1:ℕ):ℝ)+1) := by
      exact_mod_cast (show 2*m+2 ≤ 4*(2*(m-1)+1) by omega)
    have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d 4) hc.le
    linarith

theorem alternating_tail {c : ℝ} (hc : 0 < c) {m : ℕ}
    (h : 1 ≤ c*(2*(m:ℝ)+1)^4) {n : ℕ} (hn : m ≤ n) :
    weight c (2*m+2) ≤
      2 * (∑ i ∈ range n, (weight c (2*i+1) - weight c (2*i+2))) + weight c (2*n+2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    apply le_add_of_nonneg_left
    apply mul_nonneg (by norm_num)
    exact sum_nonneg fun i _ => sub_nonneg.mpr (weight_anti hc.le (by positivity) (by linarith))
  | succ n hn ih =>
    have l : (m:ℝ) ≤ n := by exact_mod_cast hn
    have v := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (by linarith : 2*(m:ℝ)+1 ≤ 2*n+1) 4) hc.le)
    have e := even_step hc (by positivity) v
    rw [show 2*(n:ℝ)+1+1=2*n+2 by ring,show 2*(n:ℝ)+1+3=2*((n+1:ℕ):ℝ)+2 by
      push_cast; ring] at e
    rw [sum_range_succ]
    linarith

def clearance : ℝ := exp (-256) / 2

theorem clearance_pos : 0 < clearance := by unfold clearance; positivity

theorem doubling_gap {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) :
    clearance ≤ kernel c 1 - kernel c 2 := by
  obtain ⟨m,h,g⟩ := start_even hc hu
  have a : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have e := (portion_tends hc (by norm_num : (0:ℝ)<1)).comp a
  have b := portion_tends hc (by norm_num : (0:ℝ)<2)
  have z : Tendsto (fun n : ℕ => weight c (2*n+2)) atTop (𝓝 0) := by
    have r := (weight_power hc (by norm_num : (0:ℝ)<2)).tendsto_atTop_zero
    simpa only [mul_add,mul_one,div_eq_mul_inv,← mul_assoc,show (2:ℝ)⁻¹*2=1 by norm_num,
      one_mul,mul_zero] using r.const_mul (2:ℝ)⁻¹
  have q : weight c (2*m+2) ≤ 2 * (kernel c 1 - kernel c 2) + 0 := by
    apply ge_of_tendsto (((e.sub b).const_mul 2).add z)
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [Function.comp_apply]
    rw [portion_double]
    exact alternating_tail hc h hn
  have w : exp (-256) ≤ weight c (2*m+2) := Real.exp_le_exp.mpr (neg_le_neg g)
  unfold clearance
  linarith

theorem even_gap {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) {j : ℕ} (hj : 0 < j) :
    kernel c (2*j) + clearance ≤ kernel c 1 := by
  linarith [doubling_gap hc hu,kernel_multiples hc (by norm_num : (0:ℝ)<2) hj]

end
end GoldbachResearchTail.PF06.Gaussian
