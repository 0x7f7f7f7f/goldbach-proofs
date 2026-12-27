import Conjectures.TriangleLogSaving.Pf06Wide.Part08
import Mathlib.Data.Nat.Squarefree

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def basis (N : ℕ) := (Icc 1 N).filter Squarefree

def base (i : ℕ) := (Nat.sq_mul_squarefree_of_pos (Nat.succ_pos i)).choose

theorem base_data (i : ℕ) :
    ∃ s : ℕ, 0 < base i ∧ 0 < s ∧ s^2 * base i = i+1 ∧ Squarefree (base i) :=
  (Nat.sq_mul_squarefree_of_pos (Nat.succ_pos i)).choose_spec

theorem base_le (i : ℕ) : base i ≤ i+1 := by
  obtain ⟨s,_,_,e,_⟩ := base_data i
  exact Nat.le_of_dvd (Nat.succ_pos _) (e ▸ dvd_mul_left _ _)

theorem base_mem (i N : ℕ) : base i ∈ basis N ↔ base i ≤ N := by
  obtain ⟨s,u,_,_,v⟩ := base_data i
  simp [basis,(show 1 ≤ base i from u),v]

def place (b i : ℕ) := (i+1)^2*b-1

theorem place_add {b : ℕ} (hb : 0 < b) (i : ℕ) : place b i + 1 = (i+1)^2*b :=
  Nat.sub_add_cancel (show 0 < (i+1)^2*b by positivity)

theorem place_inj {b : ℕ} (hb : 0 < b) : Function.Injective (place b) := by
  intro i j h
  have e := congrArg (· + 1) h
  rw [place_add hb,place_add hb] at e
  exact Nat.succ.inj (Nat.pow_left_injective (by decide : 2 ≠ 0)
    (Nat.eq_of_mul_eq_mul_right hb e))

theorem base_place {b : ℕ} (hb : Squarefree b) (i : ℕ) : base (place b i) = b := by
  obtain ⟨s,u,v,e,w⟩ := base_data (place b i)
  rw [place_add (Nat.pos_of_ne_zero hb.ne_zero)] at e
  apply Nat.eq_of_factorization_eq u.ne' hb.ne_zero
  intro p
  have m := congrArg (fun n : ℕ => n.factorization p) e
  simp only [Nat.factorization_mul (pow_ne_zero _ v.ne') u.ne',
    Nat.factorization_mul (pow_ne_zero _ (Nat.succ_ne_zero i)) hb.ne_zero,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at m
  have m₁ := hb.natFactorization_le_one p
  have m₂ := w.natFactorization_le_one p
  omega

theorem mem_place (i : ℕ) : i ∈ Set.range (place (base i)) := by
  obtain ⟨s,_,u,e,_⟩ := base_data i
  refine ⟨s-1,?_⟩
  simp [place,Nat.sub_add_cancel u,e]

def factor (M : ℝ) (b : ℕ) := π * ((b:ℝ)/M)^2

theorem factor_pos {M : ℝ} (hM : 0 < M) {b : ℕ} (hb : 0 < b) :
    0 < factor M b := by unfold factor; positivity

theorem sequence_place {b : ℕ} (hb : 0 < b) (M t : ℝ) (i : ℕ) :
    sequence (t^2/M) (place b i) = weight (factor M b) (t*((i:ℝ)+1)) := by
  rw [sequence,← Nat.cast_add_one,place_add hb,bell,weight,factor]
  push_cast
  ring_nf

def piece (q : ℕ) (a : ℝ) (b i : ℕ) :=
  if base i = b then jac q b * sequence a i else 0

theorem piece_sum (q : ℕ) {a : ℝ} (ha : 0 < a) (b : ℕ) :
    Summable (piece q a b) := by
  apply Summable.of_norm_bounded (sequence_sum ha)
  intro i
  rw [piece,Real.norm_eq_abs]
  split
  · rw [abs_mul,abs_of_pos (sequence_pos _ _)]
    exact mul_le_of_le_one_left (sequence_pos _ _).le (jac_le _ _)
  · simpa using (sequence_pos a i).le

theorem piece_kernel (q : ℕ) {b : ℕ} (hb : Squarefree b) (M t : ℝ) :
    t * ∑' i, piece q (t^2/M) b i = jac q b * kernel (factor M b) t := by
  have h := Nat.pos_of_ne_zero hb.ne_zero
  have a : Function.support (piece q (t^2/M) b) ⊆ Set.range (place b) := by
    intro i hi
    have e : base i = b := by
      by_contra w
      exact hi (by simp [piece,w])
    exact e ▸ mem_place i
  rw [← (place_inj h).tsum_eq a,kernel,← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr fun i => by rw [piece,ite_eq_left (base_place hb i),sequence_place h]; ring

def folded (N q : ℕ) (a : ℝ) (i : ℕ) :=
  if base i ≤ N then jac q (base i) * sequence a i else 0

theorem folded_eq (N q : ℕ) (a : ℝ) (i : ℕ) :
    folded N q a i = ∑ b ∈ basis N, piece q a b i := by
  simp only [folded,piece,sum_ite_eq,base_mem]

theorem folded_sum (N q : ℕ) {a : ℝ} (ha : 0 < a) : Summable (folded N q a) := by
  rw [funext (folded_eq N q a)]
  exact summable_sum fun b _ => piece_sum q ha b

def transform (N q : ℕ) (M t : ℝ) :=
  ∑ b ∈ basis N, jac q b * kernel (factor M b) t

theorem folded_transform (N q : ℕ) {M t : ℝ} (hM : 0 < M) (ht : 0 < t) :
    t * ∑' i, folded N q (t^2/M) i = transform N q M t := by
  have h : ∀ b ∈ basis N, Summable (piece q (t^2/M) b) := fun b _ =>
    piece_sum _ (by positivity) _
  rw [funext (folded_eq _ _ _),Summable.tsum_finsetSum h,mul_sum,transform]
  exact sum_congr rfl fun b hb => piece_kernel q (mem_filter.mp hb).2 M t

def selected (N q : ℕ) (a : ℝ) (i : ℕ) := if base i ≤ N then wave q a i else 0

theorem selected_sum (N q : ℕ) {a : ℝ} (ha : 0 < a) : Summable (selected N q a) :=
  ((wave_sum q ha).indicator {i | base i ≤ N}).congr fun i => by simp [selected,Set.indicator]

theorem selected_main (q : ℕ) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    theta q a ≤ (∑' i, selected N q a i) + 3 * exp (-(a*N)) / a := by
  have w := wave_sum q ha
  have s := selected_sum N q ha
  have b : ∑ i ∈ range N, wave q a i = ∑ i ∈ range N, selected N q a i := by
    exact sum_congr rfl fun i h => by
      rw [selected,ite_eq_left ((base_le i).trans (mem_range.mp h))]
  rw [theta,← w.sum_add_tsum_nat_add N,← s.sum_add_tsum_nat_add N,b,add_assoc]
  apply add_le_add_right
  apply le_trans _ (add_le_add_right (sequence_tail ha N) _)
  have p := (summable_nat_add_iff N).mpr s
  have g := (summable_nat_add_iff N).mpr (sequence_sum ha)
  rw [← p.tsum_add g]
  refine ((summable_nat_add_iff N).mpr w).tsum_le_tsum (fun i => ?_) (p.add g)
  rw [selected]
  split
  · exact le_add_of_nonneg_right (sequence_pos _ _).le
  · rw [zero_add]
    exact (le_abs_self _).trans (wave_le _ _ _)

end
end GoldbachResearchWide.PF06.Gaussian

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def multiples (d : ℕ) (a : ℝ) (i : ℕ) := if d ∣ i+1 then sequence a i else 0

theorem multiples_le {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
    ∑' i, multiples d a i ≤ 3/(a*d) := by
  let f (i : ℕ) := (i+1)*d-1
  have e (i : ℕ) : f i + 1 = (i+1)*d := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hd)
  have g : Function.Injective f := by
    intro i j h
    have v := congrArg (· + 1) h
    rw [e,e] at v
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd v)
  have v : Function.support (multiples d a) ⊆ Set.range f := by
    intro i hi
    have h : d ∣ i+1 := by by_contra z; exact hi (by simp [multiples,z])
    obtain ⟨k,m⟩ := h
    have u : 0 < k := Nat.pos_of_ne_zero (by intro b; simp [b] at m)
    refine ⟨k-1,?_⟩
    rw [show f (k-1) = (k-1+1)*d-1 from rfl,Nat.sub_add_cancel u,mul_comm,← m]
    simp
  rw [← g.tsum_eq v]
  apply le_trans _ (sequence_total (show 0 < a*d by positivity))
  apply le_of_eq
  refine tsum_congr fun i => ?_
  rw [multiples,ite_eq_left (show d ∣ f i + 1 by rw [e];exact dvd_mul_left _ _),
    sequence,sequence,← Nat.cast_add_one,e]
  push_cast
  ring_nf

def obstruction (q i : ℕ) : Prop := ∃ s : ℕ, s^2 ∣ i+1 ∧ ¬s.Coprime q

open scoped Classical in
def loss (q : ℕ) (a : ℝ) (i : ℕ) :=
  if obstruction q i then sequence a i else 0

theorem loss_nonneg (q : ℕ) (a : ℝ) (i : ℕ) : 0 ≤ loss q a i := by
  rw [loss]
  split
  · exact (sequence_pos _ _).le
  · exact le_rfl

theorem loss_sum (q : ℕ) {a : ℝ} (ha : 0 < a) : Summable (loss q a) := by
  apply Summable.of_nonneg_of_le (loss_nonneg q a) _ (sequence_sum ha)
  intro i
  rw [loss]
  split
  · exact le_rfl
  · exact (sequence_pos _ _).le

theorem loss_prime {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a) :
    ∑' i, loss p a i ≤ 3/(a*p^2) := by
  have h (i : ℕ) : obstruction p i ↔ p^2 ∣ i+1 := by
    constructor
    · rintro ⟨s,h,e⟩
      have b : p ∣ s := by
        by_contra u
        exact e (hp.coprime_iff_not_dvd.mpr u).symm
      exact (pow_dvd_pow_of_dvd b 2).trans h
    · exact fun u => ⟨p,u,fun b => hp.coprime_iff_not_dvd.mp b (dvd_refl _)⟩
  have m : loss p a = multiples (p^2) a := funext fun i => by simp [multiples,loss,h]
  rw [m,← Nat.cast_pow]
  exact multiples_le (pow_pos hp.pos _) ha

theorem loss_mul (q r : ℕ) {a : ℝ} (ha : 0 < a) :
    ∑' i, loss (q*r) a i ≤ (∑' i, loss q a i) + (∑' i, loss r a i) := by
  have h := loss_sum q ha
  have v := loss_sum r ha
  rw [← h.tsum_add v]
  refine (loss_sum (q*r) ha).tsum_le_tsum (fun i => ?_) (h.add v)
  by_cases b : obstruction (q*r) i
  · rw [loss,ite_eq_left b]
    obtain ⟨s,d,w⟩ := b
    rcases not_and_or.mp (mt Nat.coprime_mul_iff_right.mpr w) with k|k
    · apply le_add_of_le_of_nonneg _ (loss_nonneg _ _ _)
      rw [loss,ite_eq_left (show obstruction q i from ⟨s,d,k⟩)]
    · apply le_add_of_nonneg_of_le (loss_nonneg _ _ _)
      rw [loss,ite_eq_left (show obstruction r i from ⟨s,d,k⟩)]
  · rw [loss,ite_eq_right b]
    exact add_nonneg (loss_nonneg _ _ _) (loss_nonneg _ _ _)

def Rough (N q : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ N ≤ p^2 ∧ N ≤ r^2 ∧ q = p*r

theorem loss_rough {N q : ℕ} (hN : 0 < N) (hq : Rough N q) {a : ℝ} (ha : 0 < a) :
    ∑' i, loss q a i ≤ 6/(a*N) := by
  obtain ⟨p,r,hp,hr,h₁,h₂,rfl⟩ := hq
  have h₃ : (N:ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast h₁
  have h₄ : (N:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast h₂
  apply (loss_mul _ _ ha).trans
  rw [show (6:ℝ)/(a*N) = 3/(a*N)+3/(a*N) by ring]
  apply add_le_add
  · exact (loss_prime hp ha).trans (by gcongr)
  · exact (loss_prime hr ha).trans (by gcongr)

theorem loss_pair {N q r : ℕ} (hN : 0 < N) (hq : Rough N q) (hr : Rough N r)
    {a : ℝ} (ha : 0 < a) : ∑' i, loss (q*r) a i ≤ 12/(a*N) := by
  exact (loss_mul _ _ ha).trans ((add_le_add (loss_rough hN hq ha) (loss_rough hN hr ha)).trans_eq
    (by ring))

theorem folded_change (N q : ℕ) (a : ℝ) (i : ℕ) :
    |folded N q a i - selected N q a i| ≤ loss q a i := by
  rw [folded,selected]
  split
  · obtain ⟨s,_,_,e,_⟩ := base_data i
    have v : jac q ((i:ℤ)+1) = (jac q s)^2 * jac q (base i) := by
      rw [jac,jac,jac,← Nat.cast_add_one,← e,Nat.cast_mul,Nat.cast_pow,
        jacobiSym.mul_left,jacobiSym.pow_left,Int.cast_mul,Int.cast_pow]
    rw [wave,v]
    by_cases c : s.Coprime q
    · have u : (jac q s)^2 = 1 := by
        rw [jac,← Int.cast_pow,jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact c)]
        simp
      rw [u,one_mul,sub_self,abs_zero]
      exact loss_nonneg _ _ _
    · have o : obstruction q i :=
        ⟨s,by rw [← e];exact dvd_mul_right _ _,c⟩
      rw [loss,ite_eq_left o]
      have m : |jac q (base i) * sequence a i| ≤ sequence a i := by
        rw [abs_mul,abs_of_pos (sequence_pos _ _)]
        exact mul_le_of_le_one_left (sequence_pos _ _).le (jac_le _ _)
      rcases jacobiSym.trichotomy s q with k|k|k <;> simp [jac,k] at * <;>
        first | exact m | exact (sequence_pos _ _).le
  · rw [sub_self,abs_zero]
    exact loss_nonneg _ _ _

def active (N q : ℕ) (a : ℝ) := ∑' i, selected N q a i

theorem active_pair (B : ℕ) {N q r : ℕ} (hN : 0 < N) (hq : Rough N q) (hr : Rough N r)
    {M t : ℝ} (hM : 0 < M) (ht : 0 < t) :
    |transform B (q*r) M t - t * active B (q*r) (t^2/M)| ≤ 12*M/(t*N) := by
  have ha : 0 < t^2/M := by positivity
  have w := folded_sum B (q*r) ha
  have s := selected_sum B (q*r) ha
  have u := (w.sub s).abs.tsum_le_tsum (folded_change B (q*r) (t^2/M)) (loss_sum _ ha)
  have v := (norm_tsum_le_tsum_norm (w.sub s).norm)
  simp only [Real.norm_eq_abs] at v
  rw [← folded_transform _ _ hM ht,active,← mul_sub,abs_mul,abs_of_pos ht,← w.tsum_sub s]
  refine (mul_le_mul_of_nonneg_left (v.trans (u.trans (loss_pair hN hq hr ha))) ht.le).trans_eq ?_
  have n : 0 < (N:ℝ) := by exact_mod_cast hN
  field_simp

end
end GoldbachResearchWide.PF06.Gaussian

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

structure Sized (N : ℕ) (M : ℝ) : Prop where
  large : 2 ≤ N
  lower : 16*N ≤ M

structure Modulus (N q : ℕ) : Prop where
  lower : N ≤ q
  upper : q ≤ 4*N
  odd : Odd q
  squarefree : Squarefree q
  rough : Rough N q

structure Family (N : ℕ) (S : Finset ℕ) : Prop where
  member : ∀ q ∈ S, Modulus N q
  coprime : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → q.Coprime r

def Aligned (S : Finset ℕ) := ∀ q ∈ S, ∀ r ∈ S, q % 4 = r % 4

variable {N q r : ℕ} {M : ℝ} {S U : Finset ℕ}

theorem Sized.pos (h : Sized N M) : 0 < M := by
  have : 0 < N := by have := h.large; omega
  exact lt_of_lt_of_le (by positivity) h.lower

theorem Sized.initial (h : Sized N M) : 0 < N := by have := h.large; omega

theorem Modulus.pos (h : Modulus N q) : 0 < q := Nat.pos_of_ne_zero h.squarefree.ne_zero

theorem Family.restrict (h : Family N S) (v : U ⊆ S) : Family N U :=
  ⟨fun q hq => h.member q (v hq),fun q hq r hr => h.coprime q (v hq) r (v hr)⟩

theorem Family.size (h : Family N S) : S.card ≤ 4*N := by
  have b : S ⊆ Icc 1 (4*N) := fun q hq =>
    mem_Icc.mpr ⟨(h.member q hq).pos,(h.member q hq).upper⟩
  simpa using card_le_card b

def scale (M : ℝ) (q r : ℕ) := M / √((q:ℝ)*r)

theorem scale_pos (h : 0 < M) (a : 0 < q) (b : 0 < r) : 0 < scale M q r := by
  unfold scale
  positivity

theorem scale_squared (h : 0 < M) (a : 0 < q) (b : 0 < r) :
    (scale M q r)^2/M = M/(q*r : ℕ) := by
  rw [scale,div_pow,sq_sqrt (by positivity),Nat.cast_mul]
  field_simp

theorem scale_one (h : Sized N M) (a : Modulus N q) (b : Modulus N r) :
    1 ≤ scale M q r := by
  have n := h.initial
  have z := a.pos
  have w := b.pos
  have l : (q:ℝ)*r ≤ (4*(N:ℝ))^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul a.upper b.upper
  rw [scale,le_div_iff₀ (by positivity),one_mul]
  exact ((Real.sqrt_le_iff.mpr ⟨by positivity,l⟩)).trans ((show 4*(N:ℝ) ≤ 16*N by gcongr;norm_num).trans h.lower)

theorem scale_tail (h : Sized N M) (a : Modulus N q) (b : Modulus N r) :
    exp (-((scale M q r)^2/M * (N^2:ℕ))) ≤ 1/(N:ℝ) := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from h.initial)
  have v := a.pos
  have w := b.pos
  have l : ((q*r:ℕ):ℝ) ≤ 16*(N:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul a.upper b.upper).trans
      (show 4*N*(4*N) ≤ 16*N^2 by ring_nf; exact le_rfl)
  rw [exp_neg,one_div,inv_le_inv₀ (by positivity) (by positivity),← Real.log_le_iff_le_exp
    (by positivity),scale_squared h.pos v w,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left l (Real.log_nonneg n)).trans
  have u := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by positivity)
  rw [Nat.cast_pow]
  exact le_trans (show _ ≤ 16*N*(N:ℝ)^2 by nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg (N:ℝ))]) (mul_le_mul_of_nonneg_right h.lower (sq_nonneg (N:ℝ)))

theorem first_pair (h : Sized N M) (a : Modulus N q) (b : Modulus N r) :
    transform (N^2) (q*r) M 1 ≤ active (N^2) (q*r) (1/M) + 12*M/N := by
  have u := (abs_le.mp (active_pair (N^2) h.initial a.rough b.rough h.pos zero_lt_one)).2
  rw [one_pow,one_mul,one_mul] at u
  linarith

theorem dual_pair (h : Sized N M) (a : Modulus N q) (b : Modulus N r) :
    scale M q r * theta (q*r) ((scale M q r)^2/M) ≤
      transform (N^2) (q*r) M (scale M q r) + 15*M/N := by
  let t := scale M q r
  have v : 1 ≤ t := scale_one h a b
  have p : 0 < t := zero_lt_one.trans_le v
  have n := h.initial
  have z := h.pos
  have g := (abs_le.mp (active_pair (N^2) n a.rough b.rough z p)).1
  have s := mul_le_mul_of_nonneg_left (selected_main (q*r) (show 0 < t^2/M by positivity) (N^2)) p.le
  change t * _ ≤ transform (N^2) (q*r) M t + _
  apply s.trans
  rw [mul_add]
  have e : t * (3 * exp (-(t^2/M*(N^2:ℕ))) / (t^2/M)) ≤ 3*M/(t*N) := by
    refine le_trans (b:=t * (3 * (1/(N:ℝ)) / (t^2/M))) ?_ ?_
    · gcongr
      exact scale_tail h a b
    · apply le_of_eq; field_simp
  have c : 15*M/(t*N) ≤ 15*M/N :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) v)
  rw [show 15*M/(t*N) = 12*M/(t*N)+3*M/(t*N) by ring] at c
  unfold active at g
  linarith

theorem off_pair (hp : Reciprocity) (h : Sized N M) (a : Modulus N q) (b : Modulus N r)
    (c : q.Coprime r) (d : q % 4 = r % 4) :
    theta (q*r) (1/M) ≤ transform (N^2) (q*r) M (scale M q r) + 15*M/N := by
  have w : 1 < q*r := lt_of_lt_of_le (h.large.trans a.lower : 1 < q)
    (Nat.le_mul_of_pos_right _ b.pos)
  have v : q*r % 4 = 1 := by
    rw [Nat.mul_mod,d]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp b.odd) with m|m <;> rw [m]
  have z := hp (q*r) w ((Nat.squarefree_mul c).mpr ⟨a.squarefree,b.squarefree⟩)
    (a.odd.mul b.odd) v M h.pos
  rw [← scale_squared h.pos a.pos b.pos,Nat.cast_mul] at z
  rw [z]
  exact dual_pair h a b

theorem kernel_nonneg (c : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kernel c t :=
  tsum_nonneg fun _ => mul_nonneg ht (weight_pos _ _).le

theorem diagonal_nonneg (N : ℕ) {q : ℕ} (v : 0 < q) (h : 0 < M) :
    0 ≤ transform N (q*q) M (scale M q q) := by
  apply sum_nonneg
  intro b _
  rw [jac_mul v.ne' v.ne']
  exact mul_nonneg (mul_self_nonneg _) (kernel_nonneg _ (scale_pos h v v).le)

theorem pair_bound (hp : Reciprocity) (h : Sized N M)
    (f : Family N S) (a : Aligned S) (u : q ∈ S) (v : r ∈ S) :
    theta (q*r) (1/M) ≤ transform (N^2) (q*r) M (scale M q r) + 15*M/N +
      (if q = r then 3*M else 0) := by
  split
  next e =>
    subst r
    have z := h.pos
    have n := h.initial
    apply le_add_of_nonneg_of_le
    · exact add_nonneg (diagonal_nonneg (N^2) (f.member q u).pos z) (by positivity)
    · exact (theta_le _ (by positivity)).trans_eq (by field_simp)
  next e =>
    rw [add_zero]
    exact off_pair hp h (f.member q u) (f.member r v) (f.coprime q u r v e) (a q u r v)

end
end GoldbachResearchWide.PF06.Gaussian

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

variable {N : ℕ} {M : ℝ} {S : Finset ℕ}

def response (S : Finset ℕ) (b : ℕ) := ∑ q ∈ S, jac q b

def score (N : ℕ) (S : Finset ℕ) := ∑ b ∈ basis N, (response S b)^2

def quadratic (S : Finset ℕ) (b : ℕ) (u : ℕ → ℕ → ℝ) :=
  ∑ q ∈ S, ∑ r ∈ S, jac q b * jac r b * u q r

def measure (N : ℕ) (S : Finset ℕ) (M : ℝ) (u : ℕ → ℕ → ℝ) :=
  ∑ b ∈ basis N, quadratic S b (fun q r => kernel (factor M b) (u q r))

theorem quadratic_constant (S : Finset ℕ) (b : ℕ) (t : ℝ) :
    quadratic S b (fun _ _ => t) = (response S b)^2 * t := by
  rw [quadratic,response,sq,sum_mul_sum,sum_mul]
  simp only [sum_mul]

theorem measure_constant (N : ℕ) (S : Finset ℕ) (M t : ℝ) :
    measure N S M (fun _ _ => t) =
      ∑ b ∈ basis N, (response S b)^2 * kernel (factor M b) t := by
  simp only [measure,quadratic_constant]

theorem measure_eq (B : ℕ) (f : Family N S) (M : ℝ) (u : ℕ → ℕ → ℝ) :
    measure B S M u = ∑ q ∈ S, ∑ r ∈ S, transform B (q*r) M (u q r) := by
  unfold measure quadratic transform
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r hr => sum_congr rfl fun b _ => by
    rw [jac_mul (f.member _ hq).pos.ne' (f.member _ hr).pos.ne']

theorem sum_pool (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (h : ∀ d, Summable (w d)) :
    Summable (fun i => ∑ q ∈ S, ∑ r ∈ S, w (q*r) i) ∧
    (∑' i, ∑ q ∈ S, ∑ r ∈ S, w (q*r) i) = ∑ q ∈ S, ∑ r ∈ S, ∑' i, w (q*r) i := by
  have u (q : ℕ) (_ : q ∈ S) : Summable (fun i => ∑ r ∈ S, w (q*r) i) :=
    summable_sum (f := fun r i => w (q*r) i) fun r _ => h _
  refine ⟨summable_sum (f := fun q i => ∑ r ∈ S, w (q*r) i) u,?_⟩
  rw [Summable.tsum_finsetSum (f := fun q i => ∑ r ∈ S, w (q*r) i) u]
  exact sum_congr rfl fun q _ =>
    Summable.tsum_finsetSum (f := fun r i => w (q*r) i) fun _ _ => h _

theorem selected_pool (B : ℕ) (f : Family N S) {a : ℝ} (ha : 0 < a) :
    (∑ q ∈ S, ∑ r ∈ S, active B (q*r) a) ≤ ∑ q ∈ S, ∑ r ∈ S, theta (q*r) a := by
  obtain ⟨u,e⟩ := sum_pool S (fun d => selected B d a) (fun d => selected_sum B d ha)
  obtain ⟨v,g⟩ := sum_pool S (fun d => wave d a) (fun d => wave_sum d ha)
  rw [show (∑ q ∈ S, ∑ r ∈ S, active B (q*r) a) = _ from e.symm,
    show (∑ q ∈ S, ∑ r ∈ S, theta (q*r) a) = _ from g.symm]
  apply u.tsum_le_tsum _ v
  intro i
  by_cases h : base i ≤ B
  · simp [selected,h]
  · simp only [selected,h,↓reduceIte,sum_const_zero]
    have b : (∑ q ∈ S, ∑ r ∈ S, wave (q*r) a i) =
        (∑ q ∈ S, jac q ((i:ℤ)+1))^2 * sequence a i := by
      rw [sq,sum_mul_sum,sum_mul]
      refine sum_congr rfl fun q hq => ?_
      rw [sum_mul]
      exact sum_congr rfl fun r hr => by
        rw [wave,jac_mul (f.member _ hq).pos.ne' (f.member _ hr).pos.ne']
    rw [b]
    exact mul_nonneg (sq_nonneg _) (sequence_pos _ _).le

theorem total_errors (h : Sized N M) (f : Family N S) :
    (∑ q ∈ S, ∑ r ∈ S, ((12*M/N+15*M/N) + if q = r then 3*M else 0)) ≤
      111*M*S.card := by
  have s : (S.card:ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast f.size
  have n : 0 < (N:ℝ) := by exact_mod_cast h.initial
  have z := h.pos
  have w (q : ℕ) (hq : q ∈ S) : (∑ r ∈ S,
      ((12*M/N+15*M/N) + if q = r then 3*M else 0)) ≤ 111*M := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hq]
    refine (add_le_add_left (mul_le_mul_of_nonneg_right s (by positivity)) _).trans_eq ?_
    field_simp
    ring
  exact (sum_le_sum w).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem comparison (hp : Reciprocity) (h : Sized N M) (f : Family N S) (a : Aligned S) :
    measure (N^2) S M (fun _ _ => 1) ≤ measure (N^2) S M (scale M) + 111*M*S.card := by
  rw [measure_eq _ f,measure_eq _ f]
  have u := selected_pool (N^2) f (show 0 < 1/M from one_div_pos.mpr h.pos)
  have v := total_errors h f
  apply le_trans _ (add_le_add_right v _)
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr u)
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  linarith only [first_pair h (f.member _ hq) (f.member _ hr),pair_bound hp h f a hq hr]

end
end GoldbachResearchWide.PF06.Gaussian

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

theorem clearance_le : clearance ≤ 1/2 := by
  unfold clearance
  gcongr
  exact exp_le_one_iff.mpr (by norm_num)

theorem first_drop {c : ℝ} (hc : 0 < c) :
    exp (-c) - exp (-(16*c)) ≤ kernel c 1 - kernel c 2 := by
  have a : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have v := (portion_tends hc (by norm_num : (0:ℝ)<1)).comp a
  have w := portion_tends hc (by norm_num : (0:ℝ)<2)
  apply ge_of_tendsto (v.sub w)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [portion_double]
  let d (i : ℕ) := weight c (2*i+1) - weight c (2*i+2)
  have e : exp (-c) - exp (-(16*c)) = d 0 := by unfold d weight; norm_num;ring_nf
  rw [e]
  exact single_le_sum (f := d)
    (fun i _ => sub_nonneg.mpr (weight_anti hc.le (by positivity) (by linarith)))
    (mem_range.mpr hn)

theorem weighted_gap {c : ℝ} (hc : 0 < c) :
    kernel c 16 + clearance * exp (-c) ≤ kernel c 1 := by
  rcases le_total c 1 with h|h
  · have e := even_gap hc h (show 0 < 8 by decide)
    norm_num at e
    exact le_trans (add_le_add_right
      (mul_le_of_le_one_right clearance_pos.le (exp_le_one_iff.mpr (by linarith))) _) e
  have b : exp (-(16*c)) ≤ exp (-c)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    have a : (2:ℝ) ≤ exp (15*c) := by linarith [add_one_le_exp (15*c)]
    apply le_trans (mul_le_mul_of_nonneg_left a (exp_pos _).le)
    rw [← exp_add]
    apply le_of_eq
    congr 1
    ring
  have e := kernel_multiples hc (show (0:ℝ)<2 by norm_num) (show 0 < 8 by decide)
  norm_num at e
  linarith [first_drop hc,mul_le_mul_of_nonneg_right clearance_le (exp_pos (-c)).le]

def weightScore (N : ℕ) (M : ℝ) (S : Finset ℕ) :=
  ∑ b ∈ basis (N^2), exp (-(factor M b)) * response S b ^ 2

theorem weightScore_nonneg (N : ℕ) (M : ℝ) (S : Finset ℕ) :
    0 ≤ weightScore N M S := sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem measure_gap (N : ℕ) {M : ℝ} (hM : 0 < M) (S : Finset ℕ) :
    measure (N^2) S M (fun _ _ => 16) + clearance * weightScore N M S ≤
      measure (N^2) S M (fun _ _ => 1) := by
  rw [measure_constant,measure_constant,weightScore,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  have g := weighted_gap (factor_pos hM (show 0 < b from (mem_Icc.mp (mem_filter.mp hb).1).1))
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (response S b))]

theorem score_le {N : ℕ} {M : ℝ} (h : Sized N M) (S : Finset ℕ) :
    score N S ≤ 3 * weightScore N M S := by
  have n := h.initial
  have z := h.pos
  have sub : basis N ⊆ basis (N^2) := by
    intro b hb
    obtain ⟨v,w⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp v).1,(mem_Icc.mp v).2.trans
      (Nat.le_self_pow (by decide) _)⟩,w⟩
  rw [score,weightScore,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => by positivity))
  refine sum_le_sum fun b hb => ?_
  have be : (b:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hb).1).2
  have bo : (b:ℝ)/M ≤ 1/16 := by rw [div_le_div_iff₀ z (by norm_num)];linarith [h.lower]
  have f : factor M b ≤ 1 := by
    have v := mul_le_mul pi_lt_four.le (pow_le_pow_left₀ (by positivity) bo 2)
      (sq_nonneg _) (by norm_num)
    exact v.trans (by norm_num)
  have w : 1 ≤ 3 * exp (-(factor M b)) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
    exact (exp_le_exp.mpr f).trans (by linarith [exp_one_lt_d9])
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) w

end
end GoldbachResearchWide.PF06.Gaussian

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def suffix (S : Finset ℕ) (A i : ℕ) := S.filter fun q => i < q-A

theorem suffix_sub (S : Finset ℕ) (A i : ℕ) : suffix S A i ⊆ S := filter_subset _ S

def across (G : ℕ → ℕ → ℝ) (i j : ℕ) :=
  (G (i+1) (j+1) - G (i+1) j) - (G i (j+1) - G i j)

variable {S : Finset ℕ} {A D : ℕ}

theorem abel (a : ∀ q ∈ S, q-A ≤ D) (b : ℕ) (g : ℕ → ℝ) :
    (∑ q ∈ S, jac q b * g (q-A)) = response S b * g 0 +
      ∑ i ∈ range D, response (suffix S A i) b * (g (i+1)-g i) := by
  have h (i : ℕ) : response (suffix S A i) b * (g (i+1)-g i) =
      ∑ q ∈ S, if i < q-A then jac q b * (g (i+1)-g i) else 0 := by
    rw [response,suffix,sum_mul,sum_filter]
  simp_rw [h]
  rw [sum_comm,response,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have f : (range D).filter (fun i => i < q-A) = range (q-A) := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun v => v.trans_le (a q hq)
  rw [← sum_filter,f,← mul_sum,sum_range_sub]
  ring

theorem double_abel (a : ∀ q ∈ S, q-A ≤ D) (b : ℕ) (G : ℕ → ℕ → ℝ) :
    quadratic S b (fun q r => G (q-A) (r-A)) =
      response S b ^ 2 * G 0 0 +
      (∑ j ∈ range D, response S b * response (suffix S A j) b * (G 0 (j+1)-G 0 j)) +
      (∑ i ∈ range D, response (suffix S A i) b * response S b * (G (i+1) 0-G i 0)) +
      ∑ i ∈ range D, ∑ j ∈ range D,
        response (suffix S A i) b * response (suffix S A j) b * across G i j := by
  let f (i : ℕ) := ∑ r ∈ S, jac r b * G i (r-A)
  have w : quadratic S b (fun q r => G (q-A) (r-A)) =
      ∑ q ∈ S, jac q b * f (q-A) := by
    unfold quadratic f
    simp only [mul_sum,mul_assoc]
  have h (i : ℕ) : f (i+1)-f i = response S b * (G (i+1) 0-G i 0) +
      ∑ j ∈ range D, response (suffix S A j) b * across G i j := by
    have v := abel a b (fun j => G (i+1) j - G i j)
    unfold f across
    rw [← sum_sub_distrib]
    convert v using 1
    · exact sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      ring
  rw [w,abel a b f,show f 0 = _ from abel a b (G 0)]
  simp only [h,mul_add,mul_sum,sum_add_distrib,sq,mul_assoc,add_assoc]

def Dominates (N : ℕ) (M : ℝ) (S : Finset ℕ) (B : ℝ) :=
  ∀ U ⊆ S, weightScore N M U ≤ B

theorem extremizer (N : ℕ) (M : ℝ) (S : Finset ℕ) :
    ∃ U ⊆ S, Dominates N M S (weightScore N M U) := by
  obtain ⟨U,u,v⟩ := S.powerset.exists_max_image (weightScore N M) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact ⟨U,mem_powerset.mp u,fun V h => v V (mem_powerset.mpr h)⟩

theorem Dominates.cross {N : ℕ} {M B d : ℝ} {U V : Finset ℕ}
    (h : Dominates N M S B) (u : U ⊆ S) (v : V ⊆ S) (hd : 0 ≤ d)
    (f : ℕ → ℝ) (a : ∀ b ∈ basis (N^2), |f b| ≤ d * exp (-(factor M b))) :
    ∑ b ∈ basis (N^2), response U b * response V b * f b ≤ d * B := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  have z := mul_le_mul_of_nonneg_left (add_le_add (h U u) (h V v)) hd
  apply le_trans _ (z.trans_eq (by ring))
  rw [weightScore,weightScore,← sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  have g := two_mul_le_add_sq |response U b| |response V b|
  rw [sq_abs,sq_abs] at g
  apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
  rw [abs_mul,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a b hb)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ d * exp (-(factor M b)) by positivity)]

end
end GoldbachResearchWide.PF06.Gaussian

namespace GoldbachResearchWide.PF06.Gaussian
open Real Finset Filter
open scoped Topology
noncomputable section

def bend (z : ℝ) := (1-24*z+16*z^2)*exp (-z)
def envelope (z : ℝ) := (113+88*z+16*z^2)*exp (-z)

theorem tail₂_anti {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (1+b+b^2/2)*exp (-b) ≤ (1+a+a^2/2)*exp (-a) := by
  have e := Real.sum_le_exp_of_nonneg (sub_nonneg.mpr h) 3
  norm_num [sum_range_succ,Nat.factorial] at e
  apply le_of_mul_le_mul_right _ (exp_pos b)
  rw [mul_assoc,mul_assoc (1+a+a^2/2),← exp_add,neg_add_cancel,exp_zero,mul_one,
    ← exp_add,neg_add_eq_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  nlinarith [mul_nonneg ha (sq_nonneg (b-a)),mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h),
    mul_nonneg (sq_nonneg a) (sq_nonneg (b-a))]

theorem envelope_change {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    |psi b - psi a| ≤ envelope a - envelope b ∧
    |bend b - bend a| ≤ envelope a - envelope b := by
  have e₀ := exp_le_exp.mpr (neg_le_neg h)
  have e₁ := exp_tail_anti ha h
  have e₂ := tail₂_anti ha h
  unfold psi bend envelope
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem envelope_anti {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : envelope b ≤ envelope a :=
  sub_nonneg.mp ((abs_nonneg _).trans (envelope_change ha h).1)

theorem envelope_pos {a : ℝ} (ha : 0 ≤ a) : 0 < envelope a := by
  unfold envelope
  positivity

theorem envelope_zero {a : ℝ} (ha : 0 ≤ a) : |exp (-a)| ≤ envelope a := by
  rw [abs_of_pos (exp_pos _),envelope]
  exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith [sq_nonneg a])

theorem envelope_first {a : ℝ} (ha : 0 ≤ a) : |psi a| ≤ envelope a := by
  rw [psi,envelope,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a]

theorem envelope_second {a : ℝ} (ha : 0 ≤ a) : |bend a| ≤ envelope a := by
  rw [bend,envelope,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a]

theorem envelope_exp {a : ℝ} (ha : 0 ≤ a) : envelope a ≤ 500 * exp (-(a/2)) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ a/2 by positivity) 3
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [envelope,show -(a/2) = a/2 + -a by ring,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith [sq_nonneg a]

theorem envelope_initial {c t : ℝ} (hc : 0 < c) (ht : 2 ≤ t) :
    envelope (c*t^4) ≤ 500 * exp (-c) := by
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 4) hc.le
  apply (envelope_exp (by positivity)).trans
  gcongr
  linarith

theorem envelope_final {c t x : ℝ} (hc : 0 < c) (ht : 2 ≤ t) (hx : 1 ≤ x)
    (h : 1 ≤ c*x) :
    x * envelope (c*t^4*x^4) ≤ 500 * exp (-c) := by
  have a : c ≤ c*x^4 := le_mul_of_one_le_right hc.le (one_le_pow₀ hx)
  have b : x ≤ c*x^4 := calc
    x ≤ c*x*x := le_mul_of_one_le_left (by positivity) h
    _ = c*x^2 := by ring
    _ ≤ _ := by gcongr; norm_num
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) ht 4) hc.le) (show 0 ≤ x^4 by positivity)
  apply (mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp x))
    (envelope_exp (show 0 ≤ c*t^4*x^4 by positivity))
    (envelope_pos (by positivity)).le (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  gcongr
  linarith

theorem bend_deriv (c x : ℝ) :
    HasDerivAt (fun t => t * psi (c*t^4)) (bend (c*x^4)) x := by
  have d := ((hasDerivAt_id' x).fun_pow 4).const_mul c
  have h := (hasDerivAt_id' x).fun_mul (((d.const_mul 4).const_sub 1).fun_mul d.neg.exp)
  convert h using 1
  all_goals simp [bend,psi]
  ring

end
end GoldbachResearchWide.PF06.Gaussian
