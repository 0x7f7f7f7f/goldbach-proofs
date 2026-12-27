import Conjectures.TriangleLogSaving.Pf06Wide.Part06
import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace GoldbachResearchWide.PF06
open Finset Real Filter
noncomputable section

theorem select_mass {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {b : ℝ} (hb : 0 < b) (h : b ≤ harmonicMass P) :
    ∃ U ⊆ P, b ≤ harmonicMass U ∧ harmonicMass U ≤ b+1 := by
  induction P using Finset.induction_on with
  | empty => simp [harmonicMass] at h; linarith
  | @insert p P n ih =>
    by_cases m : b ≤ harmonicMass P
    · obtain ⟨U,u,a,d⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq)) m
      exact ⟨U,u.trans (subset_insert _ _),a,d⟩
    · refine ⟨insert p P,Subset.refl _,h,?_⟩
      have c : (1:ℝ) ≤ p := by exact_mod_cast (hp p (mem_insert_self _ _)).pos
      rw [harmonicMass,sum_insert n]
      unfold harmonicMass at m
      linarith [inv_le_one_of_one_le₀ c]

def cutoff (F : ℝ) := ⌊exp (exp (3*F/4))⌋₊

def cutheight (F : ℝ) := 2 * ⌈3*F⌉₊

structure Auxiliary (k : ℕ) (F : ℝ) (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  size : ∀ p ∈ P, p ≤ cutoff F
  sep : Disjoint P (testPrimes k 8)
  lower : 3*F/5 ≤ harmonicMass P
  upper : harmonicMass P ≤ F

theorem auxiliary_eventually : ∀ᶠ X : ℕ in atTop,
    ∀ k : ℕ, 0 < k → (k:ℝ) ≤ log X → ∃ P, Auxiliary k (log (log X)) P := by
  obtain ⟨N,h⟩ := column_mass
  have t : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_ge_atTop (1000*((N:ℝ)+1)))] with X a
  intro k hk kl
  let F := log (log X)
  change 1000*((N:ℝ)+1) ≤ F at a
  have hf : 1000 ≤ F := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let Q := (cutoff F+1).primesBelow
  let B := (range k).image primeCol
  have q : exp (3*F/4) ≤ log ((cutoff F:ℝ)+1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have q1 : 3*F/4 ≤ log 4 + harmonicMass Q := by
    have e := Real.log_le_log (exp_pos _) (q.trans (mass_below (cutoff F)))
    rwa [Real.log_exp,Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp] at e
  have b1 : harmonicMass B ≤ F / 10 := by
    have m : log k ≤ F := Real.log_le_log (by positivity) kl
    exact (h k).trans (by linarith)
  have m : harmonicMass Q ≤ harmonicMass (Q \ B) + harmonicMass B := by
    have s : Q ⊆ Q \ B ∪ B := by
      intro p hp
      by_cases e : p ∈ B
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,e⟩)
    unfold harmonicMass
    rw [← sum_union sdiff_disjoint]
    exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity
  have t1 (p : ℕ) (hp : p ∈ Q \ B) := Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1
  have p1 (p : ℕ) (hp : p ∈ Q \ B) : p.Prime := (t1 p hp).2
  have w : 3*F/5 ≤ harmonicMass (Q \ B) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  obtain ⟨P,s,lo,hi⟩ := select_mass p1 (by linarith) w
  refine ⟨P,fun p u => p1 p (s u),fun p u => Nat.le_of_lt_succ (t1 p (s u)).1,?_,lo,
    by linarith⟩
  exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp (s u)).2 (mem_filter.mp v).1

theorem Auxiliary.density {P : Finset ℕ} {k : ℕ} {F : ℝ} (h : Auxiliary k F P)
    (hf : 0 < F) : brunDensity P (cutheight F) ≤ 2 * exp (-(3*F/5)) := by
  apply brun_small h.prime hf h.lower h.upper
  unfold cutheight
  push_cast
  linarith [Nat.le_ceil (3*F)]

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06
open Finset Real
noncomputable section

theorem rootBit_value {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    rootBit p z = (quadraticChar (ZMod p) z : ℝ) + if z = 0 then 1 else 0 := by
  unfold rootBit
  simp only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,
    ZMod.natCast_zmod_val]
  by_cases a : z = 0
  · simp [a]
  rcases sq_eq_one_iff.mp (quadraticChar_sq_one a) with h|h <;> norm_num [h,a]

theorem sign_sum {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (u : RootFamily) :
    ∑ x ∈ range p, shifted u p x = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq : ∑ z : ZMod p, rootBit p (u p - z) = ∑ x ∈ range p, shifted u p x := by
    refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr (ZMod.val_lt z))
      (fun _ _ _ _ h => ZMod.val_injective p h) ?_ ?_
    · intro x hx
      exact ⟨x,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx)]⟩
    · intro z _
      rw [shifted,ZMod.natCast_zmod_val]
  rw [← eq]
  have f : ∑ z : ZMod p, rootBit p (u p - z) = ∑ z : ZMod p, rootBit p z :=
    (Equiv.subLeft (u p)).sum_comp (rootBit p)
  have a : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [f]
  simp only [rootBit_value,sum_add_distrib,← Int.cast_sum,quadraticChar_sum_zero a]
  simp

theorem signal_sum {T : Finset ℕ} {F : ℝ} (ht : Tame F T) (u : RootFamily) :
    ∑ x ∈ range (PF.modP T), signal (shifted u) T x = 1 := by
  have per (p : ℕ) (_ : p ∈ T) (x : ℕ) : shifted u p (x+p) = shifted u p x := by
    simp [shifted]
  unfold signal
  rw [PF.crt_sum T (fun p h => (ht p h).1) (shifted u) per]
  exact prod_eq_one fun p h => sign_sum (ht p h).1 (ht p h).2.1 u

theorem periodic_prefix {f : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hp : Function.Periodic f d) (hf : ∀ x, |f x| = 1)
    (s : ∑ x ∈ range d, f x = 1) (N : ℕ) :
    |(∑ x ∈ range N, f x) - N / (d:ℝ)| ≤ 2 * d := by
  let t := N / d
  let r := N % d
  have e : d*t + r = N := Nat.div_add_mod _ _
  have h : r < d := Nat.mod_lt _ hd
  have a : (∑ x ∈ range N, f x) =
      (t : ℝ) + ∑ x ∈ range r, f (d*t+x) := by
    rw [← e,sum_range_add,PF.sum_period_mul hp,s,mul_one]
  have b : (N:ℝ) / d = t + (r:ℝ)/d := by
    have u : (d:ℝ)*t + r = N := by exact_mod_cast e
    rw [← u]
    field_simp
  have c := abs_sum_le_sum_abs (fun x => f (d*t+x)) (range r)
  simp only [hf,sum_const,card_range,nsmul_eq_mul,mul_one] at c
  have low : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hi : (r:ℝ) ≤ d := by exact_mod_cast h.le
  have v : (r:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr hi
  rw [a,b,add_sub_add_left_eq_sub]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/d)]
  linarith

def noise (X : ℕ) (F : ℝ) (m : ℕ) := exp (-(cost F m)) * X

theorem noise_lower {X a b m : ℕ} {F V : ℝ} (h : Schedule (log X) F a b m V) (hx : 0 < X) :
    exp (log X / 2) ≤ (exp (-V) * X) := by
  calc
    _ ≤ exp (-V + log X) := Real.exp_le_exp.mpr (by linarith [cost_zero h,h.big,h.upper])
    _ = _ := by rw [Real.exp_add,Real.exp_log (by positivity)]

theorem prefix_approx {X a b m n : ℕ} {F V : ℝ} {T : Finset ℕ}
    (h : Schedule (log X) F a b m V) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (u : RootFamily) (hn : n ≤ 2*X) :
    |(∑ x ∈ range n, signal (shifted u) T x) - (n:ℝ) / PF.modP T| ≤ 50 * (exp (-V) * X) := by
  have pd := modP_pos (P := T) (fun p hp => (ht p hp).1)
  rcases le_total T.card (2*a) with sm|lg
  · apply (periodic_prefix pd (field_period u T)
      (signal_abs (shifted_binary u T) (Subset.refl T)) (signal_sum ht u) n).trans
    have z : (PF.modP T : ℝ) ≤ (exp (-V) * X) := (tiny_mask h ht sm).trans (noise_lower h hx)
    linarith [Nat.cast_nonneg (α := ℝ) (PF.modP T)]
  · obtain ⟨P,sub,e,hp⟩ := large_core h lg
    have mp : PF.modP P ≤ PF.modP T := prod_le_prod_of_subset_of_one_le sub
      fun p a _ => (ht p a).1.pos
    have lo : exp (V) ≤ (PF.modP T : ℝ) := by
      apply le_trans _ (Nat.cast_le.mpr mp)
      apply le_trans _ (core_product hp)
      rw [e]
      exact Real.exp_le_exp.mpr (by linarith [cost_zero h,h.big,h.lower])
    have u1 : (n : ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hn
    have v : (n:ℝ)/PF.modP T ≤ 2 * (exp (-V) * X) := calc
      _ ≤ (2*(X:ℝ))/exp (V) := by gcongr
      _ = _ := by rw [Real.exp_neg]; ring
    have s := iterated_sum (l := 0) h ht hx lg limit u hn
    rw [Nat.Ico_zero_eq_range] at s
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/PF.modP T)]
    linarith

end
end GoldbachResearchWide.PF06

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {p : ℕ} [NeZero p]

def UnitSign (f : ZMod p → ℝ) : Prop := ∀ x, |f x| = 1

def delta (f : ZMod p → ℝ) (h x : ZMod p) := f x * f (x+h)
def defect (f : ZMod p → ℝ) := (p:ℝ) - |∑ x, f x|
def dist (f : ZMod p → ℝ) (h : ZMod p) := (p:ℝ) - ∑ x, delta f h x

variable {f : ZMod p → ℝ}

omit [NeZero p] in
theorem UnitSign.diff (w : UnitSign f) (h : ZMod p) : UnitSign (delta f h) := by
  intro x
  rw [delta,abs_mul,w,w,one_mul]

theorem defect_nonneg (w : UnitSign f) : 0 ≤ defect f := by
  apply sub_nonneg.mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [w _,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,le_refl]

theorem defect_le (f : ZMod p → ℝ) : defect f ≤ p := sub_le_self _ (abs_nonneg _)

theorem dist_eq (f : ZMod p → ℝ) (h : ZMod p) :
    dist f h = ∑ x, (1 - f x * f (x+h)) := by
  simp only [dist,delta,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]

theorem dist_total (f : ZMod p → ℝ) :
    ∑ h, dist f h = (2*(p:ℝ)-defect f)*defect f := by
  have e : ∑ h, ∑ x, delta f h x = (∑ x, f x) * ∑ x, f x := by
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold delta
    rw [← mul_sum,show (∑ h, f (x+h)) = ∑ x, f x from Equiv.sum_comp (Equiv.addLeft x) f]
  rw [show (∑ h, dist f h) = ∑ h, ((p:ℝ) - ∑ x, delta f h x) from rfl,
    sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,e,defect]
  nlinarith only [sq_abs (∑ x, f x)]

private theorem sign_pair {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
    1-a*b ≤ (1-a)+(1-b) ∧ 1-a*b ≤ (1+a)+(1+b) := by
  rcases (abs_eq zero_le_one).mp ha with rfl|rfl <;>
    rcases (abs_eq zero_le_one).mp hb with rfl|rfl <;> norm_num

theorem dist_bound (w : UnitSign f) (h : ZMod p) : dist f h ≤ 2*defect f := by
  have a : (∑ x, f (x+h)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight h) f
  have u := sum_le_sum (s := univ) fun x _ => (sign_pair (w x) (w (x+h))).1
  have v := sum_le_sum (s := univ) fun x _ => (sign_pair (w x) (w (x+h))).2
  simp only [sum_add_distrib,sum_sub_distrib,a,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one] at u v
  rw [dist,defect]
  unfold delta
  rcases le_total 0 (∑ x, f x) with b|b
  · rw [abs_of_nonneg b]
    linarith
  · rw [abs_of_nonpos b]
    linarith

theorem dist_triangle (w : UnitSign f) (h k : ZMod p) :
    dist f (h+k) ≤ dist f h + dist f k := by
  have e : (∑ x, delta f k (x+h)) = ∑ x, delta f k x :=
    Equiv.sum_comp (Equiv.addRight h) (delta f k)
  have v := sum_le_sum (s := univ) fun x _ =>
    (sign_pair (w.diff h x) (w.diff k (x+h))).1
  have a (x : ZMod p) : delta f h x * delta f k (x+h) = delta f (h+k) x := by
    unfold delta
    rw [add_assoc,mul_assoc,← mul_assoc (f (x+h)),← sq,← sq_abs,w,one_pow,one_mul]
  simp only [a,sum_add_distrib,sum_sub_distrib,e,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one] at v
  unfold dist
  linarith

theorem dist_double (w : UnitSign f) (h : ZMod p) :
    dist f (h+h) ≤ 2*defect (delta f h) := by
  have e : dist (delta f h) h = dist f (h+h) := by
    unfold dist
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold delta
    rw [add_assoc,mul_assoc,← mul_assoc (f (x+h)),← sq,← sq_abs,w,one_pow,one_mul]
  rw [← e]
  exact dist_bound (w.diff h) h

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {p : ℕ} [NeZero p] {f : ZMod p → ℝ}

def ball (f : ZMod p → ℝ) (t : ℝ) := univ.filter fun h => dist f (h+h) ≤ t

theorem ball_mem {t : ℝ} {h : ZMod p} : h ∈ ball f t ↔ dist f (h+h) ≤ t := by
  simp [ball]

theorem ball_nonempty (w : UnitSign f) {t : ℝ} (ht : 0 ≤ t) : (ball f t).Nonempty := by
  refine ⟨0,ball_mem.mpr ?_⟩
  rw [zero_add,dist_eq]
  have a (x : ZMod p) : f x * f (x+0) = 1 := by rw [add_zero,← sq,← sq_abs,w,one_pow]
  simpa only [a,sub_self,sum_const_zero] using ht

theorem ball_add (w : UnitSign f) (a b : ℝ) :
    ball f a + ball f b ⊆ ball f (a+b) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
  rw [ball_mem,add_add_add_comm]
  exact (dist_triangle w _ _).trans (add_le_add (ball_mem.mp hu) (ball_mem.mp hv))

theorem ball_size (hp : p.Prime) (w : UnitSign f) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    min p (n*((ball f t).card-1)+1) ≤ (ball f (n*t)).card := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,zero_add,Nat.cast_zero,zero_mul] using
      (min_le_right p 1).trans (show 1 ≤ (ball f 0).card from
        card_pos.mpr (ball_nonempty w le_rfl))
  | succ n ih =>
    have u := ball_nonempty w ht
    have a := ZMod.cauchy_davenport hp (ball_nonempty w (show 0 ≤ n*t by positivity)) u
    rw [Nat.cast_succ,add_mul (n:ℝ),one_mul]
    apply le_trans _ (card_le_card (ball_add w ((n:ℝ)*t) t))
    refine le_trans ?_ a
    have b := card_pos.mpr u
    rw [Nat.succ_mul]
    omega

theorem ball_full (hp : p.Prime) (hp2 : 2 < p) (w : UnitSign f) {t : ℝ}
    (h : p ≤ (ball f t).card) : defect f ≤ t := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    have n : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr n
  have u : ball f t = univ := by
    apply eq_univ_of_card
    exact le_antisymm (card_le_univ _) (by rwa [ZMod.card])
  have s := sum_le_card_nsmul (univ : Finset (ZMod p)) (fun z => dist f (z+z)) t
    (fun z _ => ball_mem.mp (show z ∈ ball f t by rw [u]; exact mem_univ _))
  have e : ∑ z, dist f (z+z) = ∑ z, dist f z := by
    simpa only [Equiv.mulLeft₀_apply,two_mul] using
      Equiv.sum_comp (Equiv.mulLeft₀ (2:ZMod p) h2) (dist f)
  rw [e,dist_total,card_univ,ZMod.card,nsmul_eq_mul] at s
  have v : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply le_of_mul_le_mul_left _ v
  exact (mul_le_mul_of_nonneg_right (by linarith [defect_le f] : (p:ℝ) ≤
    2*p-defect f) (defect_nonneg w)).trans s

theorem ball_small (hp : p.Prime) (hp2 : 2 < p) (w : UnitSign f) {t : ℝ}
    (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m) (h : (m:ℝ)*t < defect f) :
    ((ball f t).card:ℝ) ≤ (p:ℝ)/m+1 := by
  have a := ball_size hp w ht m
  have b : m*((ball f t).card-1)+1 < p := by
    by_contra! v
    rw [min_eq_left v] at a
    exact h.not_ge (ball_full hp hp2 w a)
  have c := card_pos.mpr (ball_nonempty w ht)
  have u : (↑((ball f t).card-1:ℕ):ℝ) ≤ (p:ℝ)/m := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (by omega : m*((ball f t).card-1) ≤ p)
  rw [Nat.cast_sub (show 1 ≤ (ball f t).card from c),Nat.cast_one] at u
  linarith

theorem few_small (hp : p.Prime) (hp2 : 2 < p) (w : UnitSign f) {t : ℝ}
    (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m) (le : m ≤ p) (h : (m:ℝ)*(2*t) < defect f) :
    ((univ.filter fun a => defect (delta f a) < t).card:ℝ) ≤ 2*p/m := by
  have u : (univ.filter fun a => defect (delta f a) < t) ⊆ ball f (2*t) := by
    intro a ha
    exact ball_mem.mpr ((dist_double w a).trans (by linarith [(mem_filter.mp ha).2]))
  have v : 1 ≤ (p:ℝ)/m := (one_le_div (by positivity)).mpr (by exact_mod_cast le)
  apply le_trans (Nat.cast_le.mpr (card_le_card u))
  apply (ball_small hp hp2 w (by positivity) hm h).trans
  rw [mul_div_assoc]
  linarith

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {p m : ℕ} [NeZero p] {f : ZMod p → ℝ}

def fraction (m : ℕ) := 1-2/(m:ℝ)
def limit (p m : ℕ) := p/(2*(m:ℝ)^2)
def clipped (m : ℕ) (f : ZMod p → ℝ) := min (limit p m) (defect f)

theorem fraction_range (hm : 3 ≤ m) : 0 < fraction m ∧ fraction m ≤ 1 := by
  have z : (3:ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)),
    sub_le_self _ (by positivity)⟩

theorem limit_small (p : ℕ) (hm : 3 ≤ m) : limit p m ≤ (p:ℝ)/m := by
  have z : (3:ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)

theorem clip_nonneg (m : ℕ) (w : UnitSign f) : 0 ≤ clipped m f :=
  le_min (by unfold limit; positivity) (defect_nonneg w)

theorem clip_small (hm : 3 ≤ m) (w : UnitSign f) (lo : defect f ≤ (p:ℝ)/m) :
    fraction m * p * clipped m f ≤ ∑ h, clipped m (delta f h) := by
  have z : (3:ℝ) ≤ m := by exact_mod_cast hm
  have y : (0:ℝ) < m := by linarith
  have u := clip_nonneg m w
  have g := defect_nonneg w
  have r : clipped m f ≤ defect f := min_le_right _ _
  rcases g.eq_or_lt with e|e
  · rw [show clipped m f = 0 from le_antisymm (r.trans e.ge) u,mul_zero]
    exact sum_nonneg fun a _ => clip_nonneg _ (w.diff a)
  have dd : 2*defect f ≤ p := by
    nlinarith [(le_div_iff₀ y).mp lo]
  have sub (h : ZMod p) : dist f h = defect (delta f h) := by
    have a := (dist_bound w h).trans dd
    change (p:ℝ) - ∑ x, delta f h x ≤ p at a
    rw [dist,defect,abs_of_nonneg (by linarith : 0 ≤ ∑ x, delta f h x)]
  have s (h : ZMod p) : clipped m f * dist f h ≤
      2*defect f * clipped m (delta f h) := by
    have a := dist_bound w h
    rw [sub h] at a ⊢
    unfold clipped
    rcases le_total (limit p m) (defect (delta f h)) with b|b
    · rw [min_eq_left b]
      exact (mul_le_mul (min_le_left _ _) a (defect_nonneg (w.diff h))
        (by unfold limit; positivity)).trans_eq (by ring)
    · rw [min_eq_right b]
      exact mul_le_mul_of_nonneg_right (by linarith only [r,e] :
        clipped m f ≤ 2*defect f) (defect_nonneg (w.diff h))
  have a := sum_le_sum (s := univ) fun h _ => s h
  rw [← mul_sum,← mul_sum,dist_total] at a
  have l : 2 * (fraction m * p) ≤ 2*(p:ℝ)-defect f := by
    unfold fraction
    rw [sub_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith [show 0 ≤ (p:ℝ)/m by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < 2*defect f by positivity)
  refine le_trans ?_ a
  linarith only [mul_le_mul_of_nonneg_right l (mul_nonneg u g)]

theorem clip_large (hp : p.Prime) (hp2 : 2 < p) (hm : 3 ≤ m) (le : m ≤ p)
    (w : UnitSign f) (lo : (p:ℝ)/m < defect f) :
    fraction m * p * clipped m f ≤ ∑ h, clipped m (delta f h) := by
  have y : 0 < m := by omega
  have v : (m:ℝ)*(2*limit p m) < defect f := by
    rw [show (m:ℝ)*(2*limit p m) = (p:ℝ)/m by unfold limit; field_simp]
    exact lo
  have u : 0 ≤ limit p m := by unfold limit; positivity
  let small (a : ZMod p) := defect (delta f a) < limit p m
  have a : ((univ.filter small).card:ℝ) ≤ 2*p/m := few_small hp hp2 w u y le v
  have b : ((univ.filter small).card:ℝ) + (univ.filter fun x => ¬ small x).card = p := by
    exact_mod_cast ((card_filter_add_card_filter_not (s := univ) small).trans
      ((card_univ).trans (ZMod.card p)))
  have t : fraction m * p ≤ ((univ.filter fun x => ¬ small x).card:ℝ) := by
    rw [fraction,sub_mul,one_mul,div_mul_eq_mul_div]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right t (clip_nonneg m w))
  rw [← nsmul_eq_mul,← sum_const,← sum_filter_add_sum_filter_not univ small]
  refine le_add_of_nonneg_of_le (sum_nonneg fun h _ => clip_nonneg _ (w.diff h)) ?_
  refine sum_le_sum fun h hh => ?_
  have g : limit p m ≤ defect (delta f h) := le_of_not_gt (mem_filter.mp hh).2
  exact le_min (min_le_left _ _) ((min_le_left _ _).trans g)

theorem clip_mean (hp : p.Prime) (hm : 3 ≤ m) (le : m ≤ p) (w : UnitSign f) :
    fraction m * p * clipped m f ≤ ∑ h, clipped m (delta f h) :=
  (le_or_gt (defect f) ((p:ℝ)/m)).elim (clip_small hm w)
    (clip_large hp (by omega) hm le w)

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def cyclic (S : PF.Roots) (p : ℕ) (x : ZMod p) := PF.loc p (S p) x.val
def truncated (m : ℕ) (S : PF.Roots) (p : ℕ) :=
  min (limit p m) ((p:ℝ) - |∑ x ∈ range p, PF.loc p (S p) x|)
def factor (m s : ℕ) (S : PF.Roots) (p : ℕ) :=
  1 - fraction m ^ s * truncated m S p / p

variable {p m q : ℕ}

theorem cyclic_cast [NeZero p] (S : PF.Roots) (x : ℕ) :
    cyclic S p x = PF.loc p (S p) x := by
  unfold cyclic PF.loc
  simp only [ZMod.natCast_zmod_val]

theorem cyclic_diff [NeZero p] (S : PF.Roots) (h : ℕ) :
    cyclic (PF.diffRoots S h) p = delta (cyclic S p) h := by
  funext x
  unfold cyclic delta
  rw [PF.loc_diff]
  congr 1
  unfold PF.loc
  simp only [Nat.cast_add,ZMod.natCast_zmod_val]

theorem sum_zmod [NeZero p] (f : ZMod p → ℝ) :
    ∑ z, f z = ∑ x ∈ range p, f x := by
  refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr (ZMod.val_lt z))
    (fun _ _ _ _ h => ZMod.val_injective p h) ?_ ?_
  · intro x hx
    exact ⟨x,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx)]⟩
  · intro z _
    rw [ZMod.natCast_zmod_val]

theorem truncated_eq [NeZero p] (S : PF.Roots) (m : ℕ) :
    truncated m S p = clipped m (cyclic S p) := by
  unfold truncated clipped defect
  rw [sum_zmod]
  simp only [cyclic_cast]

theorem truncated_bound [NeZero p] (S : PF.Roots) (m : ℕ) :
    0 ≤ truncated m S p ∧ truncated m S p ≤ (p:ℝ) := by
  rw [truncated_eq]
  exact ⟨clip_nonneg _ (fun _ => PF.loc_abs _ _ _),(min_le_right _ _).trans (defect_le _)⟩

theorem factor_nonneg (p : ℕ) (hp : p.Prime) (hm : 3 ≤ m) (s : ℕ) (S : PF.Roots) :
    0 ≤ factor m s S p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [factor,sub_nonneg,div_le_iff₀ (Nat.cast_pos.mpr hp.pos),one_mul]
  have u := fraction_range hm
  have a := truncated_bound (p := p) S m
  exact (mul_le_of_le_one_left a.1 (pow_le_one₀ u.1.le u.2)).trans a.2

theorem truncated_pullback (hp : p.Prime) (hq : ¬ p ∣ q) (m : ℕ) (S : PF.Roots)
    (hm : 3 ≤ m) (le : m ≤ p) :
    fraction m * p * truncated m S p ≤ ∑ h ∈ range p, truncated m (PF.diffRoots S (q*h)) p := by
  let : Fact p.Prime := ⟨hp⟩
  have u : (q:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff q p).not.mpr hq
  have w : UnitSign (cyclic S p) := fun _ => PF.loc_abs _ _ _
  rw [truncated_eq]
  apply (clip_mean hp hm le w).trans_eq
  let f (x : ZMod p) := clipped m (delta (cyclic S p) x)
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (q:ZMod p) u) f, sum_zmod]
  refine sum_congr rfl fun h _ => ?_
  rw [truncated_eq,cyclic_diff,Nat.cast_mul]
  rfl

theorem factor_period [NeZero p] (m s : ℕ) (S : PF.Roots) (q x : ℕ) :
    factor m s (PF.diffRoots S (q*(x+p))) p = factor m s (PF.diffRoots S (q*x)) p := by
  simp only [factor,truncated_eq,cyclic_diff,Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,add_zero]

theorem factor_mean (hp : p.Prime) (hm : 3 ≤ m) (le : m ≤ p) (hq : ¬ p ∣ q)
    (s : ℕ) (S : PF.Roots) :
    (∑ h ∈ range p, factor m s (PF.diffRoots S (q*h)) p) / (p:ℝ) ≤ factor m (s+1) S p := by
  have v : (0:ℝ) < p := by exact_mod_cast hp.pos
  have u := mul_le_mul_of_nonneg_left (truncated_pullback hp hq m S hm le)
    (pow_nonneg (fraction_range hm).1.le s)
  rw [div_le_iff₀ v]
  simp only [factor,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← sum_div,← mul_sum,pow_succ]
  field_simp
  linarith only [u]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def envelope (X H m s : ℕ) (P : Finset ℕ) (S : PF.Roots) :=
  1/(H:ℝ) + (PF.modP P:ℝ)/X + ∏ p ∈ P, factor m s S p

variable {X H m q r : ℕ} {P : Finset ℕ}

theorem average_product (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p) (hm : 3 ≤ m)
    (hh : 1 ≤ H) (hd : PF.modP P ∣ H) (hq : ∀ p ∈ P, ¬p ∣ q) (S : PF.Roots) (s : ℕ) :
    (∑ h ∈ Icc 1 H, ∏ p ∈ P, factor m s (PF.diffRoots S (q*h)) p) / (H:ℝ) ≤
      ∏ p ∈ P, factor m (s+1) S p := by
  let f (p h : ℕ) := factor m s (PF.diffRoots S (q*h)) p
  have per (p : ℕ) (e : p ∈ P) (h : ℕ) : f p (h+p) = f p h := by
    let : NeZero p := ⟨(hp p e).1.ne_zero⟩
    exact factor_period _ _ _ _ _
  rw [PF.crt_multiple P (fun p h => (hp p h).1) H hh hd f per]
  refine prod_le_prod₀ ?_ fun p e => factor_mean (hp p e).1 hm (hp p e).2 (hq p e) s S
  exact fun p e => div_nonneg (sum_nonneg (fun _ _ =>
    factor_nonneg _ (hp p e).1 hm s _)) (Nat.cast_nonneg _)

theorem average_envelope (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p) (hm : 3 ≤ m)
    (hh : 1 ≤ H) (hd : PF.modP P ∣ H) (hq : ∀ p ∈ P, ¬p ∣ q) (S : PF.Roots) (s X : ℕ) :
    1/(2*H:ℝ) + (∑ h ∈ Icc 1 H, envelope X H m s P (PF.diffRoots S (q*h))) / (2*H) ≤
      envelope X H m (s+1) P S := by
  have v : (0:ℝ) < H := Nat.cast_pos.mpr hh
  have a := average_product hp hm hh hd hq S s
  have b := prod_nonneg (s := P) fun p e => factor_nonneg _ (hp p e).1 hm (s+1) S
  have t : (0:ℝ) ≤ (PF.modP P:ℝ)/X := by positivity
  simp only [envelope,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [mul_comm 2 (H:ℝ)]
  simp only [← div_div,add_div,mul_div_cancel_left₀ _ v.ne']
  linarith only [t,a,b]

theorem complete (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p) (S : PF.Roots) :
    |∑ x ∈ range (PF.modP P), PF.fieldProd P S x| ≤
      (PF.modP P:ℝ) * ∏ p ∈ P, factor m 0 S p := by
  have h := PF.crt_sum P (fun p e => (hp p e).1) (fun p => PF.loc p (S p))
    (fun p _ x => PF.loc_period _ _ _ _ (dvd_refl _))
  unfold PF.fieldProd
  rw [h,abs_prod,PF.modP,Nat.cast_prod,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p e => ?_
  have v : (0:ℝ) < p := Nat.cast_pos.mpr (hp p e).1.pos
  have a := min_le_right (limit p m) ((p:ℝ) - |∑ x ∈ range p, PF.loc p (S p) x|)
  rw [factor,pow_zero,one_mul,mul_sub,mul_one,mul_div_cancel₀ _ v.ne']
  exact le_sub_comm.mp a

theorem initial (hx : 1 ≤ X) (hr : r ≤ 2*X) (hp : ∀ p ∈ P, p.Prime ∧ m ≤ p)
    (hm : 3 ≤ m) (S : PF.Roots) (H : ℕ) :
    PF.scale X 0 r (PF.fieldProd P S) ≤ envelope X H m 0 P S := by
  let f := PF.fieldProd P S
  let d := PF.modP P
  let b := ∏ p ∈ P, factor m 0 S p
  have pos : 0 < d := modP_pos (fun p e => (hp p e).1)
  have t : (0:ℝ) ≤ b := prod_nonneg fun p e => factor_nonneg _ (hp p e).1 hm 0 S
  have per : Function.Periodic f d := by
    intro x
    exact prod_congr rfl fun p e => PF.loc_period _ _ _ _ (dvd_prod_of_mem id e)
  have hf (x : ℕ) : |f x| = 1 := by simp [f,PF.fieldProd,abs_prod,PF.loc_abs]
  have u : |∑ x ∈ range r, f x| ≤ r*b + d := by
    have a := sum_range_add f (d*(r/d)) (r % d)
    rw [Nat.div_add_mod,PF.sum_period_mul per] at a
    rw [a]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left (complete hp S) (Nat.cast_nonneg (α := ℝ) (r/d))).trans
      change (↑(r/d):ℝ) * ((d:ℝ)*b) ≤ r*b
      rw [← mul_assoc,mul_comm _ (d:ℝ),← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_div_le _ _)) t
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [hf,sum_const,card_range,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (Nat.mod_lt r pos).le
  have v : (0:ℝ) < X := Nat.cast_pos.mpr hx
  rw [PF.scale,Nat.Ico_zero_eq_range,div_le_iff₀ (by positivity)]
  refine u.trans ?_
  change _ ≤ (1/(H:ℝ)+(d:ℝ)/X+b)*(48*X)
  rw [add_mul,add_mul,show (d:ℝ)/X*(48*(X:ℝ)) = 48*d by field_simp]
  have z : (r:ℝ) ≤ 2*X := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_right z t,mul_nonneg v.le t,
    Nat.cast_nonneg (α := ℝ) d,show 0 ≤ 1/(H:ℝ)*(48*X) by positivity]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X H m s r : ℕ} {P T : Finset ℕ}

theorem steps (hx : 1 ≤ X) (hh : 1 ≤ H) (hd : PF.modP P ∣ H) (hm : 3 ≤ m)
    (hb : PF.Blocks X H P s T) (hp : ∀ p ∈ T, p.Prime) (hl : ∀ p ∈ P, m ≤ p)
    (hr : r ≤ 2*X) (S : PF.Roots) :
    PF.scale X 0 r (PF.fieldProd T S) ^ (2^s : ℕ) ≤ envelope X H m s P S := by
  induction s generalizing T r S with
  | zero =>
    rw [PF.Blocks] at hb
    subst T
    rw [pow_zero,pow_one]
    exact initial hx hr (fun p e => ⟨hp p e,hl p e⟩) hm S _
  | succ s ih =>
    rw [PF.Blocks] at hb
    obtain ⟨A,B,ha,rfl,hc,hb⟩ := hb
    have pb (p : ℕ) (e : p ∈ B) : p.Prime := hp p (mem_union_right _ e)
    have pa (p : ℕ) (e : p ∈ A) : p.Prime := hp p (mem_union_left _ e)
    have u := PF.blocks_sub hb
    have cop (p : ℕ) (e : p ∈ P) : ¬p ∣ PF.modP A :=
      (pb p (u e)).coprime_iff_not_dvd.mp
        (modP_coprime (pb p (u e)) pa (fun a => disjoint_left.mp ha a (u e)))
    refine (PF.vd_norm X H 0 r s hx hh hr S A B ha hc).trans ?_
    refine le_trans ?_ (average_envelope (fun p e => ⟨pb p (u e),hl p e⟩) hm hh hd cop S s X)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (sum_le_sum fun h _ => ih hb pb ((Nat.sub_le _ _).trans hr) _) (by positivity))

theorem single_factor {p : ℕ} (hp : p.Prime) (hm : 3 ≤ m) (le : m ≤ p)
    (u : RootFamily) (s : ℕ) :
    factor m s (rootSet u) p = 1 - fraction m ^ s / (2*(m:ℝ)^2) := by
  have h : ∑ x ∈ range p, PF.loc p (rootSet u p) x = 1 := by
    simpa only [PF.loc,rootSet,prod_singleton,PF.signP,shifted,rootBit] using
      sign_sum hp (by omega) u
  have z : (3:ℝ) ≤ m := by exact_mod_cast hm
  have v : (m:ℝ) ≤ p := by exact_mod_cast le
  have r : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have a : limit p m ≤ (p:ℝ) - 1 := by
    apply (limit_small p hm).trans
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
    nlinarith
  rw [factor,truncated,h,abs_one,min_eq_left a,limit]
  congr 1
  field_simp

theorem envelope_single (hp : ∀ p ∈ P, p.Prime) (hm : 3 ≤ m) (hl : ∀ p ∈ P, m ≤ p)
    (u : RootFamily) (X H s : ℕ) :
    envelope X H m s P (rootSet u) ≤ 1/(H:ℝ) + (PF.modP P:ℝ)/X +
      exp (-(P.card * fraction m ^ s / (2*(m:ℝ)^2))) := by
  unfold envelope
  refine add_le_add le_rfl ?_
  rw [show -(P.card * fraction m ^ s / (2*(m:ℝ)^2)) =
      (P.card:ℝ) * (-(fraction m ^ s / (2*(m:ℝ)^2))) by ring,exp_nat_mul,← prod_const]
  refine prod_le_prod₀ (fun p e => factor_nonneg p (hp p e) hm s _) fun p e => ?_
  rw [single_factor (hp p e) hm (hl p e)]
  linarith only [Real.add_one_le_exp (-(fraction m ^ s / (2*(m:ℝ)^2)))]

theorem natural_bound (hx : 1 ≤ X) (hh : 1 ≤ H) (hd : PF.modP P ∣ H) (hm : 3 ≤ m)
    (hb : PF.Blocks X H P s T) (hp : ∀ p ∈ T, p.Prime) (hl : ∀ p ∈ P, m ≤ p)
    (hr : r ≤ 2*X) (u : RootFamily) :
    (|∑ x ∈ range r, signal (shifted u) T x| / (48*X)) ^ (2^s : ℕ) ≤
      1/(H:ℝ) + (PF.modP P:ℝ)/X +
      exp (-(P.card * fraction m ^ s / (2*(m:ℝ)^2))) := by
  have e := (steps hx hh hd hm hb hp hl hr (rootSet u)).trans
    (envelope_single (fun p z => hp p (PF.blocks_sub hb z)) hm hl u X H s)
  simpa only [PF.scale,Nat.Ico_zero_eq_range,field_eq] using e

end
end GoldbachResearchWide.PF06.Balance
