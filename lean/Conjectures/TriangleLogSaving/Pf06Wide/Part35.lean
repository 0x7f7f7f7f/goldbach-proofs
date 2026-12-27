import Conjectures.TriangleLogSaving.Pf06Wide.Part34
import Conjectures.TriangleLogSaving.Pf06Wide.Part33
import Conjectures.TriangleLogSaving.Pf06Wide.Part20

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

variable {A R S : Finset ℕ} {g₁ g₂ : Table}

def errors (k : ℕ) (g : Table) (x : ℕ) :=
  (range k).filter fun j => primeTable x j ≠ g x j

def Noise (k : ℕ) (g : Table) (P : Finset ℕ) (d : ℝ) :=
  ∀ x ∈ P, 4*((errors k g x).card:ℝ) ≤ d

theorem close {x y : ℕ} (e : row g₁ k x = row g₂ k y)
    (p : 4*((errors k g₁ x).card:ℝ) ≤ d) (q : 4*((errors k g₂ y).card:ℝ) ≤ d) :
    loss k (fun _ => 1) (x,y) ≤ d := by
  let T := (range k).filter fun i => xorRow primeTable (x,y) i ≠ false
  have v : T ⊆ errors k g₁ x ∪ errors k g₂ y := by
    intro i m
    obtain ⟨l,h⟩ := mem_filter.mp m
    have t : g₁ x i = g₂ y i := congrFun e ⟨i,mem_range.mp l⟩
    by_cases a : primeTable x i = g₁ x i
    · refine mem_union_right _ (mem_filter.mpr ⟨l,fun b => h ?_⟩)
      simp [xorRow,a,t,b]
    exact mem_union_left _ (mem_filter.mpr ⟨l,a⟩)
  have b := (card_le_card v).trans (card_union_le _ _)
  have a := Nat.cast_le (α:=ℝ) |>.mpr b
  rw [Nat.cast_add] at a
  have i : loss k (fun _ => 1) (x,y) = 2*(T.card:ℝ) := by
    simpa only [T,GoldbachResearchWide.PF06.sgn,Bool.false_eq_true,ite_false,Int.cast_one]
      using loss_eq k (fun _ => false) (x,y)
  rw [i]
  linarith only [a,p,q]

theorem pair_graph (u : R ⊆ primes X) (v : S ⊆ primes X) (s : A ⊆ R \ S)
    {f : ℕ → ℕ} (i : Set.InjOn f A) (m : ∀ x ∈ A, f x ∈ S) :
    Separate (primes X) (A.image fun x => (x,f x)) := by
  constructor
  · intro e t
    obtain ⟨x,b,rfl⟩ := mem_image.mp t
    exact u (mem_sdiff.mp (s b)).1
  · intro e t
    obtain ⟨x,b,rfl⟩ := mem_image.mp t
    exact v (m x b)
  · intro e t g j l
    obtain ⟨x,b,rfl⟩ := mem_image.mp t
    obtain ⟨y,c,rfl⟩ := mem_image.mp j
    exact congrArg (fun x => (x,f x)) l
  · intro e t g j l
    obtain ⟨x,b,rfl⟩ := mem_image.mp t
    obtain ⟨y,c,rfl⟩ := mem_image.mp j
    exact congrArg (fun x => (x,f x)) (i b c l)
  intro e t g j l
  obtain ⟨x,b,rfl⟩ := mem_image.mp t
  obtain ⟨y,c,rfl⟩ := mem_image.mp j
  exact (mem_sdiff.mp (s b)).2 (by change x = f y at l;rw [l];exact m y c)

end Robust

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

variable {A R S : Finset ℕ} {g₁ g₂ : Table}

theorem residual_swap (k : ℕ) (g₁ g₂ : Table) (R S : Finset ℕ) :
    residual k g₂ g₁ S R = residual k g₁ g₂ R S := by
  simp only [residual,sub_sq_comm (reading g₂ S _:ℝ)]

theorem NearBound.recover (b : NearBound X k d B) (u : R ⊆ primes X) (v : S ⊆ primes X)
    (p : Noise k g₁ R d) (q : Noise k g₂ S d) :
    ((R \ S).card:ℝ) ≤ B + residual k g₁ g₂ R S := by
  obtain ⟨A,a,l,f,i,n⟩ := residual_match k g₁ g₂ R S
  have y := pair_graph u v a i (fun x m => (n x m).1)
  have m : ∀ e ∈ A.image (fun x => (x,f x)), loss k (fun _ => 1) e ≤ d := by
    intro e j
    obtain ⟨x,h,rfl⟩ := mem_image.mp j
    exact close (n x h).2 (p x (mem_sdiff.mp (a h)).1) (q _ (n x h).1)
  have r := b _ y _ (fun _ _ => by norm_num) m
  rw [card_image_of_injective _ (fun x y z => congrArg Prod.fst z)] at r
  exact l.trans (add_le_add_left r _)

theorem count_excess (R S : Finset ℕ) (z : ℕ) :
    count R z - count S z ≤ (R \ S).card := by
  have d : lo R z ⊆ (R \ S) ∪ lo S z := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    by_cases c : x ∈ S
    · exact mem_union_right _ (mem_filter.mpr ⟨c,b⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,c⟩)
  rw [count,count,sub_le_iff_le_add]
  exact_mod_cast (card_le_card d).trans (card_union_le _ _)

theorem NearBound.all_cuts (b : NearBound X k d B) (u : R ⊆ primes X) (v : S ⊆ primes X)
    (p : Noise k g₁ R d) (q : Noise k g₂ S d) (z : ℕ) :
    |count R z-count S z| ≤ B + residual k g₁ g₂ R S := by
  have a := (count_excess S R z).trans (b.recover v u q p)
  rw [residual_swap] at a
  exact abs_sub_le_iff.mpr ⟨(count_excess R S z).trans (b.recover u v p q),a⟩

end Robust

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

variable {A R S : Finset ℕ} {g₁ g₂ : Table}

def blank (T : Finset ℕ) : Table := fun q i => if i ∈ T then false else primeTable q i

theorem blank_read (T U R : Finset ℕ) : reading (blank T) R U = rawRead R (U \ T) := by
  rw [raw_eq,reading,reading]
  refine sum_congr rfl fun q _ => ?_
  rw [walsh,walsh,sdiff_eq_filter,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ T <;> simp [blank,h,GoldbachResearchWide.PF06.sgn]

theorem blank_noise (p : 4*(T.card:ℝ) ≤ d) (k : ℕ) (R : Finset ℕ) :
    Noise k (blank T) R d := by
  intro x _
  have h : errors k (blank T) x ⊆ T := by
    intro i m
    by_contra e
    exact (mem_filter.mp m).2 (by simp [blank,e])
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) (by norm_num)).trans p

theorem NearBound.deleted (b : NearBound X k d B) (u : R ⊆ primes X) (v : S ⊆ primes X)
    (p : 4*(T.card:ℝ) ≤ d) (q : ∀ U ⊆ range k \ T, rawRead R U = rawRead S U) :
    ((R \ S).card:ℝ) ≤ B ∧ ∀ z : ℕ, |count R z-count S z| ≤ B := by
  have r : residual k (blank T) (blank T) R S = 0 := by
    rw [residual,sum_eq_zero,zero_div]
    intro U h
    have y : U \ T ⊆ range k \ T := fun i m =>
      mem_sdiff.mpr ⟨mem_powerset.mp h (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩
    simp [blank_read,q _ y]
  constructor
  · simpa only [r,add_zero] using b.recover u v (blank_noise p k R) (blank_noise p k S)
  intro z
  simpa only [r,add_zero] using b.all_cuts u v (blank_noise p k R) (blank_noise p k S) z

theorem recover_rate (p : 0 < κ) (h : c < gainRate κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      ∀ R ⊆ primes X, ∀ S ⊆ primes X, ∀ g₁ g₂ : Table, Noise k g₁ R (η*scale X) →
      Noise k g₂ S (η*scale X) →
      let M := Gaussian.constant*X / exp (c*L X/F X) + residual k g₁ g₂ R S
      ((R \ S).card:ℝ) ≤ M ∧ ∀ z : ℕ, |count R z-count S z| ≤ M := by
  obtain ⟨η,a,b⟩ := rate p h
  refine ⟨η,a,?_⟩
  filter_upwards [b] with X y
  exact fun k e _ r _ s _ _ i j => ⟨(y k e).recover r s i j,(y k e).all_cuts r s i j⟩

end Robust

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Robust

variable {X k j i r s a h l J n m : ℕ} {T P Q U : Finset ℕ} {H : Masks}
variable {E : Edges} {e g : Edge} {f w v : Pattern} {p t c z b d C B κ δ η : ℝ}

theorem power (p : exp (-2)/2 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : ℕ,
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      NearBound X k (η*scale X) ((quota X:ℝ) / L X^A) := by
  have a : 0 < κ := (by positivity : 0 < exp (-2)/2).trans p
  have z : 0 < gainRate κ := by
    have t := (Real.lt_log_iff_exp_lt (show 0 < 2*κ by positivity)).mpr
      (by linarith : exp (-2) < 2*κ)
    unfold gainRate
    linarith
  obtain ⟨η,b,y⟩ := rate a (half_lt_self z)
  refine ⟨η,b,fun A => ?_⟩
  filter_upwards [y,dominates_power (half_pos z) (A+3),
    good_logs,eventually_quota_lower,L_top.eventually (eventually_ge_atTop (16*Gaussian.constant))]
    with X h m l u r
  intro k hk
  apply (h k hk).mono le_rfl
  rw [div_le_div_iff₀ (exp_pos _) (pow_pos l.2.1 _)]
  rw [pow_add] at m
  calc
    _ ≤ Gaussian.constant * (16*quota X*(L X)^2) * L X^A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u Gaussian.constant_pos.le)
        (pow_nonneg l.2.1.le _)
    _ = 16*Gaussian.constant * (quota X*(L X)^2*L X^A) := by ring
    _ ≤ L X * (quota X*(L X)^2*L X^A) :=
      mul_le_mul_of_nonneg_right r (by have := l.2.1; positivity)
    _ = quota X * (L X^A * L X^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)

theorem deleted_critical (p : exp (-2)/2 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      ∀ T : Finset ℕ, (T.card:ℝ) ≤ η*scale X →
      ∀ R ⊆ primes X, ∀ S ⊆ primes X, (∀ U ⊆ range k \ T, rawRead R U = rawRead S U) →
        ((R \ S).card:ℝ) ≤ quota X/L X^A ∧
        ∀ z : ℕ, |count R z-count S z| ≤ quota X/L X^A := by
  obtain ⟨η,b,y⟩ := power p
  refine ⟨η/4,by positivity,fun A => ?_⟩
  filter_upwards [y A] with X h
  intro k e T j R u S v q
  exact (h k e).deleted u v (by linarith only [j]) q

theorem rows (p : exp (-2)/2 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, Eligible κ X k →
      ∃ Q ⊆ primes X, ((primes X \ Q).card:ℝ) ≤ 2*(quota X/L X^A) ∧
        Far Q k (η*scale X) ∧ ∀ w : Pattern, signedOn (range k) w →
          ((ball Q k w (η*scale X/2)).card:ℝ) ≤ 2*(quota X/L X^A) := by
  obtain ⟨η,b,y⟩ := power p
  refine ⟨η,b,fun A => ?_⟩
  filter_upwards [y A,good_logs] with X h l
  intro k e
  obtain ⟨Q,u,v,m⟩ := (h k e).peel
  have z : 0 ≤ η*scale X := mul_nonneg b.le (div_nonneg (sq_nonneg _) l.2.2.le)
  exact ⟨Q,u,m,v,fun _ w => (h k e).arcs z v u w⟩

end Robust

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Repair

open Robust

variable {X k j n m d z : ℕ} {P Q A B U V R S T : Finset ℕ}
variable {g : Table} {w : ℕ → ℝ} {δ c b a ε : ℝ}

variable {ι : Type} [DecidableEq ι] {f : ℕ → ι}

theorem diff_freq (f : ℕ → ι) (R S : Finset ℕ) (i : ι) :
    freq f S i ≤ freq f (S \ R) i + freq f R i := by
  have t : S ⊆ (S \ R) ∪ R := by
    intro x hx
    by_cases b : x ∈ R
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,b⟩)
  apply (freq_mono f t i).trans
  rw [freq_union f sdiff_disjoint]

def surplusCount (f : ℕ → ι) (S R : Finset ℕ) (i : ι) := freq f S i - freq f R i

theorem swap_rows [Fintype ι] (f : ℕ → ι) (R S : Finset ℕ) :
    ∃ T, R ∩ S ⊆ T ∧ T ⊆ R ∪ S ∧ (∀ i, freq f R i = freq f T i) ∧
      (∀ i, freq f (S \ T) i = surplusCount f S R i) ∧
      (∀ i, freq f (T \ S) i = surplusCount f R S i) := by
  obtain ⟨A,hA,eA⟩ := select_freq f (S \ R) (surplusCount f S R)
    (fun i => Nat.sub_le_iff_le_add.mpr (diff_freq f R S i))
  obtain ⟨B,hB,eB⟩ := select_freq f (R \ S) (surplusCount f R S)
    (fun i => Nat.sub_le_iff_le_add.mpr (diff_freq f S R i))
  let T := S \ A ∪ B
  have a : A ⊆ S := hA.trans sdiff_subset
  have b : B ⊆ R := hB.trans sdiff_subset
  have i : Disjoint S B := disjoint_sdiff.mono_right hB
  have p : S \ T = A := by
    ext x
    simp only [T,Finset.mem_sdiff,Finset.mem_union]
    have l : x ∈ A → x ∈ S := fun h => a h
    have r : x ∈ S → x ∈ B → False := fun h k => disjoint_left.mp i h k
    tauto
  have q : T \ S = B := by
    ext x
    simp only [T,Finset.mem_sdiff,Finset.mem_union]
    have r : x ∈ S → x ∈ B → False := fun h k => disjoint_left.mp i h k
    tauto
  refine ⟨T,?_,union_subset (sdiff_subset.trans (subset_union_right)) (b.trans subset_union_left),
    ?_,by rw [p]; exact eA,by rw [q]; exact eB⟩
  · intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    exact mem_union_left _ (mem_sdiff.mpr ⟨v,fun e => (mem_sdiff.mp (hA e)).2 u⟩)
  · intro x
    have m := freq_union f (show Disjoint A (S \ A) from disjoint_sdiff) x
    rw [union_sdiff_of_subset a,eA] at m
    rw [show T = S \ A ∪ B from rfl,freq_union f (i.mono_left sdiff_subset),eB]
    unfold surplusCount at *
    omega

def price [Fintype ι] (f : ℕ → ι) (R S : Finset ℕ) := ∑ i, surplusCount f S R i

theorem price_symm [Fintype ι] (f : ℕ → ι) (h : R.card = S.card) :
    price f R S = price f S R := by
  have e : price f R S + R.card = price f S R + S.card := by
    rw [price,price,← sum_freq f R,← sum_freq f S,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold surplusCount; omega
  rw [h] at e
  exact Nat.add_right_cancel e

theorem price_le [Fintype ι] (e : ∀ i, freq f R i = freq f T i) (S : Finset ℕ) :
    price f R S ≤ (S \ T).card := by
  rw [price,← sum_freq f (S \ T)]
  refine sum_le_sum fun i _ => ?_
  rw [surplusCount,e i]
  exact Nat.sub_le_iff_le_add.mpr (diff_freq f T S i)

theorem optimal [Fintype ι] (f : ℕ → ι)
    (u : R ∈ P.powersetCard m) (v : S ∈ P.powersetCard m) :
    ∃ T ∈ P.powersetCard m, R ∩ S ⊆ T ∧ T ⊆ R ∪ S ∧
      (∀ i, freq f R i = freq f T i) ∧
      (S \ T).card = price f R S ∧ (T \ S).card = price f R S := by
  obtain ⟨T,i,j,e,a,b⟩ := swap_rows f R S
  obtain ⟨r,h⟩ := mem_powersetCard.mp u
  obtain ⟨s,l⟩ := mem_powersetCard.mp v
  refine ⟨T,mem_powersetCard.mpr ⟨j.trans (union_subset r s),?_⟩,i,j,e,?_,?_⟩
  · rw [← h,← sum_freq f T,← sum_freq f R]
    exact sum_congr rfl fun x _ => (e x).symm
  · rw [← sum_freq f (S \ T)]
    exact sum_congr rfl fun x _ => a x
  · rw [← sum_freq f (T \ S),price_symm f (h.trans l.symm)]
    exact sum_congr rfl fun x _ => b x

end Repair

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Repair

open Robust

variable {X k j n m d z : ℕ} {P Q A B U V R S T : Finset ℕ}
variable {g : Table} {w : ℕ → ℝ} {δ c b a ε : ℝ}

theorem two_prices (g : Table) (k : ℕ) (h : R.card = S.card) :
    2*(price (row g k) R S:ℝ) =
      ∑ v, |(freq (row g k) R v:ℝ)-freq (row g k) S v| := by
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [price_symm _ h]
  simp only [price,Nat.cast_sum,← sum_add_distrib,surplusCount]
  refine sum_congr rfl fun v _ => ?_
  rcases le_total (freq (row g k) R v) (freq (row g k) S v) with y|y
  · rw [Nat.sub_eq_zero_of_le y,Nat.cast_zero,add_zero,Nat.cast_sub y,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr y))]
  · rw [Nat.sub_eq_zero_of_le y,Nat.cast_zero,zero_add,Nat.cast_sub y,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr y))]

theorem discrete (i j : ℕ) : |(i:ℝ)-j| ≤ ((i:ℝ)-j)^2 := by
  rcases lt_trichotomy i j with a|rfl|a
  · have b : (i:ℝ)+1 ≤ j := by exact_mod_cast a
    rw [abs_of_nonpos (by linarith : (i:ℝ)-j ≤ 0)]
    nlinarith
  · simp
  · have b : (j:ℝ)+1 ≤ i := by exact_mod_cast a
    rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)-j)]
    nlinarith

theorem price_bound (g : Table) (k : ℕ) (h : R.card = S.card) :
    (price (row g k) R S:ℝ) ≤ Robust.residual k g g R S / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,two_prices _ _ h,Robust.residual_eq]
  exact sum_le_sum fun _ _ => discrete _ _

theorem correct (g : Table) (k : ℕ)
    (u : R ∈ P.powersetCard m) (v : S ∈ P.powersetCard m) :
    ∃ T ∈ P.powersetCard m, R ∩ S ⊆ T ∧ T ⊆ R ∪ S ∧ Agree g R T k ∧
      (S \ T).card = price (row g k) R S ∧
      ((S \ T).card:ℝ) ≤ Robust.residual k g g R S / 2 ∧
      ∀ z : ℕ, |count R z-count S z| - price (row g k) R S ≤ |count R z-count T z| := by
  obtain ⟨T,t,i,j,e,a,b⟩ := optimal (row g k) u v
  refine ⟨T,t,i,j,(agree_iff _ _ _ _).mpr e,a,?_,fun z => ?_⟩
  · rw [a]
    exact price_bound _ _ ((mem_powersetCard.mp u).2.trans (mem_powersetCard.mp v).2.symm)
  have l := count_excess S T z
  have r := count_excess T S z
  rw [a] at l
  rw [b] at r
  exact sub_le_iff_le_add.mpr ((abs_sub_le _ (count T z) _).trans
    (add_le_add_right (abs_sub_le_iff.mpr ⟨r,l⟩) _))

end Repair

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Repair

open Robust

variable {X k j n m d z : ℕ} {P Q A B U V R S T : Finset ℕ}
variable {g : Table} {w : ℕ → ℝ} {δ c b a ε : ℝ}

def score (g : Table) (k z : ℕ) (a : ℝ) (R S : Finset ℕ) :=
  |count R z-count S z| - a*Robust.residual k g g R S

def values (g : Table) (P : Finset ℕ) (k m z : ℕ) (a : ℝ) : Set ℝ :=
  {t | ∃ R ∈ P.powersetCard m, ∃ S ∈ P.powersetCard m, score g k z a R S = t}

theorem off_zero (e : Agree g R S k) : Robust.residual k g g R S = 0 := by
  simp only [Robust.residual_eq,(agree_iff _ _ _ _).mp e,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero]

theorem score_le (l : (1:ℝ)/2 ≤ a) (u : R ∈ P.powersetCard m) (v : S ∈ P.powersetCard m)
    (g : Table) (k z : ℕ) : score g k z a R S ≤ (limitAt (row g k) P m z:ℝ) := by
  obtain ⟨T,t,_,_,e,x,y,q⟩ := correct g k u v
  have r : |count R z-count T z| ≤ (limitAt (row g k) P m z:ℝ) := by
    have f := (agree_iff _ _ _ _).mp e
    have u₁ := Nat.sub_le_iff_le_add.mp (cut_upper _ z u t f)
    have u₂ := Nat.sub_le_iff_le_add.mp (cut_upper _ z t u (fun i => (f i).symm))
    rw [count,count,abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
    exact ⟨by exact_mod_cast u₁,by exact_mod_cast u₂⟩
  rw [x] at y
  have n : 0 ≤ Robust.residual k g g R S := by
    rw [Robust.residual_eq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  unfold score
  linarith only [q z,y,r,mul_le_mul_of_nonneg_right l n]

theorem optimum (l : (1:ℝ)/2 ≤ a) (h : m ≤ P.card) (g : Table) (k z : ℕ) :
    IsGreatest (values g P k m z a) (limitAt (row g k) P m z:ℝ) := by
  constructor
  · obtain ⟨R,u,S,v,e,x⟩ := (cut_iff g P h k z (limitAt (row g k) P m z)).mpr le_rfl
    refine ⟨R,u,S,v,?_⟩
    rw [score,off_zero e,mul_zero,sub_zero,count,count,x,Nat.cast_add,add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
  · rintro _ ⟨R,u,S,v,rfl⟩
    exact score_le l u v g k z

theorem lower_witness (l : (1:ℝ)/2 ≤ a)
    (u : R ∈ P.powersetCard m) (v : S ∈ P.powersetCard m)
    (s : b ≤ score g k z a R S) :
    ∃ T ∈ P.powersetCard m, R ∩ S ⊆ T ∧ T ⊆ R ∪ S ∧ Agree g R T k ∧
      b ≤ |count R z-count T z| := by
  obtain ⟨T,t,i,j,e,x,y,q⟩ := correct g k u v
  have n : 0 ≤ Robust.residual k g g R S := by
    rw [Robust.residual_eq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [x] at y
  unfold score at s
  exact ⟨T,t,i,j,e,by linarith only [s,q z,y,mul_le_mul_of_nonneg_right l n]⟩

end Repair

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Repair

open Robust

variable {X k j n m d z : ℕ} {P Q A B U V R S T : Finset ℕ}
variable {g : Table} {w : ℕ → ℝ} {δ c b a ε : ℝ}

def boxed (P : Finset ℕ) (w : ℕ → ℝ) := ∀ x ∈ P, 0 ≤ w x ∧ w x ≤ 1

theorem box_sq (h : boxed P w) (r : ℤ) :
    (∑ x ∈ P, w x^2) ≤ r + ((∑ x ∈ P, w x)-(r:ℝ))^2 := by
  induction P using Finset.induction_on generalizing r with
  | empty =>
    rw [sum_empty,sum_empty]
    rcases le_or_gt 0 r with i|i
    · have : 0 ≤ (r:ℝ) := by exact_mod_cast i
      positivity
    · have : (r:ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
      nlinarith
  | @insert x P e ih =>
    have l : boxed P w := fun y j => h y (mem_insert_of_mem j)
    obtain ⟨a,b⟩ := h x (mem_insert_self _ _)
    have p := mul_le_mul_of_nonneg_left (ih l r) (sub_nonneg.mpr b)
    have q := mul_le_mul_of_nonneg_left (ih l (r-1)) a
    push_cast at q
    rw [sum_insert e,sum_insert e]
    linarith only [p,q]

theorem boxed_sum (a : boxed P w) :
    (∑ x ∈ P, w x^2) ≤ (∑ x ∈ P, w x) ∧ (∑ x ∈ P, w x) ≤ (P.card:ℝ) := by
  constructor
  · refine sum_le_sum fun x i => ?_
    obtain ⟨p,q⟩ := a x i
    nlinarith
  · simpa using (sum_le_sum (s := P) (f := w) (g := fun _ => (1:ℝ))
      fun x i => (a x i).2)

theorem one_side (a : boxed A w) (b : boxed B w) :
    (∑ x ∈ A, w x^2) + (∑ x ∈ B, w x^2) - ((∑ x ∈ A, w x)-(∑ x ∈ B, w x))^2 ≤
      2*(A.card:ℝ) := by
  obtain ⟨p,q⟩ := boxed_sum a
  by_cases t : (∑ x ∈ B, w x) ≤ (A.card:ℝ)
  · linarith only [p,q,t,(boxed_sum b).1,sq_nonneg ((∑ x ∈ A, w x)-(∑ x ∈ B, w x))]
  have r := box_sq b A.card
  push_cast at r
  have y := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge t)) (sub_le_sub_left q
    (∑ x ∈ B, w x)) 2
  rw [sub_sq_comm] at y
  linarith only [p,q,r,y]

theorem single_label (a : boxed A w) (b : boxed B w) :
    (∑ x ∈ A, w x^2) + (∑ x ∈ B, w x^2) - ((∑ x ∈ A, w x)-(∑ x ∈ B, w x))^2 ≤
      2*(↑(min A.card B.card):ℝ) := by
  rcases le_total A.card B.card with h|h
  · rw [min_eq_left h];exact one_side a b
  · rw [min_eq_right h,add_comm,sub_sq_comm];exact one_side b a

end Repair

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Repair

open Robust

variable {X k j n m d z : ℕ} {P Q A B U V R S T : Finset ℕ}
variable {g : Table} {w : ℕ → ℝ} {δ c b a ε : ℝ}

def sweep (g : Table) (A : Finset ℕ) (w : ℕ → ℝ) (U : Finset ℕ) :=
  ∑ x ∈ A, w x * (walsh (g x) U:ℝ)

def massAt (g : Table) (A : Finset ℕ) (w : ℕ → ℝ) (v : Word k) :=
  ∑ x ∈ A with row g k x = v, w x

def squareCost (g : Table) (k : ℕ) (A B : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ U ∈ (range k).powerset, (sweep g A w U - sweep g B w U)^2) / (2:ℝ)^k

theorem sweep_rows (g : Table) (A : Finset ℕ) (w : ℕ → ℝ) (u : U ∈ (range k).powerset) :
    sweep g A w U = ∑ v : Word k, massAt g A w v * (walsh (extend v) U:ℝ) := by
  rw [sweep,← sum_fiberwise A (row g k)]
  refine sum_congr rfl fun v _ => ?_
  rw [massAt,sum_mul]
  exact sum_congr rfl fun x i => by rw [walsh_ext g x v (mem_filter.mp i).2 u]

theorem sweep_inverse (g : Table) (A : Finset ℕ) (w : ℕ → ℝ) (v : Word k) :
    (∑ U ∈ (range k).powerset, sweep g A w U * (walsh (extend v) U:ℝ)) =
      (2:ℝ)^k * massAt g A w v := by
  simp only [sweep,sum_mul,mul_assoc,← Int.cast_mul]
  rw [sum_comm,massAt,sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,← Int.cast_sum,walsh_kernel]
  split <;> simp [mul_comm]

theorem square_eq (g : Table) (k : ℕ) (A B : Finset ℕ) (w : ℕ → ℝ) :
    squareCost g k A B w = ∑ v : Word k, (massAt g A w v - massAt g B w v)^2 := by
  let y (U : Finset ℕ) := sweep g A w U - sweep g B w U
  let c (v : Word k) := massAt g A w v - massAt g B w v
  have l (U : Finset ℕ) (u : U ∈ (range k).powerset) :
      y U^2 = ∑ v : Word k, c v * (y U * (walsh (extend v) U:ℝ)) := by
    rw [sq,show y U * y U = y U * (sweep g A w U - sweep g B w U) from rfl,
      sweep_rows g A w u,sweep_rows g B w u,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun v _ => by unfold c; ring
  change (∑ U ∈ (range k).powerset, y U^2)/(2:ℝ)^k = _
  rw [div_eq_iff (by positivity),sum_congr rfl l,sum_comm,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum]
  simp only [y,sub_mul,sum_sub_distrib,sweep_inverse,c]
  ring

end Repair

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d : ℕ} {b : Table} {e g : Edge}

def unitTest (b : Table) (e : Edge) (u : Probe k) : ℝ :=
  if response b e.2 u.val = response b e.1 u.val then 2 else 0

def hitWeight (b : Table) (e : Edge) (f : Draw k d) : ℝ :=
  if reportBits b f e.2 = reportBits b f e.1 then (2:ℝ)^d else 0

def distinctRow (b : Table) (k : ℕ) (e : Edge) := row b k e.1 ≠ row b k e.2

theorem unit_formula (b : Table) (e : Edge) (u : Probe k) :
    unitTest b e u = 1 + (walsh (xorRow b e) u.val:ℝ) := by
  rw [unitTest,xor_product]
  exact_mod_cast response_product b e.1 e.2 u.val

theorem unit_mean (h : distinctRow b k e) :
    ∑ u : Probe k, unitTest b e u = (2:ℝ)^k := by
  unfold distinctRow at h
  simpa only [unitTest,ite_eq_right h.symm,mul_one] using response_sum b e.1 e.2 k

theorem xor_orthogonal (b : Table) (k : ℕ) (e g : Edge) :
    (∑ u : Probe k, (walsh (xorRow b e) u.val:ℝ) * (walsh (xorRow b g) u.val:ℝ)) =
      if deltaWord b k e = deltaWord b k g then (2:ℝ)^k else 0 := by
  have v : (∑ u : Probe k, walsh (xorRow b e) u.val * walsh (xorRow b g) u.val) =
      if deltaWord b k e = deltaWord b k g then (2:ℤ)^k else 0 := by
    change (∑ u ∈ (range k).powerset.attach, walsh (xorRow b e) u.val * walsh (xorRow b g) u.val) = _
    rw [sum_attach (range k).powerset (fun u => walsh (xorRow b e) u * walsh (xorRow b g) u)]
    apply Eq.trans _ (walsh_kernel (fun _ => xorRow b e) 0 (deltaWord b k g))
    exact sum_congr rfl fun u i => by rw [xor_ext i b g]
  exact_mod_cast v

theorem unit_pair (h : distinctRow b k e) (s : distinctRow b k g) :
    (∑ u : Probe k, unitTest b e u * unitTest b g u) =
      (2:ℝ)^k * (if deltaWord b k e = deltaWord b k g then 2 else 1) := by
  have w (u : Probe k) : unitTest b e u * unitTest b g u =
      unitTest b e u + unitTest b g u - 1 +
      (walsh (xorRow b e) u.val:ℝ) * (walsh (xorRow b g) u.val:ℝ) := by
    rw [unit_formula,unit_formula]
    ring
  simp only [w,sum_add_distrib,sum_sub_distrib,unit_mean h,unit_mean s,xor_orthogonal,
    sum_const,card_univ,probe_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  split <;> ring

theorem hitWeight_prod (b : Table) (e : Edge) (f : Draw k d) :
    hitWeight b e f = ∏ i, unitTest b e (f i) := by
  simp only [hitWeight,unitTest,Fintype.prod_ite_zero,prod_const,card_univ,Fintype.card_fin]
  simp only [funext_iff (f := reportBits b f e.2) (g := reportBits b f e.1),reportBits]

theorem hitWeight_mean (h : distinctRow b k e) (d : ℕ) :
    (∑ f : Draw k d, hitWeight b e f) = (Fintype.card (Draw k d):ℝ) := by
  unfold distinctRow at h
  simpa only [hitWeight,ite_eq_right h.symm,mul_zero,add_zero,mul_one] using draw_sum b e.1 e.2 k d

theorem hitWeight_pair (h : distinctRow b k e) (s : distinctRow b k g) (d : ℕ) :
    (∑ f : Draw k d, hitWeight b e f * hitWeight b g f) =
      (Fintype.card (Draw k d):ℝ) * (if deltaWord b k e = deltaWord b k g then (2:ℝ)^d else 1) := by
  let w (_ : Fin d) (u : Probe k) := unitTest b e u * unitTest b g u
  have p (f : Draw k d) : hitWeight b e f * hitWeight b g f = ∏ i, w i (f i) := by
    rw [hitWeight_prod,hitWeight_prod,← prod_mul_distrib]
  simp_rw [p]
  rw [← Fintype.prod_sum w]
  simp only [w,unit_pair h s,prod_const,card_univ,Fintype.card_fin,draw_card,Nat.cast_pow,
    Nat.cast_ofNat,mul_pow]
  split <;> simp

theorem hitWeight_covariance (h : distinctRow b k e) (s : distinctRow b k g) (d : ℕ) :
    (∑ f : Draw k d, (hitWeight b e f-1) * (hitWeight b g f-1)) =
      if deltaWord b k g = deltaWord b k e then
        Fintype.card (Draw k d) * ((2:ℝ)^d-1) else 0 := by
  simp only [sub_mul,mul_sub,mul_one,one_mul,sum_sub_distrib,hitWeight_pair h s,
    hitWeight_mean h,hitWeight_mean s,sum_const,card_univ,nsmul_eq_mul,
    eq_comm (a := deltaWord b k g) (b := deltaWord b k e)]
  split <;> ring

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d : ℕ} {b : Table} {E : Edges} {D : ℝ}

def retained (g : ℕ → Word d) (E : Edges) :=
  (E.filter fun p => g p.2 = g p.1).card

def hitError (b : Table) (E : Edges) (f : Draw k d) : ℝ :=
  (2:ℝ)^d * retained (reportBits b f) E - E.card

def loadSq (b : Table) (k : ℕ) (E : Edges) :=
  ∑ e ∈ E, multiplicity b k E (deltaWord b k e)

theorem hitError_sum (b : Table) (E : Edges) (f : Draw k d) :
    hitError b E f = ∑ e ∈ E, (hitWeight b e f - 1) := by
  simp only [hitError,retained,hitWeight,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm]

theorem hitError_center (h : ∀ e ∈ E, distinctRow b k e) (d : ℕ) :
    (∑ f : Draw k d, hitError b E f) = 0 := by
  simp_rw [hitError_sum]
  rw [sum_comm]
  exact sum_eq_zero fun e i => by
    rw [sum_sub_distrib,hitWeight_mean (h e i),sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self]

theorem hitError_variance (h : ∀ e ∈ E, distinctRow b k e) (d : ℕ) :
    (∑ f : Draw k d, (hitError b E f)^2) =
      (loadSq b k E:ℝ) * (Fintype.card (Draw k d) * ((2:ℝ)^d - 1)) := by
  simp only [hitError_sum,sq,sum_mul,mul_sum]
  rw [sum_comm]
  rw [loadSq,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun e i => ?_
  rw [sum_comm]
  simp only [multiplicity,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun g j => ?_
  simp only [hitWeight_covariance (h g j) (h e i),nsmul_eq_mul,
    eq_comm (a := deltaWord b k e) (b := deltaWord b k g)]

theorem load_le (h : ∀ x, (multiplicity b k E x:ℝ) ≤ D) :
    (loadSq b k E:ℝ) ≤ E.card * D := by
  rw [loadSq,Nat.cast_sum]
  calc
    _ ≤ ∑ _e ∈ E, D := sum_le_sum fun _ _ => h _
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem hitError_bound_of_load (h : ∀ e ∈ E, distinctRow b k e)
    (u : ∀ x, (multiplicity b k E x:ℝ) ≤ D) (d : ℕ) :
    (∑ f : Draw k d, (hitError b E f)^2) ≤
      E.card * D * (Fintype.card (Draw k d) * (2:ℝ)^d) := by
  rw [hitError_variance h]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  exact mul_le_mul_of_nonneg_right (load_le u) (by positivity)

theorem retained_product (g : ℕ → Word d) (A B : Finset ℕ) :
    retained g (A ×ˢ B) = edges g A B := by
  rw [retained,edges_fiber]
  apply Eq.trans (card_filter _ _)
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [freq,card_filter]

end
end GoldbachResearchWide.PF06.Balance
