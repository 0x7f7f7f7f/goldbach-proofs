import Conjectures.TriangleLogSaving.Pf06Wide.Part35
import Conjectures.TriangleLogSaving.Pf06Wide.Part01
import Conjectures.TriangleLogSaving.Pf06Wide.Part13
import Conjectures.TriangleLogSaving.Pf06Wide.Part22

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d : ℕ} {b : Table} {A B Q : Finset ℕ} {q : ℕ}

def fanCount (g : ℕ → Word d) (A B : Finset ℕ) :=
  ∑ v, freq g A v * freq g B v * (freq g B v - 1)

theorem fan_fiber (g : ℕ → Word d) (A B : Finset ℕ) :
    fanCount g A B = ∑ q ∈ A, freq g B (g q) * (freq g B (g q) - 1) := by
  rw [← sum_fiberwise A g]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_assoc]
  change (A.filter fun q => g q = v).card * _ = _
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun q h => by rw [(mem_filter.mp h).2]

theorem fan_extra (g : ℕ → Word d) (A B : Finset ℕ) :
    extra g A B = fanCount g A B + fanCount g B A := by
  rw [fanCount,fanCount,extra,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  generalize freq g A v = a
  generalize freq g B v = t
  rcases Nat.eq_zero_or_pos a with rfl|h
  · simp
  rcases Nat.eq_zero_or_pos t with rfl|s
  · simp
  rw [show a+t-2 = (t-1)+(a-1) by omega,mul_add,mul_comm a t]

theorem star_sum (b : Table) (q : ℕ) (B : Finset ℕ) (f : Draw k d) :
    (∑ r ∈ B, hitWeight b (q,r) f) =
      (2:ℝ)^d * freq (reportBits b f) B (reportBits b f q) := by
  simp only [hitWeight,← sum_filter,sum_const,nsmul_eq_mul,freq]
  ring

theorem star_second (u : Set.InjOn (row b k) Q) (w : B ⊆ Q) (z : q ∈ Q)
    (a : q ∉ B) (d : ℕ) :
    (∑ f : Draw k d, (∑ r ∈ B, hitWeight b (q,r) f)^2) =
      B.card * (Fintype.card (Draw k d) * ((2:ℝ)^d + (B.card-1:ℝ))) := by
  have h (r : ℕ) (i : r ∈ B) : distinctRow b k (q,r) :=
    fun e => a ((u z (w i) e).symm ▸ i)
  have e (r : ℕ) (i : r ∈ B) (t : ℕ) (j : t ∈ B) :
      deltaWord b k (q,t) = deltaWord b k (q,r) ↔ t = r :=
    ⟨fun x => u (w j) (w i) (delta_cancel x rfl),fun x => by rw [x]⟩
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun r i => ?_
  rw [sum_comm]
  have v : (∑ t ∈ B, if t = r then (2:ℝ)^d else 1) = (2:ℝ)^d + (B.card-1:ℝ) := by
    rw [← add_sum_erase _ _ i,ite_eq_left rfl]
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun t j => ite_eq_right (ne_of_mem_erase j)),
      sum_const,card_erase_of_mem i,nsmul_eq_mul,mul_one,Nat.cast_sub (card_pos.mpr ⟨r,i⟩),
      Nat.cast_one]
  rw [← v,mul_sum]
  refine sum_congr rfl fun t j => ?_
  simp only [hitWeight_pair (h t j) (h r i),e r i t j]

theorem star_first (u : Set.InjOn (row b k) Q) (w : B ⊆ Q) (z : q ∈ Q)
    (a : q ∉ B) (d : ℕ) :
    (∑ f : Draw k d, ∑ r ∈ B, hitWeight b (q,r) f) =
      (B.card:ℝ)*Fintype.card (Draw k d) := by
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun r i => hitWeight_mean (show distinctRow b k (q,r) from
    fun e => a ((u z (w i) e).symm ▸ i)) d

theorem star_correct (b : Table) (q : ℕ) (B : Finset ℕ) (f : Draw k d) :
    let g := reportBits b f
    ((2:ℝ)^d)^2 * ((freq g B (g q) * (freq g B (g q)-1):ℕ):ℝ) =
      (∑ r ∈ B, hitWeight b (q,r) f)^2 - (2:ℝ)^d * (∑ r ∈ B, hitWeight b (q,r) f) := by
  dsimp only
  rw [star_sum]
  generalize freq (reportBits b f) B (reportBits b f q) = v
  rcases Nat.eq_zero_or_pos v with rfl|p
  · simp
  rw [Nat.cast_mul,Nat.cast_sub p,Nat.cast_one]
  ring

theorem fan_mean (u : Set.InjOn (row b k) Q) (v : A ⊆ Q) (w : B ⊆ Q)
    (t : Disjoint A B) (d : ℕ) :
    (∑ f : Draw k d, ((2:ℝ)^d)^2 * (fanCount (reportBits b f) A B:ℝ)) =
      A.card * (B.card * (Fintype.card (Draw k d) * (B.card-1:ℝ))) := by
  simp only [fan_fiber,Nat.cast_sum,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun q i => ?_
  have a : q ∉ B := disjoint_left.mp t i
  simp_rw [star_correct]
  rw [sum_sub_distrib,← mul_sum,star_second u w (v i) a,star_first u w (v i) a]
  ring

theorem extra_mean (u : Set.InjOn (row b k) Q) (v : A ⊆ Q) (w : B ⊆ Q)
    (t : Disjoint A B) (d : ℕ) :
    (∑ f : Draw k d, ((2:ℝ)^d)^2 * (extra (reportBits b f) A B:ℝ)) =
      Fintype.card (Draw k d) * (A.card * B.card * ((A.card:ℝ)+B.card-2)) := by
  simp only [fan_extra,Nat.cast_add,mul_add,sum_add_distrib]
  rw [fan_mean u v w t,fan_mean u w v t.symm]
  ring

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]
variable {P Q : Finset ℕ} {X h K z t r : ℕ}

theorem cap_subset (g : ℕ → V) (a : Q ⊆ P) (z : ℕ) : cap g Q z ≤ cap g P z := by
  exact sum_le_sum fun v _ => min_le_min
    (freq_mono g (filter_subset_filter _ a) v) (freq_mono g (filter_subset_filter _ a) v)

theorem cap_delete (g : ℕ → V) (a : Q ⊆ P) (z : ℕ) :
    cap g P z ≤ cap g Q z + (P \ Q).card := by
  rw [card_sdiff_of_subset a,← sum_freq g P,← sum_freq g Q]
  have u : ∑ v, freq g Q v ≤ ∑ v, freq g P v :=
    sum_le_sum fun v _ => freq_mono g a v
  suffices t : cap g P z + ∑ v, freq g Q v ≤ cap g Q z + ∑ v, freq g P v by omega
  rw [cap,cap,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have l : freq g (lo Q z) v ≤ freq g (lo P z) v := freq_mono g (filter_subset_filter _ a) v
  have w : freq g (hi Q z) v ≤ freq g (hi P z) v := freq_mono g (filter_subset_filter _ a) v
  rw [← split_freq g P z,← split_freq g Q z]
  omega

theorem cap_slide (g : ℕ → V) (Q : Finset ℕ) (a : t ≤ z) :
    cap g Q z + (lo Q t).card ≤ cap g Q t + (lo Q z).card := by
  have l : lo Q t ⊆ lo Q z := fun _ i =>
    mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.trans a⟩
  rw [← sum_freq g (lo Q t),← sum_freq g (lo Q z),cap,cap,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have := freq_mono g l v
  have := split_freq g Q z v
  have := split_freq g Q t v
  omega

theorem cap_rank (g : ℕ → V) (Q : Finset ℕ)
    (u : (lo Q t).card ≤ (lo Q z).card) (w : (lo Q z).card < (lo Q t).card+h) :
    cap g Q z ≤ cap g Q t + h := by
  rcases le_total t z with e|e
  · have := cap_slide g Q e
    omega
  · have a : lo Q z ⊆ lo Q t := fun _ i =>
      mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.trans e⟩
    have b := eq_of_subset_of_card_le a u
    refine le_trans (b := cap g Q t) ?_ (Nat.le_add_right _ _)
    refine sum_le_sum fun v _ => ?_
    have l := congrArg (fun S => freq g S v) b
    change freq g (lo Q z) v = freq g (lo Q t) v at l
    have := split_freq g Q t v
    have := split_freq g Q z v
    omega

theorem at_rank (u : Q ⊆ primes X) (a : r ≤ Q.card) :
    ∃ z ∈ cuts X, (lo Q z).card = r := by
  have t : r ≤ freq (fun _ => ()) Q () := by simpa [freq]
  obtain ⟨z,i,e⟩ := freq_prefix (X := X) (Y := 2*X) (fun _ => ()) (by omega)
    (u.trans (filter_subset _ _)) t
  exact ⟨z,i,by simpa [freq] using e⟩

theorem rank_net (a : Q ⊆ primes X) (p : 0 < h) (s : Q.card < K*h) :
    ∃ Z : ℕ → ℕ, ∀ z : ℕ, ∃ i ∈ range K,
      (lo Q (Z i)).card ≤ (lo Q z).card ∧ (lo Q z).card < (lo Q (Z i)).card + h := by
  choose Z v j using fun i : ℕ => at_rank a (min_le_right (i*h) Q.card)
  refine ⟨Z,fun z => ?_⟩
  let r := (lo Q z).card
  have l : r ≤ Q.card := card_le_card (filter_subset _ _)
  have t := Nat.div_mul_le_self r h
  have e := (j (r/h)).trans (min_eq_left (t.trans l))
  refine ⟨r/h,mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (l.trans_lt s)),e.le.trans t,?_⟩
  rw [e,mul_comm]
  have := Nat.mod_lt r p
  have := Nat.div_add_mod r h
  change r < _
  omega

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d z : ℕ} {b : Table} {P Q : Finset ℕ}

def crossError (b : Table) (Q : Finset ℕ) (z : ℕ) (f : Draw k d) :=
  |hitError b (lo Q z ×ˢ hi Q z) f|

def crossFee (b : Table) (Q : Finset ℕ) (z : ℕ) (f : Draw k d) :=
  (2:ℝ)^d * extra (reportBits b f) (lo Q z) (hi Q z)

def peakError (b : Table) (P I : Finset ℕ) (f : Draw k d) :=
  |4*(2:ℝ)^d * peak (reportBits b f) P I - (P.card:ℝ)^2|

theorem crossError_eq (b : Table) (Q : Finset ℕ) (z : ℕ) (f : Draw k d) :
    crossError b Q z f = |(2:ℝ)^d * edges (reportBits b f) (lo Q z) (hi Q z)
      - (lo Q z).card*(hi Q z).card| := by
  rw [crossError,hitError,retained_product,card_product,Nat.cast_mul]

theorem cross_upper (b : Table) (Q : Finset ℕ) (z : ℕ) (f : Draw k d) :
    4*(2:ℝ)^d*cap (reportBits b f) Q z ≤ (Q.card:ℝ)^2 + 4*crossError b Q z f := by
  rw [crossError_eq]
  have e : (cap (reportBits b f) Q z:ℝ) ≤ edges (reportBits b f) (lo Q z) (hi Q z) :=
    Nat.cast_le.mpr (cap_le_edges _ _ _)
  have l : ((lo Q z).card:ℝ) + (hi Q z).card = Q.card := by exact_mod_cast split_card Q z
  have t := sq_nonneg (((lo Q z).card:ℝ) - (hi Q z).card)
  have a := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2^d by positivity)
  rw [← l]
  linarith only [a,le_abs_self ((2:ℝ)^d * edges (reportBits b f) (lo Q z) (hi Q z)
    - (lo Q z).card * (hi Q z).card),t]

theorem cross_lower (b : Table) (f : Draw k d) (m : (lo Q z).card = Q.card/2) :
    (Q.card:ℝ)^2 ≤ 4*(2:ℝ)^d * cap (reportBits b f) Q z + 4*crossError b Q z f +
      2*crossFee b Q z f + 1 := by
  let g := reportBits b f
  have u : 2*(edges g (lo Q z) (hi Q z):ℝ) ≤ 2*(cap g Q z:ℝ) +
      extra g (lo Q z) (hi Q z) := by exact_mod_cast edges_le_cap_extra g Q z
  have a := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 2^d by positivity)
  have v := split_card Q z
  have l : ((lo Q z).card:ℝ) + (hi Q z).card = Q.card := by exact_mod_cast v
  have y : (((lo Q z).card:ℝ) - (hi Q z).card)^2 ≤ 1 := by
    have i : ((lo Q z).card:ℝ) ≤ (hi Q z).card := by
      exact_mod_cast (show (lo Q z).card ≤ (hi Q z).card by omega)
    have j : ((hi Q z).card:ℝ) ≤ (lo Q z).card + 1 := by
      exact_mod_cast (show (hi Q z).card ≤ (lo Q z).card + 1 by omega)
    nlinarith
  rw [crossError_eq,crossFee,← l]
  unfold g at a
  linarith only [a,neg_le_abs ((2:ℝ)^d * edges (reportBits b f) (lo Q z) (hi Q z)
    - (lo Q z).card*(hi Q z).card),y]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k d z X h K : ℕ} {b : Table} {P Q I : Finset ℕ} {Z : ℕ → ℕ}

def coversRank (Q : Finset ℕ) (h K : ℕ) (Z : ℕ → ℕ) :=
  ∀ z : ℕ, ∃ i ∈ range K,
    (lo Q (Z i)).card ≤ (lo Q z).card ∧ (lo Q z).card < (lo Q (Z i)).card + h

def netCost (d : ℕ) (P Q : Finset ℕ) (h : ℕ) :=
  4*(2:ℝ)^d*((P \ Q).card+h) + 2*P.card*((P \ Q).card:ℝ) + 1

theorem peak_above (a : Q ⊆ P) (j : I.Nonempty) (v : coversRank Q h K Z)
    (b : Table) (f : Draw k d) :
    4*(2:ℝ)^d * peak (reportBits b f) P I - (P.card:ℝ)^2 ≤
      4*(2:ℝ)^d * ((P \ Q).card+h) + 4*∑ i ∈ range K, crossError b Q (Z i) f := by
  let g := reportBits b f
  obtain ⟨t,_,e⟩ := exists_mem_eq_sup I j (cap g P)
  obtain ⟨i,r,s,w⟩ := v t
  have u := (cap_delete g a t).trans (Nat.add_le_add_right (cap_rank g Q s w) _)
  have y : (peak g P I:ℝ) ≤ cap g Q (Z i) + (h:ℝ) + (P \ Q).card := by
    unfold peak
    rw [e]
    exact_mod_cast u
  have x : (Q.card:ℝ)^2 ≤ (P.card:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card a)) _
  have l : crossError b Q (Z i) f ≤ ∑ i ∈ range K, crossError b Q (Z i) f :=
    single_le_sum (f := fun i => crossError b Q (Z i) f) (fun _ _ => abs_nonneg _) r
  unfold g at y
  linarith only [x,l,cross_upper b Q (Z i) f,
    mul_le_mul_of_nonneg_left y (show (0:ℝ) ≤ 2^d by positivity)]

theorem peak_below (a : Q ⊆ P) (j : z ∈ I) (m : (lo Q z).card = Q.card/2)
    (b : Table) (f : Draw k d) :
    (P.card:ℝ)^2 - 4*(2:ℝ)^d * peak (reportBits b f) P I ≤
      2*P.card*((P \ Q).card:ℝ) + 1 + 4*crossError b Q z f + 2*crossFee b Q z f := by
  have i : (cap (reportBits b f) Q z:ℝ) ≤ peak (reportBits b f) P I :=
    Nat.cast_le.mpr ((cap_subset _ a z).trans (le_sup (f := cap (reportBits b f) P) j))
  rw [card_sdiff_of_subset a,Nat.cast_sub (card_le_card a)]
  linarith only [sq_nonneg ((P.card:ℝ)-Q.card),cross_lower b f m,
    mul_le_mul_of_nonneg_left i (show (0:ℝ) ≤ 2^d by positivity)]

theorem peak_cost (a : Q ⊆ P) (j : z ∈ I) (m : (lo Q z).card = Q.card/2)
    (v : coversRank Q h K Z) (b : Table) (f : Draw k d) :
    peakError b P I f ≤ netCost d P Q h + 4*(∑ i ∈ range K, crossError b Q (Z i) f) +
      4*crossError b Q z f + 2*crossFee b Q z f := by
  have a' := peak_above a ⟨z,j⟩ v b f
  have b' := peak_below a j m b f
  have t : 0 ≤ ∑ i ∈ range K, crossError b Q (Z i) f := sum_nonneg fun _ _ => abs_nonneg _
  have i : 0 ≤ crossError b Q z f := abs_nonneg _
  have u : 0 ≤ crossFee b Q z f := by unfold crossFee; positivity
  rw [peakError,abs_le,netCost]
  constructor
  · linarith only [b',t,show 0 ≤ 4*(2:ℝ)^d * ((P \ Q).card+h) by positivity]
  · linarith only [a',i,u,show 0 ≤ 2*P.card*((P \ Q).card:ℝ) by positivity]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

structure Spread (b : Table) (k : ℕ) (Q : Finset ℕ) (D : ℝ) : Prop where
  inj : Set.InjOn (row b k) Q
  bound : ∀ A ⊆ Q, ∀ B ⊆ Q, Disjoint A B →
    ∀ x : Word k, (multiplicity b k (A ×ˢ B) x:ℝ) ≤ D

variable {k d X : ℕ} {b : Table} {P Q : Finset ℕ} {D t : ℝ}

theorem cut_disjoint (P : Finset ℕ) (z : ℕ) : Disjoint (lo P z) (hi P z) :=
  disjoint_left.mpr fun _ i j => (mem_filter.mp j).2 (mem_filter.mp i).2

theorem pair_count (a : Q ⊆ P) (z : ℕ) :
    ((lo Q z).card:ℝ) * (hi Q z).card ≤ (P.card:ℝ)^2 := by
  rw [sq]
  exact_mod_cast Nat.mul_le_mul (card_le_card ((filter_subset _ _).trans a))
    (card_le_card ((filter_subset _ _).trans a))

theorem Spread.second (s : Spread b k Q D) (a : Q ⊆ P) (p : 0 ≤ D) (z d : ℕ) :
    (∑ f : Draw k d, (crossError b Q z f)^2) ≤
      Fintype.card (Draw k d) * ((P.card:ℝ)^2 * D * (2:ℝ)^d) := by
  have l : lo Q z ⊆ Q := filter_subset _ _
  have r : hi Q z ⊆ Q := filter_subset _ _
  have c := cut_disjoint Q z
  have h (e : Edge) (i : e ∈ lo Q z ×ˢ hi Q z) : distinctRow b k e := by
    obtain ⟨v,w⟩ := mem_product.mp i
    exact fun u => disjoint_left.mp c v ((s.inj (l v) (r w) u).symm ▸ w)
  simp only [crossError,sq_abs]
  refine (hitError_bound_of_load h (s.bound _ l _ r c) d).trans ?_
  rw [card_product,Nat.cast_mul]
  calc
    _ ≤ (P.card:ℝ)^2 * D * (Fintype.card (Draw k d) * (2:ℝ)^d) := by
      gcongr
      exact pair_count a z
    _ = _ := by ring

theorem Spread.first (s : Spread b k Q D) (a : Q ⊆ P) (p : 0 ≤ D)
    (z : ℕ) (e : (P.card:ℝ)^2 * D * (2:ℝ)^d ≤ t^2) (r : 0 ≤ t) :
    (∑ f : Draw k d, crossError b Q z f) ≤ Fintype.card (Draw k d) * t := by
  have w := (sum_mul_sq_le_sq_mul_sq (univ : Finset (Draw k d)) (fun _ => (1:ℝ))
    (crossError b Q z))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at w
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Fintype.card (Draw k d):ℝ),mul_assoc]
  exact w.trans (mul_le_mul_of_nonneg_left ((s.second a p z d).trans
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))) (Nat.cast_nonneg _))

theorem Spread.third (s : Spread b k Q D) (a : Q ⊆ P) (z d : ℕ) :
    (∑ f : Draw k d, crossFee b Q z f) ≤
      Fintype.card (Draw k d) * ((P.card:ℝ)^3 / (2:ℝ)^d) := by
  have l : lo Q z ⊆ Q := filter_subset _ _
  have r : hi Q z ⊆ Q := filter_subset _ _
  have e := extra_mean s.inj l r (cut_disjoint _ _) d
  have h : ((lo Q z).card:ℝ) + (hi Q z).card ≤ P.card := by
    exact_mod_cast (split_card Q z).le.trans (card_le_card a)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^d)
  rw [mul_sum]
  simp only [crossFee,← mul_assoc ((2:ℝ)^d) (2^d),← sq ((2:ℝ)^d),e]
  calc
    _ ≤ Fintype.card (Draw k d) * (((lo Q z).card:ℝ) * (hi Q z).card * P.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (Nat.cast_nonneg _)
    _ ≤ Fintype.card (Draw k d) * ((P.card:ℝ)^2 * P.card) := by
      gcongr
      exact pair_count a z
    _ = _ := by field_simp

theorem Spread.peak_mean (s : Spread b k Q D) (a : Q ⊆ primes X) (p : 0 ≤ D)
    {h K : ℕ} (hp : 0 < h) (g : Q.card < K*h)
    (e : (size X:ℝ)^2 * D * (2:ℝ)^d ≤ t^2) (r : 0 ≤ t) :
    (∑ f : Draw k d, peakError b (primes X) (cuts X) f) ≤
      Fintype.card (Draw k d) * (netCost d (primes X) Q h + 4*(K+1:ℝ)*t +
        2*((size X:ℝ)^3 / (2:ℝ)^d)) := by
  obtain ⟨z,j,m⟩ := at_rank a (Nat.div_le_self Q.card 2)
  obtain ⟨Z,v⟩ := rank_net a hp g
  have c := sum_le_sum (s := univ) (fun (f : Draw k d) _ => peak_cost a j m v b f)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at c
  rw [sum_comm (s := univ) (t := range K)] at c
  have u : (∑ i ∈ range K, ∑ f : Draw k d, crossError b Q (Z i) f) ≤
      K * (Fintype.card (Draw k d) * t) := by
    rw [← card_range K,← nsmul_eq_mul,← sum_const,card_range]
    exact sum_le_sum fun i _ => s.first a p (Z i) e r
  unfold size
  linarith only [c,u,s.first a p z e r,s.third a z d]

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

def reward (g : Table) (P : Finset ℕ) (k z : ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ P, w x^2) - squareCost g k (lo P z) (hi P z) w

theorem reward_bound (h : boxed P w) (g : Table) (k z : ℕ) :
    reward g P k z w ≤ 2*(cap (row g k) P z:ℝ) := by
  rw [reward,square_eq,cap,Nat.cast_sum,mul_sum,
    ← sum_filter_add_sum_filter_not P (fun x => x ≤ z) (fun x => w x^2)]
  change (∑ x ∈ lo P z, w x^2) + (∑ x ∈ hi P z, w x^2) - _ ≤ _
  rw [← sum_fiberwise (lo P z) (row g k),← sum_fiberwise (hi P z) (row g k),
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  exact single_label (fun x e => h x (mem_filter.mp (mem_filter.mp e).1).1)
    (fun x e => h x (mem_filter.mp (mem_filter.mp e).1).1)

theorem indicator_sum (h : A ⊆ P) :
    (∑ x ∈ P, indicator A x ^ 2) = (A.card:ℝ) := by
  have e : P.filter (· ∈ A) = A := filter_mem_eq_inter.trans (inter_eq_right.mpr h)
  simp only [indicator,ite_pow,sq,zero_mul,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

theorem indicator_sweep (g : Table) (P A U : Finset ℕ) :
    sweep g P (indicator A) U = (reading g (P ∩ A) U:ℝ) := by
  simp only [sweep,indicator,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    reading,Int.cast_sum]

theorem attain (h : d ≤ cap (row g k) P z) :
    ∃ w : ℕ → ℝ, boxed P w ∧ (∑ x ∈ P, w x^2) = 2*(d:ℝ) ∧ reward g P k z w = 2*(d:ℝ) := by
  obtain ⟨A,u,B,v,r,s,e⟩ := pair_at (row g k) P h
  have q : Disjoint A B := (cut_disjoint P z).mono u v
  have a : lo P z ∩ (A ∪ B) = A := by
    rw [inter_union_distrib_left,inter_eq_right.mpr u,
      disjoint_iff_inter_eq_empty.mp ((cut_disjoint P z).mono_right v),union_empty]
  have b : hi P z ∩ (A ∪ B) = B := by
    rw [inter_union_distrib_left,inter_eq_right.mpr v,
      disjoint_iff_inter_eq_empty.mp ((cut_disjoint P z).symm.mono_right u),empty_union]
  have l : A ∪ B ⊆ P := union_subset (u.trans (filter_subset _ _)) (v.trans (filter_subset _ _))
  have f := indicator_sum l
  rw [card_union_of_disjoint q,r,s,Nat.cast_add,← two_mul] at f
  refine ⟨indicator (A ∪ B),fun x _ => ?_,f,?_⟩
  · unfold indicator
    split <;> norm_num
  have y : squareCost g k (lo P z) (hi P z) (indicator (A ∪ B)) =
      Robust.residual k g g A B := by
    simp only [squareCost,indicator_sweep,a,b,Robust.residual]
  rw [reward,f,y,off_zero ((agree_iff _ _ _ _).mpr e),sub_zero]

theorem continuous_optimum (g : Table) (P : Finset ℕ) (k z : ℕ) :
    IsGreatest {t : ℝ | ∃ w : ℕ → ℝ, boxed P w ∧ reward g P k z w = t}
      (2*(cap (row g k) P z:ℝ)) := by
  obtain ⟨w,q,_,e⟩ := attain (le_refl (cap (row g k) P z))
  refine ⟨⟨w,q,e⟩,?_⟩
  rintro _ ⟨w,u,rfl⟩
  exact reward_bound u g k z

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

def orient (z : ℕ) (w : ℕ → ℝ) (x : ℕ) := if x ≤ z then w x else - w x

def advantage (X k z : ℕ) (w : ℕ → ℝ) :=
  normSq X w - (∑ U ∈ (range k).powerset, actual X (orient z w) U ^ 2) / (2:ℝ)^k

theorem orient_read (X z : ℕ) (w : ℕ → ℝ) (U : Finset ℕ) :
    actual X (orient z w) U =
      sweep primeTable (lo (primes X) z) w U - sweep primeTable (hi (primes X) z) w U := by
  rw [actual,sweep,sweep,lo,hi,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases y : x ≤ z <;> simp [orient,y]

theorem advantage_eq (X k z : ℕ) (w : ℕ → ℝ) :
    advantage X k z w = reward primeTable (primes X) k z w := by
  simp only [advantage,normSq,orient_read,reward,squareCost]

theorem exact_capacity (X k : ℕ) :
    IsGreatest {r : ℝ | ∃ z ∈ cuts X, ∃ w : ℕ → ℝ,
      boxed (primes X) w ∧ advantage X k z w = r} (2*(capacity X k:ℝ)) := by
  constructor
  · obtain ⟨z,h,e⟩ := exists_mem_eq_sup _ (cuts_ne X) (cap (row primeTable k) (primes X))
    obtain ⟨w,p,q⟩ := (continuous_optimum primeTable (primes X) k z).1
    refine ⟨z,h,w,p,?_⟩
    rw [advantage_eq,q,capacity,peak,e]
  · rintro _ ⟨z,l,w,h,rfl⟩
    rw [advantage_eq]
    exact (reward_bound h primeTable k z).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_sup (f := cap (row primeTable k) (primes X)) l)) (by norm_num))

theorem exact_gap (X k : ℕ) (h : 2*quota X ≤ size X) :
    IsGreatest {r : ℝ | ∃ z ∈ cuts X, ∃ w : ℕ → ℝ, boxed (primes X) w ∧
      normSq X w ≤ 2*quota X ∧ advantage X k z w = r} (2*(gap X k:ℝ)) := by
  rw [gap_eq h]
  constructor
  · obtain ⟨z,l,e⟩ := exists_mem_eq_sup _ (cuts_ne X) (cap (row primeTable k) (primes X))
    have v : min (quota X) (capacity X k) ≤ cap (row primeTable k) (primes X) z :=
      (min_le_right _ _).trans_eq e
    obtain ⟨w,p,q,r⟩ := attain v
    refine ⟨z,l,w,p,?_,(advantage_eq _ _ _ _).trans r⟩
    rw [normSq,q]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (by norm_num)
  · rintro _ ⟨z,l,w,q,p,rfl⟩
    rw [Nat.cast_min,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    refine le_min ?_ ((exact_capacity X k).2 ⟨z,l,w,q,rfl⟩)
    exact (sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans p

end Repair

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

structure Ready (X : ℕ) : Prop where
  big : 28 ≤ X
  l : 1 ≤ L X
  f : 1 ≤ F X
  valid : Valid X (cols X 2)
  length : (cols X 2:ℝ) ≤ 4*L X
  tame : Tame (F X) (pool (cols X 2))

theorem ready : ∀ᶠ X : ℕ in atTop, Ready X := by
  filter_upwards [eventually_ge_atTop 28,L_top.eventually (eventually_ge_atTop 1),F_top.eventually (eventually_ge_atTop 1),
    samples] with X b l f t
  have s := t 2 (by norm_num) le_rfl
  exact ⟨b,l,f,s.valid,s.right,s.tame⟩

theorem Ready.leader (r : Ready X) (u : i < cols X 2) :
    log (primeCol i) ≤ 7 * F X := by
  have f := r.f
  by_cases t : primeCol i = 2
  · rw [t,Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  have e : primeCol i ∈ pool (cols X 2) := by
    rw [pool_eq]
    exact mem_erase.mpr ⟨t,mem_image_of_mem _ (mem_range.mpr u)⟩
  have y := r.tame _ e
  have p : 0 < primeCol i := y.1.pos
  exact ((Real.log_le_iff_le_exp (by positivity)).mpr y.2.2).trans
    (by linarith only [f,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le f)])

theorem Ready.budget (r : Ready X) (l : k ≤ cols X 2) (z : U ∈ (range k).powerset) :
    conductorFactor (8*(atom U:ℝ)) ≤ 40*(L X*F X) := by
  have p := atom_pos U
  have f := r.f
  have b := r.l
  have g : (U.card:ℝ) ≤ 4*L X := (Nat.cast_le.mpr
    ((card_le_card (mem_powerset.mp z)).trans (by rw [card_range];exact l))).trans r.length
  have m : log (atom U) ≤ (U.card:ℝ)*(7*F X) := by
    rw [atom,Nat.cast_prod,Real.log_prod (fun i _ => by
      have : 0 < primeCol i := (Nat.prime_nth_prime i).pos
      positivity),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i u => r.leader ((mem_range.mp (mem_powerset.mp z u)).trans_le l)
  rw [conductorFactor,log_mul (by norm_num) (by positivity)]
  linarith only [m,mul_le_mul_of_nonneg_right g (zero_le_one.trans f),
    one_le_mul_of_one_le_of_one_le b f,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem Ready.lp (r : Ready X) : 0 < L X := zero_lt_one.trans_le r.l

theorem Ready.fp (r : Ready X) : 0 < F X := zero_lt_one.trans_le r.f

theorem Ready.charge (r : Ready X) :
    2 * Real.sqrt ((2:ℝ)*X) * Real.log (2*X) ≤ 8*Real.sqrt X*(L X*F X) := by
  have x : 0 < X := by linarith [r.big]
  have h : Real.sqrt ((2:ℝ)*X) ≤ 2*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩)
      (Real.sqrt_nonneg _)
  have j : 1 ≤ (2:ℝ)*X := by exact_mod_cast (by omega : 1 ≤ 2*X)
  have y : Real.log (2*X) ≤ 2*(L X*F X) := by
    rw [Real.log_mul (by norm_num) (by positivity),show log (X:ℝ) = L X from rfl]
    linarith only [r.l,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left r.f r.lp.le]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    y (log_nonneg j) (by positivity)).trans_eq (by ring)

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

def Represents (X : ℕ) (U : Finset ℕ) (χ : DirichletCharacter ℂ q) :=
  ∀ n ∈ primes X, χ (n : ZMod q) = ((walsh (primeTable n) U:ℝ):ℂ)

theorem empty_mask (X : ℕ) : Represents X ∅ (1 : DirichletCharacter ℂ 1) := by
  intro n _
  have e : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [e,map_one]
  simp [walsh]

theorem atom_non_square (u : U.Nonempty) : ¬IsSquare (atom U) := by
  obtain ⟨j,h⟩ := u
  rintro ⟨d,w⟩
  have p : (primeCol j).Prime := Nat.prime_nth_prime _
  have v : primeCol j ∣ d := by
    have m := (prime_dvd_atom _ _).mpr h
    rw [w] at m
    exact (p.dvd_mul.mp m).elim id id
  have i := atom_squarefree U (primeCol j) (by rw [w];exact Nat.mul_dvd_mul v v)
  exact p.ne_one (Nat.isUnit_iff.mp i)

theorem Ready.masks (r : Ready X) (l : k ≤ cols X 2) (z : U ∈ (range k).powerset) :
    ∃ q : ℕ, 0 < q ∧ conductorFactor q ≤ 40*(L X*F X) ∧
      ∃ χ : DirichletCharacter ℂ q, Represents X U χ := by
  rcases U.eq_empty_or_nonempty with e|u
  · subst U
    refine ⟨1,by omega,?_,1,empty_mask X⟩
    rw [Nat.cast_one,conductorFactor,log_one]
    linarith only [one_le_mul_of_one_le_of_one_le r.l r.f]
  have v := atom_pos U
  obtain ⟨ψ,_,f⟩ := OAI.Ostmann.exists_nonsquare_jacobi_character (atom U) v (atom_non_square u)
  let χ := ψ.ringHomComp Complex.ofRealHom
  refine ⟨8*atom U,by positivity,?_,χ,?_⟩
  · push_cast
    exact r.budget l z
  intro n p
  have y : Odd n := (mem_filter.mp p).2.odd_of_ne_two
    (by have := (mem_Ioc.mp (mem_filter.mp p).1).1;have := r.big;omega)
  have o : Valid X k := fun j m => r.valid j (m.trans_le l)
  change ((ψ (n:ZMod (8*atom U)):ℝ):ℂ) = _
  rw [f,ite_eq_left y,mask_eq o p z]
  simp only [OAI.Ostmann.realJacobi,atom,Nat.cast_prod,maskValue]

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

open Goldbach Repair

def cost (C : ℝ) (X : ℕ) := C * Real.sqrt X * (L X * F X)

def primeWeight (X : ℕ) (a : ℝ) (n : ℕ) := log n * hill a (span X) n

def side (X : ℕ) (a : ℝ) (U : Finset ℕ) :=
  sweep primeTable (primes X) (primeWeight X a) U

def Accurate (C : ℝ) (X : ℕ) :=
  ∀ q : ℕ, ∀ _ : NeZero q, conductorFactor q ≤ 40*(L X*F X) →
    ∀ (χ : DirichletCharacter ℂ q) (a : ℝ), 4 ≤ a → a ≤ 6 →
      ‖primeTent χ X a - principalFlag χ * (span X:ℂ)‖ ≤ cost C X

theorem accurate (g : GRH) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, Ready X → Accurate C X := by
  obtain ⟨D,p,q⟩ := tent_bound g
  refine ⟨8+40*D,by positivity,?_⟩
  intro X r m y i χ a l h
  have e := prime_error χ r.big a
  rw [norm_sub_rev] at e
  have f := (q m χ X a r.big l h).trans
    (mul_le_mul_of_nonneg_left i (by positivity))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (tentSum χ X a) _).trans
    ((add_le_add (e.trans r.charge) f).trans_eq (by unfold cost;ring))

theorem Represents.eval {χ : DirichletCharacter ℂ q} (e : Represents X U χ) (a : ℝ) :
    primeTent χ X a = (side X a U:ℂ) := by
  unfold side sweep primeTent
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n u => ?_
  rw [e n u,primeWeight]
  push_cast
  ring

theorem Accurate.diff (v : Accurate C X) (r : Ready X)
    (l : k ≤ cols X 2) (z : U ∈ (range k).powerset) :
    |side X 4 U - side X 6 U| ≤ 2*cost C X := by
  obtain ⟨m,p,i,χ,u⟩ := r.masks l z
  have y := v m ⟨p.ne'⟩ i χ
  have a := y 4 le_rfl (by norm_num)
  have b := y 6 (by norm_num) le_rfl
  rw [norm_sub_rev] at b
  have t := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a b)
  rw [u.eval,u.eval,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← two_mul] at t
  exact t

theorem Accurate.mass (v : Accurate C X) (r : Ready X) :
    span X - cost C X ≤ ∑ n ∈ primes X, primeWeight X 4 n := by
  have h : conductorFactor (1:ℕ) ≤ 40*(L X*F X) := by
    rw [Nat.cast_one,conductorFactor,log_one]
    linarith only [one_le_mul_of_one_le_of_one_le r.l r.f]
  have t := v 1 inferInstance h 1 4 le_rfl (by norm_num)
  rw [(empty_mask X).eval,principalFlag,ite_eq_left rfl,one_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at t
  simp only [side,sweep,walsh,prod_empty,Int.cast_one,mul_one] at t
  linarith only [(abs_le.mp t).1]

end Broad

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

open Repair

def middle (X : ℕ) := ⌊6 * span X⌋₊

def weight (X n : ℕ) := if n ≤ middle X then primeWeight X 4 n else primeWeight X 6 n

theorem mid_lower (h : n ≤ middle X) : (n:ℝ) ≤ 6*span X :=
  (Nat.le_floor_iff (show 0 ≤ 6*span X by unfold span;positivity)).mp h

theorem mid_upper (h : ¬ n ≤ middle X) : 6*span X < n :=
  (Nat.floor_lt (show 0 ≤ 6*span X by unfold span;positivity)).mp (lt_of_not_ge h)

theorem middle_mem (X : ℕ) : middle X ∈ cuts X := by
  refine mem_Icc.mpr ⟨Nat.le_floor ?_,?_⟩
  · unfold span
    linarith only [Nat.cast_nonneg (α := ℝ) X]
  have h : (middle X:ℝ) ≤ 2*X := (mid_lower le_rfl).trans (by
    unfold span;linarith only [Nat.cast_nonneg (α := ℝ) X])
  exact_mod_cast h

theorem Ready.bounded (r : Ready X) (p : n ∈ primes X) : weight X n ≤ 2*L X := by
  obtain ⟨j,y⟩ := mem_filter.mp p
  have v : 0 < span X := by linarith [span_high r.big]
  have g : 1 ≤ (n:ℝ) := by exact_mod_cast y.one_le
  have e : 0 < X := by linarith [r.big]
  have b := Real.log_le_log (zero_lt_one.trans_le g)
    (show (n:ℝ) ≤ 2*X by exact_mod_cast (mem_Ioc.mp j).2)
  rw [log_mul (by norm_num) (by positivity),show log (X:ℝ) = L X from rfl] at b
  have h (a : ℝ) : primeWeight X a n ≤ 2*L X :=
    (mul_le_of_le_one_right (log_nonneg g) (hill_box v a n).2).trans
      (by linarith only [b,log_two_lt_d9,r.l])
  unfold weight
  split <;> exact h _

theorem Ready.weighted (r : Ready X) (n : ℕ) :
    (if n ≤ middle X then weight X n else 0) = primeWeight X 4 n ∧
    (if ¬ n ≤ middle X then weight X n else 0) = primeWeight X 6 n := by
  have p : 0 < span X := by linarith [span_high r.big]
  by_cases z : n ≤ middle X
  · simp [z,weight,primeWeight,hill_left p (mid_lower z)]
  have h : hill 4 (span X) n = 0 :=
    hill_right p (by linarith only [mid_upper z])
  simp [z,weight,primeWeight,h]

theorem Ready.left (r : Ready X) :
    (∑ n ∈ lo (primes X) (middle X), weight X n) =
      ∑ n ∈ primes X, primeWeight X 4 n := by
  rw [lo,sum_filter]
  exact sum_congr rfl fun i _ => (r.weighted i).1

theorem Ready.right (r : Ready X) (U : Finset ℕ) :
    sweep primeTable (lo (primes X) (middle X)) (weight X) U = side X 4 U ∧
    sweep primeTable (hi (primes X) (middle X)) (weight X) U = side X 6 U := by
  unfold side sweep lo hi
  simp only [sum_filter]
  exact ⟨sum_congr rfl fun i _ => by rw [← (r.weighted i).1,ite_mul,zero_mul],
    sum_congr rfl fun i _ => by rw [← (r.weighted i).2,ite_mul,zero_mul]⟩

end Broad

end
end GoldbachResearchWide.PF06.Balance
