import Conjectures.TriangleLogSaving.Pf06Tail.Part48
import Conjectures.TriangleLogSaving.Pf06Tail.Part14

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

open OAI.Ostmann

def transpose : Signs := fun n p => columns p n

theorem transpose_binary (T : Finset ℕ) : Binary transpose T := by
  intro n _ p
  exact cols_binary {p} p (mem_singleton_self _) n

theorem primes_in (s : U ⊆ primes X) : ∀ p ∈ U, p.Prime :=
  fun _ h => (mem_filter.mp (s h)).2

theorem squarefree (s : U ⊆ primes X) : Squarefree (PF.modP U) := by
  induction U using Finset.induction_on with
  | empty => simp [PF.modP]
  | @insert i U h ih =>
    have a := (subset_insert i U).trans s
    have p := primes_in s _ (mem_insert_self i _)
    rw [show PF.modP (insert i U) = i*PF.modP U from prod_insert h]
    exact (Nat.squarefree_mul (modP_coprime p (primes_in a) h)).mpr ⟨p.squarefree,ih a⟩

theorem odd_mod (s : U ⊆ primes X) (h : 2 ≤ X) : Odd (PF.modP U) := by
  rw [← Nat.coprime_two_left]
  exact modP_coprime Nat.prime_two (primes_in s) (by
    intro i
    exact (not_lt.mpr h) (mem_Ioc.mp (mem_filter.mp (s i)).1).1)

theorem mod_large (s : U ⊆ primes X) (p : U.Nonempty) : 1 < PF.modP U := by
  obtain ⟨i,h⟩ := p
  exact (primes_in s _ h).one_lt.trans_le
    (Nat.le_of_dvd (modP_pos (primes_in s)) (dvd_prod_of_mem id h))

theorem trans_jacobi (s : U ⊆ primes X) (p : n.Prime) (w : n ≤ X) :
    signal transpose U n = (jacobiSym (n:ℤ) (PF.modP U):ℝ) := by
  induction U using Finset.induction_on with
  | empty => simp [PF.modP,signal,jacobiSym.one_right]
  | @insert i U h ih =>
    have a := (subset_insert i U).trans s
    have : NeZero (PF.modP U) := ⟨(modP_pos (primes_in a)).ne'⟩
    have : NeZero i := ⟨(primes_in s _ (mem_insert_self _ _)).ne_zero⟩
    rw [show PF.modP (insert i U) = i*PF.modP U from prod_insert h,
      jacobiSym.mul_right,Int.cast_mul,← ih a]
    unfold signal
    rw [prod_insert h,show transpose i n = _ from columns_eq (s (mem_insert_self i _)) p w]

theorem model (s : U ⊆ primes X) (p : U.Nonempty) (h : 2 ≤ X) :
    ∃ χ : DirichletCharacter ℂ (PF.modP U), χ ≠ 1 ∧
      ∀ n : ℕ, n.Prime → n ≤ X →
        χ (n : ZMod (PF.modP U)) = (signal transpose U n : ℂ) := by
  have v := mod_large s p
  have : NeZero (PF.modP U) := ⟨by omega⟩
  let ψ := jacobiCharacter (PF.modP U)
  have y : ψ ≠ 1 := by
    have a : ψ.conductor = PF.modP U := jacobiCharacter_squarefree_primitive _
      (squarefree s) (odd_mod s h)
    intro e
    exact v.ne' (a.symm.trans (DirichletCharacter.eq_one_iff_conductor_eq_one.mp e))
  refine ⟨ψ.ringHomComp Complex.ofRealHom,preserve_nonprincipal y,fun n q z => ?_⟩
  change ((jacobiCharacter (PF.modP U) (n : ZMod (PF.modP U)):ℝ):ℂ) = _
  rw [jacobiCharacter_natCast,trans_jacobi s q z]

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

open Goldbach

def value (Y : ℕ) (w : ℕ → ℝ) := ∑ p ∈ primes Y, primeWeight Y 4 p * w p

def total (Y : ℕ) := ∑ p ∈ primes Y, primeWeight Y 4 p

theorem value_one (Y : ℕ) : value Y 1 = total Y := by simp [value,total]

theorem weight_bounds (h : 28 ≤ Y) (i : n ∈ primes Y) :
    0 ≤ primeWeight Y 4 n ∧ primeWeight Y 4 n ≤ 2*L Y := by
  have y := (mem_filter.mp i).2
  have g : 1 ≤ (n:ℝ) := by exact_mod_cast y.one_le
  have e : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have l : 1 ≤ L Y := by
    have v : log 4 ≤ L Y := log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ Y))
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at v
    norm_num at v
    linarith only [v,log_two_gt_d9]
  have b := Real.log_le_log (zero_lt_one.trans_le g)
    (show (n:ℝ) ≤ 2*Y by exact_mod_cast (mem_Ioc.mp (mem_filter.mp i).1).2)
  rw [log_mul (by norm_num) e.ne',show log (Y:ℝ) = L Y from rfl] at b
  have w := hill_box (show 0 < Broad.span Y by linarith [span_high h]) 4 n
  exact ⟨mul_nonneg (log_nonneg g) w.1,(mul_le_of_le_one_right
    (log_nonneg g) w.2).trans (by linarith [log_two_lt_d9])⟩

theorem conductor (h : 1 ≤ L X) (s : U ⊆ primes X) (d : U.card ≤ 4) :
    conductorFactor (PF.modP U) ≤ 9*L X := by
  have e : 0 < X := by
    by_contra! v
    have z := Nat.eq_zero_of_le_zero v
    norm_num [z,L] at h
  have b : log (PF.modP U:ℝ) ≤ (U.card:ℝ) * (2*L X) := by
    rw [PF.modP,Nat.cast_prod,Real.log_prod (fun i y => by
      have : 0 < i := (primes_in s _ y).pos
      positivity),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i u => ?_
    have v : (i:ℝ) ≤ 2*X := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (s u)).1).2
    have w := (primes_in s _ u).pos
    apply (Real.log_le_log (by positivity) v).trans
    rw [log_mul (by norm_num) (by positivity),show log (X:ℝ) = L X from rfl]
    linarith only [h,log_two_lt_d9]
  have a : (U.card:ℝ) ≤ 4 := by exact_mod_cast d
  unfold conductorFactor
  nlinarith

theorem weighted (h : 2*Y ≤ X)
    {χ : DirichletCharacter ℂ (PF.modP U)}
    (f : ∀ n : ℕ, n.Prime → n ≤ X →
      χ (n : ZMod (PF.modP U)) = (signal transpose U n : ℂ)) :
    primeTent χ Y 4 = (value Y (signal transpose U):ℂ) := by
  rw [primeTent,value,Complex.ofReal_sum]
  refine sum_congr rfl fun n i => ?_
  rw [f n (mem_filter.mp i).2 ((mem_Ioc.mp (mem_filter.mp i).1).2.trans h),primeWeight]
  push_cast
  ring

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

open Goldbach

def testCost (X Y : ℕ) (C : ℝ) := C*Real.sqrt Y*L X

def Estimate (X Y : ℕ) (C : ℝ) :=
  ∀ q : ℕ, ∀ _ : NeZero q, conductorFactor q ≤ 9*L X → ∀ χ : DirichletCharacter ℂ q,
    ‖primeTent χ Y 4 - principalFlag χ * (Broad.span Y:ℂ)‖ ≤ testCost X Y C

theorem estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 1 ≤ L X → 28 ≤ Y → 2*Y ≤ X → Estimate X Y C := by
  obtain ⟨D,p,t⟩ := tent_bound LFunction_eq_zero_re
  refine ⟨4+9*D,by positivity,?_⟩
  intro X Y l y i q o h χ
  have e := prime_error χ y 4
  rw [norm_sub_rev] at e
  have a := (t q χ Y 4 y le_rfl (by norm_num)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  have u : Real.sqrt (2*Y) ≤ 2*Real.sqrt Y := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩)
      (Real.sqrt_nonneg _)
  have v : 1 ≤ (2:ℝ)*Y := by exact_mod_cast (by omega : 1 ≤ 2*Y)
  have w : log (2*Y) ≤ L X := log_le_log (by linarith) (by exact_mod_cast i)
  have j := mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
      w (log_nonneg v) (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (tentSum χ Y 4) _).trans
    ((add_le_add (e.trans j) a).trans_eq (by unfold testCost;ring))

theorem Estimate.mass (t : Estimate X Y C) (l : 1 ≤ L X) :
    (Y:ℝ)/4 - testCost X Y C ≤ total Y := by
  have i : conductorFactor (1:ℕ) ≤ 9*L X := by
    rw [Nat.cast_one,conductorFactor,log_one];linarith
  have v := t 1 inferInstance i 1
  rw [(empty_mask Y).eval,principalFlag,ite_eq_left rfl,one_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at v
  simp only [Broad.side,Repair.sweep,walsh,prod_empty,Int.cast_one,mul_one] at v
  unfold total
  unfold Broad.span at v
  linarith only [(abs_le.mp v).1]

theorem Estimate.pattern (t : Estimate X Y C) (l : 1 ≤ L X)
    (y : 28 ≤ Y) (h : 2*Y ≤ X) (s : U ⊆ primes X) (p : U.Nonempty) (d : U.card ≤ 4) :
    |value Y (signal transpose U)| ≤ testCost X Y C := by
  obtain ⟨χ,o,e⟩ := model s p (by omega)
  have v := t (PF.modP U) ⟨(modP_pos (primes_in s)).ne'⟩ (conductor l s d) χ
  rw [principalFlag,ite_eq_right o,zero_mul,sub_zero,weighted h e,
    Complex.norm_real,Real.norm_eq_abs] at v
  exact v

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def ends (e : Edge) : Finset ℕ := {e.1,e.2}

theorem ends_sub (a : e ∈ links P) : ends e ⊆ P := by
  have m := mem_links.mp a
  intro n i
  rcases mem_insert.mp i with h|h
  · exact h.symm ▸ m.1
  exact (mem_singleton.mp h).symm ▸ m.2.1

theorem ends_card (a : e ∈ links P) : (ends e).card = 2 := by
  simp [ends,(mem_links.mp a).2.2]

theorem ends_eq (a : e ∈ links P) (u : ends e = ends l) : e = l ∨ e.swap = l := by
  have q : e.1 ∈ ends l := u ▸ (show e.1 ∈ ends e from mem_insert_self _ _)
  have r : e.2 ∈ ends l := u ▸ (show e.2 ∈ ends e by simp [ends])
  simp only [ends,mem_insert,mem_singleton] at q r
  rcases q with g|g <;> rcases r with h|h
  · exact ((mem_links.mp a).2.2 (g.trans h.symm)).elim
  · exact Or.inl (Prod.ext g h)
  · exact Or.inr (Prod.ext h g)
  exact ((mem_links.mp a).2.2 (g.trans h.symm)).elim

theorem sign_ends (a : e ∈ links P) : signsOf e = signal transpose (ends e) := by
  funext p
  simp [signal,ends,(mem_links.mp a).2.2,signsOf,corr,transpose]

theorem product_ends (a : e ∈ links P) (b : l ∈ links P) :
    (fun p => signsOf e p*signsOf l p) = signal transpose (ends e ∆ ends l) := by
  rw [sign_ends a,sign_ends b]
  exact funext (signal_delta (transpose_binary P) (ends_sub a) (ends_sub b))

structure Source (X Y : ℕ) (ε : ℝ) : Prop where
  width : 28 ≤ Y
  limit : 2*Y ≤ X
  positive : 0 < ε
  mass : (Y:ℝ) ≤ 8 * total Y
  four : ∀ U ⊆ primes X, U.Nonempty → U.card ≤ 4 →
    |value Y (signal transpose U)| ≤ ε * total Y

theorem Source.tp (s : Source X Y ε) : 0 < total Y := by
  have a : (0:ℝ) < Y := by exact_mod_cast (by have := s.width;omega : 0 < Y)
  linarith only [a,s.mass]

theorem Source.different (s : Source X Y ε) (a : e ∈ links (primes X))
    (b : l ∈ links (primes X)) (u : ends e ≠ ends l) :
    |value Y (fun p => signsOf e p*signsOf l p)| ≤ ε * total Y := by
  rw [product_ends a b]
  apply s.four _ (symmDiff_subset_union.trans (union_subset (ends_sub a) (ends_sub b)))
    (nonempty_iff_ne_empty.mpr fun q => u (Finset.symmDiff_eq_empty.mp q))
  exact (card_le_card symmDiff_subset_union).trans
    ((card_union_le _ _).trans (by rw [ends_card a,ends_card b]))

theorem same (Y : ℕ) (a : e ∈ links P) (b : l ∈ links P) (u : ends e = ends l) :
    value Y (fun p => signsOf e p*signsOf l p) = total Y := by
  rw [product_ends a b,u,symmDiff_self,bot_eq_empty]
  simp [value,total,signal]

theorem Estimate.source (t : Estimate X Y C) (l : 1 ≤ L X) (y : 28 ≤ Y) (h : 2*Y ≤ X)
    (p : 0 < ε) (v : ε ≤ 1) (r : 8*C*L X ≤ ε * Real.sqrt Y) : Source X Y ε := by
  have e : 8 * testCost X Y C ≤ ε * Y := by
    have w := mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg (Y:ℝ))
    rw [mul_assoc ε,← sq,Real.sq_sqrt (by positivity)] at w
    unfold testCost
    linarith only [w]
  have a : (Y:ℝ) ≤ 8*total Y := by
    linarith only [e,t.mass l,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) Y) v]
  refine ⟨y,h,p,a,fun U s u d => (t.pattern l y h s u d).trans ?_⟩
  linarith only [e,mul_le_mul_of_nonneg_left a p.le]

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

abbrev Law := Edge → ℝ

variable {w : Law}

def sizeOfLaw (P : Finset ℕ) (w : Law) := ∑ e ∈ links P, |w e|

def vote (P : Finset ℕ) (w : Law) (p : ℕ) := ∑ e ∈ links P, w e * signsOf e p

def light (P : Finset ℕ) (w : Law) := ∀ e ∈ links P, |w e| ≤ 1

theorem sizeOfLaw_pos (P : Finset ℕ) (w : Law) : 0 ≤ sizeOfLaw P w :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem vote_le (P : Finset ℕ) (w : Law) (p : ℕ) :
    |vote P w p| ≤ sizeOfLaw P w := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e _ => ?_
  rcases sq_eq_one_iff.mp (signs_sq e p) with h|h <;> simp [h]

def gram (Y : ℕ) (e l : Edge) :=
  value Y (fun p => signsOf e p * signsOf l p)

theorem gram_expand (P : Finset ℕ) (w : Law) (Y : ℕ) :
    value Y (fun p => (vote P w p)^2) = ∑ e ∈ links P, ∑ l ∈ links P, w e * w l * gram Y e l := by
  unfold value vote gram
  simp only [value,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => by ring

def tag (e l : Edge) : ℝ := if l = e then 1 else 0

theorem tag_pos (e l : Edge) : 0 ≤ tag e l := by unfold tag;split <;> norm_num

theorem tag_sum (E : Edges) (e : Edge) : (∑ l ∈ E, tag e l) ≤ 1 := by
  rw [show (∑ l ∈ E, tag e l) = if e ∈ E then 1 else 0 by simp [tag]]
  split <;> norm_num

theorem Source.entry (s : Source X Y ε) (h : light (primes X) w)
    (a : e ∈ links (primes X)) (b : l ∈ links (primes X)) :
    w e * w l * gram Y e l ≤
      |w e| * (ε * |w l| + (tag e l + tag e.swap l)) * total Y := by
  have m := s.tp
  have u := s.positive
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  by_cases i : ends e = ends l
  · have g : |gram Y e l| = total Y := by
      rw [gram,same Y a b i,abs_of_pos m]
    rw [g]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((h _ b).trans ?_)
      (abs_nonneg _)) m.le
    have q := mul_nonneg u.le (abs_nonneg (w l))
    rcases ends_eq a i with v|v
    · linarith only [q,show tag e l = 1 from ite_eq_left v.symm,tag_pos e.swap l]
    linarith only [q,show tag e.swap l = 1 from ite_eq_left v.symm,tag_pos e l]
  have y : |gram Y e l| ≤ ε * total Y := s.different a b i
  apply (mul_le_mul_of_nonneg_left y (by positivity)).trans
  have v := mul_nonneg (mul_nonneg (abs_nonneg (w e)) (add_nonneg (tag_pos e l) (tag_pos e.swap l))) m.le
  linarith only [v]

theorem Source.moment (s : Source X Y ε) (h : light (primes X) w) :
    value Y (fun p => (vote (primes X) w p)^2) ≤
      sizeOfLaw (primes X) w * (ε * sizeOfLaw (primes X) w + 2) * total Y := by
  let P := primes X
  rw [gram_expand]
  conv_rhs => lhs; lhs; rw [sizeOfLaw]
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun e a => le_trans (sum_le_sum fun l b => s.entry h a b) ?_
  rw [← sum_mul,← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (show (∑ l ∈ links P, tag e l) + (∑ l ∈ links P, tag e.swap l) ≤ 2 by
        linarith only [tag_sum (links P) e,tag_sum (links P) e.swap])) (abs_nonneg _)) s.tp.le

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

variable {w v : Law}

def fine (X : ℕ) (ε t : ℝ) (w : Law) (p : ℕ) :=
  2 ≤ ε * sizeOfLaw (primes X) w → |vote (primes X) w p| ≤ t * sizeOfLaw (primes X) w

def reject (X Y : ℕ) (ε t : ℝ) (w : Law) :=
  (primes Y).filter fun p => ¬fine X ε t w p

def volume (Y : ℕ) (P : Finset ℕ) := ∑ p ∈ P, primeWeight Y 4 p

theorem reject_sub (X Y : ℕ) (ε t : ℝ) (w : Law) : reject X Y ε t w ⊆ primes Y :=
  filter_subset _ _

theorem grow (y : 28 ≤ Y) (s : P ⊆ Q) (q : Q ⊆ primes Y) : volume Y P ≤ volume Y Q :=
  sum_le_sum_of_subset_of_nonneg s (fun _ i _ => (weight_bounds y (q i)).1)

theorem Source.cheby (s : Source X Y ε) (p : 0 < t) (h : light (primes X) w) :
    volume Y (reject X Y ε t w) * t^2 ≤ 2*ε * total Y := by
  let M := sizeOfLaw (primes X) w
  let R := reject X Y ε t w
  rcases R.eq_empty_or_nonempty with e|⟨a,i⟩
  · change volume Y R * t^2 ≤ _
    rw [e,volume,sum_empty,zero_mul]
    have := s.positive
    have := s.tp
    positivity
  have bad (p : ℕ) (u : p ∈ R) : 2 ≤ ε*M ∧ t*M < |vote (primes X) w p| := by
    have g := (mem_filter.mp u).2
    exact ⟨not_imp.mp g |>.1,lt_of_not_ge (not_imp.mp g).2⟩
  have z := (bad a i).1
  have c : 0 < M := pos_of_mul_pos_right (by linarith only [z] : 0 < ε*M) s.positive.le
  have b : volume Y R * (t*M)^2 ≤ value Y (fun p => vote (primes X) w p ^ 2) := by
    rw [volume,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (reject_sub X Y ε t w)
      (f := fun p => primeWeight Y 4 p * vote (primes X) w p ^ 2)
      (fun _ u _ => mul_nonneg (weight_bounds s.width u).1 (sq_nonneg _)))
    refine sum_le_sum fun n u => mul_le_mul_of_nonneg_left ?_
      (weight_bounds s.width (mem_filter.mp u).1).1
    exact sq_le_sq.mpr ((le_of_eq (abs_of_pos (mul_pos p c))).trans (bad n u).2.le)
  have d : volume Y R * (t*M)^2 ≤ M * (ε*M+2) * total Y := b.trans (s.moment h)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos c)
  change volume Y R * _ * _ ≤ _
  linarith only [d,mul_le_mul_of_nonneg_right z (mul_pos c s.tp).le]

theorem Source.bad (s : Source X Y ε) (p : 0 < t) (u : 16*ε ≤ t^2)
    (h : light (primes X) w) :
    8 * volume Y (reject X Y ε t w) ≤ total Y := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [s.cheby p h,mul_le_mul_of_nonneg_right u s.tp.le]

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

variable {w v : Law}

def choices (X Y : ℕ) (ε t : ℝ) (w v : Law) :=
  (primes Y).filter fun p => fine X ε t w p ∧ fine X ε t v p

theorem choices_sub (X Y : ℕ) (ε t : ℝ) (w v : Law) :
    choices X Y ε t w v ⊆ primes Y := filter_subset _ _

theorem join (y : 28 ≤ Y) (a : P ⊆ primes Y) :
    volume Y (P ∪ Q) ≤ volume Y P + volume Y Q := by
  have b : 0 ≤ volume Y (P ∩ Q) :=
    sum_nonneg fun _ i => (weight_bounds y (a (mem_inter.mp i).1)).1
  exact (le_add_of_nonneg_right b).trans_eq sum_union_inter

theorem Source.both (s : Source X Y ε) (p : 0 < t) (u : 16*ε ≤ t^2)
    (i : light (primes X) w) (j : light (primes X) v) :
    3 * total Y ≤ 4 * volume Y (choices X Y ε t w v) := by
  let R := reject X Y ε t w
  let S := reject X Y ε t v
  let T := choices X Y ε t w v
  have l : R ⊆ primes Y := reject_sub _ _ _ _ _
  have h : T ⊆ primes Y := choices_sub _ _ _ _ _ _
  have e : T ∪ (R ∪ S) = primes Y := by
    ext n
    simp only [T,R,S,choices,reject,mem_union,mem_filter]
    tauto
  have y : total Y ≤ volume Y T + (volume Y R + volume Y S) := by
    change volume Y (primes Y) ≤ _
    conv_lhs => rw [← e]
    exact (join s.width h).trans (add_le_add le_rfl (join s.width l))
  change _ ≤ 4 * volume Y T
  have g : 8 * volume Y R ≤ total Y := s.bad p u i
  have a : 8 * volume Y S ≤ total Y := s.bad p u j
  linarith only [y,g,a]

theorem volume_size (y : 28 ≤ Y) (a : P ⊆ primes Y) :
    volume Y P ≤ P.card * (2*L Y) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ i => (weight_bounds y (a i)).2

theorem Source.ample (s : Source X Y ε) (p : 0 < t) (u : 16*ε ≤ t^2)
    (i : light (primes X) w) (j : light (primes X) v) :
    3*(Y:ℝ) ≤ 64 * (choices X Y ε t w v).card * L Y := by
  have h := (s.both p u i j).trans (mul_le_mul_of_nonneg_left
    (volume_size s.width (choices_sub _ _ _ _ _ _)) (by norm_num))
  linarith only [h,s.mass]

theorem Source.fresh (s : Source X Y ε) (p : 0 < t) (u : 16*ε ≤ t^2)
    (i : light (primes X) w) (j : light (primes X) v) (o : P.card ≤ k)
    (b : 64*(k:ℝ)*L Y < 3*Y) :
    ∃ n ∈ primes Y, n ∉ P ∧ fine X ε t w n ∧ fine X ε t v n := by
  have m : ¬ choices X Y ε t w v ⊆ P := by
    intro g
    have z : ((choices X Y ε t w v).card:ℝ) ≤ k := Nat.cast_le.mpr ((card_le_card g).trans o)
    exact b.not_ge ((s.ample p u i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num)) (log_natCast_nonneg _)))
  obtain ⟨n,h,r⟩ := not_subset.mp m
  exact ⟨n,(mem_filter.mp h).1,r,(mem_filter.mp h).2⟩

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def edgeTop (D : ℝ) (X : ℕ) := ⌈D * L X^2⌉₊

theorem interval (p : 128 ≤ D) :
    ∀ᶠ X : ℕ in atTop, 2 * edgeTop D X ≤ X := by
  filter_upwards [n_scale,L_top.eventually (eventually_ge_atTop (2*D+2))]
    with X s g
  have h := s.1
  have a : L X^4 ≤ (X:ℝ) := s.2.1.trans (Nat.cast_le.mpr (size_le X))
  have b : (edgeTop D X:ℝ) < D*L X^2+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (sq_nonneg _))
  have c : 2*D+2 ≤ L X^2 := g.trans (le_self_pow₀ h (by decide : 2 ≠ 0))
  have m : 2*(edgeTop D X:ℝ) ≤ (X:ℝ) := by
    linarith only [a,b,mul_le_mul_of_nonneg_right c (sq_nonneg (L X)),one_le_pow₀ (n := 2) h]
  exact_mod_cast m

structure Room (X Y : ℕ) (ε : ℝ) : Prop extends Source X Y ε where
  spare : 64*(cols X 2:ℝ)*L Y < 3*Y

theorem spare (r : Broad.Ready X) (d : 128 ≤ D) (y : D * L X^2 ≤ Y) (v : 2*Y ≤ X) :
    64*(cols X 2:ℝ)*L Y < 3*Y := by
  have p := r.lp
  have b : 128*L X^2 ≤ Y := (mul_le_mul_of_nonneg_right d (sq_nonneg _)).trans y
  have q : 0 < (Y:ℝ) := (by positivity : 0 < 128*L X^2).trans_le b
  have l : L Y ≤ L X := Real.log_le_log q (Nat.cast_le.mpr (by omega))
  linarith only [b,sq_pos_of_pos p,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (cols X 2)),
    mul_le_mul_of_nonneg_right r.length p.le]

theorem market (p : 0 < ε) (q : ε ≤ 1) :
    ∃ D : ℝ, 128 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
      2 * edgeTop D X ≤ X ∧ ∀ Y : ℕ, D * L X^2 ≤ Y → 2*Y ≤ X → Room X Y ε := by
  obtain ⟨C,c,s⟩ := estimate
  let D := max 128 ((8*C/ε)^2)
  have b : 128 ≤ D := le_max_left _ _
  refine ⟨D,b,?_⟩
  filter_upwards [interval b,Broad.ready] with X i r
  refine ⟨i,fun Y y h => ?_⟩
  have z : (28:ℝ) ≤ Y := by
    linarith only [y,mul_le_mul_of_nonneg_right b (sq_nonneg (L X)),one_le_pow₀ (n := 2) r.l]
  have a : 28 ≤ Y := by exact_mod_cast z
  have m : (8*C/ε*L X)^2 ≤ (Y:ℝ) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans y
  have l := r.lp
  have e := (Real.le_sqrt (by positivity) (Nat.cast_nonneg (α := ℝ) Y)).mpr m
  rw [div_mul_eq_mul_div,div_le_iff₀ p] at e
  exact ⟨(s X Y r.l a h).source r.l a h p q (by linarith only [e]),spare r b y h⟩

theorem available (p : 0 < ε) (q : ε ≤ 1) :
    ∃ D : ℝ, 128 ≤ D ∧ ∀ᶠ X : ℕ in atTop, Room X (edgeTop D X) ε := by
  obtain ⟨D,u,v⟩ := market p q
  refine ⟨D,u,?_⟩
  filter_upwards [v] with X i
  exact i.2 _ (Nat.le_ceil _) i.1

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

variable {W : Word j → Law} {E : Edges}

def supported (g : Table) (W : Word j → Law) :=
  ∀ v e, row g j e.1 ≠ v → W v e = 0

def combine (g : Table) (W : Word j → Law) : Law :=
  fun e => W (row g j e.1) e

theorem supported.sum (a : supported g W) (P : Finset ℕ)
    (H : Edge → ℝ → ℝ) (o : ∀ e, H e 0 = 0) :
    (∑ e ∈ links P, H e (combine g W e)) = ∑ v, ∑ e ∈ links P, H e (W v e) := by
  rw [sum_comm (s := (univ : Finset (Word j)))]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (row g j e.1)]
  · rfl
  · exact fun v _ m => by rw [a v e (Ne.symm m),o]
  simp

theorem supported.size (a : supported g W) (P : Finset ℕ) :
    sizeOfLaw P (combine g W) = ∑ v, sizeOfLaw P (W v) :=
  a.sum P (fun _ y => |y|) (fun _ => abs_zero)

theorem supported.vote (a : supported g W) (P : Finset ℕ) (n : ℕ) :
    vote P (combine g W) n = ∑ v, vote P (W v) n :=
  a.sum P (fun e y => y * signsOf e n) (fun _ => zero_mul _)

def piece (E : Edges) (d : ℝ) : Law := fun e => if e ∈ E then d else 0

theorem piece_sum (h : E ⊆ links P) (d : ℝ) (H : Edge → ℝ) :
    (∑ e ∈ links P, piece E d e * H e) = d * ∑ e ∈ E, H e := by
  rw [mul_sum]
  refine (sum_subset h ?_).symm.trans ?_
  · intro e _ i
    simp [piece,i]
  exact sum_congr rfl fun e i => by rw [piece,ite_eq_left i]

theorem piece_total (h : E ⊆ links P) (d : ℝ) :
    (∑ e ∈ links P, piece E d e) = d * E.card := by
  simpa using piece_sum h d (fun _ => 1)

theorem links_size (P : Finset ℕ) :
    ((links P).card:ℝ) = P.card*((P.card:ℝ)-1) := by
  have h : ((links P).card:ℝ) = ∑ e ∈ links P, (1:ℝ) := by simp
  rw [h,links,sum_filter,sum_product]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun n i => ?_
  have v : ∀ m : ℕ, (if n ≠ m then (1:ℝ) else 0) = 1 - if m = n then 1 else 0 := by
    intro m
    by_cases e : m = n <;> simp [e,Ne.symm]
  simp only [v,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  simp [i]

theorem links_eval (P : Finset ℕ) (H : Edge → ℝ) :
    (∑ e ∈ links P, H e) =
      ∑ n ∈ P, ∑ m ∈ P.erase n, H (n,m) := by
  rw [links,sum_filter,sum_product]
  refine sum_congr rfl fun n _ => ?_
  have e : P.erase n = P.filter (fun m => n ≠ m) := by
    ext m
    simp [and_comm,ne_comm]
  rw [e,sum_filter]

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def reads (g : Table) (j p : ℕ) :=
  ∀ n : ℕ, (sgn (g n j):ℝ) = columns p n

theorem reads.same (h : reads g j n) (P : Finset ℕ) (v : Word j) :
    (∑ e ∈ links (group g P v), signsOf e n) =
      signed g P v ^ 2 - amount g P v := by
  rw [signed_sq,links_eval]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h,h];rfl

theorem reads.across (h : reads g j n) (P Q : Finset ℕ) (v : Word j) :
    (∑ e ∈ group g P v ×ˢ group g Q v, signsOf e n) =
      signed g P v * signed g Q v := by
  rw [signed_cross,sum_product]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h,h];rfl

def dense (g : Table) (P : Finset ℕ) (j : ℕ) : Word j → Law :=
  fun v => piece (links (group g P v)) 1

def topLaw (g : Table) (P : Finset ℕ) (j : ℕ) := combine g (dense g P j)

theorem dense_sub (g : Table) (P : Finset ℕ) (j : ℕ) : supported g (dense g P j) := by
  intro v e h
  exact ite_eq_right (fun i => h (mem_filter.mp (mem_links.mp i).1).2)

theorem top_light (g : Table) (P : Finset ℕ) (j : ℕ) :
    light P (topLaw g P j) := by
  intro e _
  unfold topLaw combine dense piece
  split <;> norm_num

theorem top_size (g : Table) (P : Finset ℕ) (j : ℕ) :
    sizeOfLaw P (topLaw g P j) = pair g P j := by
  rw [topLaw,(dense_sub g P j).size,pair_sum]
  refine sum_congr rfl fun v _ => ?_
  have y : group g P v ⊆ P := filter_subset _ _
  have z (e : Edge) : |dense g P j v e| = dense g P j v e := by
    unfold dense piece
    split <;> norm_num
  simp only [sizeOfLaw,z]
  rw [dense,piece_total (links_mono y),one_mul,links_size,amount_card]

theorem top_vote (P : Finset ℕ) (h : reads g j n) :
    vote P (topLaw g P j) n = Flow.drift g P j := by
  rw [topLaw,(dense_sub g P j).vote,Flow.drift]
  refine sum_congr rfl fun v _ => ?_
  have y : group g P v ⊆ P := filter_subset _ _
  rw [vote,dense,piece_sum (links_mono y),one_mul]
  exact h.same P v

theorem top_prior (P : Finset ℕ) (h : row f j = row g j) :
    topLaw f P j = topLaw g P j := by
  unfold topLaw combine dense group
  rw [h]

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def crossRate (A B : Finset ℕ) (t : ℝ) := 1/den t A.card B.card ^ 2

def sameRate (A B : Finset ℕ) (t : ℝ) := t * B.card / den t A.card B.card ^ 2

def patch (A B : Finset ℕ) (t : ℝ) : Law := fun e =>
  piece (A ×ˢ B) (crossRate A B t) e -
  (piece (links A) (sameRate A B t) e + piece (links B) (sameRate B A t) e)

theorem apart (d : Disjoint P Q) (i : P ⊆ T) (j : Q ⊆ T) : P ×ˢ Q ⊆ links T := by
  intro e u
  obtain ⟨v,w⟩ := mem_product.mp u
  exact mem_links.mpr ⟨i v,j w,fun z => disjoint_left.mp d (z ▸ v) w⟩

theorem patch_abs (d : Disjoint P Q) (p : 0 ≤ t) (e : Edge) :
    |patch P Q t e| = piece (P ×ˢ Q) (crossRate P Q t) e +
      (piece (links P) (sameRate P Q t) e + piece (links Q) (sameRate Q P t) e) := by
  have a : 0 ≤ sameRate P Q t := by unfold sameRate; positivity
  have b : 0 ≤ sameRate Q P t := by unfold sameRate; positivity
  unfold patch piece
  by_cases h : e ∈ P ×ˢ Q
  · obtain ⟨i,j⟩ := mem_product.mp h
    have m : e ∉ links P := fun y => disjoint_left.mp d (mem_links.mp y).2.1 j
    have n : e ∉ links Q := fun y => disjoint_left.mp d i (mem_links.mp y).1
    have c : 0 ≤ crossRate P Q t := by unfold crossRate; positivity
    simp [h,m,n,abs_of_nonneg c]
  simp only [ite_eq_right h,zero_add,zero_sub,abs_neg]
  exact abs_of_nonneg (add_nonneg (ite_nonneg a le_rfl) (ite_nonneg b le_rfl))

theorem rate_le (a : 2 ≤ (P.card:ℝ)+Q.card) (p : 0 ≤ t) (h : t ≤ 1/2) :
    crossRate P Q t ≤ 1 ∧ sameRate P Q t ≤ 1 := by
  have v : 1 ≤ den t P.card Q.card :=
    le_add_of_nonneg_right (mul_nonneg p (by linarith))
  have r := le_self_pow₀ v (by decide : 2 ≠ 0)
  have w : 0 < den t P.card Q.card ^ 2 := zero_lt_one.trans_le (v.trans r)
  rw [crossRate,sameRate,div_le_iff₀ w,div_le_iff₀ w,one_mul]
  refine ⟨v.trans r,le_trans ?_ r⟩
  unfold den
  linarith [mul_nonneg p (Nat.cast_nonneg (α := ℝ) P.card)]

theorem double (u : e ∈ links P) : 2 ≤ (P.card:ℝ) := by
  have h : 2 ≤ P.card := (ends_card u).symm.trans_le (card_le_card (ends_sub u))
  exact_mod_cast h

theorem patch_light (d : Disjoint P Q) (p : 0 ≤ t) (h : t ≤ 1/2) (e : Edge) :
    |patch P Q t e| ≤ 1 := by
  rw [patch_abs d p]
  unfold piece
  by_cases b : e ∈ P ×ˢ Q
  · obtain ⟨i,j⟩ := mem_product.mp b
    have m : e ∉ links P := fun y => disjoint_left.mp d (mem_links.mp y).2.1 j
    have n : e ∉ links Q := fun y => disjoint_left.mp d i (mem_links.mp y).1
    simp only [ite_eq_left b,ite_eq_right m,ite_eq_right n,add_zero]
    exact (rate_le (by exact_mod_cast (show 2 ≤ P.card+Q.card by
      have := card_pos.mpr (show P.Nonempty from ⟨_,i⟩)
      have := card_pos.mpr (show Q.Nonempty from ⟨_,j⟩)
      omega)) p h).1
  rw [ite_eq_right b,zero_add]
  by_cases m : e ∈ links P
  · have n : e ∉ links Q := fun y => disjoint_left.mp d (mem_links.mp m).1 (mem_links.mp y).1
    rw [ite_eq_left m,ite_eq_right n,add_zero]
    exact (rate_le ((double m).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) p h).2
  rw [ite_eq_right m,zero_add]
  split
  · rename_i n
    exact (rate_le ((double n).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) p h).2
  exact zero_le_one

end Candidate

end
end GoldbachResearchTail.PF06.Balance
