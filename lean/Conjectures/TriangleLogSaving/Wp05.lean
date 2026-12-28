import Mathlib

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


def response (z : ℕ → ℝ) (h x : ℕ) := ∑ i ∈ Ioc (x-h) x, z i
def energy (z : ℕ → ℝ) (N h : ℕ) := ∑ x ∈ Ico 1 N, (response z h x)^2
def hit (a d h x : ℕ) := ((Ioc (x-h) x ∩ Ioc a (a+d)).card : ℝ)
def pulse (a d D : ℕ) (β : ℝ) (i : ℕ) :=
  (if i ∈ Ioc a (a+d) then β else 0) -
  (if i ∈ Ioc (a+D) (a+D+d) then β else 0)

lemma pulse_eval (a d D h x : ℕ) (β : ℝ) :
    response (pulse a d D β) h x = (hit a d h x - hit (a+D) d h x)*β := by
  simp only [response,pulse,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
    hit,filter_mem_eq_inter,sub_mul]

lemma hit_bounds (a d h x : ℕ) : 0 ≤ hit a d h x ∧ hit a d h x ≤ d ∧ hit a d h x ≤ h := by
  unfold hit
  refine ⟨by positivity,?_,?_⟩
  · exact_mod_cast (card_le_card inter_subset_right).trans (by rw [Nat.card_Ioc];omega)
  exact_mod_cast (card_le_card inter_subset_left).trans (by rw [Nat.card_Ioc];omega)

lemma hit_miss {x : ℕ} (e : x ≤ a ∨ a+d+h ≤ x) : hit a d h x = 0 := by
  have h0 : Ioc (x-h) x ∩ Ioc a (a+d) = ∅ := by
    ext i
    simp only [mem_inter,mem_Ioc,notMem_empty,iff_false]
    omega
  simp [hit,h0]

lemma hit_full {x : ℕ} (e : a+d ≤ x) (f : x ≤ a+h) : hit a d h x = d := by
  have hh : Ioc a (a+d) ⊆ Ioc (x-h) x := by
    intro i hi
    simp only [mem_Ioc] at hi ⊢
    omega
  simp [hit,inter_eq_right.mpr hh]

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma pulse_unit (a d D i : ℕ) (hb : 0 ≤ β) (hu : β ≤ 1) :
    |pulse a d D β i| ≤ 1 := by
  unfold pulse
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma envelope (B C : Finset ℕ) (f : ℕ → ℝ) (h0 : 0 ≤ t)
    (hu : ∀ x, (f x)^2 ≤ t) (hz : ∀ x ∉ C, f x=0) :
    (∑ x ∈ B, (f x)^2) ≤ (C.card:ℝ) * t := by
  calc
    _ = ∑ x ∈ B ∩ C, (f x)^2 := by
      refine (sum_subset inter_subset_left ?_).symm
      intro x hx h
      have hn : x ∉ C := fun hh => h (mem_inter.mpr ⟨hx,hh⟩)
      simp [hz x hn]
    _ ≤ ∑ _ ∈ B ∩ C, t := sum_le_sum fun x _ => hu x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) h0

lemma general_bound (N : ℕ) (β : ℝ) (L : Finset ℕ)
    (hz : ∀ x ∉ L, response (pulse a d D β) h x=0) (hs : L.card ≤ r)
    (hw : d ≤ w ∨ h ≤ w) :
    energy (pulse a d D β) N h ≤ (r:ℝ) * ((w:ℝ)^2 * β^2) := by
  apply le_trans (envelope (t:=(w:ℝ)^2*β^2) _ L _ (by positivity) _ hz)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
  intro x
  rw [pulse_eval,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨h1,h2,h3⟩ := hit_bounds a d h x
  obtain ⟨h4,h5,h6⟩ := hit_bounds (a+D) d h x
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (show (0:ℝ) ≤ w by positivity),abs_le]
  rcases hw with h|h
  · have he := Nat.cast_le (α:=ℝ) |>.mpr h
    constructor <;> linarith
  have he := Nat.cast_le (α:=ℝ) |>.mpr h
  constructor <;> linarith

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma near (a d D N h : ℕ) (β : ℝ) (hw : d ≤ w ∨ h ≤ w) :
    energy (pulse a d D β) N h ≤ 2*((d:ℝ)+h)*((w:ℝ)^2 * β^2) := by
  have hz : ∀ x ∉ Ioc a (a+d+h) ∪ Ioc (a+D) (a+D+d+h),
      response (pulse a d D β) h x=0 := by
    intro x hx
    simp only [mem_union,mem_Ioc] at hx
    rw [pulse_eval,hit_miss (by omega),hit_miss (by omega),sub_self,zero_mul]
  have hi : (Ioc a (a+d+h) ∪ Ioc (a+D) (a+D+d+h)).card ≤ 2*(d+h) := by
    apply le_trans (card_union_le _ _)
    rw [Nat.card_Ioc,Nat.card_Ioc]
    omega
  exact_mod_cast general_bound N β _ hz hi hw

lemma high (a N h : ℕ) (β : ℝ) (hd : d ≤ D) :
    energy (pulse a d D β) N h ≤ 4*(D:ℝ)*((d:ℝ)^2*β^2) := by
  have hz : ∀ x ∉ Ioc a (a+D+d) ∪ Ioc (a+h) (a+h+D+d),
      response (pulse a d D β) h x=0 := by
    intro x hx
    simp only [mem_union,mem_Ioc] at hx
    by_cases hh : x ≤ a+h ∧ a+D+d ≤ x
    · rw [pulse_eval,hit_full (by omega) hh.1,hit_full hh.2 (by omega),sub_self,zero_mul]
    rw [pulse_eval,hit_miss (by omega),hit_miss (by omega),sub_self,zero_mul]
  have hi : (Ioc a (a+D+d) ∪ Ioc (a+h) (a+h+D+d)).card ≤ 4*D := by
    apply le_trans (card_union_le _ _)
    rw [Nat.card_Ioc,Nat.card_Ioc]
    omega
  exact_mod_cast general_bound N β _ hz hi (Or.inl le_rfl)

lemma low (a d D N h : ℕ) (β : ℝ) :
    energy (pulse a d D β) N h ≤ 4*(d:ℝ)*((h:ℝ)^2*β^2) := by
  rcases le_total h d with h1|h1
  · apply le_trans (near a d D N h β (Or.inr le_rfl))
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α:=ℝ) |>.mpr h1])
      (by positivity)
  apply le_trans (near a d D N h β (Or.inl le_rfl))
  have he : (d:ℝ) ≤ h := by exact_mod_cast h1
  have he' : 2*((d:ℝ)+h)*((d:ℝ)^2 * β^2) ≤ 4*h*((d:ℝ)^2*β^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply le_trans he'
  nlinarith [mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ (d:ℝ)*h*β^2 by positivity)]

lemma regular (a d D N h : ℕ) (β : ℝ) :
    energy (pulse a d D β) N h ≤ 4*(h:ℝ)*((d:ℝ)^2*β^2) := by
  rcases le_total h d with h1|h1
  · apply le_trans (low a d D N h β)
    have he : (h:ℝ) ≤ d := by exact_mod_cast h1
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ (d:ℝ)*h*β^2 by positivity)]
  apply le_trans (near a d D N h β (Or.inl le_rfl))
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α:=ℝ) |>.mpr h1])
    (by positivity)

end WindowGap
end

noncomputable section
namespace WindowGap
open Finset
open scoped Classical
variable {m n j a d h D N w v r : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


lemma exp_large (hr : 64 ≤ r) : 16*(r:ℝ)^4 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h : (64:ℝ) ≤ r := by exact_mod_cast hr
    rw [pow_succ (2:ℝ) r,Nat.cast_succ]
    have he : ((r:ℝ)+1)^4 ≤ (11/10*(r:ℝ))^4 := by
      gcongr
      linarith
    linarith [show (0:ℝ) ≤ (r:ℝ)^4 by positivity]

end WindowGap
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {g : ℕ → ℕ} {z : ℕ → ℝ}


def prim (z : ℕ → ℝ) (x : ℕ) := response z x x
def unit (a d : ℕ) (B : ℝ) := pulse a d (3*d) (B/d)
def site (A d : ℕ) (x : ℕ) := x+6*d ≤ A ∧ A < x+10*d

lemma diff (z : ℕ → ℝ) (h x : ℕ) :
    response z h x = prim z x - prim z (x-h) := by
  simp only [prim,response,Nat.sub_self]
  have he : Ioc 0 x = Ioc 0 (x-h) ∪ Ioc (x-h) x := by
    ext i; simp only [mem_union,mem_Ioc];omega
  have hd : Disjoint (Ioc 0 (x-h)) (Ioc (x-h) x) := by
    simp only [disjoint_left,mem_Ioc];intros;omega
  rw [he,sum_union hd,add_sub_cancel_left]

lemma count (a d x : ℕ) : hit a d x x = (↑(min x (a+d)-a) : ℝ) := by
  unfold hit
  have he : Ioc (x-x) x ∩ Ioc a (a+d) = Ioc a (min x (a+d)) := by
    ext i
    simp only [mem_inter,mem_Ioc]
    omega
  rw [he,Nat.card_Ioc]

lemma amount (a d x : ℕ) (B : ℝ) : prim (unit a d B) x =
    (((min x (a+d)-a:ℕ):ℝ) - ((min x (a+3*d+d)-(a+3*d):ℕ):ℝ))*(B/d) := by
  rw [prim,unit,pulse_eval,count,count]

lemma amount_nonneg (a d x : ℕ) (hb : 0 ≤ B) : 0 ≤ prim (unit a d B) x := by
  rw [amount]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (by positivity)

lemma unsited (h : 10*d ≤ A) {x : ℕ} (hx : ¬site A d x) (B : ℝ) :
    prim (unit (A-10*d) d B) x = 0 := by
  rw [amount]
  unfold site at hx
  rw [show min x (A-10*d+d)-(A-10*d) = min x (A-10*d+3*d+d)-(A-10*d+3*d) by omega,
    sub_self,zero_mul]

lemma level (h : 10*d ≤ A) {x : ℕ} (hx : x+7*d ≤ A) (hx' : A ≤ x+9*d)
    (hd : 0 < d) (B : ℝ) : prim (unit (A-10*d) d B) x = B := by
  rw [amount,show min x (A-10*d+d)-(A-10*d)=d by omega,
    show min x (A-10*d+3*d+d)-(A-10*d+3*d)=0 by omega,Nat.cast_zero,sub_zero]
  field_simp

end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}


def atom (A : ℕ) (B : ℝ) (s : ℕ) := unit (A-10*2^s) (2^s) B
def table (A : ℕ) (B : ℝ) (K : Finset ℕ) (n : ℕ) := ∑ s ∈ K, atom A B s n
structure Band (A : ℕ) (B : ℝ) (K : Finset ℕ) : Prop where
  pos : 0 ≤ B
  bound : ∀ s ∈ K, B ≤ 2^s
  space : ∀ s ∈ K, 32*2^s ≤ A
  sep : ∀ s ∈ K, ∀ t ∈ K, s < t → 16*2^s ≤ 2^t

lemma atom_zero (ha : 10*2^s ≤ A) (hb : ¬site A (2^s) n) (B : ℝ) :
    atom A B s n = 0 := by
  unfold atom unit pulse
  unfold site at hb
  simp only [mem_Ioc]
  split_ifs <;> first | omega | ring

lemma tab_response (A : ℕ) (B : ℝ) (K : Finset ℕ) (h x : ℕ) :
    response (table A B K) h x = ∑ s ∈ K, response (atom A B s) h x := by
  unfold table response
  rw [sum_comm]

lemma tab_prim (A : ℕ) (B : ℝ) (K : Finset ℕ) (x : ℕ) :
    prim (table A B K) x = ∑ s ∈ K, prim (atom A B s) x :=
  tab_response _ _ _ _ _

namespace Band
variable (hB : Band A B K)
include hB

lemma room (hs : s ∈ K) : 10*2^s ≤ A := by have := hB.space _ hs;omega

lemma unique (hs : s ∈ K) (hi : i ∈ K) (h1 : site A (2^s) n) (h2 : site A (2^i) n) : s=i := by
  unfold site at h1 h2
  rcases lt_trichotomy s i with h|h|h
  · have := hB.sep _ hs _ hi h;omega
  · exact h
  have := hB.sep _ hi _ hs h
  omega

lemma support (n : ℕ) :
    |table A B K n| ≤ 1 ∧ (4*n < 2*A ∨ 3*(2*A) < 4*n → table A B K n=0) := by
  by_cases he : ∃ s ∈ K, site A (2^s) n
  · obtain ⟨s,hs,hx⟩ := he
    unfold table
    rw [sum_eq_single_of_mem s hs (fun i hi hh => atom_zero (hB.room hi)
      (fun h => hh (hB.unique hi hs h hx)) B)]
    have := hB.space s hs
    unfold site at hx
    exact ⟨pulse_unit _ _ _ _ (div_nonneg hB.pos (by positivity))
      ((div_le_one (by positivity)).mpr (by simpa using hB.bound s hs)),by omega⟩
  push Not at he
  have ht : table A B K n=0 := sum_eq_zero (fun i hi => atom_zero (hB.room hi) (he i hi) B)
  simp [ht]

lemma nonneg (x : ℕ) : 0 ≤ prim (table A B K) x := by
  rw [tab_prim]
  exact sum_nonneg fun _ _ => amount_nonneg _ _ _ hB.pos

lemma off {x : ℕ} (hx : ∀ s ∈ K, ¬site A (2^s) x) : prim (table A B K) x = 0 := by
  rw [tab_prim]
  exact sum_eq_zero fun i hi => unsited (hB.room hi) (hx i hi) B

lemma right {x : ℕ} (hx : A ≤ x) : prim (table A B K) x=0 := by
  apply hB.off
  intro s _
  have h : 0 < (2:ℕ)^s := by positivity
  unfold site
  omega

lemma total : (∑ n ∈ Icc 1 (2*A), table A B K n)=0 := by
  have h := hB.right (show A ≤ 2*A by omega)
  have he : Icc 1 (2*A) = Ioc 0 (2*A) := by ext;simp [Nat.succ_le_iff]
  simpa [prim,response,he] using h

end Band

end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}


def term (z : ℕ → ℝ) (N h x : ℕ) := response z h x * response z h (N-x)
def mirror (z : ℕ → ℝ) (N i : ℕ) :=
  (∑ x ∈ Ico 1 N, term z N (2^i) x) / ((2:ℝ)^i*N)

namespace Band
variable (hB : Band A B K)
include hB

lemma gap (hs : s ∈ K) {x : ℕ} (hx : x+16*2^s ≤ A) (hy : A ≤ x+32*2^s) :
    prim (table A B K) x = 0 := by
  apply hB.off
  intro i hi he
  unfold site at he
  rcases le_or_gt i s with h|h
  · have hh : (2:ℕ)^i ≤ 2^s := Nat.pow_le_pow_right (by decide) h
    omega
  have hh := hB.sep _ hs _ hi h
  omega

lemma peak (hs : s ∈ K) {x : ℕ} (hx : x+7*2^s ≤ A) (hy : A ≤ x+9*2^s) :
    B ≤ prim (table A B K) x := by
  rw [tab_prim]
  apply le_trans _ (single_le_sum (f:=fun i => prim (atom A B i) x)
    (fun i _ => amount_nonneg _ _ _ hB.pos) hs)
  exact le_of_eq (level (hB.room hs) hx hy (by positivity) B).symm

lemma term_left (hs : s ∈ K) {x : ℕ} (hx : x ≤ A) :
    term (table A B K) (2*A) (16*2^s) x ≤ 0 := by
  have ha := hB.space _ hs
  unfold term
  rw [diff,diff,hB.right (show A ≤ 2*A-x by omega)]
  by_cases h : x+16*2^s ≤ A
  · rw [hB.right (show A ≤ 2*A-x-16*2^s by omega),sub_zero,mul_zero]
  rw [hB.gap (x:=x-16*2^s) hs (by omega) (by omega),sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (hB.nonneg _) (sub_nonpos.mpr (hB.nonneg _))

lemma no_positive (hs : s ∈ K) {x : ℕ} (hx : x ≤ 2*A) :
    term (table A B K) (2*A) (16*2^s) x ≤ 0 := by
  by_cases h : x ≤ A
  · exact hB.term_left hs h
  have he := hB.term_left hs (show 2*A-x ≤ A by omega)
  rw [term,Nat.sub_sub_self hx,mul_comm] at he
  exact he

lemma negative (hs : s ∈ K) {x : ℕ} (hx : x ∈ Ioc (A-9*2^s) (A-8*2^s)) :
    term (table A B K) (2*A) (16*2^s) x ≤ -B^2 := by
  have ha := hB.space _ hs
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hx
  unfold term
  rw [diff,diff,hB.right (show A ≤ 2*A-x by omega),
    hB.gap (x:=x-16*2^s) hs (by omega) (by omega),sub_zero,zero_sub,mul_neg,neg_le_neg_iff,sq]
  exact mul_le_mul (hB.peak hs (by omega) (by omega)) (hB.peak hs (by omega) (by omega))
    hB.pos (hB.nonneg _)

end Band

end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma Band.mirror_big (hB : Band A B K) (hs : s ∈ K) :
    B^2 ≤ 16*((2*A:ℕ):ℝ)*|mirror (table A B K) (2*A) (s+4)| := by
  have ha := hB.space _ hs
  have hp : 0 < (2:ℕ)^s := by positivity
  have hA : 0 < A := by omega
  let T := term (table A B K) (2*A) (16*2^s)
  let S := Ioc (A-9*2^s) (A-8*2^s)
  have hc : S.card = 2^s := by unfold S;rw [Nat.card_Ioc];omega
  have hh : (∑ _x ∈ S, B^2) ≤ ∑ x ∈ Ico 1 (2*A), -T x := by
    calc
      _ ≤ ∑ x ∈ S, -T x := sum_le_sum fun x hx => le_neg.mpr (hB.negative hs hx)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨_,_⟩ := mem_Ioc.mp hx
          apply mem_Ico.mpr
          omega
        · exact fun x hx _ => neg_nonneg.mpr (hB.no_positive hs (mem_Ico.mp hx).2.le)
  rw [sum_const,hc,nsmul_eq_mul,sum_neg_distrib] at hh
  push_cast at hh
  have he := hh.trans (neg_le_abs _)
  rw [mirror,show (2:ℕ)^(s+4)=16*2^s by rw [pow_add,mul_comm];rfl,
    abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(s+4)*((2*A:ℕ):ℝ)),pow_add]
  change B^2 ≤ 16*((2*A:ℕ):ℝ)*(|∑ x ∈ Ico 1 (2*A), T x| / _)
  field_simp
  linarith
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma Band.square_bound (hB : Band A B K) (h x : ℕ) :
    (response (table A B K) h x)^2 ≤ 2*∑ s ∈ K, (response (atom A B s) h x)^2 := by
  let L := fun n => K.filter fun i => site A (2^i) n
  have hc (n : ℕ) : (L n).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    exact hB.unique hi' hj' hi'' hj''
  let S := L x ∪ L (x-h)
  have hs : S ⊆ K := union_subset (filter_subset _ _) (filter_subset _ _)
  have hs' : (S.card:ℝ) ≤ 2 := by
    have hh := (card_union_le (L x) (L (x-h))).trans (Nat.add_le_add (hc x) (hc (x-h)))
    exact_mod_cast (show S.card ≤ 2 from hh)
  let f := fun i => response (atom A B i) h x
  have he : (∑ i ∈ S, f i) = ∑ i ∈ K, f i := by
    apply sum_subset hs
    intro i hi hx
    simp only [S,L,mem_union,mem_filter,hi,true_and,not_or] at hx
    unfold f atom
    rw [diff,unsited (hB.room hi) hx.1,unsited (hB.room hi) hx.2,sub_self]
  rw [tab_response,←he]
  have h0 := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h0
  exact h0.trans (mul_le_mul hs' (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

def E (z : ℕ → ℝ) (M h : ℕ) := energy z M h / ((M:ℝ)*h)
def dy (M : ℕ) := (range M).filter fun i : ℕ => 2^i ≤ M

lemma Band.fold (hB : Band A B K) (M h : ℕ) :
    E (table A B K) M h ≤ 2*∑ i ∈ K, E (atom A B i) M h := by
  unfold E energy
  rw [←sum_div,←mul_div_assoc,sum_comm,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => hB.square_bound h x) (by positivity)
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma atom_low (A s : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (atom A B s) M h ≤ 12*(B^2/M)*((h:ℝ)/2^s) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (low _ _ _ _ _ _)
  push_cast
  field_simp
  nlinarith [show 0 ≤ B^2*(h:ℝ)^2 by positivity]

lemma atom_high (A s : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (atom A B s) M h ≤ 12*(B^2/M)*((2:ℝ)^s/h) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (high _ _ _ _ (show 2^s ≤ 3*2^s by omega))
  push_cast
  field_simp
  linarith

lemma atom_reg (A s : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (atom A B s) M h ≤ 4*(B^2/M) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (regular _ _ _ _ _ _)
  push_cast
  field_simp
  exact le_rfl

def weight (s i : ℕ) : ℝ := if i ≤ s then 2^i/2^s else 2^s/2^i

lemma atom_dy (A s i : ℕ) (B : ℝ) (hm : 0 < M) :
    E (atom A B s) M (2^i) ≤ 12*(B^2/M)*weight s i := by
  unfold weight
  split
  · simpa using atom_low A s B hm (show 0 < (2:ℕ)^i by positivity)
  simpa using atom_high A s B hm (show 0 < (2:ℕ)^i by positivity)
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def pot (s i : ℕ) : ℝ := if i ≤ s then 2^i/2^s else 3-2*(2^s/2^i)

lemma step (s i : ℕ) : weight s i = pot s (i+1)-pot s i := by
  unfold weight pot
  rcases lt_trichotomy i s with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left (show i+1 ≤ s from h),ite_eq_left h.le,pow_succ]
    ring
  · subst i
    rw [ite_eq_left le_rfl,ite_eq_right (by omega),ite_eq_left le_rfl,pow_succ]
    field_simp
    ring
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),pow_succ]
  ring

lemma weight_sum (M s : ℕ) : (∑ i ∈ dy M, weight s i) ≤ 3 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by unfold weight;split <;> positivity))
  simp_rw [step]
  rw [sum_range_sub]
  have hp : 0 ≤ pot s 0 := by rw [pot,ite_eq_left (Nat.zero_le _)];positivity
  apply le_trans (sub_le_self _ hp)
  unfold pot
  split
  · rename_i h
    have he : (2:ℝ)^M ≤ 2^s := pow_le_pow_right₀ (by norm_num) h
    exact ((div_le_one (by positivity)).mpr he).trans (by norm_num)
  exact sub_le_self _ (by positivity)

lemma Band.dy_bound (hB : Band A B K) (hm : 0 < M) :
    (∑ i ∈ dy M, E (table A B K) M (2^i)) ≤ 72*K.card*(B^2/M) := by
  apply le_trans (sum_le_sum fun i _ => hB.fold M (2^i))
  rw [←mul_sum,sum_comm]
  have hh (s : ℕ) : (∑ i ∈ dy M, E (atom A B s) M (2^i)) ≤ 12*(B^2/M)*3 := by
    apply le_trans (sum_le_sum fun i _ => atom_dy A s i B hm)
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (weight_sum _ _) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hh s) (by norm_num))
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma Band.short (hB : Band A B K) (hm : 0 < M) (hh : 0 < h) :
    E (table A B K) M h ≤ 8*K.card*(B^2/M) := by
  apply le_trans (hB.fold M h)
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun s (_ : s ∈ K) => atom_reg A s B hm hh) (by norm_num))
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma Band.long (hB : Band A B K) (hm : 0 < M) (hh : 0 < h)
    (hr : 64 ≤ r) (hh' : 2^(8*r) ≤ h) (hs : ∀ s ∈ K, s ≤ 7*r) :
    E (table A B K) M h * (r:ℝ)^2 ≤ 24*K.card*(B^2/M) := by
  have h0 (s : ℕ) (hi : s ∈ K) : E (atom A B s) M h * (r:ℝ)^2 ≤ 12*(B^2/M) := by
    apply le_trans (mul_le_mul_of_nonneg_right (atom_high A s B hm hh) (sq_nonneg _))
    rw [mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hr'' : (r:ℝ)^2 ≤ 2^r := by
      have hz : (r:ℝ)^2 ≤ (r:ℝ)^4 := pow_le_pow_right₀ hr' (by decide)
      linarith [exp_large hr,sq_nonneg (r:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left hr'' (by positivity))
    rw [←pow_add]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show s+r ≤ 8*r by
      have := hs _ hi;omega)).trans hh'
  apply le_trans (mul_le_mul_of_nonneg_right (hB.fold M h) (sq_nonneg _))
  rw [mul_assoc,sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum h0) (by norm_num))
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma Band.early (hB : Band A B K) (hm : 2*M ≤ A) (h : ℕ) :
    E (table A B K) M h=0 := by
  have he : ∀ x ≤ M, prim (table A B K) x = 0 := by
    intro x hx
    apply hB.off
    intro i hi
    have := hB.space i hi
    unfold site;omega
  unfold E energy
  rw [sum_eq_zero,zero_div]
  intro x hx
  have := (mem_Ico.mp hx).2.le
  rw [diff,he x this,he (x-h) (by omega),sub_self]
  norm_num
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma half_log : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

lemma cmp_log (ht : (2:ℝ)^r ≤ t) : (r:ℝ)^2 ≤ 4*(Real.log t)^2 := by
  have he := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at he
  have hh : (r:ℝ)/2 ≤ Real.log t := by
    linarith [mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (α:=ℝ) r)]
  nlinarith [pow_le_pow_left₀ (by positivity) hh 2]

def good (z : ℕ → ℝ) (M : ℕ) :=
  (∀ h : ℕ, 1 ≤ h → h ≤ M → E z M h ≤ 10000*(Real.log (2*(M:ℝ)/h))^2) ∧
  (∑ i ∈ dy M, E z M (2^i)) ≤ 10000*(Real.log M)^2

lemma Band.good_all (hB : Band A B K) (hr : 64 ≤ r) (hA : 2*A=2^(10*r))
    (hs : ∀ s ∈ K, s ≤ 7*r) (hb : K.card*B^2 ≤ 4*(r:ℝ)^2*((2*A:ℕ):ℝ))
    (M : ℕ) (hM : 16 ≤ M) : good (table A B K) M := by
  by_cases h : 2*M ≤ A
  · constructor
    · intro l _ _
      rw [hB.early h]
      positivity
    simp only [hB.early h,sum_const_zero]
    positivity
  have hm : 0 < M := by omega
  have he : (2:ℕ)^(9*r) ≤ M := by
    have hi : (2:ℕ)^(9*r+2) ≤ 2^(10*r) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add,←hA] at hi
    omega
  have hk : K.card * (B^2/M) ≤ 16*(r:ℝ)^2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have h' : ((2*A:ℕ):ℝ) ≤ 4*M := by exact_mod_cast (show 2*A ≤ 4*M by omega)
    linarith [mul_le_mul_of_nonneg_left h' (sq_nonneg (r:ℝ))]
  constructor
  · intro l hl hl'
    by_cases hu : l ≤ 2^(8*r)
    · have hp : (2:ℝ)^r ≤ 2*(M:ℝ)/l := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (show 2^r*l ≤ 2*M by
          apply le_trans (Nat.mul_le_mul_left _ hu)
          rw [←pow_add,show r+8*r=9*r by omega];omega)
      linarith [hB.short hm (show 0 < l from hl),cmp_log hp,sq_nonneg (r:ℝ)]
    have hp : (2:ℝ)^1 ≤ 2*(M:ℝ)/l := by
      rw [le_div_iff₀ (by positivity),pow_one]
      exact_mod_cast (Nat.mul_le_mul_left 2 hl')
    have ht := hB.long hm (show 0 < l from hl) hr (le_of_not_ge hu) hs
    have hc : E (table A B K) M l ≤ 384 := by
      have : 0 < r := by omega
      apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^2 by positivity)
      linarith
    have hp' := cmp_log hp
    norm_num at hp'
    linarith
  have hp : (2:ℝ)^r ≤ M := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 9*r by omega)).trans he
  linarith [hB.dy_bound hm,cmp_log hp,sq_nonneg (r:ℝ)]
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def scales (r q : ℕ) := (range (q^2)).image fun k => 6*r+4*k

lemma scales_card (r q : ℕ) : (scales r q).card = q^2 := by
  unfold scales
  rw [card_image_of_injective,card_range]
  intro x y h
  simp only at h
  omega

lemma scale_range (hr : r = 100*q^3) (hs : s ∈ scales r q) : 6*r ≤ s ∧ s ≤ 7*r := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
  have hh := mem_range.mp hk
  have hp : q^2 ≤ q^3 := by
    by_cases h : q = 0
    · simp [h]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

lemma room_exp (hr : 64 ≤ r) : (10*(r:ℝ))^2 ≤ 2^r := by
  have hp : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hh : 100 ≤ 16*(r:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (r:ℝ)),exp_large hr]

lemma scale_band (hr : r = 100*q^3) (hq : 64 ≤ q)
    (hA : 2*A=2^(10*r)) (hb : 0 ≤ B) (he : B^2 = 4*(10*(q:ℝ))^4*((2*A:ℕ):ℝ)) :
    Band A B (scales r q) := by
  have hq' : 10*q ≤ r := by
    have : q^1 ≤ q^3 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at this
    omega
  have hr' : 64 ≤ r := by omega
  refine ⟨hb,?_,?_,?_⟩
  · intro s hs
    obtain ⟨hs',_⟩ := scale_range hr hs
    have hc : 10*(q:ℝ) ≤ r := by exact_mod_cast hq'
    have hp : 4*(10*(q:ℝ))^4 ≤ 2^r := by
      linarith [pow_le_pow_left₀ (by positivity) hc 4,exp_large hr',
        show 0 ≤ (r:ℝ)^4 by positivity]
    apply le_of_sq_le_sq _ (by positivity)
    rw [he,hA]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right hp (by positivity))
    rw [←pow_add,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro s hs
    have hh := (scale_range hr hs).2
    have hi : (2:ℕ)^(6+s) ≤ 2^(10*r) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add,←hA] at hi
    omega
  · intro s hs i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [show (16:ℕ)=2^4 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma log_bound (hN : N = 2^(10*r)) : 0 ≤ Real.log N ∧ Real.log N ≤ 10*r := by
  rw [hN,Nat.cast_pow,Real.log_pow]
  push_cast
  have h : 0 ≤ Real.log 2 := by linarith [half_log]
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])⟩

lemma log_scale (hr : r = 100*q^3) (hN : N = 2^(10*r)) (k : ℕ) :
    (Real.log N)^((k:ℝ)/3) ≤ (10*(q:ℝ))^k := by
  obtain ⟨h0,h1⟩ := log_bound hN
  have hh : 10*(r:ℝ) = (10*(q:ℝ))^3 := by rw [hr];push_cast;ring
  rw [hh] at h1
  apply le_trans (Real.rpow_le_rpow h0 h1 (by positivity : 0 ≤ (k:ℝ)/3))
  rw [←Real.rpow_natCast_mul (by positivity),show (↑(3:ℕ):ℝ)*((k:ℝ)/3)=(k:ℝ) by push_cast;ring,
    Real.rpow_natCast]

lemma mid_range (hN : N = 2^(10*r)) (hi : 6*r ≤ i) (hi' : i ≤ 8*r) :
    (N:ℝ)^(3/5:ℝ) ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ (N:ℝ)^(4/5:ℝ) := by
  rw [hN,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast]
  push_cast
  have hh : 6*(r:ℝ) ≤ i := by exact_mod_cast hi
  have hh' : (i:ℝ) ≤ 8*r := by exact_mod_cast hi'
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num) <;> linarith

def index (N : ℕ) :=
  (range N).filter fun i : ℕ => 4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*(Real.log N)^2 ≤ N

lemma mem_index (hN : N = 2^(10*r)) (hr : 64 ≤ r) (hi : 6*r ≤ i) (hi' : i ≤ 8*r) :
    i ∈ index N := by
  obtain ⟨h0,h1⟩ := log_bound hN
  have he := room_exp hr
  refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,?_⟩
  · rw [hN]
    exact lt_of_le_of_lt (by omega : i ≤ 10*r) (Nat.lt_two_pow_self)
  · rw [hN,show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have h' : (64:ℝ) ≤ r := by exact_mod_cast hr
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : r ≤ i))
    nlinarith
  rw [hN] at *
  push_cast at h0 h1 ⊢
  apply le_trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h0 h1 2).trans he)
    (by positivity))
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end MirrorPulse
end

noncomputable section
namespace MirrorPulse
open Finset WindowGap
open scoped Classical
variable {m n j a d h D N M A w v r s q k i : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def severe (z : ℕ → ℝ) (N : ℕ) :=
  (index N).filter fun i => (N:ℝ)^(3/5:ℝ) ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ (N:ℝ)^(4/5:ℝ) ∧
    (Real.log N)^(4/3:ℝ)/4 ≤ |mirror z N i|

lemma severe_many (hr : r = 100*q^3) (hr' : 64 ≤ r)
    (hA : 2*A=2^(10*r)) (hB : Band A B (scales r q))
    (he : B^2 = 4*(10*(q:ℝ))^4*((2*A:ℕ):ℝ)) :
    (1/100:ℝ)*(Real.log (2*A:ℕ))^(2/3:ℝ) ≤
      ((severe (table A B (scales r q)) (2*A)).card:ℝ) := by
  have hi : (scales r q).image (fun s => s+4) ⊆ severe (table A B (scales r q)) (2*A) := by
    intro i h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := scale_range hr hs
    have hl : 6*r ≤ s+4 := by omega
    have hu : s+4 ≤ 8*r := by omega
    obtain ⟨hl',hu'⟩ := mid_range hA hl hu
    refine mem_filter.mpr ⟨mem_index hA hr' hl hu,hl',hu',?_⟩
    have hp : 0 < (2*A:ℕ) := by rw [hA]; positivity
    have hlog := log_scale hr hA 4
    rw [Nat.cast_ofNat] at hlog
    apply le_of_mul_le_mul_right _ (show 0 < ((2*A:ℕ):ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) (2*A)),hB.mirror_big hs]
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hi))
  rw [card_image_of_injective _ (show Function.Injective (fun s : ℕ => s+4) by
    intro s t h;simp only at h;omega),scales_card,Nat.cast_pow]
  have hlog := log_scale hr hA 2
  rw [Nat.cast_ofNat] at hlog
  linarith

def goal (N : ℕ) := ∃ z : ℕ → ℝ,
    (∀ n, |z n| ≤ 1 ∧ (4*n < N ∨ 3*N < 4*n → z n = 0)) ∧
    (∑ n ∈ Icc 1 N, z n) = 0 ∧ (∀ M, 16 ≤ M → good z M) ∧
    (1/100:ℝ)*(Real.log N)^(2/3:ℝ) ≤ ((severe z N).card:ℝ)

lemma result (hr : r = 100*q^3) (hq : 64 ≤ q) (hr' : 64 ≤ r) (hA : 2*A=2^(10*r)) :
    goal (2*A) := by
  let B := Real.sqrt (4*(10*(q:ℝ))^4*((2*A:ℕ):ℝ))
  have he : B^2 = 4*(10*(q:ℝ))^4*((2*A:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have hB := scale_band hr hq hA (Real.sqrt_nonneg _) he
  refine ⟨table A B (scales r q),hB.support,hB.total,?_,severe_many hr hr' hA hB he⟩
  apply hB.good_all hr' hA (fun _ hs => (scale_range hr hs).2)
  rw [scales_card,he,hr]
  push_cast
  exact le_of_eq (by ring)
end MirrorPulse
end


theorem Conjectures.TriangleLogSaving.Wp05 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℕ, ∃ m : ℕ, 4 ≤ m ∧ X ≤ 2^m ∧
let N : ℕ := 2^m
let L := Real.log N
∃ z : ℕ → ℝ, (∀ n, |z n| ≤ 1 ∧ (4*n < N ∨ 3*N < 4*n → z n = 0)) ∧
(∑ n ∈ Finset.Icc 1 N, z n) = 0 ∧
let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
let E := fun M h : ℕ => (∑ x ∈ Finset.Ico 1 M, (D h x)^2) / ((M:ℝ)*h)
let I := (Finset.range N).filter fun i : ℕ =>
 4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
let a := fun i : ℕ =>
 (∑ x ∈ Finset.Ico 1 N, D (2^i) x * D (2^i) (N-x)) / ((2:ℝ)^i*N)
(∀ M : ℕ, 16 ≤ M →
 (∀ h : ℕ, 1 ≤ h → h ≤ M → E M h ≤ C*(Real.log (2*(M:ℝ)/h))^2) ∧
 (∑ i ∈ (Finset.range M).filter (fun i : ℕ => 2^i ≤ M), E M (2^i)) ≤ C*(Real.log M)^2) ∧
c*L^(2/3:ℝ) ≤ ((I.filter fun i : ℕ =>
  (N:ℝ)^(3/5:ℝ) ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ (N:ℝ)^(4/5:ℝ) ∧
  L^(4/3:ℝ)/4 ≤ |a i|).card:ℝ)) := by
  refine ⟨1/100,10000,by norm_num,by norm_num,?_⟩
  intro X
  let q := max X 64
  let r := 100*q^3
  have hq : 64 ≤ q := le_max_right _ _
  have hq' : X ≤ q := le_max_left _ _
  have hh : q^1 ≤ q^3 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at hh
  have hr : 64 ≤ r := by unfold r;omega
  have hx : X ≤ 10*r := by unfold r;omega
  refine ⟨10*r,by omega,hx.trans (Nat.lt_two_pow_self.le),?_⟩
  change MirrorPulse.goal (2^(10*r))
  have hA : 2*2^(10*r-1)=2^(10*r) := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega)]
  exact hA ▸ MirrorPulse.result rfl hq hr hA

