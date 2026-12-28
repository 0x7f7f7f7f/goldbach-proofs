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


def term (z : ℕ → ℝ) (N h x : ℕ) := response z h x * response z h (N-x)
def mirror (z : ℕ → ℝ) (N i : ℕ) :=
  (∑ x ∈ Ico 1 N, term z N (2^i) x) / ((2:ℝ)^i*N)


def E (z : ℕ → ℝ) (M h : ℕ) := energy z M h / ((M:ℝ)*h)
def dy (M : ℕ) := (range M).filter fun i : ℕ => 2^i ≤ M


def weight (s i : ℕ) : ℝ := if i ≤ s then 2^i/2^s else 2^s/2^i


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


lemma half_log : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

lemma cmp_log (ht : (2:ℝ)^r ≤ t) : (r:ℝ)^2 ≤ 4*(Real.log t)^2 := by
  have he := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at he
  have hh : (r:ℝ)/2 ≤ Real.log t := by
    linarith [mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (α:=ℝ) r)]
  nlinarith [pow_le_pow_left₀ (by positivity) hh 2]


lemma room_exp (hr : 64 ≤ r) : (10*(r:ℝ))^2 ≤ 2^r := by
  have hp : (64:ℝ) ≤ r := by exact_mod_cast hr
  have hh : 100 ≤ 16*(r:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (r:ℝ)),exp_large hr]


lemma log_bound (hN : N = 2^(10*r)) : 0 ≤ Real.log N ∧ Real.log N ≤ 10*r := by
  rw [hN,Nat.cast_pow,Real.log_pow]
  push_cast
  have h : 0 ≤ Real.log 2 := by linarith [half_log]
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])⟩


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
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def centers : Finset ℕ := {80,176,432}
def gain (c : ℕ) : ℝ := if c=432 then 4 else 1
def loc (A d c x : ℕ) := x+(c-8)*d ≤ A ∧ A < x+(c+8)*d
def flat (A d c x : ℕ) := x+(c-7)*d ≤ A ∧ A < x+(c+7)*d
def tile (A d c : ℕ) (B : ℝ) := pulse (A-(c+8)*d) d (15*d) (gain c*B/d)
def signal (A : ℕ) (K : Finset ℕ) (B : ℝ) (x : ℕ) :=
  ∑ p ∈ K ×ˢ centers, tile A (2^p.1) p.2 B x

lemma member (hc : c ∈ centers) : c=80 ∨ c=176 ∨ c=432 := by simpa [centers] using hc
lemma gain_pos (c : ℕ) : 0 ≤ gain c := by unfold gain; split <;> norm_num
lemma gain_bound (c : ℕ) : gain c ≤ 4 := by unfold gain; split <;> norm_num
lemma offset (hc : c ∈ centers) (ha : 1024*d ≤ A) : (c+8)*d ≤ A := by
  rcases member hc with rfl|rfl|rfl <;> omega

lemma tile_amount (A d c x : ℕ) (B : ℝ) :
    prim (tile A d c B) x =
    let a := A-(c+8)*d
    (((min x (a+d)-a:ℕ):ℝ) - ((min x (a+15*d+d)-(a+15*d):ℕ):ℝ))*(gain c*B/d) := by
  rw [prim,tile,pulse_eval,count,count]

lemma tile_bounds (A c x : ℕ) (hd : 0 < d) (hb : 0 ≤ B) :
    0 ≤ prim (tile A d c B) x ∧ prim (tile A d c B) x ≤ gain c*B := by
  rw [tile_amount]
  dsimp only
  have hp := gain_pos c
  constructor
  · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (by positivity)
  refine le_trans (b:=(d:ℝ)*(gain c*B/d)) ?_ (le_of_eq (by field_simp))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (sub_le_self _ (by positivity))
  exact Nat.cast_le.mpr (by omega)

lemma tile_off (hc : c ∈ centers) (ha : 1024*d ≤ A) (hx : ¬ loc A d c x) (B : ℝ) :
    prim (tile A d c B) x = 0 := by
  rw [tile_amount]
  dsimp only
  unfold loc at hx
  suffices min x (A-(c+8)*d+d)-(A-(c+8)*d) =
      min x (A-(c+8)*d+15*d+d)-(A-(c+8)*d+15*d) by rw [this,sub_self,zero_mul]
  rcases member hc with rfl|rfl|rfl <;> omega

lemma tile_level (hc : c ∈ centers) (ha : 1024*d ≤ A) (hx : flat A d c x)
    (hd : 0 < d) (B : ℝ) : prim (tile A d c B) x = gain c*B := by
  rw [tile_amount]
  dsimp only
  unfold flat at hx
  rw [show min x (A-(c+8)*d+d)-(A-(c+8)*d)=d by rcases member hc with rfl|rfl|rfl <;> omega,
    show min x (A-(c+8)*d+15*d+d)-(A-(c+8)*d+15*d)=0 by
      rcases member hc with rfl|rfl|rfl <;> omega,Nat.cast_zero,sub_zero]
  field_simp
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

structure Packed (A : ℕ) (K : Finset ℕ) (B : ℝ) : Prop where
  pos : 0 ≤ B
  bound : ∀ s ∈ K, 4*B ≤ 2^s
  space : ∀ s ∈ K, 1024*2^s ≤ A
  sep : ∀ s ∈ K, ∀ t ∈ K, s < t → 16*2^s ≤ 2^t

lemma zone (hc : c ∈ centers) (hp : loc A d c x) :
    x+72*d ≤ A ∧ A < x+440*d := by
  unfold loc at hp
  rcases member hc with rfl|rfl|rfl <;> omega

lemma tile_zero (hc : c ∈ centers) (ha : 1024*d ≤ A) (hx : ¬ loc A d c x) (B : ℝ) :
    tile A d c B x=0 := by
  unfold tile pulse
  simp only [mem_Ioc]
  unfold loc at hx
  have h1 : ¬(A-(c+8)*d < x ∧ x ≤ A-(c+8)*d+d) := by
    rcases member hc with rfl|rfl|rfl <;> omega
  have h2 : ¬(A-(c+8)*d+15*d < x ∧ x ≤ A-(c+8)*d+15*d+d) := by
    rcases member hc with rfl|rfl|rfl <;> omega
  simp [h1,h2]

lemma sig_response (A : ℕ) (K : Finset ℕ) (B : ℝ) (h x : ℕ) :
    response (signal A K B) h x =
      ∑ p ∈ K ×ˢ centers, response (tile A (2^p.1) p.2 B) h x := by
  unfold signal response
  rw [sum_comm]

lemma sig_prim (A : ℕ) (K : Finset ℕ) (B : ℝ) (x : ℕ) :
    prim (signal A K B) x =
      ∑ p ∈ K ×ˢ centers, prim (tile A (2^p.1) p.2 B) x :=
  sig_response _ _ _ _ _

namespace Packed
variable (P : Packed A K B)
include P

lemma unique (hs : s ∈ K) (hi : i ∈ K) (hc : c ∈ centers) (he : e ∈ centers)
    (hx : loc A (2^s) c x) (hy : loc A (2^i) e x) : (s,c)=(i,e) := by
  have h1 := zone hc hx
  have h2 := zone he hy
  rcases lt_trichotomy s i with h|h|h
  · have := P.sep _ hs _ hi h;omega
  · subst i
    unfold loc at hx hy
    rcases member hc with rfl|rfl|rfl <;> rcases member he with rfl|rfl|rfl <;>
      first | rfl | omega
  have := P.sep _ hi _ hs h;omega

lemma single (hs : s ∈ K) (hc : c ∈ centers) (hx : loc A (2^s) c x) :
    prim (signal A K B) x = prim (tile A (2^s) c B) x := by
  rw [sig_prim,sum_eq_single_of_mem (s,c) (mem_product.mpr ⟨hs,hc⟩)]
  intro p hp hne
  obtain ⟨hi,he⟩ := mem_product.mp hp
  exact tile_off he (P.space _ hi) (fun hh => hne (P.unique hi hs he hc hh hx)) _

lemma nonneg (x : ℕ) : 0 ≤ prim (signal A K B) x := by
  rw [sig_prim]
  exact sum_nonneg fun _ _ => (tile_bounds _ _ _ (by positivity) P.pos).1

lemma off (hx : ∀ s ∈ K, ∀ c ∈ centers, ¬loc A (2^s) c x) :
    prim (signal A K B) x = 0 := by
  rw [sig_prim]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hi,he⟩ := mem_product.mp hp
  exact tile_off he (P.space _ hi) (hx _ hi _ he) _

lemma outside (hx : 2*x ≤ A ∨ A ≤ x) : prim (signal A K B) x = 0 := by
  apply P.off
  intro s hs c hc h
  have := zone hc h
  have := P.space s hs
  have hp : 0 < (2:ℕ)^s := by positivity
  omega

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Packed
variable (P : Packed A K B)
include P

lemma support (x : ℕ) :
    |signal A K B x| ≤ 1 ∧ (4*x < 2*A ∨ 3*(2*A) < 4*x → signal A K B x=0) := by
  by_cases hh : ∃ s ∈ K, ∃ c ∈ centers, loc A (2^s) c x
  · obtain ⟨s,hs,c,hc,hx⟩ := hh
    have hp := zone hc hx
    have ha := P.space _ hs
    unfold signal
    rw [sum_eq_single_of_mem (s,c) (mem_product.mpr ⟨hs,hc⟩)]
    · have h1 := mul_nonneg (gain_pos c) P.pos
      have h2 := (mul_le_mul_of_nonneg_right (gain_bound c) P.pos).trans (P.bound _ hs)
      exact ⟨pulse_unit _ _ _ _ (div_nonneg h1 (by positivity))
        ((div_le_one (by positivity)).mpr (by simpa using h2)),by omega⟩
    intro p h hne
    obtain ⟨hi,he⟩ := mem_product.mp h
    exact tile_zero he (P.space _ hi) (fun hy => hne (P.unique hi hs he hc hy hx)) _
  push Not at hh
  have he : signal A K B x = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨hi,he⟩ := mem_product.mp hp
    exact tile_zero he (P.space _ hi) (hh _ hi _ he) _
  simp [he]

lemma total : (∑ n ∈ Icc 1 (2*A), signal A K B n)=0 := by
  have h := P.outside (x:=2*A) (by omega)
  have he : Icc 1 (2*A) = Ioc 0 (2*A) := by ext;simp [Nat.succ_le_iff]
  simpa [prim,response,he] using h

lemma located (hx : prim (signal A K B) x ≠ 0) : ∃ s ∈ K, ∃ c ∈ centers, loc A (2^s) c x := by
  by_contra! h
  exact hx (P.off h)

lemma level (hs : s ∈ K) (hc : c ∈ centers) (hx : flat A (2^s) c x) :
    prim (signal A K B) x = gain c*B := by
  have hh : loc A (2^s) c x := by
    unfold loc
    unfold flat at hx
    rcases member hc with rfl|rfl|rfl <;> omega
  rw [P.single hs hc hh,tile_level hc (P.space _ hs) hx (by positivity)]

lemma bound_at (hs : s ∈ K) (hc : c ∈ centers) (hx : loc A (2^s) c x) :
    prim (signal A K B) x ≤ gain c*B := by
  rw [P.single hs hc hx]
  exact (tile_bounds _ _ _ (by positivity) P.pos).2

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def prodAt (z : ℕ → ℝ) (N h x : ℕ) := prim z x * prim z (N-x-h)
def conv (z : ℕ → ℝ) (N h : ℕ) := ∑ x ∈ Ico 1 N, prodAt z N h x

lemma reflect (z : ℕ → ℝ) (N h : ℕ) :
    (∑ x ∈ Ico 1 N, prim z (x-h)*prim z (N-x)) = conv z N h := by
  unfold conv prodAt
  apply sum_bij' (fun x _ => N-x) (fun x _ => N-x)
  all_goals intro x hx; obtain ⟨_,_⟩ := mem_Ico.mp hx
  · apply mem_Ico.mpr;omega
  · apply mem_Ico.mpr;omega
  · omega
  · omega
  rw [show N-(N-x)=x by omega,mul_comm]

namespace Packed
variable (P : Packed A K B)
include P

lemma shifted (hh : h ≤ A) :
    (∑ x ∈ Ico 1 (2*A), prim (signal A K B) (x-h)*prim (signal A K B) (2*A-x-h)) =
      conv (signal A K B) (2*A) (2*h) := by
  let z := signal A K B
  calc
    _ = ∑ x ∈ Ico (1+h) (2*A), prim z (x-h)*prim z (2*A-x-h) := by
      symm
      apply sum_subset
      · intro i hi; obtain ⟨_,_⟩ := mem_Ico.mp hi; apply mem_Ico.mpr;omega
      intro x hx hy
      simp only [mem_Ico] at hx hy
      rw [show prim z (x-h)=0 from P.outside (by omega),zero_mul]
    _ = ∑ x ∈ Ico 1 (2*A-h), prodAt z (2*A) (2*h) x := by
      apply sum_bij' (fun x _ => x-h) (fun x _ => x+h)
      all_goals intro x hx; obtain ⟨_,_⟩ := mem_Ico.mp hx
      · apply mem_Ico.mpr;omega
      · apply mem_Ico.mpr;omega
      · omega
      · omega
      rw [prodAt,show 2*A-x-h=2*A-(x-h)-2*h by omega]
    _ = _ := by
      apply sum_subset
      · intro i hi; obtain ⟨_,_⟩ := mem_Ico.mp hi; apply mem_Ico.mpr;omega
      intro x hx hy
      simp only [mem_Ico] at hx hy
      unfold prodAt
      rw [show prim z x=0 from P.outside (by omega),zero_mul]

lemma mirror_formula (hh : 2^i ≤ A) : mirror (signal A K B) (2*A) i =
    (conv (signal A K B) (2*A) (2*2^i) - 2*conv (signal A K B) (2*A) (2^i)) /
      ((2:ℝ)^i*((2*A:ℕ):ℝ)) := by
  let z := signal A K B
  have hz (x : ℕ) : prim z x * prim z (2*A-x) = 0 := by
    by_cases h : A ≤ x
    · rw [show prim z x = 0 from P.outside (.inr h),zero_mul]
    rw [show prim z (2*A-x) = 0 from P.outside (by omega),mul_zero]
  unfold mirror term
  congr 1
  simp_rw [diff,sub_mul,mul_sub,sum_sub_distrib]
  rw [P.shifted hh,reflect,sum_eq_zero (fun x _ => hz x)]
  unfold conv prodAt
  ring

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma skip (i j : ℕ) : (2:ℕ)^i ≤ 2^j ∨ 2*2^j ≤ 2^i := by
  rcases le_or_gt i j with h|h
  · exact .inl (Nat.pow_le_pow_right (by decide) h)
  right
  rw [mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

lemma dyadic (i s : ℕ) :
    2^i ≤ 64*2^s ∨ 2^i=128*2^s ∨ 2^i=256*2^s ∨ 2^i=512*2^s ∨ 1024*2^s ≤ 2^i := by
  have h1 := skip i (6+s)
  have h2 := skip i (7+s)
  have h3 := skip i (8+s)
  have h4 := skip i (9+s)
  rw [pow_add] at h1 h2 h3 h4
  omega

lemma separate (hc : c ∈ centers) (he : e ∈ centers) (hx : loc A (2^s) c x)
    (hy : loc A (2^j) e y) (hh : x+y+2^i=2*A) (hs : 16*2^j ≤ 2^s) : False := by
  have hy' := zone he hy
  have hd := dyadic i s
  unfold loc at hx
  rcases member hc with rfl|rfl|rfl <;> omega

def pairOf (c e : ℕ) := (c=80 ∧ e=176) ∨ (c=176 ∧ e=80)
def pairOfBig (c e : ℕ) := (c=80 ∧ e=432) ∨ (c=432 ∧ e=80)

lemma same_scale (hc : c ∈ centers) (he : e ∈ centers) (hx : loc A (2^s) c x)
    (hy : loc A (2^s) e y) (hh : x+y+2^i=2*A) :
    (i=s+8 ∧ pairOf c e) ∨ (i=s+9 ∧ pairOfBig c e) := by
  have hd := dyadic i s
  have h8 : 2^i=256*2^s → i=s+8 := by
    intro h
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    dsimp only
    rw [pow_add,mul_comm (2^s)]
    exact h
  have h9 : 2^i=512*2^s → i=s+9 := by
    intro h
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    dsimp only
    rw [pow_add,mul_comm (2^s)]
    exact h
  unfold loc at hx hy
  unfold pairOf pairOfBig
  rcases member hc with rfl|rfl|rfl <;> rcases member he with rfl|rfl|rfl <;> omega
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Packed
variable (P : Packed A K B)
include P

lemma distant (hs : s ∈ K) (hi : i ∈ K) (hlt : s < i) : s+4 ≤ i := by
  have hh := P.sep s hs i hi hlt
  by_contra! hn
  have h1 : (2:ℕ)^i ≤ 2^(3+s) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at h1
  have hp : 0 < (2:ℕ)^s := by positivity
  omega

lemma agree (hs : s ∈ K) (hi : i ∈ K) (h1 : s ≤ i+3) (h2 : i ≤ s+3) : s=i := by
  rcases lt_trichotomy s i with h|h|h
  · have := P.distant hs hi h;omega
  · exact h
  have := P.distant hi hs h;omega

lemma found (hx : prodAt (signal A K B) (2*A) (2^i) x ≠ 0) :
    ∃ s ∈ K,
      (i=s+8 ∧ prodAt (signal A K B) (2*A) (2^i) x ≤ B^2 ∧
        (loc A (2^s) 80 x ∨ loc A (2^s) 176 x)) ∨
      (i=s+9 ∧ prodAt (signal A K B) (2*A) (2^i) x ≤ 4*B^2 ∧
        (loc A (2^s) 80 x ∨ loc A (2^s) 432 x)) := by
  let y := 2*A-x-2^i
  have h1 : prim (signal A K B) x ≠ 0 := left_ne_zero_of_mul hx
  have h2 : prim (signal A K B) y ≠ 0 := right_ne_zero_of_mul hx
  have hy : 0 < y := by
    by_contra! h
    exact h2 (P.outside (by omega))
  have hh : x+y+2^i = 2*A := by unfold y at *;omega
  obtain ⟨s,hs,c,hc,hx'⟩ := P.located h1
  obtain ⟨j,hj,e,he,hy'⟩ := P.located h2
  have heq : s=j := by
    rcases lt_trichotomy s j with h|h|h
    · exact (separate he hc hy' hx' (show y+x+2^i=2*A by omega) (P.sep s hs j hj h)).elim
    · exact h
    exact (separate hc he hx' hy' hh (P.sep j hj s hs h)).elim
  subst j
  have hp : prodAt (signal A K B) (2*A) (2^i) x ≤ gain c*B*(gain e*B) :=
    mul_le_mul (P.bound_at hs hc hx') (P.bound_at hs he hy') (P.nonneg y)
      (mul_nonneg (gain_pos _) P.pos)
  refine ⟨s,hs,?_⟩
  rcases same_scale hc he hx' hy' hh with ⟨hi,hp'⟩|⟨hi,hp'⟩
  · left
    refine ⟨hi,hp.trans ?_,?_⟩
    · rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [gain,sq]
    rcases hp' with ⟨rfl,_⟩|⟨rfl,_⟩ <;> tauto
  right
  refine ⟨hi,hp.trans ?_,?_⟩
  · rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [gain] <;> exact le_of_eq (by ring)
  rcases hp' with ⟨rfl,_⟩|⟨rfl,_⟩ <;> tauto

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def window (A d c : ℕ) := Ioc (A-(c+8)*d) (A-(c-8)*d)

lemma win_card (A d : ℕ) (hc : c ∈ centers) : (window A d c).card ≤ 16*d := by
  rw [window,Nat.card_Ioc]
  rcases member hc with rfl|rfl|rfl <;> omega

lemma win_mem (hc : c ∈ centers) (ha : 1024*d ≤ A) (hx : loc A d c x) :
    x ∈ window A d c := by
  rw [window,mem_Ioc]
  unfold loc at hx
  rcases member hc with rfl|rfl|rfl <;> omega

lemma center80 : 80 ∈ centers := by simp [centers]
lemma center176 : 176 ∈ centers := by simp [centers]
lemma center432 : 432 ∈ centers := by simp [centers]

lemma upper (hc : c ∈ centers) (ha : 1024*d ≤ A) (h0 : 0 ≤ t)
    (hx : ∀ x, prodAt z (2*A) h x ≠ 0 →
      prodAt z (2*A) h x ≤ t ∧ (loc A d 80 x ∨ loc A d c x)) :
    conv z (2*A) h ≤ 32*(d:ℝ)*t := by
  let S := window A d 80 ∪ window A d c
  have hu : S.card ≤ 32*d := by
    apply le_trans (card_union_le _ _)
    have := win_card A d center80
    have := win_card A d hc
    omega
  have hi (x : ℕ) (he : prodAt z (2*A) h x ≠ 0) : x ∈ S := by
    apply mem_union.mpr
    exact (hx x he).2.imp (win_mem center80 ha) (win_mem hc ha)
  let U := Ico 1 (2*A) ∩ S
  have he : (∑ x ∈ U, prodAt z (2*A) h x) = conv z (2*A) h := by
    apply sum_subset inter_subset_left
    intro x h1 h2
    by_contra hn
    exact h2 (mem_inter.mpr ⟨h1,hi x hn⟩)
  rw [←he]
  apply le_trans (b:=∑ _x ∈ U, t)
  · exact sum_le_sum (fun x _ => by
      by_cases hn : prodAt z (2*A) h x = 0
      · rw [hn];exact h0
      exact (hx x hn).1)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ h0
  exact_mod_cast (show U.card ≤ 32*d from (card_le_card inter_subset_right).trans hu)

namespace Packed
variable (P : Packed A K B)
include P

lemma upper8 (hs : s ∈ K) :
    conv (signal A K B) (2*A) (2^(s+8)) ≤ 32*(2:ℝ)^s*B^2 := by
  apply le_trans (upper center176 (P.space _ hs) (sq_nonneg B) _)
  · simp
  intro x hx
  obtain ⟨j,hj,hh⟩ := P.found hx
  have : s=j := by apply P.agree hs hj <;> omega
  subst j
  exact (hh.resolve_right (by omega)).2

lemma upper9 (hs : s ∈ K) :
    conv (signal A K B) (2*A) (2^(s+9)) ≤ 128*(2:ℝ)^s*B^2 := by
  apply le_trans (upper center432 (P.space _ hs) (show 0 ≤ 4*B^2 by positivity) _)
  · push_cast;exact le_of_eq (by ring)
  intro x hx
  obtain ⟨j,hj,hh⟩ := P.found hx
  have : s=j := by apply P.agree hs hj <;> omega
  subst j
  exact (hh.resolve_left (by omega)).2

lemma zero10 (hs : s ∈ K) : conv (signal A K B) (2*A) (2^(s+10)) = 0 := by
  apply sum_eq_zero
  intro x _
  by_contra hx
  obtain ⟨j,hj,hh⟩ := P.found hx
  have : s=j := by apply P.agree hs hj <;> omega
  omega

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def core (A d c : ℕ) := Ioc (A-(c+7)*d) (A-(c-6)*d)

lemma core_card (hc : c ∈ centers) (ha : 1024*d ≤ A) : (core A d c).card = 13*d := by
  rw [core,Nat.card_Ioc]
  rcases member hc with rfl|rfl|rfl <;> omega

lemma core_sub (hc : c ∈ centers) (ha : 1024*d ≤ A) (hd : 0 < d) :
    core A d c ⊆ Ico 1 (2*A) := by
  intro x hx
  rw [core,mem_Ioc] at hx
  rw [mem_Ico]
  rcases member hc with rfl|rfl|rfl <;> omega

lemma core_level (hc : c ∈ centers) (he : e ∈ centers) (ha : 1024*d ≤ A)
    (hx : x ∈ core A d c) : flat A d c x ∧ flat A d e (2*A-x-(c+e)*d) := by
  rw [core,mem_Ioc] at hx
  unfold flat
  rcases member hc with rfl|rfl|rfl <;> rcases member he with rfl|rfl|rfl <;> omega

namespace Packed
variable (P : Packed A K B)
include P

lemma prod_core (hs : s ∈ K) (hc : c ∈ centers) (he : e ∈ centers)
    (hx : x ∈ core A (2^s) c) :
    prodAt (signal A K B) (2*A) ((c+e)*2^s) x = gain c*gain e*B^2 := by
  obtain ⟨h1,h2⟩ := core_level hc he (P.space _ hs) hx
  rw [prodAt,P.level hs hc h1,P.level hs he h2];ring

lemma conv_nonneg (h : ℕ) : 0 ≤ conv (signal A K B) (2*A) h :=
  sum_nonneg fun _ _ => mul_nonneg (P.nonneg _) (P.nonneg _)

lemma lower (hs : s ∈ K) (hc : c ∈ centers) (hne : c ≠ 80) :
    26*(2:ℝ)^s*gain c*B^2 ≤ conv (signal A K B) (2*A) ((80+c)*2^s) := by
  have ha := P.space _ hs
  have hd : 0 < (2:ℕ)^s := by positivity
  let S := core A (2^s) 80 ∪ core A (2^s) c
  have hS : S ⊆ Ico 1 (2*A) :=
    union_subset (core_sub center80 ha hd) (core_sub hc ha hd)
  have hj : Disjoint (core A (2^s) 80) (core A (2^s) c) := by
    simp only [disjoint_left,core,mem_Ioc]
    intro x hx hy
    rcases member hc with rfl|rfl|rfl <;> omega
  have hcard : S.card = 26*2^s := by
    unfold S
    rw [card_union_of_disjoint hj,core_card center80 ha,core_card hc ha]
    omega
  unfold conv
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hS
    (fun _ _ _ => mul_nonneg (P.nonneg _) (P.nonneg _)))
  apply le_trans (b:=∑ _x ∈ S, gain c*B^2)
  · rw [sum_const,hcard,nsmul_eq_mul];push_cast;exact le_of_eq (by ring)
  apply sum_le_sum
  intro x hx
  change gain c*B^2 ≤ prodAt (signal A K B) (2*A) ((80+c)*2^s) x
  have hg : gain 80 = 1 := by norm_num [gain]
  rcases mem_union.mp hx with h|h
  · rw [P.prod_core hs center80 hc h,hg,one_mul]
  rw [add_comm 80 c,P.prod_core hs hc center80 h,hg,mul_one]

lemma lower8 (hs : s ∈ K) : 26*(2:ℝ)^s*B^2 ≤ conv (signal A K B) (2*A) (2^(s+8)) := by
  have hh := P.lower hs center176 (by decide)
  rw [show gain 176 = 1 by norm_num [gain],mul_one] at hh
  rw [pow_add (2:ℕ),mul_comm (2^s)]
  exact hh

lemma lower9 (hs : s ∈ K) : 104*(2:ℝ)^s*B^2 ≤ conv (signal A K B) (2*A) (2^(s+9)) := by
  have hh := P.lower hs center432 (by decide)
  rw [show gain 432 = 4 by norm_num [gain]] at hh
  rw [pow_add (2:ℕ),mul_comm (2^s)]
  exact le_trans (le_of_eq (by ring)) hh

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Packed
variable (P : Packed A K B)
include P

lemma possibilities (hn : conv (signal A K B) (2*A) (2^(i+1)) ≠ 0) :
    ∃ s ∈ K, i=s+7 ∨ i=s+8 := by
  by_contra! h
  apply hn
  apply sum_eq_zero
  intro x _
  by_contra hx
  obtain ⟨s,hs,hh⟩ := P.found hx
  have := h s hs; omega

lemma posmax (hh : 2^i ≤ A) (ha : 0 < A)
    (he : B^2 = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u) :
    mirror (signal A K B) (2*A) i ≤ u/5 := by
  rw [P.mirror_formula hh,mul_comm 2 (2^i),←pow_succ,div_le_iff₀ (by positivity)]
  have h0 := P.conv_nonneg (2^i)
  by_cases h : conv (signal A K B) (2*A) (2^(i+1)) = 0
  · rw [h]
    exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)
  obtain ⟨s,hs,h'⟩ := P.possibilities h
  have hx := congrArg (fun t : ℝ => 2^s*t) he
  have hp : 0 ≤ (2:ℝ)^s*B^2 := by positivity
  rcases h' with h'|h' <;> subst i
  · rw [pow_add (2:ℝ) s 7]
    linarith [P.upper8 hs]
  rw [pow_add (2:ℝ) s 8]
  linarith [P.upper9 hs,P.lower8 hs]

lemma negmin (hs : s ∈ K) (he : B^2 = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u) :
    mirror (signal A K B) (2*A) (s+9) < -(u/4) := by
  have h1 := P.space s hs
  have hp : 0 < (2:ℕ)^s := by positivity
  have ha : 0 < A := by omega
  have hh : 2^(s+9) ≤ A := by rw [pow_add,mul_comm];omega
  rw [P.mirror_formula hh,mul_comm 2 (2^(s+9)),←pow_succ,P.zero10 hs,
    div_lt_iff₀ (by positivity),pow_add (2:ℝ) s 9]
  have hx := congrArg (fun t : ℝ => 2^s*t) he
  have hz : 0 < (2:ℝ)^s*(u*((2*A:ℕ):ℝ)) := by positivity
  linarith [P.lower9 hs]

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def bias (z : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  (((index N).filter fun i => t < mirror z N i).card:ℝ) -
    (((index N).filter fun i => mirror z N i < -t).card:ℝ)

lemma Packed.negative (P : Packed A K B) (ha : 0 < A)
    (he : B^2 = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u)
    (hi : ∀ s ∈ K, s+9 ∈ index (2*A))
    (h1 : u/5 ≤ t) (h2 : t ≤ u/4) :
    bias (signal A K B) (2*A) t ≤ -(K.card:ℝ) := by
  let z := signal A K B
  have hz : ((index (2*A)).filter fun i => t < mirror z (2*A) i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hh
    obtain ⟨hi',ht⟩ := mem_filter.mp hh
    have hx := (mem_filter.mp hi').2.1
    exact not_lt_of_ge ((P.posmax (i:=i) (by omega) ha he hu).trans h1) ht
  have hs : K.image (fun s => s+9) ⊆ (index (2*A)).filter fun i => mirror z (2*A) i < -t := by
    intro i hh
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨hi s hs,(P.negmin hs he hu).trans_le (neg_le_neg h2)⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ (show Function.Injective (fun s : ℕ => s+9) by
    intro s j h;simp only at h;omega)] at hc
  unfold bias
  change (((index (2*A)).filter fun i => t < mirror z (2*A) i).card:ℝ) - _ ≤ _
  rw [hz,card_empty,Nat.cast_zero,zero_sub,neg_le_neg_iff]
  exact Nat.cast_le.mpr hc
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Packed
variable (P : Packed A K B)
include P

lemma square_bound (h x : ℕ) :
    (response (signal A K B) h x)^2 ≤
      2*∑ p ∈ K ×ˢ centers, (response (tile A (2^p.1) p.2 B) h x)^2 := by
  let L := fun n => (K ×ˢ centers).filter fun p => loc A (2^p.1) p.2 n
  have hc (n : ℕ) : (L n).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_product.mp hi'
    obtain ⟨h3,h4⟩ := mem_product.mp hj'
    exact P.unique h1 h3 h2 h4 hi'' hj''
  let S := L x ∪ L (x-h)
  have hs : S ⊆ K ×ˢ centers := union_subset (filter_subset _ _) (filter_subset _ _)
  have hs' : (S.card:ℝ) ≤ 2 := by
    have hh := (card_union_le (L x) (L (x-h))).trans (Nat.add_le_add (hc x) (hc (x-h)))
    exact_mod_cast (show S.card ≤ 2 from hh)
  let f := fun p : ℕ × ℕ => response (tile A (2^p.1) p.2 B) h x
  have he : (∑ p ∈ S, f p) = ∑ p ∈ K ×ˢ centers, f p := by
    apply sum_subset hs
    intro i hi hx
    simp only [S,L,mem_union,mem_filter,hi,true_and,not_or] at hx
    obtain ⟨h1,h2⟩ := mem_product.mp hi
    unfold f
    rw [diff,tile_off h2 (P.space _ h1) hx.1,tile_off h2 (P.space _ h1) hx.2,sub_self]
  rw [sig_response,←he]
  have h0 := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h0
  exact h0.trans (mul_le_mul hs' (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

lemma fold (M h : ℕ) :
    E (signal A K B) M h ≤ 2*∑ p ∈ K ×ˢ centers, E (tile A (2^p.1) p.2 B) M h := by
  unfold E energy
  rw [←sum_div,←mul_div_assoc,sum_comm,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => P.square_bound h x) (by positivity)

lemma early (hm : 2*M ≤ A) (h : ℕ) :
    E (signal A K B) M h=0 := by
  unfold E energy
  rw [sum_eq_zero,zero_div]
  intro x hx
  have := (mem_Ico.mp hx).2.le
  rw [diff,P.outside (x:=x) (by omega),P.outside (x:=x-h) (by omega),sub_self]
  norm_num

end Packed
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma gain_sq (c : ℕ) (B : ℝ) : (gain c*B)^2 ≤ 16*B^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num [gain];split <;> norm_num) (sq_nonneg _)

lemma tile_low (A s c : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (tile A (2^s) c B) M h ≤ 1000*(B^2/M)*((h:ℝ)/2^s) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (low _ _ _ _ _ _)
  push_cast
  field_simp
  nlinarith [gain_sq c B]

lemma tile_high (A s c : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (tile A (2^s) c B) M h ≤ 1000*(B^2/M)*((2:ℝ)^s/h) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (high _ _ _ _ (show 2^s ≤ 15*2^s by omega))
  push_cast
  field_simp
  nlinarith [gain_sq c B]

lemma tile_weight (A s c : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h)
    (hi : 2^i ≤ h) (hi' : h ≤ 2*2^i) :
    E (tile A (2^s) c B) M h ≤ 2000*(B^2/M)*weight i s := by
  unfold weight
  split
  · apply le_trans (tile_high A s c B hm hh)
    have h1 : (2:ℝ)^i ≤ h := by exact_mod_cast hi
    gcongr
    norm_num
  apply le_trans (tile_low A s c B hm hh)
  have h2 : (h:ℝ) ≤ 2*2^i := by exact_mod_cast hi'
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2
    (by positivity : 0 ≤ (2:ℝ)^s)) (by positivity : 0 ≤ 1000*(B^2/M)))
  exact le_of_eq (by ring)

lemma weight_symm (i s : ℕ) : weight i s = weight s i := by
  unfold weight
  rcases lt_trichotomy i s with h|h|h
  · rw [ite_eq_right h.not_ge,ite_eq_left h.le]
  · rw [h]
  rw [ite_eq_left h.le,ite_eq_right h.not_ge]
end PulseBias
end

noncomputable section
namespace PulseBias
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma centers_card : centers.card = 3 := by decide

lemma tile_dy (A s c : ℕ) (B : ℝ) (hm : 0 < M) :
    (∑ i ∈ dy M, E (tile A (2^s) c B) M (2^i)) ≤ 6000*(B^2/M) := by
  have hh (i : ℕ) : E (tile A (2^s) c B) M (2^i) ≤ 2000*(B^2/M)*weight s i := by
    rw [weight_symm]
    exact tile_weight A s c B hm (by positivity) le_rfl (by omega)
  apply le_trans (sum_le_sum fun i _ => hh i)
  rw [←mul_sum]
  exact le_trans (mul_le_mul_of_nonneg_left (weight_sum _ _) (by positivity)) (le_of_eq (by ring))

namespace Packed
variable (P : Packed A K B)
include P

lemma dy_max (hm : 0 < M) :
    (∑ i ∈ dy M, E (signal A K B) M (2^i)) ≤ 36000*K.card*(B^2/M) := by
  apply le_trans (sum_le_sum fun i _ => P.fold M (2^i))
  rw [←mul_sum,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p (_ : p ∈ K ×ˢ centers) => tile_dy A p.1 p.2 B hm) (by norm_num))
  rw [sum_const,nsmul_eq_mul,card_product,centers_card]
  push_cast
  exact le_of_eq (by ring)

lemma sum_max (i : ℕ) : (∑ s ∈ K, weight i s) ≤ 3 := by
  have hs : K ⊆ dy A := by
    intro s h
    have := P.space _ h
    have hh : s < 2^s := Nat.lt_two_pow_self
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by unfold weight;split <;> positivity))
  exact weight_sum _ _

lemma unif (hm : 0 < M) (hh : 0 < h) :
    E (signal A K B) M h ≤ 36000*(B^2/M) := by
  let i := Nat.log 2 h
  have hi : 2^i ≤ h := Nat.pow_log_le_self _ hh.ne'
  have hi' : h ≤ 2*2^i := by
    rw [mul_comm,←pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  apply le_trans (P.fold M h)
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p (_ : p ∈ K ×ˢ centers) => tile_weight A p.1 p.2 B hm hh hi hi')
    (by norm_num))
  rw [sum_product]
  simp only [sum_const,centers_card,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum]
  have ht := mul_le_mul_of_nonneg_left (P.sum_max i) (by positivity : 0 ≤ B^2/M)
  linarith

lemma damp (hm : 0 < M) (hh : 0 < h)
    (hf : ∀ s ∈ K, h*2^r ≤ 2^s ∨ 2^s*2^r ≤ h) :
    E (signal A K B) M h * (2:ℝ)^r ≤ 6000*K.card*(B^2/M) := by
  have hl (s c : ℕ) (hs : s ∈ K) :
      E (tile A (2^s) c B) M h * (2:ℝ)^r ≤ 1000*(B^2/M) := by
    rcases hf _ hs with h1|h2
    · apply le_trans (mul_le_mul_of_nonneg_right (tile_low A s c B hm hh) (by positivity))
      rw [mul_assoc]
      apply mul_le_of_le_one_right (by positivity)
      rw [div_mul_eq_mul_div,div_le_one (by positivity)]
      exact_mod_cast h1
    apply le_trans (mul_le_mul_of_nonneg_right (tile_high A s c B hm hh) (by positivity))
    rw [mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact_mod_cast h2
  apply le_trans (mul_le_mul_of_nonneg_right (P.fold M h) (by positivity))
  rw [mul_assoc,sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun p (hp : p ∈ K ×ˢ centers) =>
    hl p.1 p.2 (mem_product.mp hp).1) (by norm_num))
  rw [sum_const,nsmul_eq_mul,card_product,centers_card]
  push_cast
  exact le_of_eq (by ring)

end Packed
end PulseBias
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def rev (N : ℕ) (z : ℕ → ℝ) (x : ℕ) := z (N+1-x)
def frame (N x : ℕ) : ℝ := if x=1 then 1 else if x=N-1 then -1 else 0
def edge (N x : ℕ) := frame N x - frame N (x-1)
def pad (N : ℕ) (z : ℕ → ℝ) (x : ℕ) := z x + edge N x

lemma rev_edge (hn : 16 ≤ N) (x : ℕ) : rev N (edge N) x = edge N x := by
  unfold rev edge frame
  split_ifs <;> first | omega | norm_num

lemma rev_pad (hn : 16 ≤ N) (z : ℕ → ℝ) : rev N (pad N z) = pad N (rev N z) := by
  funext x
  exact congrArg (fun t => z (N+1-x) + t) (rev_edge hn x)

lemma autocorr (z : ℕ → ℝ) (hr : r < N) :
    (∑ x ∈ Icc 1 (N-r), z x*z (x+r)) =
      ∑ x ∈ Icc 1 (N-r), rev N z x*rev N z (x+r) := by
  apply sum_bij' (fun x _ => N+1-r-x) (fun x _ => N+1-r-x)
  all_goals intro x hx;obtain ⟨_,_⟩ := mem_Icc.mp hx
  · apply mem_Icc.mpr;omega
  · apply mem_Icc.mpr;omega
  · omega
  · omega
  unfold rev
  rw [show N+1-(N+1-r-x)=x+r by omega,show N+1-(N+1-r-x+r)=x by omega,mul_comm]

lemma edge_support (hn : 16 ≤ N) (x : ℕ) : |edge N x| ≤ 1 ∧
    (x ≠ 1 ∧ x ≠ 2 ∧ x ≠ N-1 ∧ x ≠ N → edge N x=0) := by
  unfold edge frame
  split_ifs <;> first | omega | norm_num
  all_goals omega

lemma edge_prim (hn : 16 ≤ N) (x : ℕ) : prim (edge N) x = frame N x := by
  unfold prim response
  simp only [Nat.sub_self]
  induction x with
  | zero => simp [frame,show 0 ≠ N-1 by omega]
  | succ x ih =>
    have he : Ioc 0 (x+1)=insert (x+1) (Ioc 0 x) := by
      ext y;simp only [mem_insert,mem_Ioc];omega
    rw [he,sum_insert (by simp),ih,edge,Nat.add_sub_cancel]
    ring

lemma edge_response (hn : 16 ≤ N) (h x : ℕ) :
    response (edge N) h x = frame N x - frame N (x-h) := by
  rw [diff,edge_prim hn,edge_prim hn]

lemma add_response (N : ℕ) (z : ℕ → ℝ) (h x : ℕ) :
    response (pad N z) h x = response z h x + response (edge N) h x := by
  unfold response pad
  rw [sum_add_distrib]
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

structure Central (N : ℕ) (z : ℕ → ℝ) : Prop where
  large : 16 ≤ N
  support : ∀ n, |z n| ≤ 1 ∧ (4*n+4 < N ∨ 3*N+8 < 4*n → z n=0)
  total : (∑ n ∈ Icc 1 N, z n)=0

namespace Central
variable (Z : Central N z)
include Z

lemma pos (hx : z x ≠ 0) : 1 ≤ x ∧ x ≤ N := by
  have hn := Z.large
  have hh := mt (Z.support x).2 hx
  omega

lemma turn : (∑ n ∈ Icc 1 N, rev N z n)=0 := by
  rw [←Z.total]
  apply sum_bij' (fun n _ => N+1-n) (fun n _ => N+1-n)
  all_goals intro n hn;obtain ⟨_,_⟩ := mem_Icc.mp hn
  · apply mem_Icc.mpr;omega
  · apply mem_Icc.mpr;omega
  · omega
  · omega
  rfl

lemma reverse_response (h x : ℕ) :
    response (rev N z) h x = response z h (N+h-x) := by
  unfold response rev
  apply sum_bij_ne_zero (fun n _ _ => N+1-n)
  · intro n hn he
    have := Z.pos he
    rw [mem_Ioc] at hn ⊢
    omega
  · intro i _ hi j _ hj hh
    have := Z.pos hi
    have := Z.pos hj
    omega
  · intro j hj he
    have := Z.pos he
    rw [mem_Ioc] at hj
    have hh : N+1-(N+1-j)=j := by omega
    exact ⟨N+1-j,mem_Ioc.mpr (by omega),by rwa [hh],hh⟩
  · intros;rfl

lemma reverse_energy (M h : ℕ) :
    energy (rev N z) M h ≤ energy z (N+h) h := by
  unfold energy
  simp_rw [Z.reverse_response]
  apply le_trans (b:=∑ y ∈ Ico (N+h-M+1) (N+h), (response z h y)^2)
  · apply le_of_eq
    have hz : response z h 0=0 := by simp [response]
    apply sum_bij_ne_zero (fun x _ _ => N+h-x)
    · intro x hx he
      rw [mem_Ico] at hx ⊢
      have hh : N+h-x ≠ 0 := by intro h0;rw [h0,hz] at he;norm_num at he
      omega
    · intro x _ hx y _ hy he
      have hh : N+h-x ≠ 0 := by intro h0;rw [h0,hz] at hx;norm_num at hx
      have hh' : N+h-y ≠ 0 := by intro h0;rw [h0,hz] at hy;norm_num at hy
      omega
    · intro y hy he
      rw [mem_Ico] at hy
      have hh : N+h-(N+h-y)=y := by omega
      exact ⟨N+h-y,mem_Ico.mpr (by omega),by rwa [hh],hh⟩
    · intros;rfl
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro x hx
  rw [mem_Ico] at hx ⊢
  omega

end Central
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Central
variable (Z : Central N z)
include Z

lemma flipped : Central N (rev N z) := by
  have hn := Z.large
  refine ⟨hn,?_,Z.turn⟩
  intro n
  exact ⟨(Z.support _).1,fun h => (Z.support _).2 (by omega)⟩

lemma padded (n : ℕ) : |pad N z n| ≤ 1 ∧ (n=0 ∨ N<n → pad N z n=0) := by
  have hn := Z.large
  obtain ⟨he,he'⟩ := edge_support hn n
  obtain ⟨hz,hz'⟩ := Z.support n
  unfold pad
  constructor
  · by_cases h : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ N-1 ∧ n ≠ N
    · rw [he' h,add_zero];exact hz
    rw [hz' (by omega),zero_add];exact he
  intro h
  rw [hz' (by omega),he' (by omega),zero_add]

lemma total_pad : (∑ n ∈ Icc 1 N, pad N z n)=0 := by
  have hn := Z.large
  have hh := edge_prim hn N
  have he : Icc 1 N = Ioc 0 N := by ext;simp [Nat.succ_le_iff]
  simp only [prim,response,Nat.sub_self] at hh
  unfold pad
  rw [sum_add_distrib,Z.total,zero_add,he,hh,frame,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma endpts : pad N z 1 = 1 ∧ pad N z N = 1 := by
  have hn := Z.large
  unfold pad
  rw [(Z.support 1).2 (by omega),(Z.support N).2 (by omega),zero_add,zero_add]
  unfold edge frame
  split_ifs <;> first | omega | norm_num
  contradiction

lemma cross (hx : x ∈ Ico 1 N) (hh : 4 ≤ h) (hh' : 16*h ≤ N) :
    response (edge N) h x * response z h (N-x)=0 := by
  by_cases hs : x=1 ∨ x=N-1 ∨ x=h+1
  · unfold response;rw [sum_eq_zero (f:=z),mul_zero]
    intro i hi
    rw [mem_Ioc] at hi
    exact (Z.support i).2 (by omega)
  obtain ⟨_,_⟩ := mem_Ico.mp hx
  rw [edge_response Z.large,frame,frame]
  split_ifs <;> first | omega | ring

lemma mirror_pad (hh : 4 ≤ 2^i) (hh' : 16*2^i ≤ N) :
    mirror (pad N z) N i = mirror z N i + mirror (edge N) N i := by
  unfold mirror
  rw [←add_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x hx
  obtain ⟨h1,h2⟩ := mem_Ico.mp hx
  have h3 := Z.cross (x:=N-x) (mem_Ico.mpr (by omega)) hh hh'
  rw [Nat.sub_sub_self h2.le] at h3
  unfold term
  rw [add_response,add_response]
  linarith [Z.cross hx hh hh']
end Central
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma edge_shape (hx : x ∈ Ico 1 N) (hh : 4 ≤ h) (hh' : 16*h ≤ N) :
    response (edge N) h x = if x=1 then 1 else if x=N-1 ∨ x=h+1 then -1 else 0 := by
  obtain ⟨_,_⟩ := mem_Ico.mp hx
  rw [edge_response (by omega)]
  unfold frame
  split_ifs <;> first | omega | norm_num

lemma edge_term (hx : x ∈ Ico 1 N) (hh : 4 ≤ h) (hh' : 16*h ≤ N) :
    -1 ≤ term (edge N) N h x ∧ term (edge N) N h x ≤ 0 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hx
  rw [term,edge_shape hx hh hh',edge_shape (mem_Ico.mpr (by omega)) hh hh']
  split_ifs <;> first | omega | norm_num

lemma edge_mirror (hh : 4 ≤ 2^i) (hh' : 16*2^i ≤ N) :
    -1 ≤ mirror (edge N) N i ∧ mirror (edge N) N i ≤ 0 := by
  have hn : 0 < N := by omega
  unfold mirror
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (sum_le_sum fun x hx => (edge_term hx hh hh').1)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    have he : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i))
      (Nat.cast_nonneg (α:=ℝ) N)]
  · exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos (fun x hx => (edge_term hx hh hh').2))
      (by positivity)

lemma edge_sq (hn : 16 ≤ N) (h x : ℕ) : (response (edge N) h x)^2 ≤ 4 := by
  rw [edge_response hn]
  unfold frame
  split_ifs <;> norm_num

lemma pad_energy (hn : 16 ≤ N) (hm : 16 ≤ M) (hh : 1 ≤ h) (z : ℕ → ℝ) :
    E (pad N z) M h ≤ 2*E z M h + 8 := by
  have hm' : 0 < M := by omega
  have hh' : 0 < h := hh
  have hp : 0 < (M:ℝ)*h := by positivity
  unfold E energy
  rw [div_le_iff₀ hp,add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  apply le_trans (b:=∑ x ∈ Ico 1 M, (2*(response z h x)^2+8))
  · apply sum_le_sum
    intro x _
    rw [add_response]
    nlinarith [sq_nonneg (response z h x-response (edge N) h x),edge_sq hn h x]
  rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul]
  have he : ((M-1:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
  have hh'' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_left hh'' (Nat.cast_nonneg (α:=ℝ) M)]
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

structure Config (A : ℕ) (K : Finset ℕ) (B : ℝ) (r : ℕ) : Prop extends Packed A K B where
  large : 64 ≤ r
  period : 2*A = 2^(10*r)
  size : r ≤ 8*K.card ∧ K.card ≤ r
  mass : B^2 = (2/3)*(10*Real.log (2*A:ℕ))*((2*A:ℕ):ℝ)
  band : ∀ s ∈ K, 6*r ≤ s ∧ s ≤ 7*r

def ok (N : ℕ) (z : ℕ → ℝ) :=
  (∀ n, |z n| ≤ 1 ∧ (n=0 ∨ N<n → z n=0)) ∧
  (∑ n ∈ Icc 1 N, z n)=0 ∧
  ∀ M h : ℕ, 16 ≤ M → 1 ≤ h → h ≤ M →
    E z M h ≤ 10000000000*min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2)

def bad (N : ℕ) (z : ℕ → ℝ) := ∀ t : ℝ, 2*Real.log N ≤ t → t ≤ 5*Real.log N/2 →
  bias z N t ≤ -(1/80)*Real.log N

namespace Config
variable (H : Config A K B r)
include H

lemma largeN : 16 ≤ 2*A := by
  have := H.large
  rw [H.period]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 10*r by omega)

lemma central : Central (2*A) (signal A K B) := by
  refine ⟨H.largeN,?_,H.toPacked.total⟩
  intro n
  exact ⟨(H.toPacked.support n).1,fun h => (H.toPacked.support n).2 (by omega)⟩

lemma loglarge : 4 ≤ Real.log (2*A:ℕ) := by
  have hr : 64 ≤ (r:ℝ) := by exact_mod_cast H.large
  rw [H.period,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (α:=ℝ) r)]

lemma small (hi : i ∈ index (2*A)) : 4 ≤ 2^i ∧ 16*2^i ≤ 2*A := by
  obtain ⟨_,_,h1,h2⟩ := mem_filter.mp hi
  have hl := H.loglarge
  constructor
  · exact_mod_cast hl.trans h1
  have hh : (16:ℝ) ≤ Real.log (2*A:ℕ)^2 := by nlinarith
  have he := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^i)).trans h2
  rw [mul_comm] at he
  exact_mod_cast he

lemma inside (hs : s ∈ K) : s+9 ∈ index (2*A) := by
  have := H.large
  have := H.band s hs
  exact mem_index H.period H.large (by omega) (by omega)

lemma right_zero (hx : x ≤ A) (h : ℕ) : response (rev (2*A) (signal A K B)) h x=0 := by
  rw [H.central.reverse_response,diff,H.toPacked.outside (x:=2*A+h-x) (by omega),
    H.toPacked.outside (x:=2*A+h-x-h) (by omega),sub_self]

lemma reversed (hi : i ∈ index (2*A)) :
    |mirror (pad (2*A) (rev (2*A) (signal A K B))) (2*A) i| ≤ Real.log (2*A:ℕ) := by
  obtain ⟨h1,h2⟩ := H.small hi
  have hz : mirror (rev (2*A) (signal A K B)) (2*A) i=0 := by
    unfold mirror term
    rw [sum_eq_zero,zero_div]
    intro x _
    by_cases h : x ≤ A
    · rw [H.right_zero h,zero_mul]
    rw [H.right_zero (x:=2*A-x) (by omega),mul_zero]
  rw [H.central.flipped.mirror_pad h1 h2,hz,zero_add,abs_le]
  have he := edge_mirror h1 h2
  constructor <;> linarith [H.loglarge]

end Config
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Config
variable (H : Config A K B r)
include H

lemma bad_pad : bad (2*A) (pad (2*A) (signal A K B)) := by
  let z := signal A K B
  have hh (i : ℕ) (hi : i ∈ index (2*A)) :
      mirror (pad (2*A) z) (2*A) i ≤ mirror z (2*A) i := by
    obtain ⟨h1,h2⟩ := H.small hi
    rw [H.central.mirror_pad h1 h2]
    exact add_le_of_nonpos_right (edge_mirror h1 h2).2
  intro t hl hu
  have ha := H.largeN
  have hp := H.loglarge
  apply le_trans (b:=bias z (2*A) t)
  · apply sub_le_sub
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h1,h2.trans_le (hh i h1)⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,(hh i h1).trans_lt h2⟩
  apply le_trans (H.toPacked.negative (by omega) H.mass (by linarith)
    (fun _ hs => H.inside hs) (by linarith) (by linarith))
  have hc : (r:ℝ) ≤ 8*K.card := by exact_mod_cast H.size.1
  linarith [(log_bound H.period).2]

lemma major (hh : 0 < h) (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) (M : ℕ) :
    ∃ T : ℕ, 0 < T ∧ energy z M h ≤ energy (signal A K B) T h := by
  rcases hz with rfl|rfl
  · refine ⟨M+1,by omega,?_⟩
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  exact ⟨2*A+h,by omega,H.central.reverse_energy _ _⟩

lemma plain (hh : 0 < h) (hm : 0 < M)
    (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) :
    E z M h ≤ 36000*(B^2/M) := by
  obtain ⟨T,ht,he⟩ := H.major hh hz M
  have hu := H.toPacked.unif ht hh
  rw [E,div_le_iff₀ (by positivity)] at hu ⊢
  apply le_trans (he.trans hu)
  field_simp
  exact le_rfl

lemma decay (hh : 0 < h) (hm : 0 < M) (hl : 2^(8*r) ≤ h)
    (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) :
    E z M h * (2:ℝ)^r ≤ 6000*K.card*(B^2/M) := by
  obtain ⟨T,ht,he⟩ := H.major hh hz M
  have hf : ∀ s ∈ K, h*2^r ≤ 2^s ∨ 2^s*2^r ≤ h := by
    intro s hs
    have := H.band _ hs
    right
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show s+r ≤ 8*r by omega)).trans hl
  have hu := H.toPacked.damp ht hh hf
  rw [E,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu ⊢
  apply le_trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans hu)
  field_simp
  exact le_rfl
end Config
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Config
variable (H : Config A K B r)
include H

lemma early (hM : 2*M ≤ A) (h : ℕ)
    (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) : E z M h=0 := by
  rcases hz with rfl|rfl
  · exact H.toPacked.early hM _
  unfold E energy
  rw [sum_eq_zero,zero_div]
  intro x hx
  have := (mem_Ico.mp hx).2
  rw [H.right_zero (by omega),zero_pow (by decide : 2 ≠ 0)]

lemma late (hM : A < 2*M) : 2^(9*r) ≤ M := by
  have hr := H.large
  have h : (2:ℕ)^(9*r+2) ≤ 2^(10*r) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [←H.period,pow_add] at h;omega

lemma B_M (hM : A < 2*M) : B^2/M ≤ 300*(r:ℝ) := by
  have hm : 0 < M := by omega
  have h1 : ((2*A:ℕ):ℝ) ≤ 4*M := by exact_mod_cast (show 2*A ≤ 4*M by omega)
  have h2 := (log_bound H.period).2
  rw [H.mass,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) (2*A)),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) r),
    show 0 ≤ (r:ℝ)*M by positivity]

lemma flat_bound (M h : ℕ) (hh : 0 < h)
    (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) :
    E z M h ≤ 10800000*(r:ℝ) := by
  rcases le_or_gt (2*M) A with hM|hM
  · rw [H.early hM h hz];positivity
  linarith [H.plain hh (by omega : 0 < M) hz,H.B_M hM]

lemma long_bound (M h : ℕ) (hh : 0 < h) (hl : 2^(8*r) ≤ h)
    (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) :
    E z M h ≤ 1800000 := by
  rcases le_or_gt (2*M) A with hM|hM
  · rw [H.early hM h hz];norm_num
  have hk := mul_le_mul (Nat.cast_le.mpr H.size.2) (H.B_M hM) (by positivity) (by positivity)
  have hr : (r:ℝ)^2 ≤ 2^r := by linarith [room_exp H.large,sq_nonneg (r:ℝ)]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^r by positivity)
  linarith [H.decay hh (by omega : 0 < M) hl hz]
end Config
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Config
variable (H : Config A K B r)
include H

lemma both_ok (hz : z = signal A K B ∨ z = rev (2*A) (signal A K B)) :
    ok (2*A) (pad (2*A) z) := by
  have Z : Central (2*A) z := by
    rcases hz with rfl|rfl
    · exact H.central
    exact H.central.flipped
  refine ⟨Z.padded,Z.total_pad,?_⟩
  intro M h hm hh hh'
  have hm0 : 0 < M := by omega
  have hh0 : 0 < h := hh
  have hl : 1/2 ≤ Real.log M := by
    exact half_log.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (show 2 ≤ M by omega)))
  have hl' : 1/2 ≤ Real.log (2*(M:ℝ)/h) := by
    apply half_log.trans
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.mul_le_mul_left 2 hh'
  have hq : 1/4 ≤ (Real.log (2*(M:ℝ)/h))^2 := by nlinarith
  apply le_trans (pad_energy H.largeN hm hh z)
  rw [mul_min_of_nonneg _ _ (by norm_num),le_min_iff]
  rcases le_or_gt (2*M) A with hM|hM
  · rw [H.early hM h hz];constructor <;> linarith
  have hr : 1 ≤ (r:ℝ) := by
    have := H.large;exact_mod_cast (show 1 ≤ r by omega)
  have hf := H.flat_bound M h hh0 hz
  have ht := H.late hM
  constructor
  · have he : (2:ℝ)^r ≤ M := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 9*r by omega)).trans ht
    have hv := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hv
    linarith [mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (α:=ℝ) r)]
  rcases le_or_gt (2^(8*r)) h with h1|h1
  · linarith [H.long_bound M h hh0 h1 hz]
  have he : (2:ℝ)^r ≤ 2*(M:ℝ)/h := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2^r*h ≤ 2*M by
      apply le_trans (Nat.mul_le_mul_left _ h1.le)
      rw [←pow_add,show r+8*r=9*r by omega];omega)
  nlinarith [cmp_log he]
end Config
end EdgePair
end

noncomputable section
namespace EdgePair
open Finset WindowGap MirrorPulse PulseBias
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def stack (r : ℕ) := (range (r/4)).image fun k => 6*r+4*k

lemma stack_card (r : ℕ) : (stack r).card = r/4 := by
  unfold stack
  rw [card_image_of_injective,card_range]
  intro x y h
  simp only at h;omega

lemma stack_range (s : ℕ) (hs : s ∈ stack r) : 6*r ≤ s ∧ s ≤ 7*r := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
  have := mem_range.mp hk;omega

lemma config_stack (hr : 64 ≤ r) (hA : 2*A=2^(10*r)) (hb : 0 ≤ B)
    (he : B^2=(2/3)*(10*Real.log (2*A:ℕ))*((2*A:ℕ):ℝ)) :
    Config A (stack r) B r := by
  refine ⟨⟨hb,?_,?_,?_⟩,hr,hA,by rw [stack_card];omega,he,stack_range⟩
  · intro s hs
    have hh := stack_range s hs
    have hp : (16:ℝ)*((2/3)*(10*Real.log (2*A:ℕ))) ≤ 2^r := by
      have hc : 64 ≤ (r:ℝ) := by exact_mod_cast hr
      nlinarith [room_exp hr,(log_bound hA).2]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans (b:=(2:ℝ)^r*((2*A:ℕ):ℝ))
    · linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (2*A))]
    rw [hA]
    push_cast
    rw [←pow_add,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro s hs
    have hh := stack_range s hs
    have hi : (2:ℕ)^(11+s) ≤ 2^(10*r) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add,←hA] at hi;omega
  intro s hs i hi h
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  rw [show (16:ℕ)=2^4 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def objective (N : ℕ) :=
  ∃ u v : ℕ → ℝ, ok N u ∧ ok N v ∧ u 1 = 1 ∧ u N = 1 ∧ v 1 = 1 ∧ v N = 1 ∧
    (∀ r : ℕ, r < N → (∑ x ∈ Icc 1 (N-r), u x*u (x+r)) =
      ∑ x ∈ Icc 1 (N-r), v x*v (x+r)) ∧ bad N u ∧
      (∀ i ∈ index N, |mirror v N i| ≤ Real.log N)

lemma solve_pair (hr : 64 ≤ r) (hA : 2*A=2^(10*r)) : objective (2*A) := by
  let B := Real.sqrt ((2/3)*(10*Real.log (2*A:ℕ))*((2*A:ℕ):ℝ))
  have hl := (log_bound hA).1
  have he : B^2=(2/3)*(10*Real.log (2*A:ℕ))*((2*A:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have H := config_stack hr hA (Real.sqrt_nonneg _) he
  let z := signal A (stack r) B
  have h1 := H.central.endpts
  have h2 := H.central.flipped.endpts
  refine ⟨pad (2*A) z,pad (2*A) (rev (2*A) z),H.both_ok (.inl rfl),H.both_ok (.inr rfl),
    h1.1,h1.2,h2.1,h2.2,?_,H.bad_pad,fun _ hi => H.reversed hi⟩
  intro j hj
  rw [←rev_pad H.largeN]
  exact autocorr _ hj

lemma pairs_unbounded (X : ℕ) : ∃ N : ℕ, X ≤ N ∧ 16 ≤ N ∧ objective N := by
  let r := max 64 X
  have hr : 64 ≤ r := le_max_left _ _
  have hx : X ≤ r := le_max_right _ _
  have hh : 10*r < 2^(10*r) := Nat.lt_two_pow_self
  refine ⟨2^(10*r),by omega,by omega,?_⟩
  have ha : 2*2^(10*r-1)=2^(10*r) := by rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega)]
  exact ha ▸ solve_pair hr ha
end EdgePair
end


theorem Conjectures.TriangleLogSaving.Wh04 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 16 ≤ N ∧
let L := Real.log N
let I := (Finset.range N).filter fun i => 4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
let D := fun (z : ℕ → ℝ) (h x : ℕ) => ∑ r ∈ Finset.Ioc (x-h) x, z r
let ok := fun z : ℕ → ℝ =>
 (∀ n, |z n| ≤ 1 ∧ (n = 0 ∨ N < n → z n = 0)) ∧
 (∑ n ∈ Finset.Icc 1 N, z n) = 0 ∧
 ∀ M h : ℕ, 16 ≤ M → 1 ≤ h → h ≤ M →
 (∑ x ∈ Finset.Ico 1 M, (D z h x)^2) / ((M:ℝ)*h) ≤
 C * min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2)
let a := fun (z : ℕ → ℝ) (i : ℕ) =>
 (∑ x ∈ Finset.Ico 1 N, D z (2^i) x * D z (2^i) (N-x)) / ((2:ℝ)^i*N)
let bad := fun z : ℕ → ℝ => ∀ t : ℝ, 2*L ≤ t → t ≤ 5*L/2 →
 (((I.filter (fun i => t < a z i)).card:ℝ) - ((I.filter (fun i => a z i < -t)).card:ℝ)) ≤ -c*L
let R := fun (z : ℕ → ℝ) (r : ℕ) => ∑ x ∈ Finset.Icc 1 (N-r), z x*z (x+r)
∃ u v : ℕ → ℝ, ok u ∧ ok v ∧ u 1 = 1 ∧ u N = 1 ∧ v 1 = 1 ∧ v N = 1 ∧
 (∀ r : ℕ, r < N → R u r = R v r) ∧ bad u ∧ (∀ i ∈ I, |a v i| ≤ L)) := by
  refine ⟨1/80,10000000000,by norm_num,by norm_num,?_⟩
  exact EdgePair.pairs_unbounded

