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


def index (N : ℕ) :=
  (range N).filter fun i : ℕ => 4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*(Real.log N)^2 ≤ N


end MirrorPulse
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def centers : Finset ℕ := {80,176,432}
def factor (A : ℕ) : ℝ :=
  max 0 (min 1 (10*Real.log (2*A:ℕ)/(Real.log (2*A:ℕ))^(4/3:ℝ)))
lemma factor_pos (A : ℕ) : 0 ≤ factor A := le_max_left _ _
lemma factor_le (A : ℕ) : factor A ≤ 1 := max_le (by norm_num) (min_le_left _ _)
def gain (A c : ℕ) : ℝ := if c=80 then 1 else if c=432 then 4*factor A else factor A
def loc (A d c x : ℕ) := x+(c-8)*d ≤ A ∧ A < x+(c+8)*d
def flat (A d c x : ℕ) := x+(c-7)*d ≤ A ∧ A < x+(c+7)*d
def tile (A d c : ℕ) (B : ℝ) := pulse (A-(c+8)*d) d (15*d) (gain A c*B/d)
def signal (A : ℕ) (K : Finset ℕ) (B : ℝ) (x : ℕ) :=
  ∑ p ∈ K ×ˢ centers, tile A (2^p.1) p.2 B x

lemma member (hc : c ∈ centers) : c=80 ∨ c=176 ∨ c=432 := by simpa [centers] using hc
lemma gain_pos (A c : ℕ) : 0 ≤ gain A c := by
  unfold gain; split_ifs <;> linarith [factor_pos A,factor_le A]
lemma gain_bound (A c : ℕ) : gain A c ≤ 4 := by
  unfold gain; split_ifs <;> linarith [factor_pos A,factor_le A]
lemma offset (hc : c ∈ centers) (ha : 1024*d ≤ A) : (c+8)*d ≤ A := by
  rcases member hc with rfl|rfl|rfl <;> omega

lemma tile_amount (A d c x : ℕ) (B : ℝ) :
    prim (tile A d c B) x =
    let a := A-(c+8)*d
    (((min x (a+d)-a:ℕ):ℝ) - ((min x (a+15*d+d)-(a+15*d):ℕ):ℝ))*(gain A c*B/d) := by
  rw [prim,tile,pulse_eval,count,count]

lemma tile_bounds (A c x : ℕ) (hd : 0 < d) (hb : 0 ≤ B) :
    0 ≤ prim (tile A d c B) x ∧ prim (tile A d c B) x ≤ gain A c*B := by
  rw [tile_amount]
  dsimp only
  have hp := gain_pos A c
  constructor
  · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (by positivity)
  refine le_trans (b:=(d:ℝ)*(gain A c*B/d)) ?_ (le_of_eq (by field_simp))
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
    (hd : 0 < d) (B : ℝ) : prim (tile A d c B) x = gain A c*B := by
  rw [tile_amount]
  dsimp only
  unfold flat at hx
  rw [show min x (A-(c+8)*d+d)-(A-(c+8)*d)=d by rcases member hc with rfl|rfl|rfl <;> omega,
    show min x (A-(c+8)*d+15*d+d)-(A-(c+8)*d+15*d)=0 by
      rcases member hc with rfl|rfl|rfl <;> omega,Nat.cast_zero,sub_zero]
  field_simp
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
    · have h1 := mul_nonneg (gain_pos A c) P.pos
      have h2 := (mul_le_mul_of_nonneg_right (gain_bound A c) P.pos).trans (P.bound _ hs)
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
    prim (signal A K B) x = gain A c*B := by
  have hh : loc A (2^s) c x := by
    unfold loc
    unfold flat at hx
    rcases member hc with rfl|rfl|rfl <;> omega
  rw [P.single hs hc hh,tile_level hc (P.space _ hs) hx (by positivity)]

lemma bound_at (hs : s ∈ K) (hc : c ∈ centers) (hx : loc A (2^s) c x) :
    prim (signal A K B) x ≤ gain A c*B := by
  rw [P.single hs hc hx]
  exact (tile_bounds _ _ _ (by positivity) P.pos).2

end Packed
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
end PulseRatio
end


noncomputable section
namespace PulseRatio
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
      (i=s+8 ∧ prodAt (signal A K B) (2*A) (2^i) x ≤ (factor A*B^2) ∧
        (loc A (2^s) 80 x ∨ loc A (2^s) 176 x)) ∨
      (i=s+9 ∧ prodAt (signal A K B) (2*A) (2^i) x ≤ 4*(factor A*B^2) ∧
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
  have hp : prodAt (signal A K B) (2*A) (2^i) x ≤ gain A c*B*(gain A e*B) :=
    mul_le_mul (P.bound_at hs hc hx') (P.bound_at hs he hy') (P.nonneg y)
      (mul_nonneg (gain_pos A _) P.pos)
  refine ⟨s,hs,?_⟩
  rcases same_scale hc he hx' hy' hh with ⟨hi,hp'⟩|⟨hi,hp'⟩
  · left
    refine ⟨hi,hp.trans ?_,?_⟩
    · rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [gain] <;> exact le_of_eq (by ring)
    rcases hp' with ⟨rfl,_⟩|⟨rfl,_⟩ <;> tauto
  right
  refine ⟨hi,hp.trans ?_,?_⟩
  · rcases hp' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [gain] <;> exact le_of_eq (by ring)
  rcases hp' with ⟨rfl,_⟩|⟨rfl,_⟩ <;> tauto

end Packed
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
    conv (signal A K B) (2*A) (2^(s+8)) ≤ 32*(2:ℝ)^s*(factor A*B^2) := by
  apply le_trans (upper center176 (P.space _ hs) (mul_nonneg (factor_pos A) (sq_nonneg B)) _)
  · simp
  intro x hx
  obtain ⟨j,hj,hh⟩ := P.found hx
  have : s=j := by apply P.agree hs hj <;> omega
  subst j
  exact (hh.resolve_right (by omega)).2

lemma upper9 (hs : s ∈ K) :
    conv (signal A K B) (2*A) (2^(s+9)) ≤ 128*(2:ℝ)^s*(factor A*B^2) := by
  apply le_trans (upper center432 (P.space _ hs) (show 0 ≤ 4*(factor A*B^2) by have := factor_pos A; positivity) _)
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
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
    prodAt (signal A K B) (2*A) ((c+e)*2^s) x = gain A c*gain A e*B^2 := by
  obtain ⟨h1,h2⟩ := core_level hc he (P.space _ hs) hx
  rw [prodAt,P.level hs hc h1,P.level hs he h2];ring

lemma conv_nonneg (h : ℕ) : 0 ≤ conv (signal A K B) (2*A) h :=
  sum_nonneg fun _ _ => mul_nonneg (P.nonneg _) (P.nonneg _)

lemma lower (hs : s ∈ K) (hc : c ∈ centers) (hne : c ≠ 80) :
    26*(2:ℝ)^s*gain A c*B^2 ≤ conv (signal A K B) (2*A) ((80+c)*2^s) := by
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
  apply le_trans (b:=∑ _x ∈ S, gain A c*B^2)
  · rw [sum_const,hcard,nsmul_eq_mul];push_cast;exact le_of_eq (by ring)
  apply sum_le_sum
  intro x hx
  change gain A c*B^2 ≤ prodAt (signal A K B) (2*A) ((80+c)*2^s) x
  have hg : gain A 80 = 1 := by norm_num [gain]
  rcases mem_union.mp hx with h|h
  · rw [P.prod_core hs center80 hc h,hg,one_mul]
  rw [add_comm 80 c,P.prod_core hs hc center80 h,hg,mul_one]

lemma lower8 (hs : s ∈ K) : 26*(2:ℝ)^s*factor A*B^2 ≤ conv (signal A K B) (2*A) (2^(s+8)) := by
  have hh := P.lower hs center176 (by decide)
  rw [show gain A 176 = factor A by norm_num [gain]] at hh
  rw [pow_add (2:ℕ),mul_comm (2^s)]
  exact hh

lemma lower9 (hs : s ∈ K) : 104*(2:ℝ)^s*factor A*B^2 ≤ conv (signal A K B) (2*A) (2^(s+9)) := by
  have hh := P.lower hs center432 (by decide)
  rw [show gain A 432 = 4*factor A by norm_num [gain]] at hh
  rw [pow_add (2:ℕ),mul_comm (2^s)]
  exact le_trans (le_of_eq (by ring)) hh

end Packed
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
    (he : (factor A*B^2) = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u) :
    mirror (signal A K B) (2*A) i ≤ u/5 := by
  rw [P.mirror_formula hh,mul_comm 2 (2^i),←pow_succ,div_le_iff₀ (by positivity)]
  have h0 := P.conv_nonneg (2^i)
  by_cases h : conv (signal A K B) (2*A) (2^(i+1)) = 0
  · rw [h]
    exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)
  obtain ⟨s,hs,h'⟩ := P.possibilities h
  have hx := congrArg (fun t : ℝ => 2^s*t) he
  have hp : 0 ≤ (2:ℝ)^s*(factor A*B^2) := by have := factor_pos A; positivity
  rcases h' with h'|h' <;> subst i
  · rw [pow_add (2:ℝ) s 7]
    linarith [P.upper8 hs]
  rw [pow_add (2:ℝ) s 8]
  linarith [P.upper9 hs,P.lower8 hs]

lemma negmin (hs : s ∈ K) (he : (factor A*B^2) = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u) :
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
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def bias (z : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  (((index N).filter fun i => t < mirror z N i).card:ℝ) -
    (((index N).filter fun i => mirror z N i < -t).card:ℝ)

lemma Packed.negative (P : Packed A K B) (ha : 0 < A)
    (he : (factor A*B^2) = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u)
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
end PulseRatio
end


noncomputable section
namespace PulseRatio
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
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma gain_sq (A c : ℕ) (B : ℝ) : (gain A c*B)^2 ≤ 16*B^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gain_pos A c) (gain_bound A c) 2 |>.trans (by norm_num)) (sq_nonneg _)

lemma tile_low (A s c : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (tile A (2^s) c B) M h ≤ 1000*(B^2/M)*((h:ℝ)/2^s) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (low _ _ _ _ _ _)
  push_cast
  field_simp
  nlinarith [gain_sq A c B]

lemma tile_high (A s c : ℕ) (B : ℝ) (hm : 0 < M) (hh : 0 < h) :
    E (tile A (2^s) c B) M h ≤ 1000*(B^2/M)*((2:ℝ)^s/h) := by
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
  apply le_trans (high _ _ _ _ (show 2^s ≤ 15*2^s by omega))
  push_cast
  field_simp
  nlinarith [gain_sq A c B]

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
end PulseRatio
end

noncomputable section
namespace PulseRatio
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
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

structure Layout (A : ℕ) (K : Finset ℕ) (B : ℝ) (m r : ℕ) : Prop extends Packed A K B where
  large : 64 ≤ r
  deep : 100*r ≤ m
  relation : (m:ℝ)^2 = 1000*(r:ℝ)^3
  period : 2*A = 2^m
  size : K.card ≤ r
  mass : B^2 ≤ 100*(r:ℝ)^2*((2*A:ℕ):ℝ)
  band : ∀ s ∈ K, m ≤ s+4*r ∧ s+3*r ≤ m

lemma r_cube (hr : 64 ≤ r) : (r:ℝ)^3 ≤ 2^r := by
  have hh : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  exact le_trans (pow_le_pow_right₀ hh (by decide : 3 ≤ 4)) (by
    linarith [exp_large hr,show 0 ≤ (r:ℝ)^4 by positivity])

namespace Layout
variable (H : Layout A K B m r)
include H

lemma late (h : A < 2*M) : 2^(m-2) ≤ M := by
  have hr := H.large
  have hd := H.deep
  have hh := H.period
  have hp : 2^m = 2^(m-2)*4 := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  omega

lemma mass_M (h : A < 2*M) : B^2/M ≤ 400*(r:ℝ)^2 := by
  have hm : 0 < M := by omega
  rw [div_le_iff₀ (by positivity)]
  have h' : ((2*A:ℕ):ℝ) ≤ 4*M := by exact_mod_cast (show 2*A ≤ 4*M by omega)
  linarith [H.mass,mul_le_mul_of_nonneg_left h' (sq_nonneg (r:ℝ))]

lemma cubic_mass (h : A < 2*M) : K.card*(B^2/M) ≤ 400*(r:ℝ)^3 := by
  apply le_trans (mul_le_mul (Nat.cast_le.mpr H.size) (H.mass_M h) (by positivity)
    (by positivity))
  exact le_of_eq (by ring)

lemma weight_damp (hM : A < 2*M) (hh : 0 < h)
    (hf : ∀ s ∈ K, h*2^r ≤ 2^s ∨ 2^s*2^r ≤ h) :
    E (signal A K B) M h ≤ 2400000 := by
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^r by positivity)
  linarith [H.toPacked.damp (by omega : 0 < M) hh hf,H.cubic_mass hM,r_cube H.large]

lemma log_M (hM : A < 2*M) : 12*(m:ℝ) ≤ 25*Real.log M := by
  have hr := H.large
  have hd := H.deep
  have hh : (2:ℝ)^(m-2) ≤ M := by exact_mod_cast H.late hM
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] at he
  have hm : 50 ≤ (m:ℝ) := by exact_mod_cast (show 50 ≤ m by omega)
  linarith [mul_le_mul_of_nonneg_left half_log (by linarith : 0 ≤ (m:ℝ)-2)]

end Layout
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Layout
variable (H : Layout A K B m r)
include H

lemma total_bound (h : A < 2*M) :
    (∑ i ∈ dy M, E (signal A K B) M (2^i)) ≤ 100000000*(Real.log M)^2 := by
  have hm : 0 < M := by omega
  have hs := pow_le_pow_left₀ (by positivity) (H.log_M h) 2
  linarith [H.toPacked.dy_max hm,H.cubic_mass h,H.relation,sq_nonneg (Real.log M)]

lemma single_bound (hM : A < 2*M) (hh : 1 ≤ h) (hh' : h ≤ M) :
    E (signal A K B) M h ≤ 100000000*(Real.log (2*(M:ℝ)/h))^2 := by
  have hm : 0 < M := by omega
  have hh0 : 0 < h := hh
  have hr := H.large
  have hd := H.deep
  by_cases hs : h ≤ 2^(m-2*r)
  · have hl : (2:ℝ)^r ≤ 2*(M:ℝ)/h := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (show 2^r*h ≤ 2*M by
        apply le_trans (Nat.mul_le_mul_left _ hs)
        rw [←pow_add]
        apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show r+(m-2*r) ≤ m-2 by omega))
        have := H.late hM;omega)
    linarith [cmp_log hl,H.toPacked.unif hm hh0,H.mass_M hM,sq_nonneg (r:ℝ)]
  have hl : (2:ℝ)^1 ≤ 2*(M:ℝ)/h := by
    rw [le_div_iff₀ (by positivity),pow_one]
    exact_mod_cast (Nat.mul_le_mul_left 2 hh')
  have he := cmp_log hl
  norm_num at he
  have hf : ∀ s ∈ K, h*2^r ≤ 2^s ∨ 2^s*2^r ≤ h := by
    intro s hi
    right
    rw [←pow_add]
    have := H.band _ hi
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show s+r ≤ m-2*r by omega))
    omega
  linarith [H.weight_damp hM hh0 hf]

lemma all_M (M : ℕ) (_hM : 16 ≤ M) :
    (∀ h : ℕ, 1 ≤ h → h ≤ M → E (signal A K B) M h ≤ 100000000*(Real.log (2*(M:ℝ)/h))^2) ∧
    (∑ i ∈ dy M, E (signal A K B) M (2^i)) ≤ 100000000*(Real.log M)^2 := by
  rcases le_or_gt (2*M) A with h|h
  · constructor
    · intro l _ _
      rw [H.toPacked.early h]; positivity
    simp only [H.toPacked.early h,sum_const_zero]
    positivity
  exact ⟨fun _ => H.single_bound h,H.total_bound h⟩

end Layout
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Layout
variable (H : Layout A K B m r)
include H

lemma j_large (h : A < 2*2^k)
    (hh : (Real.log ((2:ℝ)^k))^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2) : 6*r ≤ j := by
  have hM := H.log_M h
  push_cast at hM
  have hl : 0 ≤ Real.log ((2:ℝ)^k) := by
    apply Real.log_nonneg
    exact one_le_pow₀ (by norm_num)
  have hh' := hh.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
  have hj := pow_le_pow_left₀ (by positivity) hh' 3
  rw [←Real.rpow_mul_natCast hl,show (2/3:ℝ)*(↑(3:ℕ):ℝ)=(↑(2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hj
  have hs := pow_le_pow_left₀ (by positivity) hM 2
  have hc : (6*(r:ℝ))^3 ≤ (j:ℝ)^3 := by
    linarith [H.relation,show 0 ≤ (r:ℝ)^3 by positivity]
  exact_mod_cast ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hc)

lemma huge (hk : m+r ≤ k) (hh : 0 < h) :
    E (signal A K B) (2^k) h ≤ 100000000 := by
  have hm : 0 < (2:ℕ)^k := by positivity
  have hr := H.large
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hc : (r:ℝ)^2 ≤ 2^r := (pow_le_pow_right₀ hr' (by decide : 2 ≤ 3)).trans (r_cube hr)
  have hn : (2:ℝ)^r*((2*A:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ) := by
    rw [H.period]
    push_cast
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : B^2/((2^k:ℕ):ℝ) ≤ 100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [H.mass,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (2*A))]
  linarith [H.toPacked.unif hm hh]

lemma restricted (k j : ℕ) (_hk : 4 ≤ k) (hj : j < k)
    (hh : (Real.log ((2:ℝ)^k))^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2) :
    E (signal A K B) (2^k) (2^(k-j)) ≤ 100000000 := by
  rcases le_or_gt (2*2^k) A with hl|hl
  · rw [H.toPacked.early hl];norm_num
  rcases le_or_gt (m+r) k with hk'|hk'
  · exact H.huge hk' (by positivity)
  have hj' := H.j_large hl hh
  refine le_trans (H.weight_damp hl (by positivity) ?_) (by norm_num)
  intro s hs
  left
  rw [←pow_add]
  have := H.band s hs
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Layout
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma m_exp (hr : 64 ≤ r) (he : (m:ℝ)^2 = 1000*(r:ℝ)^3) : (m:ℝ)^2 ≤ 2^r := by
  have hh : 1000 ≤ 16*(r:ℝ) := by
    have : 64 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (r:ℝ)^3 by positivity),exp_large hr]

lemma logN (hN : N = 2^m) (hm : 1 ≤ m) : 0 < Real.log N ∧ Real.log N ≤ m := by
  rw [hN,Nat.cast_pow,Real.log_pow]
  push_cast
  have h : 0 < Real.log 2 := by linarith [half_log]
  have hm' : 0 < m := hm
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])⟩

lemma Layout.mem (H : Layout A K B m r) (hs : s ∈ K) : s+9 ∈ index (2*A) := by
  have hr := H.large
  have hd := H.deep
  have he := m_exp hr H.relation
  have hb := H.band _ hs
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨h0,h1⟩ := logN H.period (by omega)
  refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,?_⟩
  · rw [H.period]
    exact lt_of_le_of_lt (by omega : s+9 ≤ m) (Nat.lt_two_pow_self)
  · rw [H.period,show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : r ≤ s+9))
    nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h0.le h1 2).trans he)
    (by positivity))
  rw [H.period,←pow_add]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma frac_log (hN : N = 2^m) (hm : 1 ≤ m) (he : m=(100*q)^3) (k : ℕ) :
    (Real.log N)^((k:ℝ)/3) ≤ (100*(q:ℝ))^k := by
  obtain ⟨h0,h1⟩ := logN hN hm
  rw [he] at h1
  push_cast at h1
  apply le_trans (Real.rpow_le_rpow h0.le h1 (by positivity : 0 ≤ (k:ℝ)/3))
  rw [←Real.rpow_natCast_mul (by positivity),show (↑(3:ℕ):ℝ)*((k:ℝ)/3)=(k:ℝ) by push_cast;ring,
    Real.rpow_natCast]
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def chosen (q m r : ℕ) := (range (q^2)).image fun k => m-4*r+4*k

lemma chosen_card (q m r : ℕ) : (chosen q m r).card = q^2 := by
  unfold chosen
  rw [card_image_of_injective,card_range]
  intro x y h
  simp only at h
  omega

lemma parameters (hq : 64 ≤ q) (hm : m=(100*q)^3) (hr : r=1000*q^2) :
    64 ≤ r ∧ 100*r ≤ m ∧ (m:ℝ)^2=1000*(r:ℝ)^3 := by
  have h2 : 64^2 ≤ q^2 := Nat.pow_le_pow_left hq 2
  have h3 : q^2 ≤ q^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨by omega,?_,?_⟩
  · rw [hm,mul_pow]
    omega
  rw [hm,hr]
  push_cast
  ring

lemma lay (hq : 64 ≤ q) (hm : m=(100*q)^3) (hr : r=1000*q^2)
    (hN : 2*A=2^m) (h0 : 0 ≤ B)
    (he : B^2=(2/3)*(Real.log (2*A:ℕ))^(4/3:ℝ)*((2*A:ℕ):ℝ)) :
    Layout A (chosen q m r) B m r := by
  obtain ⟨h1,h2,h3⟩ := parameters hq hm hr
  have hb (s : ℕ) (hs : s ∈ chosen q m r) : m ≤ s+4*r ∧ s+3*r ≤ m := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    have := mem_range.mp hk;omega
  have hc : B^2 ≤ 100*(r:ℝ)^2*((2*A:ℕ):ℝ) := by
    have hh := frac_log hN (by omega) hm 4
    rw [Nat.cast_ofNat] at hh
    rw [he,hr]
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast at hh
    linarith [show 0 ≤ (q:ℝ)^4 by positivity]
  refine ⟨⟨h0,?_,?_,?_⟩,h1,h2,h3,hN,by rw [chosen_card];omega,hc,hb⟩
  · intro s hs
    have hh := hb _ hs
    have hd : 1600*(r:ℝ)^2 ≤ 2^r := by
      have hl : 64 ≤ (r:ℝ) := by exact_mod_cast h1
      have hg : 1600 ≤ 1000*(r:ℝ) := by linarith
      linarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (r:ℝ)),m_exp h1 h3]
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans (b:=(2:ℝ)^r*((2*A:ℕ):ℝ))
    · linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (2*A))]
    rw [hN]
    push_cast
    rw [←pow_add,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro s hs
    have hh := hb _ hs
    have hi : (2:ℕ)^(11+s) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add,←hN] at hi;omega
  intro s hs i hi h
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  rw [show (16:ℕ)=2^4 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end PulseRatio
end


noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Packed
variable (P : Packed A K B)
include P

lemma possible (hn : conv (signal A K B) (2*A) (2^i) ≠ 0) :
    ∃ s ∈ K, i=s+8 ∨ i=s+9 := by
  by_contra! h
  apply hn
  apply sum_eq_zero
  intro x _
  by_contra hx
  obtain ⟨s,hs,hh⟩ := P.found hx
  have := h s hs;omega

lemma active (hh : 2^i ≤ A) (hn : mirror (signal A K B) (2*A) i ≠ 0) :
    ∃ s ∈ K, i=s+7 ∨ i=s+8 ∨ i=s+9 := by
  by_cases h : conv (signal A K B) (2*A) (2^(i+1)) = 0
  · have hh' : conv (signal A K B) (2*A) (2^i) ≠ 0 := by
      intro he
      apply hn
      rw [P.mirror_formula hh,mul_comm 2 (2^i),←pow_succ,h,he]
      simp
    obtain ⟨s,hs,h'⟩ := P.possible hh'
    exact ⟨s,hs,.inr h'⟩
  obtain ⟨s,hs,h'⟩ := P.possibilities h
  exact ⟨s,hs,by omega⟩

lemma lower_mirror (hh : 2^i ≤ A) (ha : 0 < A)
    (he : factor A*B^2 = (2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u) :
    -u ≤ mirror (signal A K B) (2*A) i := by
  rw [P.mirror_formula hh,le_div_iff₀ (by positivity)]
  have h0 := P.conv_nonneg (2*2^i)
  by_cases h : conv (signal A K B) (2*A) (2^i) = 0
  · rw [h,mul_zero,sub_zero]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) h0
  obtain ⟨s,hs,h'⟩ := P.possible h
  have hx := congrArg (fun t : ℝ => 2^s*t) he
  have hp : 0 ≤ (2:ℝ)^s*(factor A*B^2) := by have := factor_pos A; positivity
  rcases h' with h'|h' <;> subst i
  · rw [pow_add (2:ℝ) s 8]
    linarith [P.upper8 hs]
  rw [pow_add (2:ℝ) s 9]
  linarith [P.upper9 hs]

lemma core_response (hs : s ∈ K) (hi : i=s+7 ∨ i=s+8 ∨ i=s+9)
    (hx : x ∈ core A (2^s) 80) : response (signal A K B) (2^i) x = B := by
  have h1 := P.space s hs
  have h2 := (core_level center80 center80 h1 hx).1
  have h3 : prim (signal A K B) (x-2^i)=0 := by
    apply P.off
    intro j hj c hc hy
    have hz := zone hc hy
    have hi' : 2^i=128*2^s ∨ 2^i=256*2^s ∨ 2^i=512*2^s := by
      rcases hi with rfl|rfl|rfl <;> rw [pow_add,mul_comm] <;> omega
    unfold flat at h2
    rcases lt_trichotomy j s with h|h|h
    · have := P.sep j hj s hs h;omega
    · subst j
      unfold loc at hy
      rcases member hc with rfl|rfl|rfl <;> omega
    have := P.sep s hs j hj h;omega
  rw [diff,h3,sub_zero,P.level hs center80 h2,show gain A 80 = 1 by norm_num [gain],one_mul]

end Packed
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

namespace Packed
variable (P : Packed A K B)
include P

lemma energy_floor (hs : s ∈ K) (hi : i=s+7 ∨ i=s+8 ∨ i=s+9)
    (he : B^2=(2/3)*u*((2*A:ℕ):ℝ)) (hu : 0 < u) :
    u/100 ≤ E (signal A K B) (2*A) (2^i) := by
  have h1 := P.space _ hs
  have hd : 0 < (2:ℕ)^s := by positivity
  have ha : 0 < A := by omega
  rw [E,le_div_iff₀ (by positivity)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (core_sub center80 h1 hd) (fun _ _ _ => sq_nonneg _))
  have hh : (∑ x ∈ core A (2^s) 80, (response (signal A K B) (2^i) x)^2) =
      13*(2:ℝ)^s*B^2 := by
    rw [sum_congr rfl (fun x (hx : x ∈ core A (2^s) 80) =>
      congrArg (fun a => a^2) (P.core_response hs hi hx)),sum_const,core_card center80 h1,nsmul_eq_mul]
    push_cast
    rfl
  rw [hh,he,Nat.cast_pow,Nat.cast_ofNat]
  have hi' : (2:ℝ)^i ≤ 512*2^s := by
    rw [show (512:ℝ)=2^9 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp := mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ u*((2*A:ℕ):ℝ))
  linarith [show 0 < u*((2*A:ℕ):ℝ)*2^s by positivity]

lemma ratio_single (hh : 2^i ≤ A) (ha : 0 < A)
    (he : factor A*B^2 = (2/3)*(10*u)*((2*A:ℕ):ℝ))
    (hb : B^2=(2/3)*u^(4/3:ℝ)*((2*A:ℕ):ℝ)) (hu : 0 < u)
    (h0 : 0 < E (signal A K B) (2*A) (2^i)) :
    (mirror (signal A K B) (2*A) i)^2 / E (signal A K B) (2*A) (2^i) ≤
      10000*u^(2/3:ℝ) := by
  by_cases hn : mirror (signal A K B) (2*A) i = 0
  · rw [hn,zero_pow (by decide : 2 ≠ 0),zero_div]; positivity
  obtain ⟨s,hs,hi⟩ := P.active hh hn
  have hf := P.energy_floor hs hi hb (by positivity)
  have hl := P.lower_mirror hh ha he (by positivity)
  have hx := P.posmax hh ha he (by positivity)
  rw [div_le_iff₀ h0]
  apply le_trans (b:=(10*u)^2)
  · rw [sq_le_sq,abs_of_pos (by positivity : 0 < 10*u),abs_le]
    exact ⟨hl,by linarith⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by positivity))
  have hr : u^(2/3:ℝ)*u^(4/3:ℝ) = u^2 := by
    rw [←Real.rpow_add hu,show (2/3:ℝ)+4/3=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact le_of_eq (by linarith)

end Packed
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def few (K : Finset ℕ) :=
  (K.image fun s => s+7) ∪ (K.image fun s => s+8) ∪ (K.image fun s => s+9)

lemma few_card (K : Finset ℕ) : (few K).card ≤ 3*K.card := by
  unfold few
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) le_rfl)
  omega

def ratioSum (z : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ (index N).filter (fun i => 0 < E z N (2^i)), (mirror z N i)^2 / E z N (2^i)

lemma Packed.ratio_sum (P : Packed A K B) (ha : 0 < A)
    (he : factor A*B^2 = (2/3)*(10*u)*((2*A:ℕ):ℝ))
    (hb : B^2=(2/3)*u^(4/3:ℝ)*((2*A:ℕ):ℝ)) (hu : 0 < u)
    (hc : (K.card:ℝ) ≤ 2*u^((1/2:ℝ)+ε)) :
    ratioSum (signal A K B) (2*A) ≤ 100000000*u^((7/6:ℝ)+ε) := by
  let z := signal A K B
  let I := (index (2*A)).filter (fun i => 0 < E z (2*A) (2^i))
  let f := fun i => (mirror z (2*A) i)^2 / E z (2*A) (2^i)
  have hi (i : ℕ) (hh : i ∈ I) : 2^i ≤ A := by
    have := (mem_filter.mp (mem_filter.mp hh).1).2.1;omega
  have h0 : (∑ i ∈ I ∩ few K, f i) = ratioSum z (2*A) := by
    apply sum_subset inter_subset_left
    intro i hh h
    have hz : mirror z (2*A) i = 0 := by
      by_contra hn
      obtain ⟨s,hs,heq⟩ := P.active (hi _ hh) hn
      apply h
      apply mem_inter.mpr
      refine ⟨hh,?_⟩
      simp only [few,mem_union,mem_image]
      rcases heq with rfl|rfl|rfl
      · exact .inl (.inl ⟨s,hs,rfl⟩)
      · exact .inl (.inr ⟨s,hs,rfl⟩)
      exact .inr ⟨s,hs,rfl⟩
    simp [f,hz]
  change ratioSum z (2*A) ≤ _
  rw [←h0]
  apply le_trans (b:=∑ _i ∈ I ∩ few K, 10000*u^(2/3:ℝ))
  · apply sum_le_sum
    intro i h
    have h' := (mem_inter.mp h).1
    exact P.ratio_single (hi _ h') ha he hb hu (mem_filter.mp h').2
  rw [sum_const,nsmul_eq_mul]
  have hn : ((I ∩ few K).card:ℝ) ≤ 3*K.card := by
    exact_mod_cast (card_le_card (inter_subset_right (s₁:=I))).trans (few_card K)
  apply le_trans (mul_le_mul_of_nonneg_right (hn.trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))) (by positivity))
  have hr : u^((1/2:ℝ)+ε)*u^(2/3:ℝ)=u^((7/6:ℝ)+ε) := by
    rw [←Real.rpow_add hu];ring_nf
  linarith [show 0 ≤ u^((7/6:ℝ)+ε) by positivity]
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

lemma Layout.shrink (H : Layout A K B m r) {S : Finset ℕ} (h : S ⊆ K) : Layout A S B m r := by
  have P := H.toPacked
  exact ⟨⟨P.pos,fun s hs => P.bound s (h hs),fun s hs => P.space s (h hs),
    fun s hs j hj => P.sep s (h hs) j (h hj)⟩,H.large,H.deep,H.relation,H.period,
    (card_le_card h).trans H.size,H.mass,fun s hs => H.band s (h hs)⟩

lemma Layout.trim (H : Layout A K B m r) (hε : 0 < ε) (hε' : ε < 1/6)
    (hL : 1 ≤ u) (hK : u^(2/3:ℝ) ≤ 10000*K.card) :
    ∃ S : Finset ℕ, Layout A S B m r ∧
      (1/10000)*u^((1/2:ℝ)+ε) ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ 2*u^((1/2:ℝ)+ε) := by
  have hl : 1 ≤ u^((1/2:ℝ)+ε) := Real.one_le_rpow hL (by linarith)
  have hu : u^((1/2:ℝ)+ε) ≤ u^(2/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  let b := (1/10000)*u^((1/2:ℝ)+ε)
  have hh : ⌈b⌉₊ ≤ K.card := Nat.ceil_le.mpr (by unfold b;linarith)
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq hh
  refine ⟨S,H.shrink hs,?_⟩
  rw [he]
  refine ⟨Nat.le_ceil b,?_⟩
  have hb := Nat.ceil_lt_add_one (show 0 ≤ b by unfold b;linarith)
  unfold b at *
  linarith

lemma Layout.biglog (H : Layout A K B m r) : 1000 ≤ Real.log (2*A:ℕ) := by
  have h1 := H.large
  have h2 := H.deep
  have hm : 2000 ≤ (m:ℝ) := by exact_mod_cast (show 2000 ≤ m by omega)
  rw [H.period,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg (α:=ℝ) m)]

lemma factor_exact (hl : 1000 ≤ u) : 10*u ≤ u^(4/3:ℝ) := by
  have hu : 0 < u := by linarith
  have ht : 10 ≤ u^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [←Real.rpow_mul_natCast hu.le,show (1/3:ℝ)*(↑(3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    norm_num;exact hl
  rw [show (4/3:ℝ)=1/3+1 by norm_num,Real.rpow_add hu,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right ht hu.le

lemma factor_eq (hl : 1000 ≤ Real.log (2*A:ℕ))
    (hb : B^2 = (2/3)*(Real.log (2*A:ℕ))^(4/3:ℝ)*((2*A:ℕ):ℝ)) :
    factor A*B^2 = (2/3)*(10*Real.log (2*A:ℕ))*((2*A:ℕ):ℝ) := by
  have hp : 0 < Real.log (2*A:ℕ) := by linarith
  rw [factor,min_eq_right ((div_le_one (by positivity)).mpr (factor_exact hl)),
    max_eq_right (by positivity),hb]
  field_simp
end PulseRatio
end

noncomputable section
namespace PulseRatio
open Finset WindowGap MirrorPulse
open scoped Classical
variable {m n j a d h D N M A w v r s q k i c e x y : ℕ} {ε β t u B C : ℝ} {K : Finset ℕ} {z : ℕ → ℝ}

def target (ε : ℝ) (N : ℕ) := ∃ z : ℕ → ℝ,
    (∀ n, |z n| ≤ 1 ∧ (4*n < N ∨ 3*N < 4*n → z n = 0)) ∧
    (∑ n ∈ Icc 1 N, z n) = 0 ∧
    (∀ M : ℕ, 16 ≤ M →
      (∀ h : ℕ, 1 ≤ h → h ≤ M → E z M h ≤ 100000000*(Real.log (2*(M:ℝ)/h))^2) ∧
      (∑ i ∈ dy M, E z M (2^i)) ≤ 100000000*(Real.log M)^2) ∧
    (∀ k j : ℕ, 4 ≤ k → j < k →
      (Real.log ((2:ℝ)^k))^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2 → E z (2^k) (2^(k-j)) ≤ 100000000) ∧
    ratioSum z N ≤ 100000000*(Real.log N)^((7/6:ℝ)+ε) ∧
    ∀ t : ℝ, 2*Real.log N ≤ t → t ≤ 5*Real.log N/2 →
      bias z N t ≤ -(1/10000)*(Real.log N)^((1/2:ℝ)+ε)

lemma final_build (hε : 0 < ε) (hε' : ε < 1/6) (hq : 64 ≤ q) (hm : m=(100*q)^3) (hr : r=1000*q^2)
    (hN : 2*A=2^m) : target ε (2*A) := by
  obtain ⟨h1,h2,_⟩ := parameters hq hm hr
  have ha : 0 < A := by
    have : 0 < (2:ℕ)^m := by positivity
    omega
  have hl := (logN hN (by omega)).1
  let u := (Real.log (2*A:ℕ))^(4/3:ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hl _
  let B := Real.sqrt ((2/3)*u*((2*A:ℕ):ℝ))
  have he : B^2 = (2/3)*u*((2*A:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have H := lay hq hm hr hN (Real.sqrt_nonneg _) he
  have hh := frac_log hN (by omega) hm 2
  rw [Nat.cast_ofNat] at hh
  have hl' := H.biglog
  obtain ⟨S,G,hS,hS'⟩ := H.trim hε hε' (show 1 ≤ Real.log (2*A:ℕ) by linarith)
    (by rw [chosen_card,Nat.cast_pow];linarith)
  have hf := factor_eq hl' he
  refine ⟨signal A S B,G.toPacked.support,G.toPacked.total,G.all_M,G.restricted,
    G.toPacked.ratio_sum ha hf he hl hS',?_⟩
  intro t ht ht'
  apply le_trans (G.toPacked.negative ha hf (by positivity) (fun _ hs => G.mem hs)
    (t:=t) (by linarith) (by linarith))
  linarith

lemma exists_build (hε : 0 < ε) (hε' : ε < 1/6) (X : ℕ) : ∃ m : ℕ, 4 ≤ m ∧ X ≤ 2^m ∧ target ε (2^m) := by
  let q := max X 64
  let r := 1000*q^2
  let m := (100*q)^3
  have hq : 64 ≤ q := le_max_right _ _
  have hx : X ≤ q := le_max_left _ _
  obtain ⟨hr,hm,_⟩ := parameters hq (show m=(100*q)^3 from rfl) (show r=1000*q^2 from rfl)
  have hh : q^1 ≤ q^2 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at hh
  have hx' : X ≤ m := by unfold r at hm;omega
  refine ⟨m,by omega,hx'.trans (Nat.lt_two_pow_self.le),?_⟩
  have ha : 2*2^(m-1)=2^m := by rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega)]
  exact ha ▸ final_build hε hε' hq rfl (show r=1000*q^2 from rfl) ha
end PulseRatio
end


theorem Conjectures.TriangleLogSaving.Wp07 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ε < 1/6 →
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
(∀ k j : ℕ, 4 ≤ k → j < k →
 (Real.log ((2:ℝ)^k))^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2 → E (2^k) (2^(k-j)) ≤ C) ∧
let diff := fun t : ℝ =>
 ((I.filter fun i => t < a i).card:ℝ) - ((I.filter fun i => a i < -t).card:ℝ)
(∑ i ∈ I.filter (fun i => 0 < E N (2^i)), (a i)^2 / E N (2^i)) ≤ C*L^((7/6:ℝ)+ε) ∧
∀ t : ℝ, 2*L ≤ t → t ≤ 5*L/2 → diff t ≤ -c*L^((1/2:ℝ)+ε)) := by
  intro ε hε hε'
  refine ⟨1/10000,100000000,by norm_num,by norm_num,?_⟩
  exact PulseRatio.exists_build hε hε'

