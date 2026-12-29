import Conjectures.Collatz.InverseUniformGrowth.G029
import Conjectures.Collatz.InverseUniformGrowth.G035
section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Bridge
open MathFind.Raw (Counts group view width representative representative_mem fits)
open Ternary.Cover Finset Real
open scoped Classical

def Geometry (B E : ℕ) (κ ε ζ U : ℝ) : Prop :=
  ∀ {m d k : ℕ} (s : Table m) (H : ℕ) (e : Counts) (work : ℝ), Board d B k s →
    fits d (bundle s++e) → 0 ≤ work →
    MathFind.Raw.mass (aux d) s ≤ U*work →
    MathFind.Raw.mass (light d E) s ≤ ε*ζ/4*work →
    ζ*work ≤ bill d H κ s → ζ/2*work ≤ view d H ε (bundle s++e)

variable {B E P : ℕ} {κ ε ζ U C : ℝ}

theorem geometry (hk : 0 ≤ κ) (hε : 0 < ε) (hζ : 0 < ζ) (hU : 0 < U)
    (hs : Screen B (8*U/ζ) κ P C) (hf : far E P C (ε*ζ/(16*U))) :
    Geometry B E κ ε ζ U := by
  intro m d k s H e work hb hfit hw hu hl hbill
  have hm : 2*MathFind.Raw.mass (aux d) s ≤ (8*U/ζ)*(ζ/4*work) := by
    rw [show 8*U/ζ*(ζ/4*work) = 2*(U*work) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have he : 0 ≤ ε*ζ/(16*U) := by positivity
  obtain ⟨xs,hlegal,harea,hprice⟩ := hs.plan hk hb H (representative_mem hfit) hf he
    (by positivity : 0 ≤ ζ/4*work) hm
  have ha : ζ/2*work ≤ (covered xs:ℝ) := by linarith only [hbill,harea]
  have hp : price logSegment logGap 0 xs ≤ ε*covered xs := by
    have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he)
    rw [show 4*(ε*ζ/(16*U))*(U*work) = ε*ζ/4*work by field_simp; ring] at h₁
    linarith only [hprice,h₁,hl,mul_le_mul_of_nonneg_left ha hε.le]
  have hi := le_best (ok:=bad d (representative d (bundle s++e))) (seg:=logSegment)
    (gap:=logGap) (ε:=ε) (H:=H) (xs:=xs) (a:=0) (b:=width d (bundle s++e)) ⟨hlegal,hp⟩
  exact ha.trans (Nat.cast_le.mpr hi)

theorem geometry_exists (B L : ℕ) (J : ℝ) (hk : 0 ≤ κ)
    (hε : 0 < ε) (hζ : 0 < ζ) (hU : 0 < U) :
    ∃ G : ℕ, 2*L+1 ≤ G ∧ enough J (2^G) ∧ Geometry B (2^G) κ ε ζ U := by
  obtain ⟨P,_,C,hC,hs⟩ := screen_exists B (by positivity : 0 < 8*U/ζ) hk
  obtain ⟨G,hl,he,hf⟩ := choose_far (P:=P) hC (by positivity : 0 < ε*ζ/(16*U)) J L
  exact ⟨G,hl,he,geometry hk hε hζ hU hs hf⟩

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Raw
open MathFind.Collision (Ring3)
open Real
open scoped Classical

def target (d : ℕ) (η : ℝ) := η/(4*scale d)

def limit (d H : ℕ) (ε η : ℝ) :=
  min 1 (min (η/(4*tariff d H)) (ε*target d η/4))

def amount (B : ℕ) : ℝ := 2+B

def stage (m d H B k : ℕ) (J : ℝ) : Class m :=
  cat d (grammar m d H B k J) (terminal m d)

structure OptionAt (d B k E : ℕ) (J K ε η : ℝ) : Prop where
  rules : Rules d B k K J
  high : enough J E
  geometry : Geometry B E (joint B J) ε (target d η) (amount B)

structure Ready (d H B E k : ℕ) (ε η work : ℝ) {m : ℕ}
    (s : Table m) (v w : Ring3 m) (e : Counts) : Prop where
  linked : Linked d B k v s w
  last : Last d w e
  rank : MathFind.Scan.rank s ≤ m
  positive : 0 ≤ work
  fees : mass Frame.fee s ≤ η/4*work
  logs : mass (light d E) s ≤ limit d H ε η*work
  pulse : mass (aux d) s ≤ amount B*work

variable {m d H k k₀ B E : ℕ} {J K ε η work : ℝ} {s : Table m}
  {v w : Ring3 m} {e : Counts}

theorem target_pos (d : ℕ) (hη : 0 < η) : 0 < target d η :=
  div_pos hη (mul_pos (by norm_num) (scale_pos d))

theorem tariff_pos (d H : ℕ) : 0 < tariff d H := lt_of_lt_of_le (by norm_num) (tariff_ge ..)

theorem limit_pos (d H : ℕ) (hε : 0 < ε) (hη : 0 < η) : 0 < limit d H ε η :=
  lt_min zero_lt_one (lt_min (div_pos hη (mul_pos (by norm_num) (tariff_pos ..)))
    (div_pos (mul_pos hε (target_pos _ hη)) (by norm_num)))

theorem base_eq (d H E : ℕ) (s : Table m) :
    mass (base d H E) s = mass Frame.fee s + tariff d H * mass (light d E) s := by
  induction s with
  | nil => simp
  | cons a s ih => rw [mass_cons,mass_cons,mass_cons,base,ih]; ring

theorem Ready.base_le (h : Ready d H B E k ε η work s v w e) :
    mass (base d H E) s ≤ η/2*work := by
  have ht := tariff_pos d H
  have hl : limit d H ε η ≤ η/(4*tariff d H) := (min_le_right ..).trans (min_le_left ..)
  have he := mul_le_mul_of_nonneg_left
    (h.logs.trans (mul_le_mul_of_nonneg_right hl h.positive)) ht.le
  rw [← mul_assoc (tariff d H),show tariff d H * (η/(4*tariff d H)) = η/4 by field_simp] at he
  rw [base_eq]
  linarith only [h.fees,he]

theorem OptionAt.recover (h : OptionAt d B k E J K ε η) (hη : 0 < η)
    (hr : Ready d H B E k ε η work s v w e)
    (hl : view d H ε (bundle s++e) < target d η/2 * work) :
    ∃ z, stage m d H B k J (bundle s++e) v z ∧ z ≤ η * work := by
  have hc : limit d H ε η ≤ ε*target d η/4 := (min_le_right ..).trans (min_le_right ..)
  have hf : fits d (bundle s++e) := fits_add.mpr ⟨hr.linked.fit,hr.last.fit⟩
  have ht : bill d H (joint B J) s < target d η*work := by
    apply lt_of_not_ge
    intro hn
    exact (not_le.mpr hl) (h.geometry s H e work ⟨hr.linked.all⟩ hf hr.positive hr.pulse
      (hr.logs.trans (mul_le_mul_of_nonneg_right hc hr.positive)) hn)
  obtain ⟨x,hx,he⟩ := exists_lt_of_csInf_lt (bill_nonempty ..) ht
  obtain ⟨z,hz,hz'⟩ := Route.recover hx h.rules h.high hr.linked hr.rank
  have hu : terminal m d e w 0 := ⟨hr.last.fit,hr.last.openRun,hr.last.ending,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)⟩
  refine ⟨z,⟨bundle s,e,z,0,rfl,(add_zero _).symm,hz,by rw [hr.linked.exit]; exact hu⟩,?_⟩
  have h₁ := scale_pos d
  have h₂ := mul_le_mul_of_nonneg_left he.le h₁.le
  rw [← mul_assoc (scale d),target,show scale d * (η/(4*scale d)) = η/4 by field_simp] at h₂
  linarith only [hz',hr.base_le,h₂,mul_nonneg hη.le hr.positive]

theorem OptionAt.bound (h : OptionAt d B k E J K ε η)
    (hd : 1024 ≤ d) (m H : ℕ) :
    Bound d power (stage m d H B k J) (K*2*2^d) := by
  have ht : Bound d power (terminal m d) (2^d) := by
    simpa using (terminal_bound hd m).transport le_rfl power_pos.le (t:=0)
      (Q:=terminal m d) (fun _ _ z hh => ⟨z,hh,by simp⟩)
  exact (h.rules.grammar_bound m H).append ht

theorem option_exists (hd : Settings d k₀) (hb : d+4 ≤ B) (hk : k₀ ≤ k)
    (hε : 0 < ε) (hη : 0 < η) (L : ℕ) :
    ∃ (G : ℕ) (J K : ℝ), 2*L+1 ≤ G ∧ OptionAt d B k (2^G) J K ε η := by
  obtain ⟨K,J,hr⟩ := rules_exist hd hb hk
  obtain ⟨G,hl,he,hg⟩ := geometry_exists B L J hr.joint_nonneg hε (target_pos d hη)
    (by unfold amount; positivity : 0 < amount B)
  exact ⟨G,J,K,hl,hr,he,hg⟩

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Real
open scoped Classical

def capacity (L : ℕ) := (2:ℕ)^L*2^L
def bulk (d L : ℕ) := capacity L*d
def fixed (L : ℕ) := 6*(L:ℝ)

structure Sized (d k : ℕ) (ν : ℝ) (L : ℕ) : Prop where
  pos : 1 ≤ L
  wide : d ≤ L
  eligible : 64*2^k ≤ L
  large : 8*(d+4) ≤ 2^L
  cheap : fixed L ≤ (ν/4)*2^L

variable {d k L n : ℕ} {ν : ℝ}

theorem capacity_pos (L : ℕ) : 0 < capacity L := by unfold capacity; positivity
theorem fixed_nonneg (L : ℕ) : 0 ≤ fixed L := by unfold fixed; positivity

theorem square_le_exp (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith only [ih,h]

theorem sized_exists (d k : ℕ) (hν : 0 < ν) :
    ∃ L₀, ∀ L ≥ L₀, Sized d k ν L := by
  obtain ⟨n,hn⟩ := exists_nat_ge (24/ν)
  refine ⟨n+64*2^k+8*(d+4),?_⟩
  intro L hL
  have hp : L < 2^L := Nat.lt_two_pow_self
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  have ht := (div_le_iff₀ hν).mp (hn.trans
    (Nat.cast_le.mpr (show n ≤ L by omega)))
  have hu : (L:ℝ)^2 ≤ 2^L := by exact_mod_cast square_le_exp (show 4 ≤ L by omega)
  unfold fixed
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left hu hν.le]

theorem Sized.threshold (h : Sized d k ν L) :
    MathFind.Raw.threshold k ≤ 2^L := pow_le_pow_right₀ (by decide) h.eligible

theorem Sized.big (h : Sized d k ν L) (hd : 0 < d) : d+4 ≤ bulk d L := by
  have he := h.large
  have ht : 2^L ≤ capacity L :=
    Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^L)
  exact (show d+4 ≤ capacity L by omega).trans (Nat.le_mul_of_pos_right _ hd)

theorem Sized.age (h : Sized d k ν L) : MathFind.Raw.age (bulk d L) ≤ fixed L := by
  have ht : d ≤ 2^L := h.wide.trans Nat.lt_two_pow_self.le
  have hu : bulk d L ≤ 2^(L+L+L) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_left _ ht
  have hh : 1+(bulk d L:ℝ) ≤ 2^(L+L+L+1) := by
    have he : 1 ≤ 2^(L+L+L) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show 1+bulk d L ≤ 2^(L+L+L+1) by rw [pow_succ]; omega)
  have he := log_le_log (by positivity) hh
  rw [log_pow,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one] at he
  have hp : (1:ℝ) ≤ L := by exact_mod_cast h.pos
  unfold MathFind.Raw.age fixed
  linarith only [he,hp,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) (show 0 ≤ (L:ℝ)+L+L+1 by positivity)]

theorem Sized.bill (h : Sized d k ν L) :
    fixed L / (capacity L:ℝ) * 2^L ≤ ν/4 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast capacity_pos L),capacity,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.cheap (by positivity)

end MathFind.Group
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Finset Real
open scoped Classical

def levels (L₀ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => L₀
  | i+1 => G (levels L₀ G i)

def residual (L t : ℕ) : ℝ := if 2^L < t then fixed L else 0
def mid (L G t : ℕ) : ℝ := if 2^L < t ∧ t ≤ 2^G then age t else 0

def load {m : ℕ} (L G : ℕ) (a : Segment m) :=
  residual L a.b.t + mid L G a.b.t

structure Ladder (l : ℕ → ℕ) : Prop where
  grow : ∀ i, 2*l i+1 ≤ l (i+1)

variable {m n L G t : ℕ} {l : ℕ → ℕ}

theorem residual_nonneg (L t : ℕ) : 0 ≤ residual L t := by
  unfold residual; split
  · exact fixed_nonneg _
  exact le_rfl

theorem mid_nonneg (L G t : ℕ) : 0 ≤ mid L G t := by
  unfold mid; split
  · exact (age_pos _).le
  exact le_rfl

theorem load_nonneg (L G : ℕ) (a : Segment m) : 0 ≤ load L G a := by
  exact add_nonneg (residual_nonneg ..) (mid_nonneg ..)

theorem long_credit (ht : 2^L < t) : fixed L ≤ 12*age t := by
  have hh := log_le_log (by positivity : (0:ℝ)<2^L)
    (show (2:ℝ)^L ≤ 1+t by exact_mod_cast (show 2^L ≤ 1+t by omega))
  rw [log_pow] at hh
  unfold fixed age
  linarith only [hh,mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg L)]

theorem Ladder.mono (h : Ladder l) : Monotone l := by
  apply monotone_nat_of_le_succ
  intro i
  have := h.grow i
  omega

theorem Ladder.fees (h : Ladder l) (n : ℕ) :
    ∑ i ∈ range n, fixed (l i) ≤ fixed (l n) := by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact fixed_nonneg _
  | succ n ih =>
    rw [sum_range_succ]
    have hg : 2*(l n:ℝ)+1 ≤ l (n+1) := by exact_mod_cast h.grow n
    unfold fixed at *
    linarith only [ih,hg]

theorem Ladder.residual_sum (h : Ladder l) (t n : ℕ) :
    ∑ i ∈ range n, residual (l i) t ≤ 24*age t := by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact mul_nonneg (by norm_num) (age_pos _).le
  | succ n ih =>
    rw [sum_range_succ]
    by_cases ht : 2^(l n) < t
    · have he : ∑ i ∈ range n, residual (l i) t ≤ fixed (l n) := by
        refine le_trans (sum_le_sum (fun i _ => ?_)) (h.fees n)
        unfold residual
        split
        · exact le_rfl
        exact fixed_nonneg _
      have hh : residual (l n) t = fixed (l n) := ite_eq_left ht
      rw [hh]
      linarith only [he,long_credit ht]
    · rw [show residual (l n) t = 0 from ite_eq_right ht,add_zero]; exact ih

theorem Ladder.mid_sum (h : Ladder l) (t n : ℕ) :
    ∑ i ∈ range n, mid (l i) (l (i+1)) t ≤ age t := by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact (age_pos _).le
  | succ n ih =>
    rw [sum_range_succ]
    by_cases ht : 2^(l n)<t ∧ t≤2^(l (n+1))
    · have he (i) (hi : i ∈ range n) : mid (l i) (l (i+1)) t = 0 := by
        have hg := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
          (h.mono (show i+1 ≤ n from mem_range.mp hi))
        exact ite_eq_right (fun hh => (not_le.mpr ht.1) (hh.2.trans hg))
      rw [sum_eq_zero he,zero_add,mid,ite_eq_left ht]
    · rw [show mid (l n) (l (n+1)) t = 0 from ite_eq_right ht,add_zero]; exact ih

theorem Ladder.total (h : Ladder l) (s : Trail m) (n : ℕ) :
    ∑ i ∈ range n, mass (load (l i) (l (i+1))) s ≤ 25*fuel s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [mass_cons,sum_add_distrib,fuel_step]
    have h₁ : ∑ i ∈ range n, load (l i) (l (i+1)) a ≤ 25*toll a.b := by
      unfold load
      rw [sum_add_distrib]
      linarith only [h.mid_sum a.b.t n,h.residual_sum a.b.t n,toll_age a.b]
    linarith only [h₁,ih]

end MathFind.Group
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Finset Real
open scoped Classical

structure Menu (d k : ℕ) (ε η ν : ℝ) (N : ℕ) (l : ℕ → ℕ) (J K : ℕ → ℝ) : Prop where
  ladder : Ladder l
  many : 100 ≤ N * ν
  wide : ∀ i, Sized d k ν (l i)
  options : ∀ i, OptionAt d (bulk d (l i)) k (2^l (i+1)) (J i) (K i) ε η

variable {m d H k k₀ N : ℕ} {ε η ν : ℝ} {l : ℕ → ℕ} {J K : ℕ → ℝ}

theorem menu_exists (hd : Settings d k₀) (hk : k₀ ≤ k) (hε : 0 < ε) (hη : 0 < η)
    (hν : 0 < ν) : ∃ N l J K, Menu d k ε η ν N l J K := by
  obtain ⟨L₀,hL⟩ := sized_exists d k hν
  obtain ⟨N,hN⟩ := exists_nat_ge (100/ν)
  have hx (L : ℕ) (hl : L₀ ≤ L) := option_exists hd ((hL L hl).big hd.pos) hk hε hη L
  choose! g p q hg using hx
  let l := levels L₀ g
  have hl (i : ℕ) : L₀ ≤ l i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change L₀ ≤ g (l i)
      have hh := (hg _ ih).1
      omega
  refine ⟨N,l,fun i => p (l i),fun i => q (l i),⟨?_⟩,(div_le_iff₀ hν).mp hN,?_,?_⟩
  · exact fun i => (hg _ (hl i)).1
  · exact fun i => hL _ (hl i)
  · exact fun i => (hg _ (hl i)).2

theorem Menu.npos (h : Menu d k ε η ν N l J K) : 0 < N := by
  by_contra! he
  have hh := h.many
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at hh
  norm_num at hh

theorem Menu.pick (h : Menu d k ε η ν N l J K) (s : Trail m) :
    ∃ i : Fin N, mass (load (l i) (l (i.val+1))) s ≤ ν/4 * fuel s := by
  by_contra! hn
  have ht (i) (hi : i ∈ range N) : ν/4 * fuel s < mass (load (l i) (l (i+1))) s :=
    hn ⟨i,mem_range.mp hi⟩
  have hh := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr h.npos.ne') ht
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh,h.ladder.total s N,mul_le_mul_of_nonneg_right h.many (fuel_nonneg s)]

theorem Menu.fixed_le (h : Menu d k ε η ν N l J K) (i : Fin N) :
    fixed (l i) ≤ fixed (l N) :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.ladder.mono i.isLt.le)) (by norm_num)

end MathFind.Group
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Real
open MathFind.Collision (Ring3)
open scoped Classical

variable {m d k L E B : ℕ} {ν : ℝ} {s : Table m} {c e : Counts} {v : Ring3 m}

def longAge (d : ℕ) (a : Frame m) := if a.long then age (span d a) else 0

def short (c : Counts) (v : Ring3 m) : Frame m := ⟨c,v,false,0⟩

def unitCost (L : ℕ) := fixed L / (capacity L:ℝ)

structure Chunks (d k L E : ℕ) (c : Counts) (v : Ring3 m) (s : Table m) : Prop where
  stream : Linked d (bulk d L) k v s (post d c v)
  letters : bundle s = c
  fees : mass Frame.fee s = 0
  longs : mass (longAge d) s = 0
  lights : mass (light d E) s ≤ fixed L + unitCost L*c.length

theorem unitCost_nonneg (L : ℕ) : 0 ≤ unitCost L :=
  div_nonneg (fixed_nonneg _) (Nat.cast_nonneg _)

theorem short_proper (hd : 0 < d) (hc : fits d c) (hn : 0 < c.length)
    (hw : c.length ≤ capacity L) (v : Ring3 m) (k : ℕ) :
    Proper d (bulk d L) k (short c v) :=
  ⟨hc,Nat.mul_pos hn hd,le_rfl,fun _ => Nat.mul_le_mul_right d hw,fun h => nomatch h⟩

theorem short_light (h : Sized d k ν L) (hw : c.length ≤ capacity L)
    (v : Ring3 m) (E : ℕ) :
    light d E (short c v) ≤ fixed L := by
  have he : ¬extreme d E (short c v) := by simp [extreme,short]
  rw [light,ite_eq_right he]
  exact (age_mono (Nat.mul_le_mul_right d hw)).trans h.age

theorem Chunks.prepend (h : Sized d k ν L) (hd : 0 < d) (hc : fits d c)
    (hw : c.length = capacity L) (he : Chunks d k L E e (post d c v) s) :
    Chunks d k L E (c++e) v (short c v::s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [post_add]
    exact .cons (short_proper hd hc (hw.symm ▸ capacity_pos _) hw.le v k) he.stream
  · rw [bundle_cons,he.letters]; rfl
  · simp [short,he.fees]
  · simp [short,longAge,he.longs]
  · rw [mass_cons,List.length_append,hw,Nat.cast_add,mul_add]
    have hu : unitCost L * (capacity L:ℝ) = fixed L :=
      div_mul_cancel₀ _ (by exact_mod_cast (capacity_pos L).ne')
    linarith only [he.lights,short_light h hw.le v E,hu]

theorem chunks_exist (h : Sized d k ν L) (hd : 0 < d) (E : ℕ)
    {c : Counts} (hc : fits d c) (v : Ring3 m) :
    ∃ s, Chunks d k L E c v s := by
  by_cases he : c = []
  · subst c
    exact ⟨[],⟨by rw [post_nil]; exact .nil _,rfl,rfl,rfl,by simpa using fixed_nonneg L⟩⟩
  by_cases hw : c.length ≤ capacity L
  · refine ⟨[short c v],.cons (short_proper hd hc (List.length_pos_iff.mpr he) hw v k)
      (.nil _),by simp [short],by simp [short],by simp [short,longAge],?_⟩
    rw [mass_cons,mass_nil,add_zero]
    exact le_add_of_le_of_nonneg (short_light h hw ..)
      (mul_nonneg (unitCost_nonneg _) (Nat.cast_nonneg _))
  let p := c.take (capacity L)
  let q := c.drop (capacity L)
  have hp : p.length = capacity L := by simp [p,min_eq_left (le_of_not_ge hw)]
  have hs : p++q=c := List.take_append_drop ..
  obtain ⟨hp',hq⟩ := fits_add.mp (show fits d (p++q) from hs.symm ▸ hc)
  obtain ⟨s,he⟩ := chunks_exist h hd E hq (post d p v)
  exact ⟨_,hs ▸ Chunks.prepend h hd hp' hp he⟩
termination_by c.length
decreasing_by
  rw [List.length_drop]
  have := capacity_pos L
  omega

end MathFind.Group
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Real
open MathFind.Collision (Ring3)
open scoped Classical

variable {m d k L G : ℕ} {ν : ℝ} {s p : Trail m} {a : Segment m}
  {v w : Ring3 m} {l : List Step} {y : ℝ}

def grand (L : ℕ) (a : Segment m) := regular a.b ∧ 2^L < a.b.t

def retain (a : Segment m) : Frame m := ⟨a.c,a.v,true,a.fee⟩

theorem trace_cut (h : Trace d l v (p++s) w) :
    ∃ u j, Trace d l v p u ∧ j = revs p++l ∧ Trace d j u s w := by
  induction p generalizing v l with
  | nil => exact ⟨v,l,.nil _ _,rfl,h⟩
  | cons a p ih =>
    cases h with
    | cons ha he ht =>
      obtain ⟨u,j,hu,rfl,hj⟩ := ih ht
      exact ⟨u,_,.cons ha he hu,rfl,by simpa using hj⟩

theorem trace_head (h : Trace d l v (a::s) w) :
    v = a.v ∧ Checked d a ∧ a.fee = rowFee (Lit a.b l) a.b.t ∧
    Trace d (a.b::l) (a.exit d) s w := by
  cases h with
  | cons ha he ht => exact ⟨rfl,ha,he,ht⟩

theorem grand_eligible (h : Sized d k ν L) (ha : grand L a) : Eligible k a.b :=
  eligible_iff.mpr (h.threshold.trans ha.2.le)

theorem retain_proper (h : Sized d k ν L) (hg : grand L a)
    (ha : Checked d a) (hf : a.fee = rowFee (Lit a.b l) a.b.t)
    (ht : Tape d (scaled d a.v) l y) :
    Proper d (bulk d L) k (retain a) := by
  have hs : 8*(d+4) ≤ a.b.t := h.large.trans hg.2.le
  have he : a.b.t = span d (retain a) := ha.time
  refine ⟨ha.fit,by omega,by change 0 ≤ a.fee; rw [hf]; exact rowFee_nonneg ..,
    (by simp [retain]),ha'⟩
where
  ha' : (retain a).long = true → Large d k (retain a) := by
    intro _
    have hs : 8*(d+4) ≤ a.b.t := h.large.trans hg.2.le
    have he : a.b.t = span d (retain a) := ha.time
    have hr : a.b.r = (retain a).c.sum := ha.rank
    refine ⟨ha.canon,he ▸ hs,by rw [← he,← hr]; exact hg.1.1,
      by rw [← he,← hr]; exact hg.1.2,?_⟩
    rw [← he]
    change longRow m d k a.c a.v (a.fee - age a.b.t / 256)
    rw [hf]
    exact longRow_fee _ _ _ _ _ ha.fit ha.canon.toOpenRun ha.time ha.rank
      (grand_eligible h hg) hg.1 (by omega) ha.motion ht

theorem retain_light (ha : Checked d a) (hg : grand L a) (G : ℕ) :
    fixed L + light d (2^G) (retain a) = load L G a := by
  simp only [load,residual,↓reduceIte,mid,light,extreme,retain,span,
    ← ha.time,true_and,hg.2]
  split <;> split <;> first | rfl | omega

theorem retain_age (ha : Checked d a) :
    longAge d (retain a) ≤ toll a.b := by
  change age (width d a.c) ≤ toll a.b
  rw [← ha.time]
  exact toll_age _

theorem retain_fee (h : Sized d k ν L) (ha : grand L a) :
    (retain a).fee = extra k a := by rw [extra,ite_eq_left (grand_eligible h ha)]; rfl

theorem short_count (h : Trace d l v s w) (hs : ∀ a ∈ s, ¬grand L a) :
    ((flat s).length:ℝ) ≤ 2^L*fuel s := by
  induction h with
  | nil => simp
  | @cons l a s w ha he ht ih =>
    have hd : 0 < d := by
      by_contra! hn
      have hh := ha.canon.stop
      simp [width,Nat.eq_zero_of_le_zero hn] at hh
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hs
    have hu : (a.c.length:ℝ) ≤ a.b.t := by
      rw [ha.time]
      exact_mod_cast width_ge hd a.c
    have hg : (a.c.length:ℝ) ≤ 2^L*toll a.b := by
      by_cases hr : regular a.b
      · have hp := le_of_not_gt (show ¬2^L < a.b.t from fun hh => h₁ ⟨hr,hh⟩)
        exact hu.trans ((show (a.b.t:ℝ) ≤ 2^L by exact_mod_cast hp).trans
          (le_mul_of_one_le_right (by positivity) (toll_one _)))
      have hp : (a.b.t:ℝ) ≤ toll a.b := by
        rw [toll,ite_eq_right hr]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (age_pos _).le)
      exact (hu.trans hp).trans (le_mul_of_one_le_left (toll_nonneg _)
        (one_le_pow₀ (by norm_num)))
    rw [flat_cons,List.length_append,Nat.cast_add,fuel_step,mul_add]
    exact add_le_add hg (ih h₂)

end MathFind.Group
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Real
open MathFind.Collision (Ring3)
open scoped Classical

structure Assembled (d k L G : ℕ) (ν : ℝ) {m : ℕ} (v : Ring3 m)
    (s : Trail m) (w : Ring3 m) (t : Table m) : Prop where
  stream : Linked d (bulk d L) k v t w
  letters : bundle t = flat s
  fees : mass Frame.fee t ≤ mass (extra k) s
  longs : mass (longAge d) t ≤ fuel s
  lights : mass (light d (2^G)) t ≤ fixed L + mass (load L G) s + ν/4*fuel s

variable {m d k L G : ℕ} {ν : ℝ} {p s : Trail m} {t : Table m} {a : Segment m}
  {v w : Ring3 m} {l : List Step} {y : ℝ}

theorem short_assembly (h : Sized d k ν L) (hd : 0 < d)
    (ht : Trace d l v s w) (hs : ∀ a ∈ s, ¬grand L a) (G : ℕ) :
    ∃ t, Linked d (bulk d L) k v t w ∧ bundle t=flat s ∧
      mass Frame.fee t = 0 ∧ mass (longAge d) t = 0 ∧
      mass (light d (2^G)) t ≤ fixed L + ν/4*fuel s := by
  obtain ⟨t,hu⟩ := chunks_exist h hd (2^G) ht.fit v
  refine ⟨t,ht.exit ▸ hu.stream,hu.letters,hu.fees,hu.longs,hu.lights.trans
    (add_le_add le_rfl ?_)⟩
  have he := mul_le_mul_of_nonneg_left (short_count ht hs) (unitCost_nonneg L)
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right h.bill (fuel_nonneg _))

theorem all_short (h : Sized d k ν L) (hd : 0 < d) (ht : Trace d l v s w)
    (hs : ∀ a ∈ s, ¬grand L a) (G : ℕ) :
    ∃ t, Assembled d k L G ν v s w t := by
  obtain ⟨t,hu,he,hf,hg,hl⟩ := short_assembly h hd ht hs G
  exact ⟨t,hu,he,hf.trans_le (mass_nonneg (ht.extra_nonneg k)),
    hg.trans_le (fuel_nonneg _),by
      linarith only [hl,mass_nonneg (s:=s) (fun a _ => load_nonneg L G a)]⟩

theorem extend (h : Sized d k ν L) (hd : 0 < d) (hν : 0 ≤ ν)
    (hp : Trace d l v p a.v) (hs : ∀ b ∈ p, ¬grand L b)
    (ha : Checked d a) (hg : grand L a)
    (ho : Proper d (bulk d L) k (retain a))
    (ht : Assembled d k L G ν (a.exit d) s w t) :
    ∃ t, Assembled d k L G ν v (p++a::s) w t := by
  obtain ⟨q,hq,he,hf,hc,hl⟩ := short_assembly h hd hp hs G
  refine ⟨q++retain a::t,hq.append (.cons ho ht.stream),?_,?_,?_,?_⟩
  · rw [bundle_add,bundle_cons,he,ht.letters,flat_add,flat_cons]; rfl
  · rw [mass_add,mass_add,mass_cons,mass_cons,hf,zero_add,retain_fee h hg]
    exact le_add_of_nonneg_of_le (mass_nonneg (hp.extra_nonneg k)) (add_le_add le_rfl ht.fees)
  · rw [mass_add,mass_cons,hc,zero_add,fuel_add,fuel_step]
    exact le_add_of_nonneg_of_le (fuel_nonneg _) (add_le_add (retain_age ha) ht.longs)
  · rw [mass_add,mass_cons,mass_add,mass_cons,fuel_add,fuel_step]
    linarith only [hl,ht.lights,retain_light ha hg G,
      mass_nonneg (s:=p) (fun a _ => load_nonneg L G a),
      mul_nonneg hν (toll_nonneg a.b)]

theorem first_grand (L : ℕ) (s : Trail m) :
    (∀ a ∈ s, ¬grand L a) ∨
    ∃ p a q, s = p++a::q ∧ (∀ b ∈ p, ¬grand L b) ∧ grand L a := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha : grand L a
    · exact Or.inr ⟨[],a,s,rfl,by simp,ha⟩
    rcases ih with hs | ⟨p,b,q,hp,hq,hb⟩
    · exact Or.inl (List.forall_mem_cons.mpr ⟨ha,hs⟩)
    exact Or.inr ⟨a::p,b,q,by rw [List.cons_append,hp],
      List.forall_mem_cons.mpr ⟨ha,hq⟩,hb⟩

theorem assemble (h : Sized d k ν L) (hd : 0 < d) (hν : 0 ≤ ν) (G : ℕ)
    {v : Ring3 m} {l : List Step} {s : Trail m} (ht : Trace d l v s w)
    (hy : Tape d (scaled d v) l y) : ∃ t, Assembled d k L G ν v s w t := by
  rcases first_grand L s with hs | ⟨p,a,q,rfl,hs,hg⟩
  · exact all_short h hd ht hs G
  obtain ⟨u,j,hp,rfl,hq⟩ := trace_cut ht
  obtain ⟨rfl,ha,hf,hh⟩ := trace_head hq
  have ho := retain_proper h hg ha hf (hp.tape hy)
  obtain ⟨t,he⟩ := assemble h hd hν G hh (.cons ha.motion (hp.tape hy))
  exact extend h hd hν hp hs ha hg ho he
termination_by s.length
decreasing_by simp_all only [List.length_append,List.length_cons]; omega

end MathFind.Group
end
end

section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Real
open MathFind.Collision (Ring3)
open scoped Classical

variable {m d H k k₀ B E N : ℕ} {ε η ν A : ℝ} {l : ℕ → ℕ}
  {J K : ℕ → ℝ} {t : Table m} {s : Trail m} {v w : Ring3 m} {e : Counts}

theorem aux_part (h : Board d B k t) (E : ℕ) :
    mass (aux d) t ≤ mass (longAge d) t + B*mass (light d E) t := by
  induction t with
  | nil => simp
  | cons a s ih =>
    have ht := ih h.tail
    have ha : aux d a ≤ longAge d a + B*light d E a := by
      cases he : a.long with
      | true =>
        rw [aux,longAge,ite_eq_left he,ite_eq_left he]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (light_nonneg ..))
      | false =>
        have hh : ¬extreme d E a := by simp [extreme,he]
        simp only [aux,longAge,he,Bool.false_eq_true,↓reduceIte,zero_add,light,ite_eq_right hh]
        exact (Nat.cast_le.mpr (h.head.small he)).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) (age_one _))
    simp only [mass_cons]
    linarith only [ha,ht]

structure Pad (d : ℕ) (η ν : ℝ) (L : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  terminal : fixed L ≤ ν*A
  missed : entryCost d (η/4) ≤ η/4*A

theorem pad_exists (d L : ℕ) (hη : 0 < η) (hν : 0 < ν) :
    ∃ A, Pad d η ν L A := by
  let A := max 0 (max (fixed L/ν) (entryCost d (η/4)/(η/4)))
  refine ⟨A,le_max_left ..,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ hν]
    exact (le_max_left ..).trans (le_max_right ..)
  · rw [mul_comm,← div_le_iff₀ (by positivity : 0 < η/4)]
    exact (le_max_right ..).trans (le_max_right ..)

theorem choose_k (k₀ : ℕ) (hη : 0 < η) :
    ∃ k : ℕ, k₀ ≤ k ∧ 48*33280/(2:ℝ)^k ≤ η/4/2 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (48*33280/(η/4/2))
    (by norm_num : (1:ℝ)<2)
  refine ⟨max k₀ n,le_max_left ..,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm (η/4/2),← div_le_iff₀ (by positivity)]
  exact hn.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right ..))

theorem prepared (hd : 0 < d) (hε : 0 < ε) (hη : 0 < η)
    (hk : 48*33280/(2:ℝ)^k ≤ η/4/2)
    (hm : Menu d k ε η (limit d H ε η) N l J K)
    (ha : Pad d η (limit d H ε η) (l N) A)
    (hj : Journey d v s e w) :
    ∃ (i : Fin N) (t : Table m), bundle t = flat s ∧
      Ready d H (bulk d (l i)) (2^l (i.val+1)) k ε η (total d s e+A) t v w e := by
  let ν := limit d H ε η
  have hν : 0 < ν := limit_pos d H hε hη
  obtain ⟨i,hi⟩ := hm.pick s
  obtain ⟨t,ht⟩ := assemble (hm.wide i) hd hν.le (l (i.val+1)) hj.trace (.nil _)
  have hu : fuel s ≤ total d s e := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hw := add_nonneg (total_nonneg d s e) ha.nonneg
  have hl : mass (light d (2^l (i.val+1))) t ≤ limit d H ε η * (total d s e+A) := by
    linarith only [ht.lights,hi,(hm.fixed_le i).trans ha.terminal,
      mul_le_mul_of_nonneg_left hu hν.le,mul_nonneg hν.le (fuel_nonneg s)]
  refine ⟨i,t,ht.letters,ht.stream,hj.last,?_,hw,?_,hl,?_⟩
  · rw [rank,ht.letters]
    exact hj.landed_lt.le
  · have he := hj.small_extra hd (by positivity : 0 < η/4) hk
    linarith only [ht.fees,he,ha.missed]
  · have hg := aux_part (show Board d (bulk d (l i)) k t from ⟨ht.stream.all⟩)
      (2^l (i.val+1))
    have hh := hl.trans (mul_le_of_le_one_left hw (show limit d H ε η ≤ 1 from min_le_left ..))
    unfold amount
    linarith only [hg,ht.longs,hu,ha.nonneg,hw,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (bulk d (l i)))]

end MathFind.Group
end
end
