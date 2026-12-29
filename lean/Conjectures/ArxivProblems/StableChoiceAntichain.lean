import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

variable {I J : Type} [Fintype I] [Fintype J]

def av (f : I → ℝ) := (∑ i, f i) / Fintype.card I

lemma av_eq (f : I → ℝ) [Nonempty I] :
    (Fintype.card I : ℝ) * av f = ∑ i, f i := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold av
  field_simp

@[simp] lemma av_zero : av (fun _ : I => (0 : ℝ)) = 0 := by simp [av]

@[simp] lemma av_const (c : ℝ) [Nonempty I] : av (fun _ : I => c) = c := by
  rw [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

lemma av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma av_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f := by
  simpa only [av_zero] using av_mono h

lemma av_le [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : av f ≤ a :=
  (av_mono h).trans_eq (av_const _)

lemma le_av [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ av f :=
  (av_const _).symm.trans_le (av_mono h)

lemma av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av,sum_add_distrib,add_div]

lemma av_sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av,sum_sub_distrib,sub_div]

lemma av_mul (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f := by
  simp [av,← mul_sum,mul_div_assoc]

lemma av_rmul (f : I → ℝ) (c : ℝ) : av (fun i => f i * c) = av f * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) by ext; ring,av_mul,mul_comm]

lemma av_div (f : I → ℝ) (c : ℝ) : av (fun i => f i / c) = av f / c := by
  simp only [div_eq_mul_inv,av_rmul]

lemma av_sum {A : Type} (s : Finset A) (f : I → A → ℝ) :
    av (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, av (fun i => f i a) := by
  simp only [av,← sum_div]
  rw [sum_comm]

lemma av_swap (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

lemma av_equiv (f : I → ℝ) (e : I ≃ J) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    av f = av g := by
  simp only [av,Fintype.card_congr e,Fintype.sum_equiv e f g h]

lemma av_invol (f : I → ℝ) {e : I → I} (he : Function.Involutive e) :
    av (fun i => f (e i)) = av f :=
  av_equiv _ (⟨e,e,he,he⟩ : I ≃ I) _ (fun _ => rfl)

lemma av_indicator (a : Finset I) [DecidableEq I] :
    av (fun i => if i ∈ a then (1 : ℝ) else 0) = a.card / (Fintype.card I : ℝ) := by
  simp [av]

lemma av_exp (f : I → ℝ) [Nonempty I] :
    exp (av f) ≤ av (fun i => exp (f i)) := by
  have tang (i : I) : (f i - av f + 1) * exp (av f) ≤ exp (f i) := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp (f i - av f)) (exp_pos _).le)
    rw [← Real.exp_add,sub_add_cancel]
  have h := av_mono tang
  rwa [av_rmul,av_add,av_sub,av_const,av_const,sub_self,zero_add,one_mul] at h

lemma exists_small [Nonempty I] (f : I → ℝ) : ∃ i, f i ≤ av f := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨i,le_av fun j => hi j (mem_univ _)⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def turn (v : V) (S : Finset V) := symmDiff S {v}

def spin (v : V) (S : Finset V) : ℝ := if v ∈ S then 1 else -1

lemma turn_invol (v : V) : Function.Involutive (turn v) :=
  fun S => symmDiff_symmDiff_cancel_right _ S

@[simp] lemma turn_twice (v : V) (S : Finset V) : turn v (turn v S) = S :=
  turn_invol v S

lemma turn_swap (v w : V) (S : Finset V) :
    turn v (turn w S) = turn w (turn v S) := by
  ext u
  simp only [turn,mem_symmDiff,mem_singleton]
  tauto

@[simp] lemma turn_mem (v : V) (S : Finset V) : v ∈ turn v S ↔ v ∉ S := by
  simp [turn,mem_symmDiff]

lemma turn_mem' {v w : V} (h : v ≠ w) (S : Finset V) :
    v ∈ turn w S ↔ v ∈ S := by simp [turn,mem_symmDiff,h]

lemma turn_more {v : V} {S : Finset V} (h : v ∉ S) : S ⊂ turn v S := by
  exact ⟨fun u hu => (turn_mem' (show u ≠ v by rintro rfl; contradiction) S).mpr hu,
    fun he => h (he ((turn_mem _ _).mpr h))⟩

lemma turn_less {v : V} {S : Finset V} (h : v ∈ S) : turn v S ⊂ S := by
  simpa only [turn_twice] using turn_more (show v ∉ turn v S by simp [h])

@[simp] lemma spin_turn (v : V) (S : Finset V) : spin v (turn v S) = - spin v S := by
  by_cases h : v ∈ S <;> simp [spin,h]

lemma spin_turn' {v w : V} (h : v ≠ w) (S : Finset V) :
    spin v (turn w S) = spin v S := by simp [spin,turn_mem' h S]

@[simp] lemma spin_sq (v : V) (S : Finset V) : spin v S ^ 2 = 1 := by
  unfold spin
  split <;> norm_num

@[simp] lemma spin_abs (v : V) (S : Finset V) : |spin v S| = 1 := by
  unfold spin
  split <;> simp

def both (v : V) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  (f S + f (turn v S))/2

lemma both_turn (v : V) (f : Finset V → ℝ) (S : Finset V) :
    both v f (turn v S) = both v f S := by
  simp only [both,turn_twice,add_comm]

lemma steady {f : Finset V → ℝ} (h : ∀ v S, f (turn v S) = f S) (S : Finset V) :
    f S = f ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert v S hv ih =>
    have e : insert v S = turn v S := by
      ext u
      by_cases he : u = v
      · simp [he,hv]
      · simp [turn_mem' he,he]
    rw [e,h,ih]

variable [Fintype V]

lemma av_both (v : V) (f : Finset V → ℝ) : av (both v f) = av f := by
  unfold both
  rw [av_div,av_add,av_invol f (turn_invol v)]
  ring

lemma av_odd (v : V) (f : Finset V → ℝ) (h : ∀ S, f (turn v S) = -f S) : av f = 0 := by
  rw [← av_both v f]
  have e : both v f = (fun _ => 0) := by funext S; simp [both,h]
  rw [e,av_zero]

@[simp] lemma av_spin (v : V) : av (spin v) = 0 := av_odd v _ (spin_turn v)

lemma sum_along (v : V) (f g : Finset V → ℝ)
    (h : ∀ S, v ∉ S → f S + f (turn v S) ≤ g S + g (turn v S)) :
    av f ≤ av g := by
  rw [← av_both v f,← av_both v g]
  apply av_mono
  intro S
  by_cases hv : v ∈ S
  · rw [← both_turn v f,← both_turn v g]
    exact div_le_div_of_nonneg_right (h _ (by simp [hv])) (by norm_num)
  · exact div_le_div_of_nonneg_right (h _ hv) (by norm_num)

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

structure Rule (V : Type) [DecidableEq V] where
  take : Finset V → Finset V
  sub : ∀ S, take S ⊆ S
  keep : ∀ S i, i ∉ take S → take (S.erase i) = take S

namespace Rule
variable (R : Rule V) {i j : V} {S : Finset V}

def free (S : Finset V) := S \ R.take S

lemma idle (S : Finset V) (i : V) :
    i ∈ R.free S ↔ i ∈ S ∧ i ∉ R.take S := mem_sdiff

lemma freely (h : i ∈ R.free S) : R.take (S.erase i) = R.take S :=
  R.keep S i ((R.idle _ _).mp h).2

lemma erase_iff (h : i ∈ S) :
    i ∈ R.free S ↔ R.take (S.erase i) = R.take S := by
  refine ⟨R.freely,fun e => (R.idle _ _).mpr ⟨h,fun hy => ?_⟩⟩
  rw [← e] at hy
  exact (notMem_erase i S) (R.sub _ hy)

lemma free_size (S : Finset V) : (R.free S).card + (R.take S).card = S.card :=
  card_sdiff_add_card_eq_card (R.sub _)

def partners (S : Finset V) (i : V) :=
  if i ∈ R.take S then ((R.take S).erase i).filter
    (fun j => R.take (S.erase i) = R.take (S.erase j)) else ∅

lemma partner_iff : j ∈ R.partners S i ↔
    i ∈ R.take S ∧ j ≠ i ∧ j ∈ R.take S ∧ R.take (S.erase i) = R.take (S.erase j) := by
  by_cases h : i ∈ R.take S <;> simp [partners,h,and_assoc]

lemma partner_symm : j ∈ R.partners S i ↔ i ∈ R.partners S j := by
  simp only [partner_iff]
  exact ⟨fun h => ⟨h.2.2.1,h.2.1.symm,h.1,h.2.2.2.symm⟩,
    fun h => ⟨h.2.2.1,h.2.1.symm,h.1,h.2.2.2.symm⟩⟩

lemma partner_off (h : j ∈ R.partners S i) :
    i ∈ R.free (S.erase j) ∧ j ∈ R.free (S.erase i) := by
  obtain ⟨a,b,c,e⟩ := R.partner_iff.mp h
  rw [idle,idle]
  refine ⟨⟨mem_erase.mpr ⟨b.symm,R.sub _ a⟩,fun g => ?_⟩,
    ⟨mem_erase.mpr ⟨b,R.sub _ c⟩,fun g => ?_⟩⟩
  · rw [← e] at g
    exact notMem_erase _ _ (R.sub _ g)
  · rw [e] at g
    exact notMem_erase _ _ (R.sub _ g)

lemma partner_from (a : i ∈ R.free (S.erase j)) (b : j ∈ R.free (S.erase i))
    (c : j ∈ R.take S) : j ∈ R.partners S i := by
  have e : R.take (S.erase i) = R.take (S.erase j) := by
    rw [← R.freely b,erase_right_comm, R.freely a]
  refine R.partner_iff.mpr ⟨?_,(mem_erase.mp ((R.idle _ _).mp b).1).1,c,e⟩
  by_contra h
  rw [R.keep S i h] at e
  rw [e] at c
  exact notMem_erase _ _ (R.sub _ c)

lemma mate_same (n : j ≠ i) (h : i ∈ R.free S) :
    j ∈ R.free (S.erase i) ↔ j ∈ R.free S := by
  rw [idle,idle,mem_erase,R.freely h]
  tauto

def Bound (l : ℕ) := ∀ S i, (R.partners S i).card ≤ l

lemma off_loss (S : Finset V) (i : V) :
    R.partners S i ⊆ (R.take S \ R.take (S.erase i)).erase i := by
  intro j hj
  obtain ⟨_,ne,u,_⟩ := R.partner_iff.mp hj
  exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨u,((R.idle _ _).mp (R.partner_off hj).2).2⟩⟩

lemma bound_loss {l : ℕ}
    (h : ∀ S i, i ∈ R.take S → (R.take S \ R.take (S.erase i)).card ≤ l+1) :
    R.Bound l := by
  intro S i
  by_cases hs : i ∈ R.take S
  · have hd : i ∈ R.take S \ R.take (S.erase i) :=
      mem_sdiff.mpr ⟨hs,fun g => notMem_erase _ _ (R.sub _ g)⟩
    have c := card_le_card (R.off_loss S i)
    rw [card_erase_of_mem hd] at c
    have := h S i hs
    omega
  · simp [partners,hs]

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
open Square.Hits
variable {V : Type} [DecidableEq V] [Fintype V]

structure Law (V : Type) [DecidableEq V] [Fintype V] where
  p : V → ℝ
  w : Finset V → ℝ
  pos : ∀ i, 0 ≤ p i
  high : ∀ i, p i ≤ 1
  nn : ∀ S, 0 ≤ w S
  norm : av w = 1
  balance : ∀ S i, i ∈ S → w (S.erase i)*p i = w S*(1-p i)

namespace Law
variable (L : Law V)

def fair (V : Type) [DecidableEq V] [Fintype V] : Law V where
  p := fun _ => 1/2
  w := fun _ => 1
  pos := by intro; norm_num
  high := by intro; norm_num
  nn := by intro; norm_num
  norm := av_const _
  balance := by intros; norm_num

def E (f : Finset V → ℝ) := av fun S => L.w S*f S

lemma E_fair (f : Finset V → ℝ) : (fair V).E f = av f := by
  simp [fair,E]

lemma const (a : ℝ) : L.E (fun _ => a) = a := by
  rw [E,av_rmul,L.norm,one_mul]

lemma mono {f g : Finset V → ℝ} (h : ∀ S, f S ≤ g S) : L.E f ≤ L.E g :=
  av_mono fun S => mul_le_mul_of_nonneg_left (h S) (L.nn S)

lemma cong {f g : Finset V → ℝ} (h : ∀ S, f S = g S) : L.E f = L.E g :=
  congrArg L.E (funext h)

lemma add (f g : Finset V → ℝ) :
    L.E (fun S => f S + g S) = L.E f + L.E g := by simp only [E,mul_add,av_add]

lemma sub (f g : Finset V → ℝ) :
    L.E (fun S => f S - g S) = L.E f - L.E g := by simp only [E,mul_sub,av_sub]

lemma mul (x : ℝ) (f : Finset V → ℝ) :
    L.E (fun S => x * f S) = x*L.E f := by
  rw [E,E,← av_mul]
  exact av_congr fun S => mul_left_comm _ _ _

lemma sum {J : Type} (A : Finset J) (f : J → Finset V → ℝ) :
    L.E (fun S => ∑ j ∈ A, f j S) = ∑ j ∈ A, L.E (f j) := by
  simp only [E,mul_sum,av_sum]

lemma along (i : V) {f g : Finset V → ℝ}
    (h : ∀ S, i ∈ S → L.p i * f S + (1-L.p i)*f (S.erase i) =
      L.p i * g S + (1-L.p i)*g (S.erase i)) :
    L.E f = L.E g := by
  have e (S : Finset V) (hi : i ∉ S) :
      L.w S*f S + L.w (turn i S)*f (turn i S) =
      L.w S*g S + L.w (turn i S)*g (turn i S) := by
    have he : (turn i S).erase i = S := by
      ext v
      by_cases ne : v = i
      · subst v; simp [hi]
      · rw [mem_erase,turn_mem' ne]
        tauto
    have a := h _ ((turn_mem i S).mpr hi)
    have b := L.balance _ _ ((turn_mem i S).mpr hi)
    rw [he] at a b
    linarith only [congrArg (fun t => (L.w S+L.w (turn i S))*t) a,
      congrArg (fun t => (f S - f (turn i S) - g S + g (turn i S))*t) b]
  exact le_antisymm (sum_along i _ _ (fun S hi => (e S hi).le))
    (sum_along i _ _ (fun S hi => (e S hi).ge))

lemma chance (i : V) : L.E (fun S => if i ∈ S then (1:ℝ) else 0) = L.p i := by
  rw [← L.const (L.p i)]
  apply L.along i
  intro S hi
  simp only [ite_eq_left hi,notMem_erase,ite_false]
  ring

end Law

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Rule
variable (R : Rule V) (L : Law V) (a : V → ℝ) {i j : V} {S : Finset V}

def cost (L : Law V) (a : V → ℝ) (i : V) := (1-L.p i)*a i

def z (i : V) (S : Finset V) : ℝ :=
  if i ∈ S then if i ∈ R.free S then cost L a i else 0
  else if i ∈ R.free (insert i S) then -L.p i*a i else 0

def divg (S : Finset V) := ∑ i, R.z L a i S

def diff (i : V) (g : Finset V → ℝ) (S : Finset V) :=
  if i ∈ R.free S then cost L a i * (g S-g (S.erase i)) else 0

lemma below (h : i ∈ S) :
    R.z L a i (S.erase i) = if i ∈ R.free S then -L.p i*a i else 0 := by
  simp only [z,notMem_erase,ite_false,insert_erase h]

lemma by_parts (i : V) (g : Finset V → ℝ) :
    L.E (fun S => R.z L a i S*g S) = L.E (R.diff L a i g) := by
  apply L.along i
  intro S hi
  rw [R.below L a hi]
  have h : i ∉ R.free (S.erase i) := fun e => notMem_erase _ _ ((R.idle _ _).mp e).1
  rw [z,ite_eq_left hi,diff,diff,ite_eq_right h]
  unfold cost
  split <;> ring

lemma divg_parts (g : Finset V → ℝ) :
    L.E (fun S => R.divg L a S * g S) =
      L.E (fun S => ∑ i, R.diff L a i g S) := by
  simp only [divg,sum_mul]
  rw [L.sum univ (fun i S => R.z L a i S * g S),
    L.sum univ (fun i S => R.diff L a i g S)]
  exact sum_congr rfl fun i _ => R.by_parts L a i g

lemma centered : L.E (R.divg L a) = 0 := by
  simpa only [mul_one,diff,sub_self,mul_zero,ite_self,sum_const_zero,L.const] using
    R.divg_parts L a (fun _ => 1)

def diagonal (i : V) (S : Finset V) : ℝ :=
  if i ∈ R.free S then (1-L.p i)*(a i)^2 else 0

lemma self_diff (i : V) (S : Finset V) :
    R.diff L a i (R.z L a i) S = R.diagonal L a i S := by
  unfold diff diagonal
  split
  · next h =>
    have hi := ((R.idle _ _).mp h).1
    rw [R.below L a hi,z,ite_eq_left hi,ite_eq_left h,ite_eq_left h]
    unfold cost
    ring
  · rfl

lemma same_diff (n : j ≠ i) (h : j ∈ S) :
    R.diff L a i (R.z L a j) S = 0 := by
  unfold diff
  split
  · next hi =>
    rw [z,z,ite_eq_left h,ite_eq_left (mem_erase.mpr ⟨n,h⟩)]
    simp only [R.mate_same n hi,sub_self,mul_zero]
  · rfl

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Rule
variable (R : Rule V) (L : Law V) (a : V → ℝ) {i j : V} {S : Finset V}

def cross (i j : V) (S : Finset V) : ℝ :=
  if j ∈ R.partners S i then cost L a i * cost L a j else 0

lemma erase_diff (n : j ≠ i) (h : j ∈ S) :
    R.diff L a i (R.z L a j) (S.erase j) =
      if j ∈ R.partners S i then cost L a i*L.p j*a j else 0 := by
  rw [diff,R.below L a h,erase_right_comm,R.below L a (mem_erase.mpr ⟨n,h⟩)]
  by_cases hi : i ∈ R.free (S.erase j)
  · rw [ite_eq_left hi]
    by_cases hj : j ∈ R.take S
    · have h₀ : j ∉ R.free S := fun e => ((R.idle _ _).mp e).2 hj
      rw [ite_eq_right h₀]
      by_cases hg : j ∈ R.free (S.erase i)
      · rw [ite_eq_left hg,ite_eq_left (R.partner_from hi hg hj)]
        ring
      · have he : j ∉ R.partners S i := fun e => hg (R.partner_off e).2
        rw [ite_eq_right hg,ite_eq_right he]
        ring
    · have f := (R.idle S j).mpr ⟨h,hj⟩
      have fi : i ∈ R.free S := (R.mate_same n.symm f).mp hi
      have g := (R.mate_same n fi).mpr f
      have he : j ∉ R.partners S i := fun e => hj (R.partner_iff.mp e).2.2.1
      rw [ite_eq_left f,ite_eq_left g,ite_eq_right he]
      ring
  · have he : j ∉ R.partners S i := fun e => hi (R.partner_off e).1
    rw [ite_eq_right hi,ite_eq_right he]

lemma cross_moment (n : j ≠ i) :
    L.E (fun S => R.z L a i S * R.z L a j S) = L.E (R.cross L a i j) := by
  rw [R.by_parts]
  apply L.along j
  intro S h
  have he : j ∉ R.partners (S.erase j) i := by
    intro e
    exact notMem_erase _ _ (R.sub _ (R.partner_iff.mp e).2.2.1)
  rw [R.same_diff L a n h,R.erase_diff L a n h,cross,cross,ite_eq_right he]
  unfold cost
  split <;> ring

lemma second (i j : V) :
    L.E (fun S => R.z L a i S * R.z L a j S) =
      L.E (R.cross L a i j) + if j = i then L.E (R.diagonal L a i) else 0 := by
  by_cases e : j = i
  · subst j
    have h : R.cross L a i i = fun _ => 0 := by
      funext S
      simp [cross,partner_iff]
    rw [R.by_parts,h,L.const,ite_eq_left rfl,zero_add]
    exact L.cong fun S => R.self_diff L a i S
  · rw [R.cross_moment L a e,ite_eq_right e,add_zero]

def square_cost (S : Finset V) :=
  (∑ i, R.diagonal L a i S) + ∑ i, ∑ j, R.cross L a i j S

theorem second_identity :
    L.E (fun S => (R.divg L a S)^2) = L.E (R.square_cost L a) := by
  have e (S) : (R.divg L a S)^2 =
      ∑ i, ∑ j, R.z L a i S * R.z L a j S := by
    simp only [divg,sq,sum_mul,mul_sum]
    exact sum_comm
  change _ = L.E (fun S => (∑ i, R.diagonal L a i S) + ∑ i, ∑ j, R.cross L a i j S)
  simp only [e,L.add,L.sum,R.second L a,sum_add_distrib]
  simp [add_comm]

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Rule
variable (R : Rule V) (L : Law V) (a : V → ℝ)

def charge (i j : V) (S : Finset V) : ℝ :=
  if j ∈ R.partners S i then (cost L a i)^2 else 0

lemma split_charge (i j : V) (S : Finset V) :
    2*R.cross L a i j S ≤ R.charge L a i j S + R.charge L a j i S := by
  unfold cross charge
  simp only [R.partner_symm (i := i) (j := j)]
  split
  · nlinarith only [sq_nonneg (cost L a i - cost L a j)]
  · norm_num

lemma total_charge (i : V) (S : Finset V) :
    (∑ j, R.charge L a i j S) = (R.partners S i).card * (cost L a i)^2 := by
  simp [charge]

lemma charge_bound (S : Finset V) :
    (∑ i, ∑ j, R.cross L a i j S) ≤
      ∑ i, (R.partners S i).card * (cost L a i)^2 := by
  have e := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => R.split_charge L a i j S
  simp only [← mul_sum,sum_add_distrib] at e
  rw [sum_comm (f := fun i j => R.charge L a j i S)] at e
  simp only [R.total_charge] at e
  linarith only [e]

def budget (l : ℕ) (i : V) (S : Finset V) : ℝ :=
  if i ∈ R.take S then l*(cost L a i)^2 else 0

lemma assigned {l : ℕ} (hl : R.Bound l) (S : Finset V) :
    R.square_cost L a S ≤ ∑ i, (R.diagonal L a i S + R.budget L a l i S) := by
  rw [square_cost,sum_add_distrib]
  refine add_le_add le_rfl ((R.charge_bound L a S).trans (sum_le_sum fun i _ => ?_))
  unfold budget
  split
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl S i) (sq_nonneg _)
  · next h => simp [partners,h]

def scale (L : Law V) (a : V → ℝ) (i : V) := (1-L.p i)*(a i)^2

lemma combine (l : ℕ) (i : V) (S : Finset V) :
    R.diagonal L a i S + R.budget L a l i S =
    scale L a i * (if i ∈ S then (1:ℝ) else 0) +
      (if i ∈ R.take S then scale L a i*(l*(1-L.p i)-1) else 0) := by
  by_cases h : i ∈ R.take S
  · simp only [diagonal,budget,scale,cost,idle,h,R.sub _ h,not_true_eq_false,
      and_false,ite_false,ite_true]
    ring
  · simp [diagonal,budget,scale,idle,h]

theorem variance {l : ℕ} (hl : R.Bound l) :
    L.E (fun S => (R.divg L a S)^2) ≤
    (∑ i, scale L a i * L.p i) + L.E (fun S =>
      ∑ i, if i ∈ R.take S then scale L a i*(l*(1-L.p i)-1) else 0) := by
  rw [R.second_identity]
  refine (L.mono (R.assigned L a hl)).trans ?_
  simp only [R.combine,sum_add_distrib,L.add,L.sum,L.mul,L.chance,le_refl]

theorem variance_two (hl : R.Bound 1) :
    L.E (fun S => (R.divg L a S)^2) ≤ ∑ i, scale L a i * L.p i := by
  refine (R.variance L a hl).trans (add_le_of_nonpos_right ?_)
  conv_rhs => rw [← L.const 0]
  apply L.mono
  intro S
  apply sum_nonpos
  intro i _
  split
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr (L.high i)) (sq_nonneg _))
      (by norm_num; linarith only [L.pos i])
  · exact le_rfl

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Rule
variable (R : Rule V) (L : Law V) (a : V → ℝ)
variable (A : Finset (Finset V))

def event (A : Finset (Finset V)) (S : Finset V) : ℝ := if S ∈ A then 1 else 0

def exposed (A : Finset (Finset V)) (i : V) (S : Finset V) : ℝ :=
  if i ∈ R.free S then event A S else 0

def pay (S : Finset V) := ∑ i, cost L a i * R.exposed A i S

structure Climb (h : ℝ) (g : Finset V → ℝ) : Prop where
  low : ∀ S, 0 ≤ g S
  high : ∀ S, g S ≤ h
  step : ∀ S i, i ∈ R.free S → event A S ≤ g S - g (S.erase i)

lemma cost_nonneg (ha : ∀ i, 0 ≤ a i) (i : V) : 0 ≤ cost L a i :=
  mul_nonneg (sub_nonneg.mpr (L.high i)) (ha i)

omit [Fintype V] in
lemma exposed_nonneg (i : V) (S : Finset V) : 0 ≤ R.exposed A i S := by
  unfold exposed event
  split_ifs <;> norm_num

lemma earned {h : ℝ} {g : Finset V → ℝ} (hg : R.Climb A h g)
    (ha : ∀ i, 0 ≤ a i) :
    0 ≤ L.E (R.pay L a A) ∧
      L.E (R.pay L a A) ≤ L.E (fun S => R.divg L a S * g S) := by
  constructor
  · conv_lhs => rw [← L.const 0]
    exact L.mono fun S => sum_nonneg fun i _ =>
      mul_nonneg (cost_nonneg L a ha i) (R.exposed_nonneg A i S)
  · rw [R.divg_parts]
    apply L.mono
    intro S
    apply sum_le_sum
    intro i _
    unfold diff exposed
    split
    · next hi => exact mul_le_mul_of_nonneg_left (hg.step S i hi) (cost_nonneg L a ha i)
    · simp

lemma mean_square (D g : Finset V → ℝ) {h : ℝ} (h₀ : L.E D = 0)
    (low : ∀ S, 0 ≤ g S) (high : ∀ S, g S ≤ h) :
    4*(L.E (fun S => D S*g S))^2 ≤ h^2*L.E (fun S => (D S)^2) := by
  let t := L.E (fun S => D S*g S)
  have e (S) : 8*t*(D S*g S) ≤
      h^2*(D S)^2 + (4*t*h)*D S + 4*t^2 := by
    have k := mul_nonneg (sq_nonneg (D S))
      (mul_nonneg (low S) (sub_nonneg.mpr (high S)))
    linarith only [k,sq_nonneg (2*(D S*g S-t)-h*D S)]
  have b := L.mono e
  rw [L.mul,L.add,L.add,L.mul,L.mul,h₀,L.const] at b
  dsimp only [t] at b
  linarith only [b]

theorem payment {h : ℝ} {g : Finset V → ℝ} (hg : R.Climb A h g)
    (ha : ∀ i, 0 ≤ a i) :
    4*(L.E (R.pay L a A))^2 ≤ h^2*L.E (fun S => (R.divg L a S)^2) := by
  obtain ⟨lo,hi⟩ := R.earned L a A hg ha
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo hi 2) (by norm_num))
    (mean_square L _ _ (R.centered L a) hg.low hg.high)

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

namespace Rule
variable (R : Rule V) (A : Finset (Finset V)) {h : ℕ}

def Sperner := ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → R.take S = R.take T → S = T

def Height (h : ℕ) := ∃ f : Finset V → ℕ,
  (∀ S ∈ A, 1 ≤ f S ∧ f S ≤ h) ∧
  ∀ S ∈ A, ∀ T ∈ A, S ⊂ T → R.take S = R.take T → f S < f T

lemma height_one (ha : R.Sperner A) : R.Height A 1 := by
  refine ⟨fun _ => 1,fun _ _ => ⟨le_rfl,le_rfl⟩,?_⟩
  intro S hs T ht hst e
  exact False.elim ((Finset.ssubset_iff_subset_ne.mp hst).2 (ha S hs T ht hst.1 e))

def down (S : Finset V) := A.filter fun T => T ⊆ S ∧ R.take T = R.take S

lemma down_mono {S : Finset V} {i : V} (hi : i ∈ R.free S) :
    R.down A (S.erase i) ⊆ R.down A S := by
  intro T ht
  obtain ⟨t,u,v⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨t,Subset.trans u (erase_subset _ _),v.trans (R.freely hi)⟩

lemma climb_of_height (ha : R.Height A h) :
    ∃ g, R.Climb A h g := by
  obtain ⟨f,hf,lt⟩ := ha
  let r := fun S => (R.down A S).sup f
  refine ⟨fun S => (r S : ℝ),fun S => Nat.cast_nonneg _,fun S => ?_,?_⟩
  · exact Nat.cast_le.mpr (Finset.sup_le fun T ht => (hf T (mem_filter.mp ht).1).2)
  intro S i hi
  rw [le_sub_iff_add_le,event]
  split
  · next hs =>
    have lb : f S ≤ r S := le_sup (mem_filter.mpr ⟨hs,Subset.rfl,rfl⟩)
    have small : r (S.erase i) ≤ f S - 1 := by
      refine Finset.sup_le ?_
      intro T ht
      obtain ⟨t,u,v⟩ := mem_filter.mp ht
      have hts : T ⊂ S := ⟨Subset.trans u (erase_subset _ _),
        fun b => notMem_erase _ _ (u (b ((R.idle S i).mp hi).1))⟩
      have := lt T t S hs hts (v.trans (R.freely hi))
      omega
    have pos := (hf S hs).1
    have goal : 1 + r (S.erase i) ≤ r S := by omega
    exact_mod_cast goal
  · rw [zero_add]
    exact Nat.cast_le.mpr (sup_mono (R.down_mono A hi))

variable [Fintype V]

theorem height_payment (L : Law V) (a : V → ℝ) (he : R.Height A h)
    (ha : ∀ i, 0 ≤ a i) :
    4*(L.E (R.pay L a A))^2 ≤ (h : ℝ)^2*L.E (fun S => (R.divg L a S)^2) := by
  obtain ⟨_,hg⟩ := R.climb_of_height A he
  exact R.payment L a A hg ha

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Rule
variable (R : Rule V) (L : Law V) (a : V → ℝ)
variable (A : Finset (Finset V)) {h : ℕ}

def part (i : V) := L.E (R.exposed A i)

lemma part_nonneg (i : V) : 0 ≤ R.part L A i := by
  conv_lhs => rw [← L.const 0]
  exact L.mono (R.exposed_nonneg A i)

lemma payment_sum :
    L.E (R.pay L a A) = ∑ i, cost L a i * R.part L A i := by
  unfold pay
  simp only [L.sum,L.mul,part]

def score (b : V → ℝ) := ∑ i, (1-L.p i)*(R.part L A i)^2 / b i

lemma optimize (b : V → ℝ) :
    let y := fun i => R.part L A i / b i
    L.E (R.pay L y A) = R.score L A b ∧
      (∑ i, scale L y i * b i) = R.score L A b := by
  dsimp only
  rw [payment_sum]
  constructor
  · refine sum_congr rfl ?_
    intro i _
    unfold cost
    ring
  · refine sum_congr rfl ?_
    intro i _
    unfold scale
    by_cases e : b i = 0
    · simp [e]
    · field_simp

theorem score_bound (b : V → ℝ) (hb : ∀ i, 0 ≤ b i) (he : R.Height A h)
    (hv : ∀ y : V → ℝ,
      L.E (fun S => (R.divg L y S)^2) ≤ ∑ i, scale L y i * b i) :
    4*R.score L A b ≤ (h : ℝ)^2 := by
  let y := fun i => R.part L A i / b i
  obtain ⟨eq₁,eq₂⟩ := R.optimize L A b
  have main := (R.height_payment A L y he fun i =>
    div_nonneg (R.part_nonneg L A i) (hb i)).trans
    (mul_le_mul_of_nonneg_left (hv y) (sq_nonneg _))
  dsimp only [y] at main
  rw [eq₁,eq₂] at main
  rcases le_or_gt (R.score L A b) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) e).trans (sq_nonneg _)
  · apply le_of_mul_le_mul_right _ e
    linarith only [main]

theorem score_two (hl : R.Bound 1) (he : R.Height A h) :
    4*R.score L A L.p ≤ (h : ℝ)^2 :=
  R.score_bound L A L.p L.pos he fun y => R.variance_two L y hl

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Rule
variable (R : Rule V) (L : Law V) (a : V → ℝ)
variable (A : Finset (Finset V)) {h : ℕ}

def ticket (i : V) (S : Finset V) : ℝ :=
  (if i ∈ R.free S then 1 else 0) + (R.partners S i).card * (1-L.p i)

def denom (i : V) := L.E (R.ticket L i)

lemma denom_nn (i : V) : 0 ≤ R.denom L i := by
  conv_lhs => rw [← L.const 0]
  apply L.mono
  intro S
  exact add_nonneg (by split <;> norm_num) (mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (L.high i)))

lemma weight_ticket (i : V) (S : Finset V) :
    R.diagonal L a i S + (R.partners S i).card * (cost L a i)^2 =
    scale L a i * R.ticket L i S := by
  unfold diagonal cost scale ticket
  split <;> ring

theorem variance_ticket :
    L.E (fun S => (R.divg L a S)^2) ≤ ∑ i, scale L a i * R.denom L i := by
  rw [R.second_identity]
  have h (S : Finset V) : R.square_cost L a S ≤
      ∑ i, scale L a i * R.ticket L i S := by
    simp only [← R.weight_ticket L a,sum_add_distrib]
    exact add_le_add le_rfl (R.charge_bound L a S)
  exact (L.mono h).trans (by simp only [L.sum,L.mul,denom,le_refl])

theorem score_local (he : R.Height A h) :
    4*R.score L A (R.denom L) ≤ (h : ℝ)^2 :=
  R.score_bound L A (R.denom L) (R.denom_nn L) he fun y => R.variance_ticket L y

theorem exact_fair_cost (S : Finset V) :
    R.square_cost (Law.fair V) (fun _ => 1) S =
    ((R.free S).card:ℝ)/2 + (∑ i, ((R.partners S i).card:ℝ))/4 := by
  have h (i j : V) : R.cross (Law.fair V) (fun _ => 1) i j S =
      R.charge (Law.fair V) (fun _ => 1) i j S := by simp [cross,charge,cost,Law.fair,sq]
  simp only [square_cost,h,R.total_charge,diagonal]
  simp only [cost,Law.fair]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,← sum_mul]
  ring

end Rule

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
open Square.Hits
variable {V : Type} [DecidableEq V] [Fintype V]

namespace Law
variable (p : V → ℝ)

def mass (S : Finset V) := (∏ i ∈ S, p i) * ∏ i ∈ univ \ S, (1-p i)

lemma mass_sum : ∑ S, mass p S = 1 := by
  have e := prod_add p (fun i => 1-p i) univ
  simp only [powerset_univ,add_sub_cancel,prod_const_one] at e
  exact e.symm

lemma mass_step (S : Finset V) (i : V) (hi : i ∈ S) :
    mass p (S.erase i)*p i = mass p S*(1-p i) := by
  have c : univ \ S.erase i = insert i (univ \ S) := by
    ext j
    by_cases e : j = i <;> simp [e]
  have n : i ∉ univ \ S := fun h => (mem_sdiff.mp h).2 hi
  rw [mass,mass,c,prod_insert n,← prod_erase_mul _ p hi]
  ring

def independent (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1) : Law V where
  p := p
  w := fun S => (Fintype.card (Finset V):ℝ) * mass p S
  pos := lo
  high := hi
  nn := fun S => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (prod_nonneg fun i _ => lo i)
      (prod_nonneg fun i _ => sub_nonneg.mpr (hi i)))
  norm := by
    rw [av,← mul_sum,mass_sum,mul_one]
    exact div_self (by positivity)
  balance := by
    intro S i h
    simp only [mul_assoc,mass_step p S i h]

lemma independent_mean (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 1)
    (f : Finset V → ℝ) :
    (independent p lo hi).E f = ∑ S, mass p S * f S := by
  simp only [E,independent,av,mul_assoc,← mul_sum]
  field_simp

end Law

end
end PartitionCuts.Flow
end

section
namespace PartitionCuts.Flow

open Finset
noncomputable section
open Square.Hits
variable {V : Type} [DecidableEq V] [Fintype V]

lemma fair_size (V : Type) [DecidableEq V] [Fintype V] :
    av (fun S : Finset V => (S.card:ℝ)) = Fintype.card V / 2 := by
  let f := fun (i : V) (S : Finset V) => if i ∈ S then (1:ℝ) else 0
  have h (S : Finset V) : (S.card:ℝ) = ∑ i, f i S := by simp [f]
  rw [← Law.E_fair]
  simp only [h,Law.sum]
  simp [f,Law.chance,Law.fair]
  ring

namespace Rule
variable (R : Rule V) (A : Finset (Finset V)) {h : ℕ}

def count (S : Finset V) : ℝ := (R.free S).card

def weight (S : Finset V) := R.count S * event A S

omit [Fintype V] in
lemma count_le (S : Finset V) : R.count S ≤ S.card :=
  Nat.cast_le.mpr (card_le_card sdiff_subset)

lemma coin_pay (S : Finset V) :
    R.pay (Law.fair V) (fun _ => 1) A S = R.weight A S / 2 := by
  simp only [pay,cost,Law.fair,exposed,← mul_sum,weight,count]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  ring

lemma pair_budget (hl : R.Bound 1) (S : Finset V) :
    R.square_cost (Law.fair V) (fun _ => 1) S ≤
      ((S.card:ℝ) + R.count S)/4 := by
  have k (i : V) : ((R.partners S i).card:ℝ) ≤ (if i ∈ R.take S then 1 else 0) := by
    split
    · exact_mod_cast hl S i
    · next hi => simp [partners,hi]
  have a := sum_le_sum (s := univ) fun i _ => k i
  simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at a
  have b : ((R.free S).card:ℝ) + (R.take S).card = S.card := by
    exact_mod_cast R.free_size S
  rw [R.exact_fair_cost,count]
  linarith only [a,b]

lemma coin_variance (hl : R.Bound 1) :
    (Law.fair V).E (fun S => (R.divg (Law.fair V) (fun _ => 1) S)^2) ≤
      (Fintype.card V:ℝ)/8 + av R.count / 4 := by
  rw [R.second_identity,Law.E_fair]
  refine (av_mono (R.pair_budget hl)).trans ?_
  rw [av_div,av_add,fair_size]
  exact le_of_eq (by ring)

theorem fair_height (hl : R.Bound 1) (he : R.Height A h) :
    (av (R.weight A))^2 ≤ (h:ℝ)^2 * ((Fintype.card V:ℝ)/8 + av R.count / 4) := by
  have p := (R.height_payment A (Law.fair V) (fun _ => 1) he (fun _ => zero_le_one)).trans
    (mul_le_mul_of_nonneg_left (R.coin_variance hl) (sq_nonneg _))
  rw [Law.E_fair,funext (R.coin_pay A),av_div] at p
  linarith only [p]

theorem fair_sperner (hl : R.Bound 1) (he : R.Sperner A) :
    (av (R.weight A))^2 ≤ (Fintype.card V:ℝ)/8 + av R.count / 4 ∧
      (av (R.weight A))^2 ≤ (Fintype.card V:ℝ)/4 := by
  have e := R.fair_height A hl (R.height_one A he)
  rw [Nat.cast_one,one_pow,one_mul] at e
  have k := av_mono R.count_le
  rw [fair_size] at k
  exact ⟨e,by linarith only [e,k]⟩

end Rule

end
end PartitionCuts.Flow
end

theorem Conjectures.ArxivProblems.StableChoiceAntichain :
  (by
  classical
  exact ∀ (V : Type) [DecidableEq V] [Fintype V] (T : Finset V → Finset V) (A : Finset (Finset V)),
    (∀ S, T S ⊆ S) → (∀ S i, i ∉ T S → T (S.erase i) = T S) →
    (∀ S i, (if i ∈ T S then ((T S).erase i).filter
      (fun j => T (S.erase i) = T (S.erase j)) else ∅).card ≤ 1) →
    (∀ S ∈ A, ∀ R ∈ A, S ⊆ R → T S = T R → S = R) →
    let av := fun f : Finset V → ℝ => (∑ S, f S) / Fintype.card (Finset V)
    let u := fun S => ((S \ T S).card : ℝ)
    let b := av fun S => u S * (if S ∈ A then 1 else 0)
    b^2 ≤ (Fintype.card V:ℝ)/8 + av u / 4 ∧ b^2 ≤ (Fintype.card V:ℝ)/4) := by
  classical
  intro V _ _ T A sub keep parts ok
  let R : PartitionCuts.Flow.Rule V := ⟨T,sub,keep⟩
  exact PartitionCuts.Flow.Rule.fair_sperner R A parts ok
