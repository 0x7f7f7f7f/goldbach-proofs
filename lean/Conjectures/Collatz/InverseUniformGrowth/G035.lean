import Conjectures.Collatz.InverseUniformGrowth.G036
import Conjectures.Collatz.InverseUniformGrowth.G052
section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Raw Finset Real
open scoped Classical

structure Board (d B k : ℕ) {m : ℕ} (s : Table m) : Prop where
  ok : ∀ a ∈ s, Proper d B k a

variable {m d B k i : ℕ} {a b : Frame m} {s t u p q r : Table m}

theorem Board.left (h : Board d B k (s++t)) : Board d B k s :=
  ⟨fun a ha => h.ok a (List.mem_append_left _ ha)⟩

theorem Board.right (h : Board d B k (s++t)) : Board d B k t :=
  ⟨fun a ha => h.ok a (List.mem_append_right _ ha)⟩

theorem Board.head (h : Board d B k (a::s)) : Proper d B k a :=
  h.ok _ (List.mem_cons_self ..)

theorem Board.tail (h : Board d B k (a::s)) : Board d B k s :=
  ⟨fun b hb => h.ok b (List.mem_cons_of_mem _ hb)⟩

theorem Board.middle (h : Board d B k (p++a::q)) : Proper d B k a := h.right.head

theorem Board.last (h : Board d B k (p++[a])) : Proper d B k a := h.middle

theorem Board.dur_zero (h : Board d B k s) (he : dur d s = 0) : s=[] := by
  cases s with
  | nil => rfl
  | cons a s => have := h.head.pos; rw [dur_cons] at he; omega

theorem Board.rank_le (h : Board d B k s) : rank s ≤ dur d s := by
  induction s with
  | nil => simp
  | cons a s ih => rw [rank_cons,dur_cons]; exact Nat.add_le_add h.head.fit.bound (ih h.tail)

theorem prefix_eq (h : Board d B k s)
    (hp : s = p++q) (ht : s = t++u) (he : dur d p = dur d t) : p=t := by
  rcases List.append_eq_append_iff.mp (hp.symm.trans ht) with ⟨r,rfl,_⟩|⟨r,rfl,_⟩
  · rw [dur_add] at he
    rw [ht] at h
    rw [h.left.right.dur_zero (by omega),List.append_nil]
  · rw [dur_add] at he
    rw [hp] at h
    rw [h.left.right.dur_zero (by omega),List.append_nil]

structure Inside (d : ℕ) (s : Table m) (i : ℕ) (p : Table m) (a : Frame m) : Prop where
  part : ∃ q, s = p++a::q
  lt : dur d p < i
  le : i ≤ dur d p + span d a

theorem Inside.unique (h : Board d B k s)
    (h₁ : Inside d s i p a) (h₂ : Inside d s i t b) : p=t ∧ a=b := by
  obtain ⟨q,hq⟩ := h₁.part
  obtain ⟨u,hu⟩ := h₂.part
  have ht := h₁.lt
  have hp := h₂.lt
  have hl := h₁.le
  have hr := h₂.le
  have he : dur d p = dur d t := by
    rcases List.append_eq_append_iff.mp (hq.symm.trans hu) with ⟨r,rfl,hh⟩|⟨r,rfl,hh⟩
    · cases r with
      | nil => simp
      | cons c r =>
        have := (List.cons.inj hh).1
        subst c
        rw [dur_add,dur_cons] at hp
        omega
    · cases r with
      | nil => simp
      | cons c r =>
        have := (List.cons.inj hh).1
        subst c
        rw [dur_add,dur_cons] at ht
        omega
  have hu' := prefix_eq h hq hu he
  subst t
  exact ⟨rfl,(List.cons.inj (List.append_cancel_left (hq.symm.trans hu))).1⟩

theorem inside_exists (d : ℕ) (s : Table m) (hi : 0 < i) (hs : i ≤ dur d s) :
    ∃ p a, Inside d s i p a := by
  induction s generalizing i with
  | nil => simp at hs; omega
  | cons a s ih =>
    rw [dur_cons] at hs
    by_cases he : i ≤ span d a
    · exact ⟨[],a,⟨s,rfl⟩,by simpa using hi,by simpa using he⟩
    obtain ⟨p,b,⟨⟨q,hq⟩,hl,hr⟩⟩ := ih (i:=i-span d a) (by omega) (by omega)
    exact ⟨a::p,b,⟨q,by rw [List.cons_append,hq]⟩,
      by rw [dur_cons]; omega,by rw [dur_cons]; omega⟩

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k H i : ℕ} {a : Frame m} {s t u p q : Table m} {κ x : ℝ}

def bill (d H : ℕ) (κ : ℝ) (s : Table m) := sInf {x | Route d H κ s x}

def offers (d H : ℕ) (κ : ℝ) (s : Table m) (i : ℕ) : Set ℝ :=
  {x | ∃ p q, s = p++q ∧ dur d p=i ∧ Route d H κ p x}

def outgo (d H : ℕ) (κ : ℝ) (s : Table m) (i : ℕ) := sInf (offers d H κ s i)
def flow (d H : ℕ) (κ : ℝ) (s : Table m) := gain (outgo d H κ s)

theorem bill_nonempty (d H : ℕ) (κ : ℝ) (s : Table m) :
    {x | Route d H κ s x}.Nonempty := ⟨_,Route.plain ..⟩

theorem bill_nonneg (hk : 0 ≤ κ) (d H : ℕ) (s : Table m) :
    0 ≤ bill d H κ s :=
  le_csInf (bill_nonempty ..) (fun _ h => Route.nonneg h hk)

theorem Route.bill_le (hr : Route d H κ s x) (hk : 0 ≤ κ) : bill d H κ s ≤ x :=
  csInf_le ⟨0,fun _ h => Route.nonneg h hk⟩ hr

theorem bill_add (hp : Route d H κ s x) (hk : 0 ≤ κ) (p : Table m) :
    bill d H κ (p++s) ≤ bill d H κ p + x := by
  rw [← sub_le_iff_le_add]
  exact le_csInf (bill_nonempty ..)
    (fun _ h => sub_le_iff_le_add.mpr ((Route.append h hp).bill_le hk))

theorem outgo_at (h : Board d B k (p++q)) (H : ℕ) (κ : ℝ) :
    outgo d H κ (p++q) (dur d p) = bill d H κ p := by
  unfold outgo bill
  congr 1
  ext x
  constructor
  · rintro ⟨s,t,he,ht,hg⟩
    exact prefix_eq h he rfl ht ▸ hg
  · exact fun hr => ⟨p,q,rfl,rfl,hr⟩

theorem outgo_zero (h : Board d B k s) (hk : 0 ≤ κ) (H : ℕ) :
    outgo d H κ s 0 = 0 := by
  have he := outgo_at (p:=[]) (q:=s) h H κ
  rw [List.nil_append,dur_nil] at he
  exact he.trans (le_antisymm (Route.nil.bill_le hk) (bill_nonneg hk ..))

theorem flow_nonneg (d H : ℕ) (κ : ℝ) (s : Table m) (i : ℕ) :
    0 ≤ flow d H κ s i := gain_nonneg ..

theorem flow_total (h : Board d B k s) (hk : 0 ≤ κ) (H : ℕ) :
    bill d H κ s ≤ mass (flow d H κ s) 0 (dur d s) := by
  have he := outgo_at (p:=s) (q:=[]) (by simpa using h : Board d B k (s++[])) H κ
  rw [List.append_nil] at he
  exact he.ge.trans (mass_gain_ge (outgo_zero h hk H) _)

theorem flow_cost (h : Board d B k ((p++s)++q)) (hk : 0 ≤ κ)
    (hi : 0 < flow d H κ ((p++s)++q) (dur d (p++s))) (hr : Route d H κ s x) :
    mass (flow d H κ ((p++s)++q)) (dur d p) (dur d (p++s)) ≤ x := by
  refine mass_gain_le (by rw [dur_add]; omega) hi ?_
  rw [outgo_at h]
  have he : Board d B k (p++(s++q)) := by rwa [← List.append_assoc]
  rw [List.append_assoc,outgo_at he]
  exact bill_add hr hk p

theorem flow_endpoint (h : Board d B k s) (hk : 0 ≤ κ)
    (hf : 0 < flow d H κ s i) :
    ∃ p a q, s = p++a::q ∧ i = dur d p + span d a := by
  have hp : 0 < outgo d H κ s i := by
    have he := running_eq_of_gain_pos hf
    have hl : 0 ≤ running (outgo d H κ s) (i-1) :=
      (outgo_zero h hk H).ge.trans ((le_running _ 0).trans (running_mono _ (Nat.zero_le _)))
    unfold flow gain at hf
    rw [he] at hf
    exact hl.trans_lt (sub_pos.mp hf)
  have hn : (offers d H κ s i).Nonempty := by
    by_contra he
    rw [outgo,Set.not_nonempty_iff_eq_empty.mp he,Real.sInf_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,p,q,rfl,rfl,_⟩ := hn
  cases p using List.reverseRecOn with
  | nil =>
    rw [dur_nil,outgo_zero h hk H] at hp
    exact (lt_irrefl _ hp).elim
  | append_singleton p a =>
    exact ⟨p,a,q,by simp,by simp⟩

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Raw (penalty pays)
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k H i : ℕ} {a : Frame m} {s t p q : Table m} {κ : ℝ}

theorem bump_bounds (h : Proper d B k a) (H : ℕ) :
    bump d H a ≤ span d a ∧ bump d H a ≤ B := by
  unfold bump
  split
  · exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  next hl =>
    have ht := h.small (Bool.eq_false_iff.mpr hl)
    unfold penalty
    split
    · exact ⟨le_rfl,Nat.cast_le.mpr ht⟩
    exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩

theorem bump_data (h : 0 < bump d H a) :
    a.long = false ∧ H ≤ span d a ∧ 13*span d a ≤ 50*a.c.sum := by
  unfold bump at h
  split at h
  · exact (lt_irrefl _ h).elim
  next hl =>
    unfold penalty at h
    split at h
    next he => exact ⟨Bool.eq_false_iff.mpr hl,he⟩
    exact (lt_irrefl _ h).elim

theorem row_flow (h : Board d B k (p++a::q)) (hk : 0 ≤ κ) (H : ℕ) :
    mass (flow d H κ (p++a::q)) (dur d p) (dur d p + span d a) ≤ bump d H a := by
  by_cases he : 0 < flow d H κ (p++a::q) (dur d p+span d a)
  · have hb : Board d B k ((p++[a])++q) := by simpa using h
    have hi : 0 < flow d H κ ((p++[a])++q) (dur d (p++[a])) := by simpa using he
    simpa using flow_cost hb hk hi (Route.single d H κ a)
  refine le_trans ?_ (bump_nonneg ..)
  apply le_of_eq
  unfold mass
  apply sum_eq_zero
  intro i hi
  by_contra hn
  have hh := lt_of_le_of_ne (flow_nonneg d H κ (p++a::q) i) (Ne.symm hn)
  obtain ⟨u,b,t,ht,hu⟩ := flow_endpoint h hk hh
  have ha : Inside d (p++a::q) i p a :=
    ⟨⟨q,rfl⟩,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
  have hb : Inside d (p++a::q) i u b := by
    have hs : Board d B k (u++b::t) := ht ▸ h
    exact ⟨⟨t,ht⟩,by rw [hu]; exact Nat.lt_add_of_pos_right hs.middle.pos,hu.le⟩
  obtain ⟨rfl,rfl⟩ := ha.unique h hb
  exact he (hu ▸ hh)

theorem gain_le_bump (h : Board d B k (p++a::q)) (hk : 0 ≤ κ) (H : ℕ) :
    flow d H κ (p++a::q) (dur d p+span d a) ≤ bump d H a :=
  (single_le_sum (f:=flow d H κ (p++a::q)) (fun _ _ => flow_nonneg ..)
    (mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right h.middle.pos,le_rfl⟩)).trans (row_flow h hk H)

theorem flow_cap (h : Board d B k s) (hk : 0 ≤ κ) (H i : ℕ) :
    flow d H κ s i ≤ B := by
  rcases (flow_nonneg d H κ s i).eq_or_lt with hh|hh
  · exact hh.ge.trans (Nat.cast_nonneg _)
  obtain ⟨p,a,q,rfl,rfl⟩ := flow_endpoint h hk hh
  exact (gain_le_bump h hk H).trans (bump_bounds h.middle H).2

theorem flow_part (h : Board d B k (p++s++q)) (hk : 0 ≤ κ) (H : ℕ) :
    mass (flow d H κ (p++s++q)) (dur d p) (dur d (p++s)) ≤ dur d s := by
  induction s generalizing p with
  | nil => simp [mass]
  | cons a s ih =>
    have hh : Board d B k ((p++[a])++s++q) := by simpa using h
    have he := ih (p:=p++[a]) hh
    have ha : Board d B k (p++a::(s++q)) := by simpa using h
    have hu := (row_flow ha hk H).trans (bump_bounds ha.middle H).1
    have hd : dur d p + span d a ≤ dur d (p++a::s) := by simp
    rw [← mass_add (Nat.le_add_right ..) hd,dur_cons,Nat.cast_add]
    exact add_le_add (by simpa using hu) (by simpa using he)

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Raw (age age_one)
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k H i : ℕ} {a : Frame m} {s p q : Table m} {κ : ℝ}

theorem flow_unit (h : Board d B k s) (hk : 0 ≤ κ) {b : ℕ}
    (hb : 0 < flow d H κ s b) (r : ℕ) (hr : r ≤ b) :
    mass (flow d H κ s) (b-r) b ≤ (r:ℝ)+B := by
  by_cases he : r=0
  · subst r; simp [mass]
  obtain ⟨u,f,q,rfl,rfl⟩ := flow_endpoint h hk hb
  let b := dur d u + span d f
  have ht : b = dur d (u++[f]) := by simp [b]
  obtain ⟨p,a,⟨⟨t,hu⟩,hp,ha⟩⟩ := inside_exists d (u++[f]) (i:=b-r+1)
    (by omega) (by omega)
  have hh : Board d B k ((p++[a])++t++q) := by
    rw [List.append_assoc p [a] t,List.singleton_append,← hu]
    simpa using h
  have hh' : Board d B k (p++a::(t++q)) := by simpa using hh
  have hs := (row_flow hh' hk H).trans (bump_bounds hh'.middle H).2
  have hf := flow_part hh hk H
  have h₁ : u++f::q = p++a::(t++q) := by
    simpa using congrArg (fun l => l++q) hu
  have h₂ : b = dur d p + span d a + dur d t := by rw [ht,hu,dur_add,dur_cons]; omega
  have h₃ : dur d t ≤ r := by omega
  change mass _ (b-r) b ≤ _
  rw [h₁,← mass_add (show b-r ≤ dur d p+span d a by omega)
    (show dur d p+span d a ≤ b by omega),add_comm (r:ℝ)]
  refine add_le_add ((mass_mono (fun _ => flow_nonneg ..) (by omega) le_rfl).trans hs) ?_
  rw [h₂]
  exact le_trans (by simpa [add_assoc] using hf) (Nat.cast_le.mpr h₃)

def edge (d : ℕ) (s : Table m) (i : ℕ) (a : Frame m) : Prop :=
  ∃ p, Inside d s i p a ∧ (i = dur d p+1 ∨ i = dur d p + span d a)

def pulse (d : ℕ) (s : Table m) (i : ℕ) : ℝ :=
  if h : ∃ a, edge d s i a then aux d h.choose else 0

theorem pulse_nonneg (d : ℕ) (s : Table m) (i : ℕ) : 0 ≤ pulse d s i := by
  unfold pulse; split
  · exact aux_nonneg ..
  exact le_rfl

theorem pulse_at (h : Board d B k s) (hi : Inside d s i p a) :
    pulse d s i =
      if i=dur d p+1 ∨ i=dur d p+span d a then aux d a else 0 := by
  unfold pulse
  split
  next he =>
    obtain ⟨t,ht,hj⟩ := he.choose_spec
    obtain ⟨rfl,hb⟩ := hi.unique h ht
    rw [ite_eq_left (by rw [hb]; exact hj),hb]
  next he => rw [ite_eq_right (fun hj => he ⟨a,p,hi,hj⟩)]

theorem pulse_start (h : Board d B k (p++a::q)) :
    pulse d (p++a::q) (dur d p+1) = aux d a := by
  have hi : Inside d (p++a::q) (dur d p+1) p a :=
    ⟨⟨q,rfl⟩,Nat.lt_succ_self _,Nat.add_le_add_left h.middle.pos _⟩
  rw [pulse_at h hi,ite_eq_left (Or.inl rfl)]

theorem pulse_end (h : Board d B k (p++a::q)) :
    pulse d (p++a::q) (dur d p+span d a) = aux d a := by
  have hi : Inside d (p++a::q) (dur d p+span d a) p a :=
    ⟨⟨q,rfl⟩,Nat.lt_add_of_pos_right h.middle.pos,le_rfl⟩
  rw [pulse_at h hi,ite_eq_left (Or.inr rfl)]

theorem Proper.aux_one (h : Proper d B k a) : 1 ≤ aux d a := by
  unfold aux
  split
  · exact age_one _
  exact_mod_cast h.pos

theorem Proper.aux_time (_h : Proper d B k a) : (span d a:ℝ) ≤ exp (aux d a) := by
  unfold aux age
  split
  · exact (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1)).trans
      ((exp_log (by positivity : (0:ℝ) < 1+span d a)).symm.trans_le
        (exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one)))
  · linarith only [add_one_le_exp (span d a)]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k y : ℕ} {a : Frame m} {s p q : Table m}

theorem pulse_row (h : Board d B k (p++a::q)) :
    mass (pulse d (p++a::q)) (dur d p) (dur d p+span d a) ≤ 2*aux d a := by
  let A := dur d p+1
  let C := dur d p+span d a
  have hp := h.middle.pos
  have he (i : ℕ) (hi : i ∈ Ioc (dur d p) C) :
      pulse d (p++a::q) i ≤ (if i=A then aux d a else 0) + if i=C then aux d a else 0 := by
    have hh : Inside d (p++a::q) i p a :=
      ⟨⟨q,rfl⟩,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
    rw [pulse_at h hh]
    change (if i=A ∨ i=C then _ else _) ≤ _
    have := aux_nonneg d a
    split_ifs <;> first | omega | grind
  refine (sum_le_sum he).trans ?_
  have ha : A ∈ Ioc (dur d p) C := mem_Ioc.mpr
    ⟨Nat.lt_succ_self _,Nat.add_le_add_left hp _⟩
  have hc : C ∈ Ioc (dur d p) C := mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right hp,le_rfl⟩
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left ha,ite_eq_left hc,two_mul]

theorem pulse_part (h : Board d B k (p++s++q)) :
    mass (pulse d (p++s++q)) (dur d p) (dur d (p++s)) ≤ 2*MathFind.Raw.mass (aux d) s := by
  induction s generalizing p with
  | nil => simp [mass]
  | cons a s ih =>
    have hh : Board d B k ((p++[a])++s++q) := by simpa using h
    have ha : Board d B k (p++a::(s++q)) := by simpa using h
    have hd : dur d p + span d a ≤ dur d (p++a::s) := by simp
    rw [← mass_add (Nat.le_add_right ..) hd,MathFind.Raw.mass_cons,mul_add]
    exact add_le_add (by simpa using pulse_row ha) (by simpa using ih hh)

theorem pulse_total (h : Board d B k s) :
    mass (pulse d s) 0 (dur d s) ≤ 2*MathFind.Raw.mass (aux d) s := by
  simpa using pulse_part (p:=[]) (s:=s) (q:=[]) (by simpa using h : Board d B k ([]++s++[]))

def starts (d : ℕ) (p s : Table m) (y : ℕ) : Prop :=
  ∀ u a v, s = u++a::v → dur d (p++u) < y

theorem pulse_charged (h : Board d B k (p++s++q)) (hy : starts d p s y) :
    MathFind.Raw.mass (aux d) s ≤ mass (pulse d (p++s++q)) (dur d p) y := by
  induction s generalizing p with
  | nil => exact mass_nonneg (pulse_nonneg _ _) _ _
  | cons a s ih =>
    have hh : Board d B k ((p++[a])++s++q) := by simpa using h
    have ha : Board d B k (p++a::(s++q)) := by simpa using h
    have hl : dur d p < y := by simpa using hy [] a s rfl
    have hs : starts d (p++[a]) s y := by
      intro u b v he
      simpa [add_assoc] using hy (a::u) b v (by rw [List.cons_append,he])
    rw [← mass_add (Nat.le_succ _) hl,MathFind.Raw.mass_cons]
    refine add_le_add ?_ ?_
    · rw [List.append_assoc,List.cons_append,← pulse_start ha]
      exact single_le_sum (f:=pulse d (p++a::(s++q))) (fun _ _ => pulse_nonneg ..)
        (mem_Ioc.mpr ⟨Nat.lt_succ_self _,le_rfl⟩)
    · have he := ih hh hs
      refine he.trans ?_
      simp only [List.append_assoc,List.cons_append]
      exact mass_mono (pulse_nonneg _ _) (by
        rw [dur_add,dur_cons,dur_nil,Nat.add_zero]
        exact Nat.add_le_add_left ha.middle.pos _) le_rfl

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k H x : ℕ} {a : Frame m} {s p q : Table m} {κ : ℝ}

def sites (d : ℕ) (s : Table m) :=
  (Ioc 0 (dur d s)).filter (fun i => 1 ≤ pulse d s i)

def witness (d : ℕ) (s : Table m) (i : ℕ) :=
  if i ∈ sites d s then exp (pulse d s i) else 0

theorem witness_nonneg (d : ℕ) (s : Table m) (i : ℕ) : 0 ≤ witness d s i := by
  unfold witness; split <;> positivity

theorem site_sum (d : ℕ) (s : Table m) :
    ∑ i ∈ sites d s, pulse d s i ≤ mass (pulse d s) 0 (dur d s) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => pulse_nonneg ..)

theorem end_witness (h : Board d B k (p++a::q)) :
    (span d a:ℝ) ≤ witness d (p++a::q) (dur d p + span d a) := by
  have hp := h.middle
  have hi : dur d p+span d a ∈ sites d (p++a::q) := by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.add_pos_right _ hp.pos,?_⟩,?_⟩
    · rw [dur_add,dur_cons]; omega
    · rw [pulse_end h]; exact hp.aux_one
  rw [witness,ite_eq_left hi,pulse_end h]
  exact hp.aux_time

theorem witness_span (h : Board d B k (p++q)) (hx : x ≤ dur d p) :
    (dur d p:ℝ) - x ≤ mass (witness d (p++q)) x (dur d p) := by
  induction p using List.reverseRecOn generalizing q with
  | nil => simp [mass]
  | append_singleton p a ih =>
    have hh : Board d B k (p++a::q) := by simpa using h
    simp only [dur_add,dur_cons,dur_nil,Nat.add_zero] at hx ⊢
    rw [List.append_assoc,List.singleton_append,Nat.cast_add]
    have he (y : ℕ) (hy : y < dur d p+span d a) :
        (span d a:ℝ) ≤ mass (witness d (p++a::q)) y (dur d p+span d a) :=
      (end_witness hh).trans (single_le_sum
        (f:=witness d (p++a::q)) (fun _ _ => witness_nonneg ..)
        (mem_Ioc.mpr ⟨hy,le_rfl⟩))
    by_cases hp : x ≤ dur d p
    · rw [← mass_add hp (Nat.le_add_right ..)]
      linarith only [ih hh hp,he _ (Nat.lt_add_of_pos_right hh.middle.pos)]
    rcases hx.eq_or_lt with hx|hx
    · rw [hx,Nat.cast_add,sub_self]
      exact mass_nonneg (witness_nonneg _ _) _ _
    · linarith only [he x hx,show (dur d p:ℝ) ≤ x by exact_mod_cast le_of_not_ge hp]

theorem interval_witness (d x b : ℕ) (s : Table m) :
    mass (witness d s) x b =
      ∑ i ∈ sites d s with i ∈ Ioc x b, exp (pulse d s i) := by
  unfold mass witness
  rw [← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,inter_comm]

theorem length_cover (h : Board d B k s) (hk : 0 ≤ κ) {b : ℕ}
    (hb : 0 < flow d H κ s b) : LengthCover (pulse d s) (pulse d s) (sites d s) b := by
  intro r hr
  refine le_add_of_nonneg_of_le (mass_nonneg (pulse_nonneg _ _) _ _) ?_
  rw [← interval_witness]
  obtain ⟨p,a,q,hp,he⟩ := flow_endpoint h hk hb
  have ht : s=(p++[a])++q := by simpa using hp
  have hr' : b=dur d (p++[a]) := by simpa using he
  rw [ht,hr']
  have hh := witness_span (show Board d B k ((p++[a])++q) from ht ▸ h)
    (Nat.sub_le (dur d (p++[a])) r)
  rw [Nat.cast_sub (by omega)] at hh
  linarith only [hh]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k x y : ℕ} {a b : Frame m} {s p q u : Table m}

theorem prefix_time (d : ℕ) (h : p++[a] = q++b::u) : dur d q ≤ dur d p := by
  rcases List.append_eq_append_iff.mp h with ⟨t,rfl,he⟩|⟨t,rfl,_⟩
  · have ht := congrArg List.length he
    rw [List.length_singleton,List.length_append,List.length_cons] at ht
    rw [List.eq_nil_of_length_eq_zero (show t.length=0 by omega),List.append_nil]
  rw [dur_add]; omega

theorem trim (d : ℕ) (s : Table m) (z : ℕ) (h : y ≤ z+dur d s) :
    ∃ p q, s=p++q ∧ y ≤ z+dur d p ∧
      ∀ u a v, p = u++a::v → z+dur d u < y := by
  by_cases he : y ≤ z
  · exact ⟨[],s,rfl,he.trans (Nat.le_add_right ..),fun _ _ _ hh => by simp at hh⟩
  obtain ⟨p,a,⟨⟨q,hq⟩,hl,hr⟩⟩ :=
    inside_exists d s (i:=y-z) (by omega) (by omega)
  exact ⟨p++[a],q,by simpa using hq,by simp; omega,fun u b v hu => by
    have := prefix_time d hu
    omega⟩

theorem annulus_cut (d : ℕ) (s : Table m) (hxy : x < y) (hy : y ≤ dur d s) :
    ∃ p a C D, s = p ++ ((a::C)++D) ∧ dur d p ≤ x ∧ x < dur d (p++[a]) ∧
      y ≤ dur d (p++(a::C)) ∧ starts d (p++[a]) C y := by
  obtain ⟨p,a,⟨⟨q,hq⟩,hl,hr⟩⟩ := inside_exists d s (i:=x+1) (by omega) (by omega)
  rw [hq,dur_add,dur_cons] at hy
  obtain ⟨C,D,he,h₁,h₂⟩ := trim d q (dur d p+span d a) (y:=y) (by omega)
  refine ⟨p,a,C,D,by rw [hq,he,List.cons_append],by omega,by simp; omega,?_,?_⟩
  · rw [dur_add,dur_cons]; omega
  intro u b v hu
  have ht := h₂ _ _ _ hu
  simpa [add_assoc] using ht

theorem middle_charge {C D : Table m}
    (h : Board d B k ((p++((a::C)++D))++q))
    (hx : x < dur d (p++[a])) (hy : starts d (p++[a]) C y) :
    MathFind.Raw.mass (aux d) C ≤ mass (pulse d ((p++((a::C)++D))++q)) x y := by
  have hh : Board d B k ((p++[a])++C++(D++q)) := by simpa using h
  have he := (pulse_charged hh hy).trans
    (mass_mono (pulse_nonneg _ _) hx.le le_rfl)
  simpa using he

theorem rank_excess (h : Proper d B k a) :
    2*a.c.sum ≤ span d a + B := by
  cases he : a.long with
  | true => exact (h.large he).upper.trans (Nat.le_add_right ..)
  | false =>
    have ht : a.c.sum ≤ span d a := h.fit.bound
    have hb := h.small he
    omega

theorem rank_aux (h : Board d B k s) :
    2*(rank s:ℝ) ≤ dur d s + MathFind.Raw.mass (aux d) s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [rank_cons,dur_cons,MathFind.Raw.mass_cons,Nat.cast_add,Nat.cast_add]
    have hh := ih h.tail
    cases he : a.long with
    | true =>
      have ha : 2*(a.c.sum:ℝ) ≤ span d a := by exact_mod_cast (h.head.large he).upper
      linarith only [hh,ha,aux_nonneg d a]
    | false =>
      have ha : (a.c.sum:ℝ) ≤ span d a := by exact_mod_cast h.head.fit.bound
      rw [aux,ite_eq_right (by simp [he])]
      linarith only [hh,ha]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

variable {m d B k H M t A u a₀ : ℕ} {a : Frame m} {s p q C D : Table m} {κ : ℝ}

theorem room_of_counts {T R : ℕ} (h : 5+8*R ≤ 5*T) : room T R := by
  unfold room
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Nat.zero_le _)
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm R 5,pow_mul 3]
  refine (Nat.mul_le_mul_left _ (pow_le_pow_left₀ (by decide : (0:ℕ) ≤ 3^5)
    (by decide : (3:ℕ)^5 ≤ 2^8) R)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem annulus_room (h : Board d B k ((a::C)++D))
    (ht : 15*u ≤ dur d (a::C)) (hd : dur d D ≤ u)
    (hu : 4 ≤ u) (hb : B ≤ u)
    (hw : MathFind.Raw.mass (aux d) C ≤ (u:ℝ)/16) :
    available d a C D := by
  have ha : 2*(a.c.sum:ℝ) ≤ span d a + (B:ℝ) := by exact_mod_cast rank_excess h.left.head
  have hc := rank_aux h.left.tail
  have hr : (rank D:ℝ) ≤ u := by exact_mod_cast h.right.rank_le.trans hd
  rw [dur_cons] at ht
  have ht' : 15*(u:ℝ) ≤ span d a + (dur d C:ℝ) := by exact_mod_cast ht
  apply room_of_counts
  rw [rank_cons,dur_cons]
  have hh : (5:ℝ)+8*(a.c.sum+(rank C:ℝ)+rank D) ≤ 5*(span d a+(dur d C:ℝ)) := by
    linarith only [ha,hc,hr,ht',hw,show (B:ℝ) ≤ u by exact_mod_cast hb,
      show (4:ℝ) ≤ u by exact_mod_cast hu]
  exact_mod_cast hh

theorem flow_annulus (h : Board d B k s) (hk : 0 ≤ κ)
    (hb : 2*B ≤ a₀) (ha : 8 ≤ a₀) (ht : 1 ≤ t) {b : ℕ}
    (hf : 0 < flow d H κ s b) :
    AnnulusCharge (flow d H κ s) (pulse d s) b a₀ M t κ := by
  intro A hA r hr hr' u hu hu' hw
  have ht' : r ≤ t*r := Nat.le_mul_of_pos_left _ ht
  have hh : 2*r ≥ A := by
    exact_mod_cast (show (A:ℝ) ≤ 2*r by linarith only [hr])
  have hs : 4 ≤ u := by omega
  have hb' : B ≤ u := by omega
  obtain ⟨p,a,q,he,hz⟩ := flow_endpoint h hk hf
  let l := p++[a]
  have he' : s=l++q := by simpa [l] using he
  have hl : dur d l = b := by simpa [l] using hz.symm
  obtain ⟨p,a,C,D,hj,hx,hx',hy,hy'⟩ := annulus_cut d l (x:=b-16*u) (y:=b-u)
    (by omega) (by omega)
  let U := (a::C)++D
  have h₁ : s=(p++U)++q := by rw [he',hj]
  have h₂ : Board d B k ((p++U)++q) := h₁ ▸ h
  have hw' := middle_charge (C:=C) (D:=D) (a:=a) h₂ hx' hy'
  rw [← h₁] at hw'
  have hC := hw'.trans hw
  have hC' : MathFind.Raw.mass (aux d) C ≤ (u:ℝ)/16 := by
    linarith only [hr,hC,show (r:ℝ) ≤ u by exact_mod_cast ht'.trans hu]
  have h₃ : dur d (p++U) = b := hj ▸ hl
  have hD : dur d D ≤ u := by
    unfold U at h₃
    rw [← List.append_assoc,dur_add] at h₃
    omega
  have hT : 15*u ≤ dur d (a::C) := by rw [dur_add] at hy; omega
  have hg := annulus_room (C:=C) (D:=D) (a:=a) h₂.left.right hT hD hs hb' hC'
  have hq' := flow_cost h₂ hk
    (by rw [← h₁,h₃]; exact hf : 0 < flow d H κ ((p++U)++q) (dur d (p++U)))
    (Route.link hg H κ)
  rw [← h₁,h₃] at hq'
  have hsmall := mass_mono (flow_nonneg d H κ s)
    (show dur d p ≤ b-r by omega) (le_refl b)
  have hrate := rateD_mono (hD.trans (show u ≤ factor M t*r by omega))
  rw [rateD,rateD,Nat.cast_mul,← mul_assoc] at hrate
  unfold crossCost rateD at hq'
  linarith only [hsmall,hq',hC,hrate,Nat.cast_nonneg (α:=ℝ) A]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

theorem seeds_large {a D : ℝ} (hD : 0 < D) (ha : 65536*D ≤ a) :
    2*D*a + 2*D*a/1 * exp (1/32*a/2) ≤ exp (1/32*a) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ a/128)
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (a/128))) 2
  rw [sq (exp _),← exp_add,show a/128+a/128=1/32*a/2 by ring] at hq
  let u := exp (1/32*a/2)
  have hu : 4*D*a ≤ u := by
    unfold u
    linarith only [hq,mul_le_mul_of_nonneg_right ha hp.le]
  have h₁ : 1 ≤ u := one_le_exp_iff.mpr (by positivity)
  rw [show exp (1/32*a)=u*u by unfold u; rw [← exp_add]; ring_nf]
  linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left h₁ (mul_pos hD hp).le]

structure Seed (B : ℕ) (D κ : ℝ) (a M : ℕ) (J : Finset ℕ) : Prop where
  big : 8 ≤ a
  cover : 2*B ≤ a
  count : 256*D ≤ J.card
  many : 64*D ≤ M
  pos : M ≠ 0
  start : (factor M 1:ℝ) ≤ exp (1/32*a)
  slack : 2*log (1+2*(factor M 1:ℝ))+κ < 57*a/64
  nonempty : J.Nonempty
  seed : ∀ j ∈ J, a ≤ 2^j
  large : ∀ j ∈ J, 65536*D ≤ ((2^j:ℕ):ℝ)

theorem seeds_exist (B : ℕ) {D : ℝ} (hD : 0 < D) (κ : ℝ) :
    ∃ a M J, Seed B D κ a M J := by
  obtain ⟨M,hM⟩ := exists_nat_gt (64*D)
  obtain ⟨n,hn⟩ := exists_nat_gt (256*D)
  let K := factor M 1
  obtain ⟨a,ha⟩ := exists_nat_gt
    (max (max 8 (2*(B:ℝ))) (max (65536*D) (max (32*(K:ℝ)) (2*(2*log (1+2*(K:ℝ))+κ)))))
  simp only [max_lt_iff] at ha
  let J := Ico a (a+n)
  have ht (j : ℕ) (hj : j ∈ J) : a ≤ 2^j :=
    (mem_Ico.mp hj).1.trans Nat.lt_two_pow_self.le
  refine ⟨a,M,J,?_,?_,?_,hM.le,?_,?_,?_,?_,ht,?_⟩
  · exact_mod_cast ha.1.1.le
  · exact_mod_cast ha.1.2.le
  · rw [show J.card = n by simp [J]]
    exact hn.le
  · have hp : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
    exact hp.ne'
  · have hp : 32*(factor M 1:ℝ) < a := ha.2.2.1
    linarith only [hp,add_one_le_exp (1/32*(a:ℝ))]
  · have hp : 2*(2*log (1+2*(factor M 1:ℝ))+κ) < a := ha.2.2.2
    linarith only [hp,ha.1.1]
  · exact ⟨a,mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right
      (Nat.cast_pos.mp (lt_trans (by positivity) hn))⟩⟩
  · intro j hj
    exact ha.2.1.le.trans (Nat.cast_le.mpr (ht j hj))

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open Ternary.PowerWindows Finset Real
open scoped Classical

def selected (μ : ℕ → ℝ) (E : Finset ℕ) (P N : ℕ) (C : ℝ) : Prop :=
  ∀ b ∈ E, 0 < b ∧ b ≤ N ∧ 0 < μ b ∧ PowerAt μ P C b

def Screen (B : ℕ) (D κ : ℝ) (P : ℕ) (C : ℝ) : Prop :=
  ∀ {m d k : ℕ} (s : Table m) (H : ℕ) (loss : ℝ),
    Board d B k s → 0 ≤ loss → mass (pulse d s) 0 (dur d s) ≤ D * loss →
    ∃ E : Finset ℕ, selected (flow d H κ s) E P (dur d s) C ∧
      bill d H κ s - 2*loss ≤ ∑ b ∈ E, flow d H κ s b

theorem screen_exists (B : ℕ) {D κ : ℝ} (hD : 0 < D) (hk : 0 ≤ κ) :
    ∃ P C, 2 ≤ P ∧ 0 < C ∧ Screen B D κ P C := by
  obtain ⟨a,M,J,h⟩ := seeds_exist B hD κ
  obtain ⟨P,hP,C,hC,main⟩ := finite_windows (B:=(B:ℝ))
    (by norm_num : (0:ℝ) < 1/32) le_rfl hD zero_lt_one (Nat.cast_nonneg _)
    (by exact_mod_cast h.cover : 2*(B:ℝ) ≤ a) h.pos h.many (le_refl 1)
    h.start h.slack h.nonempty h.seed (fun j hj => seeds_large hD (h.large j hj))
  refine ⟨P,C,hP,hC,?_⟩
  intro m d k s H loss hs hl hb
  let μ := flow d H κ s
  let S := (Ioc 0 (dur d s)).filter (fun b => 0 < μ b)
  have he : (8 : ℝ)/(1/32)*(∑ i ∈ sites d s, pulse d s i) ≤ J.card * loss := by
    linarith only [mul_le_mul_of_nonneg_right h.count hl,site_sum d s,hb]
  have hm (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  obtain ⟨E,hE,_,h₁,h₂,_⟩ := main μ (pulse d s) (pulse d s) loss S (sites d s)
    (dur d s) (flow_nonneg _ _ _ _) (pulse_nonneg _ _) (flow_cap hs hk H)
    (fun i hi => (mem_Ioc.mp (mem_filter.mp hi).1).2) (fun _ _ => pulse_nonneg ..)
    (fun _ hi => (mem_filter.mp hi).2) hb he
    (fun b h₃ => flow_unit hs hk (hm b h₃))
    (fun b h₃ => length_cover hs hk (hm b h₃))
    (fun b h₃ => flow_annulus hs hk h.cover h.big le_rfl (hm b h₃))
  refine ⟨E,?_,?_⟩
  · intro b hbe
    obtain ⟨h₃,h₄⟩ := mem_filter.mp (hE hbe)
    exact ⟨(mem_Ioc.mp h₃).1,(mem_Ioc.mp h₃).2,h₄,h₂ b hbe⟩
  · have ht : ∑ i ∈ S, μ i = mass μ 0 (dur d s) :=
      sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne
        (flow_nonneg ..) (Ne.symm hi))
    rw [ht] at h₁
    exact (sub_le_sub_right (flow_total hs hk H) _).trans h₁

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Raw (age age_pos age_one log_square)
open Ternary.PowerWindows Finset Real
open scoped Classical

def far (E P : ℕ) (C ξ : ℝ) : Prop :=
  ∀ t : ℕ, E < t → ∀ x : ℝ, 1 ≤ x → t ≤ C * x^P → log (1+(t:ℝ)) ≤ ξ*x

theorem log_sq {x : ℝ} (hx : 1 ≤ x) : log x ^ 2 ≤ 4*x := by
  exact (pow_le_pow_left₀ (log_nonneg hx) (le_add_of_nonneg_left zero_le_one) 2).trans
    (log_square hx)

theorem large_log {C x : ℝ} {t P : ℕ} (hC : 0 < C) (hx : 1 ≤ x)
    (ht : t ≤ C*x^P) :
    log (1+(t:ℝ))^2 ≤ (2*log (1+C)^2+8*(P:ℝ)^2)*x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have he : 1+(t:ℝ) ≤ (1+C)*x^P := by linarith only [ht,one_le_pow₀ hx (n:=P)]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  have hh := pow_le_pow_left₀ (log_nonneg (by simp)) hl 2
  linarith only [hh,sq_nonneg (log (1+C)-P*log x),
    mul_le_mul_of_nonneg_left (log_sq hx) (sq_nonneg (P:ℝ)),
    mul_le_mul_of_nonneg_left hx (sq_nonneg (log (1+C)))]

theorem choose_far {P : ℕ} {C ξ : ℝ} (hC : 0 < C) (hξ : 0 < ξ)
    (J : ℝ) (L : ℕ) :
    ∃ G : ℕ, 2*L+1 ≤ G ∧ enough J (2^G) ∧ far (2^G) P C ξ := by
  let A := 2*log (1+C)^2+8*(P:ℝ)^2
  obtain ⟨G,hG⟩ := exists_nat_ge (max ((2*L+1:ℕ):ℝ) (max (512*J) (2*A/ξ)))
  obtain ⟨h₁,h₂,h₃⟩ := max_le_iff.mp hG |>.imp_right max_le_iff.mp
  refine ⟨G,by exact_mod_cast h₁,enough_of h₂,?_⟩
  intro t ht x hx he
  have hu := log_le_log (by positivity : 0 < (2:ℝ)^G)
    (by exact_mod_cast (show 2^G ≤ 1+t by omega) : (2:ℝ)^G ≤ 1+t)
  rw [log_pow] at hu
  have hh := (mul_le_mul_of_nonneg_left MathFind.Full.half_log_two
    (Nat.cast_nonneg G)).trans hu
  have ha : A ≤ log (1+(t:ℝ))*ξ := by
    linarith only [(div_le_iff₀ hξ).mp h₃,mul_le_mul_of_nonneg_right hh hξ.le]
  have hp : 0 < log (1+(t:ℝ)) := log_pos (by
    have := (show 0 < (2:ℕ)^G by positivity).trans ht
    exact lt_add_of_pos_right _ (Nat.cast_pos.mpr this))
  apply le_of_mul_le_mul_left _ hp
  rw [← sq]
  exact (large_log hC hx he).trans ((mul_le_mul_of_nonneg_right ha
    (zero_le_one.trans hx)).trans_eq (mul_assoc ..))

variable {m d B k H i : ℕ} {s : Table m} {κ : ℝ}

theorem flow_le_pulse (h : Board d B k s) (hk : 0 ≤ κ) (H i : ℕ) :
    flow d H κ s i ≤ pulse d s i := by
  rcases (flow_nonneg d H κ s i).eq_or_lt with hh|hh
  · exact hh.ge.trans (pulse_nonneg ..)
  obtain ⟨p,a,q,rfl,rfl⟩ := flow_endpoint h hk hh
  have he := gain_le_bump h hk H
  have ht := (bump_data (hh.trans_le he)).1
  rw [pulse_end h,aux,ite_eq_right (by simp [ht])]
  exact he.trans (bump_bounds h.middle H).1

theorem flow_pulse_total (h : Board d B k s) (hk : 0 ≤ κ) (H : ℕ) :
    mass (flow d H κ s) 0 (dur d s) ≤ mass (pulse d s) 0 (dur d s) :=
  sum_le_sum (fun i _ => flow_le_pulse h hk H i)

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Bridge
open MathFind.Raw (Counts group width group_take group_data)
open Ternary.PowerWindows Ternary.Cover Finset Real
open scoped Classical

variable {m d B k H P i b : ℕ} {a : Frame m} {s p q u : Table m}
  {κ C : ℝ} {w : Word} {e : Counts} {E : Finset ℕ}

theorem group_left {c : Counts} (hw : w ∈ group d (c++e)) :
    ones (w.take (width d c)) = c.sum := by
  have he := (group_data (group_take hw c.length)).2.1
  rw [List.take_left] at he
  exact he

theorem row_bad (hw : w ∈ group d (bundle (p++a::q)++e))
    (hb : 13*span d a ≤ 50*a.c.sum) :
    bad d w (dur d p) (dur d p+span d a) := by
  have h₁ : ones (w.take (dur d p)) = rank p := by
    rw [bundle_add,List.append_assoc] at hw
    exact group_left hw
  have h₂ : ones (w.take (dur d p+span d a)) = rank p+a.c.sum := by
    rw [bundle_add,bundle_cons,← List.append_assoc,List.append_assoc] at hw
    have he := group_left hw
    rw [MathFind.Raw.width_add,List.sum_append] at he
    exact he
  rw [bad,high,h₁,h₂,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  have hd : d ∣ dur d p := dvd_mul_left ..
  exact ⟨hd,dvd_add hd (dvd_mul_left ..),hb⟩

structure Chosen (d H : ℕ) (w : Word) (s : Table m) (μ : ℕ → ℝ) (b : ℕ)
    (p : Table m) (a : Frame m) : Prop where
  part : ∃ q, s = p++a::q
  time : b = dur d p+span d a
  small : a.long = false
  positive : 0 < span d a
  wide : H ≤ span d a
  weight : μ b ≤ span d a
  hit : bad d w (dur d p) b

theorem positive_row (h : Board d B k s) (hk : 0 ≤ κ)
    (hw : w ∈ group d (bundle s++e)) (hf : 0 < flow d H κ s b) :
    ∃ p a, Chosen d H w s (flow d H κ s) b p a := by
  obtain ⟨p,a,q,rfl,rfl⟩ := flow_endpoint h hk hf
  have hb := gain_le_bump h hk H
  obtain ⟨hs,hl,hn⟩ := bump_data (hf.trans_le hb)
  exact ⟨p,a,⟨q,rfl⟩,rfl,hs,h.middle.pos,hl,hb.trans (bump_bounds h.middle H).1,
    row_bad hw hn⟩

theorem selected_card (h : Board d B k s) (hk : 0 ≤ κ)
    (he : selected (flow d H κ s) E P (dur d s) C) :
    (E.card:ℝ) ≤ mass (pulse d s) 0 (dur d s) := by
  have hs : E ⊆ Ioc 0 (dur d s) := fun b hb =>
    mem_Ioc.mpr ⟨(he b hb).1,(he b hb).2.1⟩
  have hl (b) (hb : b ∈ E) : (1:ℝ) ≤ pulse d s b := by
    obtain ⟨p,a,q,rfl,rfl⟩ := flow_endpoint h hk (he b hb).2.2.1
    rw [pulse_end h]
    exact h.middle.aux_one
  simpa [mass] using (sum_le_sum hl).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pulse_nonneg ..))

theorem skip_prefix (_h : Board d B k s) {t : Table m} (hp : s = p++q)
    (ht : s = u++a::t) (hl : dur d p < dur d u+span d a) :
    ∃ gap, u = p++gap := by
  rcases List.append_eq_append_iff.mp (hp.symm.trans ht) with ⟨r,he,_⟩|⟨r,rfl,he⟩
  · exact ⟨_,he⟩
  cases r with
  | nil => exact ⟨[],by simp⟩
  | cons b r =>
    have := (List.cons.inj he).1
    subst b
    rw [dur_add,dur_cons] at hl
    omega

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Bridge
open MathFind.Raw (age)
open Ternary.PowerWindows Ternary.Cover Finset Real
open scoped Classical

variable {m d H P E b : ℕ} {a : Frame m} {s p q u : Table m}
  {C ξ : ℝ} {w : Word} {μ : ℕ → ℝ}

theorem light_sum_nonneg (d E : ℕ) (s : Table m) :
    0 ≤ MathFind.Raw.mass (light d E) s :=
  MathFind.Raw.mass_nonneg (fun _ _ => light_nonneg ..)

theorem span_le (d : ℕ) (h : a ∈ s) : span d a ≤ dur d s := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    rw [dur_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right ..
    exact (ih h).trans (Nat.le_add_left ..)

theorem gap_split (a b : ℕ) : logGap (a+b) ≤ logGap a+logGap b := by
  unfold logGap
  rw [← log_mul (by positivity) (by positivity),Nat.cast_add]
  exact log_le_log (by positivity)
    (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg b)])

theorem light_gap (h : dur d s ≤ E) :
    logGap (dur d s) ≤ MathFind.Raw.mass (light d E) s := by
  induction s with
  | nil => simp [logGap]
  | cons a s ih =>
    have hh : ¬extreme d E a := fun he => not_lt.mpr
      ((span_le d (show a ∈ a::s from List.mem_cons_self)).trans h) he.2
    rw [dur_cons] at h ⊢
    rw [MathFind.Raw.mass_cons,light,ite_eq_right hh]
    exact (gap_split ..).trans (add_le_add (le_add_of_nonneg_left zero_le_one) (ih (by omega)))

theorem gap_cost (hd : far E P C ξ) (hξ : 0 ≤ ξ) (hm : ∀ i, 0 ≤ μ i)
    (hp : PowerAt μ P C b) (ht : dur d s ≤ b-dur d p) :
    logGap (dur d s) ≤ MathFind.Raw.mass (light d E) s + ξ*(1+mass μ (dur d p) b) := by
  rcases le_or_gt (dur d s) E with h|h
  · exact le_add_of_le_of_nonneg (light_gap h)
      (mul_nonneg hξ (add_nonneg zero_le_one (mass_nonneg hm ..)))
  exact le_add_of_nonneg_of_le (light_sum_nonneg ..)
    (hd _ h _ (le_add_of_nonneg_right (mass_nonneg hm ..))
      ((Nat.cast_le.mpr ht).trans (hp _)))

theorem stop_snoc (xs : Plan) (x l r : ℕ) : stop x (xs++[(l,r)]) = r := by
  induction xs generalizing x with
  | nil => rfl
  | cons a s ih => exact ih _

theorem Chosen.legal (h : Chosen d H w s μ b (p++q) a) :
    Legal (bad d w) H (dur d p) b [(dur d (p++q),b)] := by
  have he := h.time
  have ht := h.positive
  have hl := h.wide
  exact ⟨by rw [dur_add]; omega,by omega,by omega,h.hit,le_rfl⟩

theorem Chosen.cost (h : Chosen d H w s μ b (p++q) a)
    (hd : far E P C ξ) (hξ : 0 ≤ ξ) (hm : ∀ i, 0 ≤ μ i)
    (hp : PowerAt μ P C b) :
    logGap (dur d (p++q)-dur d p) + logSegment (b-dur d (p++q)) ≤
      MathFind.Raw.mass (light d E) q + light d E a + ξ*(1+mass μ (dur d p) b) := by
  have ht : dur d q ≤ b-dur d p := by rw [h.time,dur_add]; omega
  have hh : ¬extreme d E a := by simp [extreme,h.small]
  rw [h.time,Nat.add_sub_cancel_left,dur_add,Nat.add_sub_cancel_left,
    light,ite_eq_right hh]
  have hf := gap_cost hd hξ hm hp ht
  rw [h.time,dur_add] at hf
  unfold logSegment age
  linarith only [hf]

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Bridge
open MathFind.Raw (Counts group)
open Ternary.PowerWindows Ternary.Cover Finset Real
open scoped Classical

variable {m d B k H P E b : ℕ} {a : Frame m} {s p q : Table m}
  {C ξ κ : ℝ} {w : Word} {μ : ℕ → ℝ} {S : Finset ℕ} {e : Counts}

structure Draft (d H E : ℕ) (ξ : ℝ) (w : Word) (s : Table m) (μ : ℕ → ℝ)
    (S : Finset ℕ) (p : Table m) (xs : Plan) : Prop where
  part : ∃ q, s=p++q
  time : dur d p = S.sup id
  legal : Legal (bad d w) H 0 (dur d p) xs
  last : stop 0 xs = dur d p
  area : ∑ i ∈ S, μ i ≤ (covered xs:ℝ)
  cost : price logSegment logGap 0 xs ≤
    MathFind.Raw.mass (light d E) p + ξ*(S.card+mass μ 0 (dur d p))

theorem empty_draft (d H E : ℕ) (ξ : ℝ) (w : Word) (s : Table m) (μ : ℕ → ℝ) :
    Draft d H E ξ w s μ ∅ [] [] :=
  ⟨⟨s,rfl⟩,by simp,Nat.zero_le _,by simp [stop],by simp [covered],by simp [mass,price]⟩

theorem Draft.add {xs : Plan} (h : Draft d H E ξ w s μ S p xs)
    (hh : Chosen d H w s μ b (p++q) a) (hl : dur d p < b)
    (hf : far E P C ξ) (hξ : 0 ≤ ξ) (hm : ∀ i, 0 ≤ μ i)
    (hp : PowerAt μ P C b) :
    ∃ u ys, Draft d H E ξ w s μ (insert b S) u ys := by
  let u := (p++q)++[a]
  let ys := xs++[(dur d (p++q),b)]
  have hu : dur d u = b := by simpa [u,add_assoc] using hh.time.symm
  have hb : b ∉ S := fun ht => Nat.not_lt_of_ge
    (show b ≤ dur d p by rw [h.time]; exact le_sup (f:=id) ht) hl
  obtain ⟨t,ht⟩ := hh.part
  refine ⟨u,ys,⟨t,by simpa [u] using ht⟩,?_,?_,?_,?_,?_⟩
  · rw [hu,sup_insert,id_eq,← h.time,sup_eq_left.mpr hl.le]
  · rw [hu]
    exact legal_append h.legal hh.legal
  · rw [hu]; exact stop_snoc ..
  · rw [sum_insert hb,add_comm]
    unfold ys
    rw [covered_append,covered,covered,Nat.add_zero,hh.time,Nat.add_sub_cancel_left,Nat.cast_add]
    exact add_le_add h.area (by rw [← hh.time]; exact hh.weight)
  · have hc := hh.cost hf hξ hm hp
    rw [hu,card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,
      ← mass_add (Nat.zero_le _) hl.le]
    unfold u ys
    rw [price_append,h.last,price,price,add_zero,MathFind.Raw.mass_add,MathFind.Raw.mass_add,
      MathFind.Raw.mass_cons,MathFind.Raw.mass_nil]
    linarith only [h.cost,hc]

theorem selected_plan (h : Board d B k s) (hk : 0 ≤ κ)
    (hw : w ∈ group d (bundle s++e))
    (hf : far E P C ξ) (hξ : 0 ≤ ξ)
    (he : selected (flow d H κ s) S P (dur d s) C) :
    ∃ p xs, Draft d H E ξ w s (flow d H κ s) S p xs := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨[],[],empty_draft ..⟩
  | insert b S hlt ih =>
    obtain ⟨p,xs,hp⟩ := ih (fun i hi => he i (mem_insert_of_mem hi))
    obtain ⟨hb,_,h₁,h₂⟩ := he b (mem_insert_self ..)
    obtain ⟨u,a,hu⟩ := positive_row h hk hw h₁
    have hl : dur d p < b := by rw [hp.time]; exact (Finset.sup_lt_iff hb).mpr hlt
    obtain ⟨q,hq⟩ := hp.part
    obtain ⟨t,ht⟩ := hu.part
    obtain ⟨gap,hg⟩ := skip_prefix h hq ht (hl.trans_eq hu.time)
    subst u
    exact hp.add hu hl hf hξ (flow_nonneg _ _ _ _) h₂

end MathFind.Scan
end
end

section
 
noncomputable section
namespace MathFind.Scan
open MathFind.Bridge
open MathFind.Raw (Counts group width)
open Ternary.PowerWindows Ternary.Cover Finset Real
open scoped Classical

variable {m d B k H P E : ℕ} {s p : Table m} {C ξ κ D loss : ℝ}
  {w : Word} {e : Counts} {S : Finset ℕ} {xs : Plan}

theorem Draft.uncut (h : Draft d H E ξ w s (flow d H κ s) S p xs)
    (hs : Board d B k s) (hk : 0 ≤ κ) (hξ : 0 ≤ ξ)
    (he : selected (flow d H κ s) S P (dur d s) C) (e : Counts) :
    Legal (bad d w) H 0 (width d (bundle s++e)) xs ∧
    price logSegment logGap 0 xs ≤
      MathFind.Raw.mass (light d E) s + 4*ξ*MathFind.Raw.mass (aux d) s := by
  have hc := (selected_card hs hk he).trans (pulse_total hs)
  have hm := (flow_pulse_total hs hk H).trans (pulse_total hs)
  obtain ⟨q,hq⟩ := h.part
  have ht : dur d p ≤ dur d s := by rw [hq,dur_add]; omega
  have hl : MathFind.Raw.mass (light d E) p ≤ MathFind.Raw.mass (light d E) s := by
    rw [hq,MathFind.Raw.mass_add]
    exact le_add_of_nonneg_right (light_sum_nonneg ..)
  have hu := (mass_mono (flow_nonneg d H κ s) le_rfl ht).trans hm
  refine ⟨legal_mono h.legal le_rfl (ht.trans ?_),?_⟩
  · rw [MathFind.Raw.width_add]
    exact Nat.le_add_right ..
  · linarith only [h.cost,hl,mul_le_mul_of_nonneg_left (add_le_add hc hu) hξ]

theorem Screen.plan (h : Screen B D κ P C) (hk : 0 ≤ κ)
    (hs : Board d B k s) (H : ℕ) (hw : w ∈ group d (bundle s++e))
    (hf : far E P C ξ) (hξ : 0 ≤ ξ) (hl : 0 ≤ loss)
    (hm : 2*MathFind.Raw.mass (aux d) s ≤ D*loss) :
    ∃ xs, Legal (bad d w) H 0 (width d (bundle s++e)) xs ∧
      bill d H κ s - 2*loss ≤ (covered xs:ℝ) ∧
      price logSegment logGap 0 xs ≤
        MathFind.Raw.mass (light d E) s + 4*ξ*MathFind.Raw.mass (aux d) s := by
  obtain ⟨F,hF,hb⟩ := h s H loss hs hl ((pulse_total hs).trans hm)
  obtain ⟨p,xs,hp⟩ := selected_plan hs hk hw hf hξ hF
  obtain ⟨hg,hc⟩ := hp.uncut hs hk hξ hF e
  exact ⟨xs,hg,hb.trans hp.area,hc⟩

end MathFind.Scan
end
end
