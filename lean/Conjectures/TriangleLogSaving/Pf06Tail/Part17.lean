import Conjectures.TriangleLogSaving.Pf06Tail.Part16
import Conjectures.TriangleLogSaving.Pf06Tail.Part11

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal
open Correction

variable {ι κ : Type} {Q P : Finset ℕ} {W : κ → Finset ℕ} {U : ι → Finset ℕ}
  {r E : ℕ} {b h D A : ℝ} {j : Fin r → κ} {f : Vec} {I : Set κ}

structure Ticket (P : Finset ℕ) (W : κ → Finset ℕ) (U : ι → Finset ℕ)
    (I : Set κ) (E : ℕ) (A h D : ℝ) (f : Vec) : Prop where
  simple : Simple P f
  total : cost P f ≤ A*D
  small : ∀ i, |value P (U i) f| ≤ E
  visible : ∃ v ∈ I, D/2 ≤ |area (W v) f|
  remote : ∀ v ∉ I, |area (W v) f| ≤ D/(8*h)

theorem Ticket.grow (v : Ticket Q W U I E A h D f) (s : Q ⊆ P) :
    Ticket P W U I E A h D f := by
  refine ⟨v.simple.enlarge s,?_,?_,v.visible,v.remote⟩
  · rw [v.simple.available s]
    exact v.total
  · intro i
    rw [v.simple.restrict s]
    exact v.small i

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

def items (ι κ : Type) [Fintype ι] [Fintype κ] := Fintype.card ι + Fintype.card κ + 1

theorem take_integer (u : Correction.Room Q W U r b) (s : Correction.Fits Q.card b h D r)
    (l : Function.Injective j) (p : (items ι κ:ℝ) ≤ D/(16*h)) :
    ∃ f, Ticket Q W U (Set.range j) (items ι κ) (3*(r:ℝ)^2) h D f := by
  obtain ⟨g,m,q,z,⟨i,hi⟩,y⟩ := real_block u s l
  let V : ι ⊕ κ → ℕ → ℝ := Sum.elim (fun w => signAt (U w))
    (fun v x => if x ∈ W v then 1 else 0)
  have t (w : ι ⊕ κ) (x : ℕ) (_ : x ∈ Q) : |V w x| ≤ 1 := by
    cases w with
    | inl w => exact (sign_norm _ _).le
    | inr v => simp only [V,Sum.elim_inr]; split <;> norm_num
  obtain ⟨f,a,c,d,e⟩ := Rounding.signed V t m
  have sf : Simple Q f := ⟨a,c⟩
  have k : (Fintype.card (ι ⊕ κ):ℝ)+1 = items ι κ := by
    simp [items]
  have near (v : κ) : |area (W v) f - ∑ x ∈ Q ∩ W v, g x| ≤ D/(16*h) := by
    have w := e (.inr v)
    have r' : (Q.filter fun x => x ∈ W v) = Q ∩ W v := by ext; simp
    simp only [k,V,Sum.elim_inr,mul_ite,mul_one,mul_zero,← sum_filter,r'] at w
    rw [sf.area_eq]
    exact w.trans p
  refine ⟨f,sf,d.trans q,?_,⟨j i,⟨i,rfl⟩,?_⟩,?_⟩
  · intro w
    have v := e (.inl w)
    change |value Q (U w) f - read g Q (U w)| ≤ _ at v
    rwa [z w,sub_zero,k] at v
  · have b' : D/(16*h) ≤ D/4 :=
      div_le_div_of_nonneg_left s.pos.le (by norm_num) (by linarith [s.lanes])
    have w := near (j i)
    rw [abs_sub_comm] at w
    linarith only [hi,b',(abs_sub_abs_le_abs_sub _ _).trans w]
  · intro v hv
    have k' : D/(8*h) = D/(16*h) + D/(16*h) := by ring
    rw [k']
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans (near v),y v hv]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {σ : Type} {P Q T U : Finset ℕ} {f g : Vec}

theorem cost_zero (P : Finset ℕ) : cost P 0 = 0 := by simp [cost]

theorem cost_neg (P : Finset ℕ) (f : Vec) : cost P (-f) = cost P f := by simp [cost]

theorem area_neg (T : Finset ℕ) (f : Vec) : area T (-f) = - area T f := by simp [area]

theorem value_neg (P U : Finset ℕ) (f : Vec) : value P U (-f) = -value P U f := by
  simp [value,read]

theorem cost_sub (P : Finset ℕ) (f g : Vec) : cost P (f-g) ≤ cost P f + cost P g := by
  simp only [cost,Pi.sub_apply,Int.cast_sub,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub _ _

theorem area_add (T : Finset ℕ) (f g : Vec) : area T (f+g) = area T f + area T g := by
  simp [area,sum_add_distrib]

theorem area_sub (T : Finset ℕ) (f g : Vec) : area T (f-g) = area T f - area T g := by
  simp [area,sum_sub_distrib]

theorem value_add (P U : Finset ℕ) (f g : Vec) :
    value P U (f+g) = value P U f + value P U g := by
  simp [value,read,add_mul,sum_add_distrib]

theorem value_sub (P U : Finset ℕ) (f g : Vec) :
    value P U (f-g) = value P U f - value P U g := by
  simp [value,read,sub_mul,sum_sub_distrib]

theorem cost_sum (P : Finset ℕ) (s : Finset σ) (F : σ → Vec) :
    cost P (∑ i ∈ s, F i) ≤ ∑ i ∈ s, cost P (F i) := by
  simp only [cost,Finset.sum_apply,Int.cast_sum]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem area_sum (T : Finset ℕ) (s : Finset σ) (F : σ → Vec) :
    area T (∑ i ∈ s, F i) = ∑ i ∈ s, area T (F i) := by
  simp only [area,Finset.sum_apply,Int.cast_sum]
  exact sum_comm

theorem value_sum (P U : Finset ℕ) (s : Finset σ) (F : σ → Vec) :
    value P U (∑ i ∈ s, F i) = ∑ i ∈ s, value P U (F i) := by
  simp only [value,read,Finset.sum_apply,Int.cast_sum,sum_mul]
  exact sum_comm

theorem abs_one_le [Fintype σ] [DecidableEq σ] (a : σ → ℝ) (i : σ) :
    |a i| ≤ |∑ j, a j| + ∑ j ∈ univ.erase i, |a j| := by
  have e := add_sum_erase univ a (mem_univ i)
  have h := abs_sub (∑ j, a j) (∑ j ∈ univ.erase i, a j)
  rw [← e,add_sub_cancel_right] at h
  rw [← e]
  exact h.trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))

theorem abs_sup (s : Finset σ) (a : σ → ℝ) {d : ℝ}
    (h : ∀ i ∈ s, |a i| ≤ d) : |∑ i ∈ s, a i| ≤ s.card * d := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem Simple.union_marks {I : Finset σ} {F : σ → Vec} {C : ℝ}
    (s : ∀ i ∈ I, Simple P (F i)) (m : ∀ i ∈ I, cost P (F i) ≤ C) :
    ((I.biUnion fun i => marks P (F i)).card:ℝ) ≤ I.card * C := by
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le))
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (s i hi).card.le.trans (m i hi)

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {σ τ : Type} {P : Finset ℕ} {C : ℝ}

theorem Separate.flip {f g : Vec} (h : Separate f g) : Separate g f :=
  fun x => (h x).symm

theorem reserve (I : Finset σ) (H : σ → Vec → Prop) (p : 0 ≤ C)
    (a : ∀ i ∈ I, ∀ B : Finset ℕ, (B.card:ℝ) ≤ I.card * C →
      ∃ f, Simple (P \ B) f ∧ cost P f ≤ C ∧ H i f) :
    ∃ F : σ → Vec, (∀ i ∈ I, Simple P (F i) ∧ cost P (F i) ≤ C ∧ H i (F i)) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Separate (F i) (F j) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i I hi ih =>
    have m : I.card * C ≤ (insert i I).card * C :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_insert i I))) p
    obtain ⟨F,h,s⟩ := ih fun j hj B b => a j (mem_insert_of_mem hj) B (b.trans m)
    let B := I.biUnion (fun j => marks P (F j))
    have w : (B.card:ℝ) ≤ I.card * C :=
      Simple.union_marks (fun j hj => (h j hj).1) (fun j hj => (h j hj).2.1)
    obtain ⟨g,t,d,e⟩ := a i (mem_insert_self _ _) B (w.trans m)
    have y (j : σ) (hj : j ∈ I) : Separate (F j) g :=
      free_of_sdiff (h j hj).1 t (subset_biUnion_of_mem (fun j => marks P (F j)) hj)
    let G (j : σ) := if j = i then g else F j
    have b (j : σ) (hj : j ∈ I) : G j = F j :=
      ite_eq_right (show j ≠ i from fun e' => hi (e' ▸ hj))
    have z : G i = g := ite_eq_left rfl
    refine ⟨G,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|u
      · rw [z]; exact ⟨t.enlarge sdiff_subset,d,e⟩
      · rw [b j u]; exact h j u
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl|u <;> rcases mem_insert.mp hk with rfl|v
      · exact False.elim (ne rfl)
      · rw [z,b k v]; exact (y k v).flip
      · rw [b j u,z]; exact y j u
      · rw [b j u,b k v]; exact s _ u _ v ne

variable [Fintype τ] {F : σ → Vec}

theorem unique_term (s : Pairwise fun i j => Separate (F i) (F j))
    (w : τ → σ) (a : Function.Injective w) {i : σ} {x : ℕ} (p : F i x ≠ 0) :
    (∑ t, F (w t)) x = 0 ∨ (∑ t, F (w t)) x = F i x := by
  rw [Finset.sum_apply]
  by_cases e : i ∈ Set.range w
  · obtain ⟨t,rfl⟩ := e
    right
    apply sum_eq_single_of_mem t (mem_univ t)
    intro u _ ne
    exact (s (a.ne ne) x).resolve_right p
  · left
    refine sum_eq_zero fun t _ => ?_
    exact (s (show w t ≠ i from fun l => e ⟨t,l⟩) x).resolve_right p

theorem difference (h : ∀ i, Simple P (F i))
    (s : Pairwise fun i j => Separate (F i) (F j))
    {w v : τ → σ} (a : Function.Injective w) (b : Function.Injective v) :
    Simple P ((∑ t, F (w t)) - (∑ t, F (v t))) := by
  constructor
  · intro x hx
    simp [Finset.sum_apply,fun i => (h i).outside x hx]
  · intro x
    rw [Pi.sub_apply]
    by_cases e : ∃ i, F i x ≠ 0
    · obtain ⟨i,u⟩ := e
      rcases unique_term s w a u with l|l <;> rcases unique_term s v b u with r|r <;>
        rw [l,r] <;> simp [(h i).bound x]
    · push Not at e
      simp [Finset.sum_apply,e]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

abbrev Slot (h J : ℕ) := Fin h × Fin J
abbrev Windows (h J r : ℕ) := Slot h J × Fin r
abbrev Letter (h J : ℕ) := Fin h → Fin J

variable {h J r E : ℕ} {P : Finset ℕ} {ι : Type}
  {U : ι → Finset ℕ} {W : Windows h J r → Finset ℕ} {A D : ℝ}

def window (r : ℕ) (c : Slot h J) (i : Fin r) := (c,i)

theorem window_inj (r : ℕ) (c : Slot h J) : Function.Injective (window r c) :=
  fun _ _ w => congrArg Prod.snd w

def Level (P : Finset ℕ) (W : Windows h J r → Finset ℕ) (U : ι → Finset ℕ)
    (E : ℕ) (A D : ℝ) (F : Slot h J → Vec) : Prop :=
  ∀ c, Ticket P W U (Set.range (window r c)) E A h D (F c)

def select (F : Slot h J → Vec) (w : Letter h J) : Vec := ∑ i, F (i,w i)

variable {F : Slot h J → Vec}

theorem Level.cost_le (s : Level P W U E A D F) (w : Letter h J) :
    cost P (select F w) ≤ (h:ℝ)*A*D := by
  apply (cost_sum _ _ _).trans
  have k := sum_le_sum (s := univ) (fun i _ => (s (i,w i)).total)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using k

theorem Level.error_le (s : Level P W U E A D F) (w : Letter h J) (l : ι) :
    |value P (U l) (select F w)| ≤ (h:ℝ)*E := by
  unfold select
  rw [value_sum]
  simpa only [card_univ,Fintype.card_fin] using
    (abs_sup univ _ (fun i _ => (s (i,w i)).small l))

theorem Level.remote (s : Level P W U E A D F) {c : Slot h J} (k : Fin r)
    (w : Letter h J) (S : Finset (Fin h)) (a : ∀ i ∈ S, (i,w i) ≠ c)
    (p : 0 < h) (d : 0 < D) :
    ∑ i ∈ S, |area (W (c,k)) (F (i,w i))| ≤ D/8 := by
  have b (i : Fin h) (hi : i ∈ S) : |area (W (c,k)) (F (i,w i))| ≤ D/(8*h) := by
    apply (s _).remote
    rintro ⟨m,u⟩
    exact a i hi (congrArg Prod.fst u)
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul]
  have g : (S.card:ℝ) ≤ h := by exact_mod_cast ((card_le_univ S).trans (Fintype.card_fin _).le)
  apply le_trans (mul_le_mul_of_nonneg_right g (by positivity))
  exact le_of_eq (by field_simp)

theorem Level.distinct (s : Level P W U E A D F) (d : 0 < D) {w v : Letter h J} (ne : w ≠ v) :
    ∃ u, D/4 ≤ |area (W u) (select F w - select F v)| := by
  obtain ⟨i,b⟩ := Function.ne_iff.mp ne
  have p : 0 < h := i.pos
  let c := (i,w i)
  obtain ⟨u,⟨k,rfl⟩,e⟩ := (s c).visible
  have m := s.remote (c := c) k w (univ.erase i)
    (fun j hj eq => (mem_erase.mp hj).1 (congrArg Prod.fst eq)) p d
  have n := s.remote (c := c) k v univ (by
    rintro j _ eq
    have z : j = i := congrArg Prod.fst eq
    subst j
    exact b (congrArg Prod.snd eq.symm)) p d
  have y := abs_one_le (fun j => area (W (c,k)) (F (j,w j))) i
  have z := (abs_sum_le_sum_abs _ _).trans n
  refine ⟨(c,k),?_⟩
  rw [area_sub,select,select,area_sum,area_sum]
  change D/2 ≤ |area (W (c,k)) (F (i,w i))| at e
  apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
  have c' := sub_le_iff_le_add.mpr ((e.trans y).trans (add_le_add le_rfl m))
  exact le_trans (show D/4 ≤ (D/2-D/8)-D/8 by linarith) (sub_le_sub c' z)

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

abbrev Book (t h J : ℕ) := Fin t → Letter h J
abbrev Cell (t h J : ℕ) := Fin t × Slot h J

variable {t h J r E : ℕ} {P : Finset ℕ} {ι : Type}
  {U : ι → Finset ℕ} {W : Windows h J r → Finset ℕ} {A : ℝ} {D : Fin t → ℝ}

def rowSum (F : Cell t h J → Vec) (w : Book t h J) (k : Fin t) :=
  select (fun b => F (k,b)) (w k)

def encode (F : Cell t h J → Vec) (w : Book t h J) : Vec :=
  ∑ k, rowSum F w k

structure Bank (P : Finset ℕ) (W : Windows h J r → Finset ℕ) (U : ι → Finset ℕ)
    (E : ℕ) (A : ℝ) (D : Fin t → ℝ) (F : Cell t h J → Vec) : Prop where
  level : ∀ k : Fin t, Level P W U E A (D k) (fun b => F (k,b))
  apart : Pairwise fun i j => Separate (F i) (F j)

def address (w : Book t h J) (a : Fin t × Fin h) : Cell t h J := (a.1,a.2,w a.1 a.2)

theorem address_inj (w : Book t h J) : Function.Injective (address w) := by
  intro x y e
  exact Prod.ext (congrArg (fun a : Cell t h J => a.1) e) (congrArg (fun a : Cell t h J => a.2.1) e)

theorem address_sum (F : Cell t h J → Vec) (w : Book t h J) :
    (∑ u, F (address w u)) = encode F w := by
  rw [Fintype.sum_prod_type]
  rfl

variable {F : Cell t h J → Vec}

theorem Bank.simple (s : Bank P W U E A D F) (w v : Book t h J) :
    Simple P (encode F w - encode F v) := by
  rw [← address_sum,← address_sum]
  exact difference (fun i => (s.level i.1 i.2).simple) s.apart (address_inj w) (address_inj v)

theorem Bank.line (s : Bank P W U E A D F) (w v : Book t h J) (k : Fin t) :
    Simple P (rowSum F w k - rowSum F v k) := by
  let a (x : Book t h J) (i : Fin h) : Cell t h J := (k,i,x k i)
  have p (x : Book t h J) : Function.Injective (a x) := fun _ _ e =>
    congrArg (fun b => b.2.1) e
  exact difference (fun i => (s.level i.1 i.2).simple) s.apart (p w) (p v)

theorem Bank.error (s : Bank P W U E A D F) (w : Book t h J) (i : ι) :
    |value P (U i) (encode F w)| ≤ ((t*h*E:ℕ):ℝ) := by
  rw [encode,value_sum]
  have b := abs_sup univ _ (fun k _ => (s.level k).error_le (w k) i)
  simpa only [rowSum,card_univ,Fintype.card_fin,Nat.cast_mul,mul_assoc] using b

theorem Bank.cost (s : Bank P W U E A D F) (w v : Book t h J) (k : Fin t) :
    Signal.cost P (rowSum F w k - rowSum F v k) ≤ 2*h*A*D k := by
  apply (cost_sub _ _ _).trans
  apply le_trans (add_le_add ((s.level k).cost_le (w k)) ((s.level k).cost_le (v k)))
  exact le_of_eq (by ring)

theorem Bank.visible (s : Bank P W U E A D F) (w v : Book t h J)
    (k : Fin t) (d : 0 < D k) (ne : w k ≠ v k) :
    ∃ u, D k/4 ≤ |area (W u) (rowSum F w k - rowSum F v k)| :=
  (s.level k).distinct d ne

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {ι σ : Type} [Fintype ι] [Fintype σ] {B : ℕ}

theorem box (V : σ → ι → ℝ) (a : ∀ w i, ∃ z : ℤ, V w i = z)
    (b : ∀ w i, |V w i| ≤ B)
    (p : (2*B+1)^Fintype.card ι < Fintype.card σ) :
    ∃ w v, w ≠ v ∧ ∀ i, V w i = V v i := by
  let blockIndex := Icc (-(B:ℤ)) B
  have k : Fintype.card ↥blockIndex = 2*B+1 := by
    unfold blockIndex
    rw [Fintype.card_coe,Int.card_Icc]
    omega
  have y (w : σ) (i : ι) : ∃ z : ↥blockIndex, V w i = (z.val:ℝ) := by
    obtain ⟨z,e⟩ := a w i
    have l := b w i
    rw [e] at l
    have n : |z| ≤ (B:ℤ) := by exact_mod_cast l
    exact ⟨⟨z,mem_Icc.mpr (abs_le.mp n)⟩,e⟩
  choose f q using y
  have r : ¬ Function.Injective f := by
    intro j
    have u := Fintype.card_le_of_injective f j
    rw [Fintype.card_fun,k] at u
    exact p.not_ge u
  rw [Function.Injective] at r
  push Not at r
  obtain ⟨w,v,h,g⟩ := r
  exact ⟨w,v,g,fun i => by rw [q w i,q v i,h]⟩

variable {t h J r E : ℕ} {P : Finset ℕ}
  {U : ι → Finset ℕ} {W : Windows h J r → Finset ℕ} {A : ℝ} {D : Fin t → ℝ}
  {F : Cell t h J → Vec}

theorem Bank.equal (s : Bank P W U E A D F)
    (p : (2*(t*h*E)+1)^Fintype.card ι < (J^h)^t) :
    ∃ w v, w ≠ v ∧ ∀ i, value P (U i) (encode F w - encode F v) = 0 := by
  have n : Fintype.card (Book t h J) = (J^h)^t := by simp [Book,Letter]
  obtain ⟨w,v,g,c⟩ := box (fun w i => value P (U i) (encode F w))
    (fun _ _ => value_int _ _ _) s.error (p.trans_eq n.symm)
  exact ⟨w,v,g,fun i => by rw [value_sub,c i,sub_self]⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {t h J r E : ℕ} {P : Finset ℕ} {ι : Type}
  {U : ι → Finset ℕ} {W : Windows h J r → Finset ℕ} {A : ℝ} {D : Fin t → ℝ}
  {F : Cell t h J → Vec} {w v : Book t h J}

def lineDiff (F : Cell t h J → Vec) (w v : Book t h J) (k : Fin t) :=
  rowSum F w k - rowSum F v k

def Spaced (h : ℕ) (A : ℝ) (D : Fin t → ℝ) :=
  ∀ k, ∑ i ∈ Iio k, 2*h*A*D i ≤ D k/8

theorem Bank.last (s : Bank P W U E A D F) (b : Spaced h A D) (e : w ≠ v) :
    ∃ k : Fin t, w k ≠ v k ∧
      ∑ i ∈ univ.erase k, Signal.cost P (lineDiff F w v i) ≤ D k/8 := by
  obtain ⟨i,j⟩ := Function.ne_iff.mp e
  let S := univ.filter fun l => w l ≠ v l
  obtain ⟨k,hk,m⟩ := exists_max_image S id ⟨i,mem_filter.mpr ⟨mem_univ _,j⟩⟩
  have sub : Iio k ⊆ univ.erase k := fun l hl =>
    mem_erase.mpr ⟨(mem_Iio.mp hl).ne,mem_univ _⟩
  have u (l : Fin t) (a : l ∈ univ.erase k) (d : l ∉ Iio k) :
      Signal.cost P (lineDiff F w v l) = 0 := by
    have q : w l = v l := by
      by_contra n
      have x : l ≤ k := m l (mem_filter.mpr ⟨mem_univ _,n⟩)
      exact d (mem_Iio.mpr (x.lt_of_ne (mem_erase.mp a).1))
    rw [lineDiff,rowSum,rowSum,q,sub_self,cost_zero]
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  rw [← sum_subset sub u]
  exact (sum_le_sum (fun l _ => s.cost w v l)).trans (b k)

theorem Bank.separate (s : Bank P W U E A D F)
    (d : ∀ i, 0 < D i) (b : Spaced h A D) (e : w ≠ v) :
    ∃ (k : Fin t) (u : Windows h J r),
      Signal.cost P (encode F w - encode F v) ≤ (2*h*A+1)*D k ∧
      D k/8 ≤ |area (W u) (encode F w - encode F v)| := by
  obtain ⟨k,a,m⟩ := s.last b e
  obtain ⟨u,z⟩ := s.visible w v k (d k) a
  have eq : encode F w - encode F v = ∑ i, lineDiff F w v i := by
    rw [encode,encode,← sum_sub_distrib]
    rfl
  rw [eq]
  refine ⟨k,u,?_,?_⟩
  · apply (cost_sum P univ _).trans
    rw [← add_sum_erase _ _ (mem_univ k)]
    apply le_trans (add_le_add (s.cost w v k) m)
    linarith only [d k]
  · rw [area_sum]
    have y := (sum_le_sum (s := univ.erase k) (fun i _ => (s.line w v i).area_le (W u))).trans m
    have q := abs_one_le (fun i => area (W u) (lineDiff F w v i)) k
    have x := z.trans q
    have l := sub_le_iff_le_add.mpr (x.trans (add_le_add le_rfl y))
    exact (show D k/8 ≤ D k/4-D k/8 by linarith).trans l

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {t h J r E : ℕ} {P : Finset ℕ} {ι : Type}
  {U : ι → Finset ℕ} {W : Windows h J r → Finset ℕ} {A H m : ℝ} {D : Fin t → ℝ}

def work (t h J : ℕ) (H : ℝ) := (Fintype.card (Cell t h J):ℝ)*H

theorem build (p : 0 ≤ H) (u : ∀ i, A*D i ≤ H)
    (a : ∀ i, ∀ c : Slot h J, ∀ B : Finset ℕ, (B.card:ℝ) ≤ work t h J H →
      ∃ f, Ticket (P \ B) W U (Set.range (window r c)) E A h (D i) f) :
    ∃ F, Bank P W U E A D F := by
  let G (x : Cell t h J) := Ticket P W U (Set.range (window r x.2)) E A h (D x.1)
  have b (x : Cell t h J) (_ : x ∈ (univ : Finset (Cell t h J))) (B : Finset ℕ)
      (y : (B.card:ℝ) ≤ (univ : Finset (Cell t h J)).card*H) :
      ∃ f, Simple (P \ B) f ∧ cost P f ≤ H ∧ G x f := by
    rw [card_univ] at y
    obtain ⟨f,e⟩ := a x.1 x.2 B y
    have l := e.grow (show P \ B ⊆ P from sdiff_subset)
    exact ⟨f,e.simple,l.total.trans (u x.1),l⟩
  obtain ⟨F,s,l⟩ := reserve _ G p b
  exact ⟨F,fun i c => (s (i,c) (mem_univ _)).2.2, fun i j => l i (mem_univ _) j (mem_univ _)⟩

structure Gain (P : Finset ℕ) (U : ι → Finset ℕ) (T : Finset ℕ) (K : ℝ) (f : Vec) : Prop where
  simple : Simple P f
  vanish : ∀ i, value P (U i) f = 0
  lower : cost P f ≤ K*area T f

theorem orient {f : Vec} {T : Finset ℕ} {K : ℝ} (s : Simple P f)
    (v : ∀ i, value P (U i) f = 0) (e : cost P f ≤ K * |area T f|) :
    ∃ g, Gain P U T K g ∧ cost P g = cost P f := by
  rcases le_total 0 (area T f) with k|k
  · rw [abs_of_nonneg k] at e
    exact ⟨f,⟨s,v,e⟩,rfl⟩
  · rw [abs_of_nonpos k] at e
    exact ⟨-f,⟨s.neg,fun i => by rw [value_neg,v,neg_zero],by rw [cost_neg,area_neg];exact e⟩,
      cost_neg _ _⟩

def width (h : ℕ) (A : ℝ) := 2*h*A+1

variable [Fintype ι] {F : Cell t h J → Vec}

theorem extract (s : Bank P W U E A D F) (l : 0 ≤ A)
    (p : (2*(t*h*E)+1)^Fintype.card ι < (J^h)^t)
    (d : ∀ i, 0 < D i) (b : Spaced h A D) (u : ∀ i, width h A * D i ≤ m/2) :
    ∃ v f, Gain P U (W v) (8*width h A) f ∧ 0 < cost P f ∧ cost P f ≤ m/2 := by
  obtain ⟨w,v,g,q⟩ := s.equal p
  obtain ⟨k,i,y,z⟩ := s.separate d b g
  have r := s.simple w v
  have a : 0 < width h A := by unfold width; positivity
  have e : cost P (encode F w - encode F v) ≤
      8*width h A * |area (W i) (encode F w - encode F v)| := by
    apply y.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 8*width h A))
    unfold width
    exact le_of_eq (by ring)
  obtain ⟨f,hf,sf⟩ := orient r q e
  refine ⟨i,f,hf,?_⟩
  rw [sf]
  exact ⟨(div_pos (d k) (by norm_num : (0:ℝ) < 8)).trans_le (z.trans (r.area_le _)),
    y.trans (u k)⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {ι κ : Type} {P Q T : Finset ℕ} {U : ι → Finset ℕ} {m : ℕ}
    {W : κ → Finset ℕ} {K : ℝ} {f g : Vec}

theorem Gain.start (P : Finset ℕ) (U : ι → Finset ℕ) (T : Finset ℕ) (K : ℝ) :
    Gain P U T K 0 := by
  refine ⟨⟨by simp,by simp⟩,?_,?_⟩
  · simp [value,read]
  · simp [cost,area]

theorem Gain.grow (a : Gain Q U T K f) (s : Q ⊆ P) : Gain P U T K f := by
  refine ⟨a.simple.enlarge s,fun i => ?_,?_⟩
  · rw [a.simple.restrict s,a.vanish]
  · rw [a.simple.available s]
    exact a.lower

theorem Gain.join (a : Gain P U T K f) (b : Gain P U T K g)
    (e : Separate f g) : Gain P U T K (f+g) := by
  refine ⟨a.simple.join b.simple e,fun i => ?_,?_⟩
  · rw [value_add,a.vanish,b.vanish,add_zero]
  · rw [cost_add e,area_add,mul_add]
    exact add_le_add a.lower b.lower

theorem maximal (P : Finset ℕ) (U : ι → Finset ℕ) (T : Finset ℕ) (K : ℝ) (m : ℕ) :
    ∃ f, Gain P U T K f ∧ cost P f ≤ m ∧
      ∀ g, Gain P U T K g → cost P g ≤ m → cost P g ≤ cost P f := by
  let S := (range (m+1)).filter fun n : ℕ => ∃ f, Gain P U T K f ∧ cost P f = n
  have e : S.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),0,Gain.start _ _ _ _,by simp [cost_zero]⟩⟩
  obtain ⟨i,a,b⟩ := exists_max_image S id e
  obtain ⟨l,f,u,w⟩ := mem_filter.mp a
  refine ⟨f,u,w.le.trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp l))),?_⟩
  intro g v h
  have m' := v.simple.card
  have k : (marks P g).card ≤ m := Nat.cast_le (α := ℝ) |>.mp (m'.le.trans h)
  rw [← m',w]
  exact Nat.cast_le.mpr (b _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le k),g,v,m'.symm⟩))

variable [Fintype κ]

theorem accumulate (a : ∀ B : Finset ℕ, (B.card:ℝ) ≤ (Fintype.card κ:ℝ)*m →
    ∃ v f, Gain (P \ B) U (W v) K f ∧ 0 < cost (P \ B) f ∧ cost (P \ B) f ≤ (m:ℝ)/2) :
    ∃ v f, Gain P U (W v) K f ∧ (m:ℝ)/2 ≤ cost P f ∧ cost P f ≤ m := by
  choose F e d j using fun v => maximal P U (W v) K m
  let B := univ.biUnion fun v => marks P (F v)
  have b : (B.card:ℝ) ≤ (Fintype.card κ:ℝ)*m := by
    simpa only [card_univ] using Simple.union_marks
      (fun v (_ : v ∈ (univ : Finset κ)) => (e v).simple) (fun v _ => d v)
  obtain ⟨v,g,s,l,z⟩ := a B b
  refine ⟨v,F v,e v,?_,d v⟩
  by_contra! h
  have t := free_of_sdiff (e v).simple s.simple
    (subset_biUnion_of_mem (fun w => marks P (F w)) (mem_univ v))
  have q : cost P (F v + g) = cost P (F v) + cost (P \ B) g := by
    rw [cost_add t,s.simple.available sdiff_subset]
  have y := j v _ ((e v).join (s.grow sdiff_subset) t) (by linarith only [q,h,z])
  linarith only [y,q,l]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {t h J r m : ℕ} {P : Finset ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : ι → Finset ℕ} {W : Windows h J r → Finset ℕ} {b H : ℝ} {D : Fin t → ℝ}

def rate (r : ℕ) : ℝ := 3*(r:ℝ)^2

def deletion (t h J r m : ℕ) (H : ℝ) :=
  (Fintype.card (Windows h J r):ℝ)*m + work t h J H

structure Parameters (ι : Type) [Fintype ι] (h J r m : ℕ) (D : Fin t → ℝ) (H : ℝ) : Prop where
  cap : 0 ≤ H
  pos : ∀ i, 0 < D i
  space : Spaced h (rate r) D
  errors : (2*(t*h*items ι (Windows h J r))+1)^Fintype.card ι < (J^h)^t
  cost : ∀ i, rate r*D i ≤ H
  size : ∀ i, width h (rate r)*D i ≤ (m:ℝ)/2
  budget : ∀ i, (items ι (Windows h J r):ℝ) ≤ D i/(16*h)

theorem finite_exact (a : Parameters ι h J r m D H)
    (l : ∀ B : Finset ℕ, (B.card:ℝ) ≤ deletion t h J r m H →
      Correction.Room (P \ B) W U r b ∧ ∀ i, Correction.Fits (P \ B).card b h (D i) r) :
    ∃ v f, Gain P U (W v) (8*width h (rate r)) f ∧
      (m:ℝ)/2 ≤ cost P f ∧ cost P f ≤ m := by
  apply accumulate
  intro B u
  have v (i : Fin t) (c : Slot h J) (S : Finset ℕ) (q : (S.card:ℝ) ≤ work t h J H) :
      ∃ f, Ticket ((P \ B) \ S) W U (Set.range (window r c))
        (items ι (Windows h J r)) (rate r) h (D i) f := by
    have x : ((B ∪ S).card:ℝ) ≤ deletion t h J r m H := by
      apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
      rw [Nat.cast_add]
      exact add_le_add u q
    obtain ⟨e,d⟩ := l _ x
    rw [sdiff_sdiff_left]
    exact take_integer e (d i) (window_inj r c) (a.budget i)
  obtain ⟨F,g⟩ := build a.cap a.cost v
  exact extract g (by unfold rate; positivity) a.errors a.pos a.space a.size

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06
open Finset Real
noncomputable section

def levelBound (F : ℝ) := (cutoff F)^(cutheight F)

def sieveError (X : ℕ) (F : ℝ) (m : ℕ) : ℝ :=
  104 * (levelBound F:ℝ)^3 * noise X F m

def blockMain (X : ℕ) (F : ℝ) : ℝ :=
  260 * (size X:ℝ) * exp (-(3*F/5))

theorem cutoff_pos (F : ℝ) : 1 ≤ cutoff F :=
  Nat.le_floor (by simpa using Real.one_le_exp (exp_pos (3*F/4)).le)

theorem brun_expand (P : Finset ℕ) (s : ℕ) (T A : Finset ℕ) :
    coefficient (shifted 0) A (brun P s) T =
      ∑ V ∈ sections P s, (-1:ℝ)^V.card *
        ∑ x ∈ A, onMultiples (PF.modP V) (signal (shifted 0) T) x := by
  unfold coefficient brun
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun V _ => sum_congr rfl fun x _ => ?_
  unfold onMultiples
  split <;> simp

theorem brun_main (P : Finset ℕ) (s : ℕ) (T : Finset ℕ) (J : ℕ) :
    J * brunDensity P s / PF.modP T =
      ∑ V ∈ sections P s, (-1:ℝ)^V.card * (J / (PF.modP V:ℝ) / PF.modP T) := by
  rw [brunDensity,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem brun_interval {X a b m l r k : ℕ} {F : ℝ} {T P : Finset ℕ}
    (h : Room (log X) F a b m) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (aux : Auxiliary k F P) (sub : T ⊆ testPrimes k 8)
    (hl : l ≤ r) (hr : r ≤ 2*X) :
    |coefficient (shifted 0) (Ico l r) (brun P (cutheight F)) T -
      (↑(r-l:ℕ):ℝ) * brunDensity P (cutheight F) / PF.modP T| ≤ sieveError X F m := by
  let D := levelBound F
  let S := sections P (cutheight F)
  have z := sections_size (h := cutheight F) aux.prime (cutoff_pos F) aux.size
  have bound (V : Finset ℕ) (hv : V ∈ S) :
      |(-1:ℝ)^V.card * (∑ x ∈ Ico l r, onMultiples (PF.modP V) (signal (shifted 0) T) x) -
        (-1:ℝ)^V.card * ((↑(r-l:ℕ):ℝ) / PF.modP V / PF.modP T)| ≤
        104 * (D:ℝ)^2 * noise X F m := by
    have vp (p : ℕ) (h : p ∈ V) := aux.prime p ((mem_sections.mp hv).1 h)
    have cp (p : ℕ) (u : p ∈ T) : ¬ p ∣ PF.modP V := by
      have e : p ∉ V := fun t =>
        disjoint_left.mp aux.sep ((mem_sections.mp hv).1 t) (sub u)
      exact ((ht p u).1.coprime_iff_not_dvd.mp (modP_coprime (ht p u).1 vp e))
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (square_interval h ht hx limit (modP_pos vp) cp hl hr).trans
    have vd : PF.modP V ≤ D := z.2 V hv
    have n : 0 ≤ noise X F m := by unfold noise; positivity
    gcongr
  rw [brun_expand,brun_main,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul S _ _ bound).trans
  rw [nsmul_eq_mul]
  have lo : 0 ≤ noise X F m := by unfold noise; positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (S.card:ℝ) ≤ D by exact_mod_cast z.1) (by positivity))
  unfold sieveError D
  exact le_of_eq (by ring)

theorem brun_density_nonneg {P : Finset ℕ} {h : ℕ} (hp : ∀ p ∈ P, p.Prime) (he : Even h) :
    0 ≤ brunDensity P h := by
  induction P using Finset.induction_on with
  | empty => rw [brunDensity,sections,sum_filter]; simp [PF.modP]
  | @insert p P n ih =>
    have l : (1:ℝ) ≤ p := by exact_mod_cast (hp p (mem_insert_self _ _)).pos
    have a := ih (fun q hq => hp q (mem_insert_of_mem hq))
    apply le_trans (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ l)) a)
    unfold brunDensity sections
    rw [sum_filter,sum_filter,sum_powerset_insert n,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun U hu => ?_
    have e : p ∉ U := fun m => n (mem_powerset.mp hu m)
    have u : PF.modP (insert p U) = p * PF.modP U := by unfold PF.modP; rw [prod_insert e]
    rw [card_insert_of_notMem e,u]
    rcases lt_trichotomy U.card h with lt|eq|gt
    · simp only [lt.le,show U.card+1 ≤ h by omega,ite_true,pow_succ,Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]
      exact le_of_eq (by ring)
    · simp only [eq,le_refl,ite_true,Nat.not_succ_le_self,ite_false,he.neg_one_pow,add_zero]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
    · simp [show ¬ U.card ≤ h by omega,show ¬ U.card+1 ≤ h by omega]

theorem brun_slab {X a b m k i : ℕ} {F : ℝ} {T P : Finset ℕ}
    (h : Room (log X) F a b m) (ht : Tame F T) (hx : 0 < X)
    (limit : T.card ≤ m) (aux : Auxiliary k F P) (sub : T ⊆ testPrimes k 8)
    (hi : i ∈ range (2*X/(65*size X)+1)) :
    |coefficient (shifted 0) (slab X (65*size X) i) (brun P (cutheight F)) T| ≤
      blockMain X F / PF.modP T + sieveError X F m := by
  let W := 65*size X
  let l := i*W
  let r := min ((i+2)*W) (2*X)
  have v : i*W ≤ 2*X :=
    (Nat.mul_le_mul_right W (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.div_mul_le_self _ _)
  have hl : l ≤ r := le_min (Nat.mul_le_mul_right W (by omega)) v
  have hr : r ≤ 2*X := min_le_right _ _
  have b : r-l ≤ 130*size X := by unfold r l W; rw [add_mul]; omega
  have br := aux.density (by linarith [h.high])
  have t : ((r-l:ℕ):ℝ) * brunDensity P (cutheight F) ≤ blockMain X F := calc
    _ ≤ ((r-l:ℕ):ℝ) * (2 * exp (-(3*F/5))) := mul_le_mul_of_nonneg_left br (by positivity)
    _ ≤ 130 * size X * (2 * exp (-(3*F/5))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)
    _ = _ := by unfold blockMain; ring
  have np : 0 ≤ brunDensity P (cutheight F) := by
    exact brun_density_nonneg aux.prime (even_two_mul _)
  have pp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (r-l)) np
  have s := brun_interval h ht hx limit aux sub hl hr
  have tt := div_le_div_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) (PF.modP T))
  change |coefficient (shifted 0) (Ico l r) (brun P (cutheight F)) T| ≤ _
  rw [abs_le] at s ⊢
  constructor <;> linarith [div_nonneg pp (Nat.cast_nonneg (α := ℝ) (PF.modP T))]

theorem full_of_auxiliary {X k a b m R : ℕ} {F : ℝ} {P : Finset ℕ}
    (hx : 2 ≤ X) (hl : 16 ≤ log X)
    (hn : (X:ℝ) ≤ 8 * size X * log X) (hp : 0 < size X) (hm : 2*quota X ≤ size X)
    (hk : 0 < k) (ok : Valid X k) (ht : Tame F (testPrimes k 8))
    (h : Room (log X) F a b m) (aux : Auxiliary k F P) (hz : cutoff F ≤ X)
    (limit : ∀ j : ℕ, 2*R*j ≤ (R+1)*k → j ≤ m)
    (err : (2:ℝ)^k * (sieveError X F m)^2 ≤ (blockMain X F)^2)
    (budget : 256 * log X * (((R:ℝ)+1) * (6 * (blockMain X F)^2)) ≤ (size X : ℝ)^2) :
    gap X k = quota X := by
  have w := brun_nonneg aux.prime (show Even (cutheight F) from even_two_mul _)
  have clean (q : ℕ) (hq : q ∈ primes X) : 1 ≤ brun P (cutheight F) q := by
    refine (brun_clean _ ?_).ge
    intro p h d
    have e := (Nat.prime_dvd_prime_iff_eq (aux.prime p h) (mem_filter.mp hq).2).mp d
    have t := (aux.size p h).trans hz
    have := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  apply full_of_grid hx ok hl hn hp hm w clean (by positivity) budget
  intro i hi
  apply energy_bound (shifted_binary _ _) (fun x _ => w x) hk (test_size _ _)
    (fun p u => (ht p u).1.two_le) R err
  intro U sub hU
  have t := brun_slab h (ht.subset sub) (by omega) (limit _ hU) aux sub hi
  exact t

end
end GoldbachResearchTail.PF06
