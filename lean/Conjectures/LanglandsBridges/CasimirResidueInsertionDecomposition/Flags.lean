import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Rel -/
section
namespace LiuCas
open Classical
set_option maxHeartbeats 600000 in
abbrev Edge (n : ℕ) := Fin n × Fin n
set_option maxHeartbeats 600000 in
abbrev Word (n r : ℕ) := Fin r → Edge n
set_option maxHeartbeats 600000 in
abbrev Part (n : ℕ) := Setoid (Fin n)
variable {n r : ℕ} {P Q : Part n}
set_option maxHeartbeats 600000 in
noncomputable def grow (P : Part n) (a : Edge n) : Part n where
  r x y := P x y ∨ (P x a.1 ∧ P a.2 y) ∨ (P x a.2 ∧ P a.1 y)
  iseqv := by
    constructor
    · exact fun x => .inl (P.refl x)
    · intro x y h
      rcases h with h|h|h
      · exact .inl (P.symm h)
      · exact .inr (.inr ⟨P.symm h.2,P.symm h.1⟩)
      · exact .inr (.inl ⟨P.symm h.2,P.symm h.1⟩)
    intro x y z h g
    rcases h with h|h|h <;> rcases g with g|g|g
    · exact .inl (P.trans h g)
    · exact .inr (.inl ⟨P.trans h g.1,g.2⟩)
    · exact .inr (.inr ⟨P.trans h g.1,g.2⟩)
    · exact .inr (.inl ⟨h.1,P.trans h.2 g⟩)
    · exact .inr (.inl ⟨h.1,g.2⟩)
    · exact .inl (P.trans h.1 g.2)
    · exact .inr (.inr ⟨h.1,P.trans h.2 g⟩)
    · exact .inl (P.trans h.1 g.2)
    · exact .inr (.inr ⟨h.1,g.2⟩)
set_option maxHeartbeats 600000 in
theorem grow_le {a : Edge n} : grow P a≤Q ↔ P≤Q ∧ Q a.1 a.2 := by
  constructor
  · intro h
    exact ⟨Setoid.le_def.mpr (fun e => h (.inl e)),h (.inr (.inl ⟨P.refl _,P.refl _⟩))⟩
  rintro ⟨h,e⟩
  apply Setoid.le_def.mpr
  intro x y u;rcases u with u|u|u
  · exact h u
  · exact Q.trans (h u.1) (Q.trans e (h u.2))
  exact Q.trans (h u.1) (Q.trans (Q.symm e) (h u.2))
set_option maxHeartbeats 600000 in
theorem le_grow (P : Part n) (a : Edge n) : P≤grow P a := (grow_le.mp le_rfl).1
set_option maxHeartbeats 600000 in
theorem grow_edge (P : Part n) (a : Edge n) : grow P a a.1 a.2 := (grow_le.mp le_rfl).2
set_option maxHeartbeats 600000 in
theorem grow_unique {a b : Edge n} (h : grow P a b.1 b.2) (hn : ¬ P b.1 b.2) :
    grow P a=grow P b := by
  refine le_antisymm (grow_le.mpr ⟨le_grow _ _,?_⟩) (grow_le.mpr ⟨le_grow _ _,h⟩)
  rcases h with h|h|h
  · exact False.elim (hn h)
  · exact .inr (.inl ⟨P.symm h.1,P.symm h.2⟩)
  exact .inr (.inr ⟨h.2,h.1⟩)
set_option maxHeartbeats 600000 in
def conn (f : Word n r) (s : ℕ) : Part n where
  r := Relation.EqvGen (fun i j => ∃ t : Fin r, t.val<s ∧ f t=(i,j))
  iseqv := ⟨.refl,fun h => .symm _ _ h,fun h g => .trans _ _ _ h g⟩
set_option maxHeartbeats 600000 in
theorem conn_le {f : Word n r} {s : ℕ} :
    conn f s ≤ P ↔ ∀ t : Fin r, t.val<s → P (f t).1 (f t).2 := by
  constructor
  · intro h t ht;exact h (.rel _ _ ⟨t,ht,rfl⟩)
  intro h
  apply Setoid.le_def.mpr
  intro i j e
  change Relation.EqvGen _ _ _ at e
  induction e with
  | rel x y hxy => obtain ⟨t,ht,he⟩ := hxy;simpa [he] using h t ht
  | refl => exact P.refl _
  | symm _ _ _ ih => exact P.symm ih
  | trans _ _ _ _ _ ih jh => exact P.trans ih jh
set_option maxHeartbeats 600000 in
theorem conn_mono (f : Word n r) : Monotone (conn f) := by
  intro s t h
  exact conn_le.mpr (fun i hi => conn_le.mp le_rfl i (lt_of_lt_of_le hi h))
set_option maxHeartbeats 600000 in
theorem conn_zero (f : Word n r) : conn f 0=⊥ :=
  bot_unique (conn_le.mpr (fun i hi => by omega))
set_option maxHeartbeats 600000 in
theorem conn_succ (f : Word n r) (i : Fin r) :
    conn f (i.val+1)=grow (conn f i.val) (f i) := by
  apply le_antisymm
  · apply conn_le.mpr
    intro t ht
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h|h
    · exact le_grow _ _ (conn_le.mp le_rfl t h)
    rw [Fin.ext h];exact grow_edge _ _
  exact grow_le.mpr ⟨conn_mono f (by omega),conn_le.mp le_rfl i (by omega)⟩
end LiuCas
end

/- Rank -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {P Q : Part n}
set_option maxHeartbeats 800000 in
noncomputable def block (P : Part n) (i : Fin n) := Finset.univ.filter (fun j => P j i)
set_option maxHeartbeats 800000 in
theorem mem_block {i j : Fin n} : j∈block P i ↔ P j i := by simp [block]
set_option maxHeartbeats 800000 in
theorem block_ne (P : Part n) (i : Fin n) : (block P i).Nonempty := ⟨i,mem_block.mpr (P.refl _)⟩
set_option maxHeartbeats 800000 in
noncomputable def least (P : Part n) (i : Fin n) := (block P i).min' (block_ne P i)
set_option maxHeartbeats 800000 in
theorem least_rel (P : Part n) (i : Fin n) : P (least P i) i := mem_block.mp (Finset.min'_mem _ _)
set_option maxHeartbeats 800000 in
theorem least_le {i j : Fin n} (h : P j i) : least P i≤j := Finset.min'_le _ _ (mem_block.mpr h)
set_option maxHeartbeats 800000 in
theorem least_eq {i j : Fin n} (h : P i j) : least P i=least P j :=
  le_antisymm (least_le (P.trans (least_rel _ _) (P.symm h))) (least_le (P.trans (least_rel _ _) h))
set_option maxHeartbeats 800000 in
noncomputable def active (P : Part n) :=
  Finset.univ.filter (fun i => ∃ j, j < i ∧ P j i)
set_option maxHeartbeats 800000 in
noncomputable def rk (P : Part n) := (active P).card
set_option maxHeartbeats 800000 in
theorem mem_active {i : Fin n} : i∈active P ↔ ∃ j, j < i ∧ P j i := by simp [active]
set_option maxHeartbeats 800000 in
theorem least_free (P : Part n) (i : Fin n) : least P i ∉ active P := by
  intro h;obtain ⟨j,hj,he⟩ := mem_active.mp h
  exact (not_lt_of_ge (least_le (P.trans he (least_rel P i)))) hj
set_option maxHeartbeats 800000 in
theorem free_least {i : Fin n} (h : i∉active P) : least P i=i := by
  exact le_antisymm (least_le (P.refl i)) (le_of_not_gt (fun h' => h (mem_active.mpr ⟨_,h',least_rel _ _⟩)))
set_option maxHeartbeats 800000 in
theorem active_mono (h : P≤Q) : active P⊆active Q := by
  intro i hi;obtain ⟨j,hj,he⟩ := mem_active.mp hi
  exact mem_active.mpr ⟨j,hj,h he⟩
set_option maxHeartbeats 800000 in
theorem rk_strict (h : P<Q) : rk P<rk Q := by
  apply Finset.card_lt_card
  refine ⟨active_mono h.le,?_⟩
  intro hs;apply h.not_ge;apply Setoid.le_def.mpr
  intro i j hij
  have hq := Q.trans (h.le (least_rel P i)) (Q.trans hij (Q.symm (h.le (least_rel P j))))
  have he : least P i=least P j := by
    rw [← free_least (P:=Q) (i:=least P i) (fun x => least_free P i (hs x)),
        ← free_least (P:=Q) (i:=least P j) (fun x => least_free P j (hs x))]
    exact least_eq hq
  exact P.trans (P.symm (least_rel P i)) (he.symm ▸ least_rel P j)
set_option maxHeartbeats 800000 in
theorem rk_eq (h : P≤Q) (hh : rk Q≤rk P) : P=Q :=
  h.eq_or_lt.resolve_right (fun he => (not_lt_of_ge hh) (rk_strict he))
set_option maxHeartbeats 800000 in
theorem rk_bot : rk (⊥ : Part n)=0 := by
  unfold rk;rw [Finset.card_eq_zero];ext i;simp [mem_active,Setoid.bot_def]
set_option maxHeartbeats 800000 in
theorem rk_lt (P : Part n) (hn : 1≤n) : rk P<n := by
  have h : active P ⊂ Finset.univ := ⟨Finset.subset_univ _,
    fun e => least_free P ⟨0,hn⟩ (e (Finset.mem_univ _))⟩
  simpa [rk] using Finset.card_lt_card h
set_option maxHeartbeats 800000 in
theorem grow_active (P : Part n) (a : Edge n) :
    active (grow P a)⊆insert (max (least P a.1) (least P a.2)) (active P) := by
  intro i hi
  by_cases hf : i∈active P
  · exact Finset.mem_insert_of_mem hf
  obtain ⟨j,hj,he⟩ := mem_active.mp hi
  have e := free_least hf
  apply Finset.mem_insert.mpr;left
  rcases he with h|h|h
  · exact False.elim (hf (mem_active.mpr ⟨_,hj,h⟩))
  · have h1 := least_le h.1
    have h2 := least_eq h.2
    rw [h2,e,max_eq_right (by omega)]
  have h1 := least_le h.1
  have h2 := least_eq h.2
  rw [h2,e,max_eq_left (by omega)]
set_option maxHeartbeats 800000 in
theorem rk_grow (P : Part n) (a : Edge n) : rk (grow P a)≤rk P+1 :=
  (Finset.card_le_card (grow_active _ _)).trans (Finset.card_insert_le _ _)
set_option maxHeartbeats 800000 in
theorem rk_conn (f : Word n r) (s : ℕ) (hs : s≤r) : rk (conn f s)≤s := by
  induction s with
  | zero => rw [conn_zero,rk_bot]
  | succ s ih =>
    rw [conn_succ f ⟨s,hs⟩]
    exact (rk_grow _ _).trans (Nat.succ_le_succ (ih (by omega)))
end LiuCas
end

/- Mon -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E : Type} [Field E] {P Q : Part n} {l f : Word n r}
set_option maxHeartbeats 900000 in
def born (f : Word n r) (i : Fin r) (a : Edge n) :=
  ¬conn f i.val a.1 a.2 ∧ conn f (i.val+1) a.1 a.2
set_option maxHeartbeats 900000 in
noncomputable def mat (E : Type) [Field E] (l f : Word n r) :=
  Matrix.of fun i j : Fin r => if born f i (l j) then (1:E) else 0
set_option maxHeartbeats 900000 in
noncomputable def mon (E : Type) [Field E] (l f : Word n r) := (mat E l f).det
set_option maxHeartbeats 900000 in
theorem mon_sign (E : Type) [Field E] (l f : Word n r) (s : Equiv.Perm (Fin r)) :
    mon E (l ∘ s) f=(((Equiv.Perm.sign s : ℤˣ):ℤ):E)*mon E l f :=
  Matrix.det_permute' _ (mat E l f)
set_option maxHeartbeats 900000 in
theorem mon_row (h : mon E l f≠0) (i : Fin r) : ∃ j, born f i (l j) := by
  by_contra! hn
  exact h (Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [mat,hn j]))
set_option maxHeartbeats 900000 in
theorem mon_col (h : mon E l f≠0) (j : Fin r) : ∃ i, born f i (l j) := by
  by_contra! hn
  exact h (Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp [mat,hn i]))
set_option maxHeartbeats 900000 in
theorem born_le {i : Fin r} {a : Edge n} (h : born f i a) :
    conn f (i.val+1)=grow (conn f i.val) a := by
  have ht := h.2
  rw [conn_succ] at ht
  rw [conn_succ];exact grow_unique ht h.1
set_option maxHeartbeats 900000 in
theorem mon_part (h : mon E l f≠0) : conn f r=conn l r := by
  apply le_antisymm
  · suffices ∀ s, s≤r → conn f s≤conn l r from this r le_rfl
    intro s hs
    induction s with
    | zero => rw [conn_zero];exact bot_le
    | succ s ih =>
      obtain ⟨j,hj⟩ := mon_row h ⟨s,hs⟩
      rw [born_le hj];exact grow_le.mpr ⟨ih (by omega),conn_le.mp le_rfl j j.isLt⟩
  apply conn_le.mpr
  intro j _
  obtain ⟨i,hi⟩ := mon_col h j
  exact conn_mono f (show i.val+1≤r from i.isLt) hi.2
set_option maxHeartbeats 900000 in
theorem mon_rk (h : mon E l f≠0) (s : ℕ) (hs : s≤r) : rk (conn f s)=s := by
  apply le_antisymm (rk_conn _ _ hs)
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    obtain ⟨j,hj⟩ := mon_row h ⟨s,hs⟩
    have he : conn f s < conn f (s+1) :=
      lt_of_le_not_ge (conn_mono _ (by omega)) (fun he => hj.1 (he hj.2))
    exact lt_of_le_of_lt (ih (by omega)) (rk_strict he)
set_option maxHeartbeats 900000 in
theorem mon_top (E : Type) [Field E] (hn : 1≤n) (hr : n≤r) (l f : Word n r) :
    mon E l f=0 := by
  by_contra h;have := rk_lt (conn f r) hn;rw [mon_rk h r le_rfl] at this;omega
end LiuCas
end

/- Defs -/
section
namespace LiuCas
open Classical
set_option maxHeartbeats 1000000 in
abbrev T (n r : ℕ) (W : Type) := Word n r → W
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1000000 in
noncomputable def term (E : Type) [Field E] [Module E W] (l : Word n r) (w : W) : T n r W :=
  fun f => mon E l f • w
set_option maxHeartbeats 1000000 in
noncomputable def os (E : Type) [Field E] (W : Type) [AddCommGroup W] [Module E W] (n r : ℕ) :=
  Submodule.span E {x : T n r W | ∃ l w, ∀ f, x f=term E l w f}
variable (B : Fin n → Fin n → Module.End E W)
set_option maxHeartbeats 1000000 in
def K (r : ℕ) := {x : T n r W | x∈os E W n r ∧ ∀ f i, i.val=0 →
  x f ∈ LinearMap.range (B (f i).1 (f i).2)}
set_option maxHeartbeats 1000000 in
noncomputable def gen (R : Fin n → Fin n → Prop) (g : Equiv.Perm (Fin n))
    (p : Fin r → Fin n) (w : W) (f : Word n r) :=
  ∑ z : Fin r → Fin n, if ∀ i, z i < p i ∧ R (g (z i)) (g (p i)) then
    let l := fun i => (g (z i),g (p i))
    mon E l f • ((List.ofFn (fun i => B (l i).1 (l i).2)).prod w)
  else 0
set_option maxHeartbeats 1000000 in
noncomputable def span (r : ℕ) := Submodule.span E {x : T n r W |
  ∃ g p w, StrictAnti p ∧ x=gen B (fun _ _ => True) g p w}
set_option maxHeartbeats 1000000 in
noncomputable def part (r : ℕ) (R : Part n) := Submodule.span E {x : T n r W |
  ∃ g p w, StrictAnti p ∧
  (∀ i, i ∈ Set.range p ↔ ∃ j, j < i ∧ R (g j) (g i)) ∧ x=gen B R.r g p w}
set_option maxHeartbeats 1000000 in
def pull (g : Equiv.Perm (Fin n)) (R : Part n) : Part n where
  r i j := R (g i) (g j)
  iseqv := ⟨fun _ => R.refl _,fun h => R.symm h,fun h h' => R.trans h h'⟩
set_option maxHeartbeats 1000000 in
theorem forest {R : Part n} (g : Equiv.Perm (Fin n)) (p z : Fin r → Fin n)
    (hp : ∀ i, i ∈ Set.range p ↔ ∃ j, j < i ∧ R (g j) (g i))
    (hz : ∀ i, z i < p i ∧ R (g (z i)) (g (p i))) :
    conn (fun i => (g (z i),g (p i))) r=R := by
  let l : Word n r := fun i => (g (z i),g (p i))
  have he : conn l r≤R := conn_le.mpr (fun i _ => (hz i).2)
  have hm : pull g (conn l r)≤pull g R := Setoid.le_def.mpr (fun h => he h)
  have hs : active (pull g R)⊆active (pull g (conn l r)) := by
    intro i hi
    obtain ⟨t,rfl⟩ := (hp i).mpr (mem_active.mp hi)
    exact mem_active.mpr ⟨z t,(hz t).1,conn_le.mp (le_refl (conn l r)) t t.isLt⟩
  have hh := rk_eq hm (Finset.card_le_card hs)
  apply Setoid.ext
  intro i j
  have h := Setoid.ext_iff.mp hh (g.symm i) (g.symm j)
  change conn l r (g (g.symm i)) (g (g.symm j)) ↔ R (g (g.symm i)) (g (g.symm j)) at h
  simpa [l] using h
set_option maxHeartbeats 1000000 in
theorem part_support (R : Part n) {x : T n r W} (hx : x∈part B r R) :
    ∀ f, x f ≠ 0 → conn f r=R := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,p,w,_,hp,rfl⟩ := hx
    intro f hn
    by_contra hh;apply hn
    apply Finset.sum_eq_zero
    intro z _
    split
    next hz =>
      have he : mon E (fun i => (g (z i),g (p i))) f=0 := by
        by_contra h;exact hh ((mon_part h).trans (forest g p z hp hz))
      simp [he]
    rfl
  | zero => simp
  | add x y _ _ hx hy =>
    intro f hn;by_contra hh
    exact hn (by simp [not_not.mp (mt (hx f) hh),not_not.mp (mt (hy f) hh)])
  | smul a x _ hx =>
    intro f hn;by_contra hh
    exact hn (by simp [not_not.mp (mt (hx f) hh)])
set_option maxHeartbeats 1000000 in
theorem K_top (hn : 1≤n) (hr : n≤r) : K B r={0} := by
  ext x;constructor
  · intro hx;have ho := hx.1;clear hx
    change x=0
    induction ho using Submodule.span_induction with
    | mem x hx => obtain ⟨l,w,h⟩ := hx;funext f;rw [h,term,mon_top E hn hr];simp
    | zero => rfl
    | add _ _ _ _ h g => simp [h,g]
    | smul _ _ _ h => simp [h]
  intro h;rw [show x=0 from h]
  exact ⟨Submodule.zero_mem _,fun _ _ _ => Submodule.zero_mem _⟩
end LiuCas
end

/- Flag -/
section
namespace LiuCas
open Classical
set_option maxHeartbeats 900000 in
abbrev Flag (n r : ℕ) := Fin r → Part n
set_option maxHeartbeats 900000 in
abbrev Raw (n r : ℕ) (W : Type) := Flag n r → W
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 900000 in
def sat (f : Word n r) : Flag n r := fun i => conn f (i.val+1)
set_option maxHeartbeats 900000 in
theorem sat_mono (f : Word n r) : Monotone (sat f) :=
  fun _ _ h => conn_mono f (Nat.succ_le_succ h)
set_option maxHeartbeats 900000 in
noncomputable def bit (E : Type) [Field E] (P : Part n) (a : Edge n) :=
  if a.1≠a.2 ∧ P a.1 a.2 then (1:E) else 0
set_option maxHeartbeats 900000 in
theorem bit_bot (E : Type) [Field E] (a : Edge n) : bit E ⊥ a=0 := by
  simp [bit,Setoid.bot_def]
set_option maxHeartbeats 900000 in
noncomputable def full (E : Type) [Field E] (l : Word n r) (F : Flag n r) :=
  Matrix.of fun i j => bit E (F i) (l j)
set_option maxHeartbeats 900000 in
noncomputable def vol (E : Type) [Field E] (l : Word n r) (F : Flag n r) :=
  (full E l F).det
set_option maxHeartbeats 900000 in
noncomputable def lower (E : Type) [Field E] (r : ℕ) :=
  Matrix.of fun i j : Fin r => if j ≤ i then (1:E) else 0
set_option maxHeartbeats 900000 in
theorem lower_det (E : Type) [Field E] (r : ℕ) : (lower E r).det=1 := by
  rw [Matrix.det_of_isLowerTriangular _ (by
    intro i j h
    exact ite_eq_right (not_le.mpr h))]
  simp [lower]
set_option maxHeartbeats 900000 in
theorem bit_diff (E : Type) [Field E] (f : Word n r) (i : Fin r) (a : Edge n) :
    bit E (conn f (i.val+1)) a - bit E (conn f i.val) a = if born f i a then 1 else 0 := by
  unfold bit born
  by_cases h : conn f i.val a.1 a.2
  · have ht := conn_mono f (Nat.le_succ i.val) h;simp [h,ht]
  have hn : a.1≠a.2 := fun e => h (by rw [e])
  simp [hn,h]
set_option maxHeartbeats 900000 in
theorem prefix_mul (E : Type) [Field E] (l f : Word n r) :
    full E l (sat f)=lower E r * mat E l f := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_fin_eq_sum_range]
  let v : ℕ → E := fun s => bit E (conn f s) (l j)
  have hi : i.val+1≤r := i.isLt
  have hs : Finset.range (i.val+1)⊆Finset.range r := Finset.range_mono hi
  have he := Finset.sum_range_sub v (i.val+1)
  have hz : v 0=0 := by simp [v,conn_zero,bit_bot]
  rw [hz,sub_zero] at he
  change v (i.val+1)=_
  rw [← he]
  symm
  refine (Finset.sum_subset hs ?_).symm.trans ?_
  · intro s h₁ h₂
    have hr := Finset.mem_range.mp h₁
    rw [dite_eq_left hr]
    have hn : ¬ (⟨s,hr⟩ : Fin r) ≤ i := by change ¬ s ≤ i.val;simp at h₂;omega
    simp [lower,hn]
  apply Finset.sum_congr rfl
  intro s hs'
  have h₁ := Finset.mem_range.mp hs'
  have hr := Finset.mem_range.mp (hs hs')
  rw [dite_eq_left hr]
  have hle : (⟨s,hr⟩ : Fin r) ≤ i := Nat.le_of_lt_succ h₁
  simp only [lower,Matrix.of_apply,ite_eq_left hle,one_mul]
  exact (bit_diff E f ⟨s,hr⟩ (l j)).symm
set_option maxHeartbeats 900000 in
theorem sat_vol (E : Type) [Field E] (l f : Word n r) :
    vol E l (sat f)=mon E l f := by
  rw [vol,prefix_mul,Matrix.det_mul,lower_det,one_mul];rfl
end LiuCas
end

/- Jump -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1100000 in
noncomputable def jumps (P Q : Part n) :=
  (Finset.univ.filter (fun a : Edge n => Q a.1 a.2)).image (grow P)
set_option maxHeartbeats 1100000 in
theorem jump_mem {P Q S : Part n} : S∈jumps P Q ↔ ∃ a : Edge n, Q a.1 a.2 ∧ grow P a=S := by
  simp [jumps]
set_option maxHeartbeats 1100000 in
theorem bit_jump (E : Type) [Field E] {P Q : Part n} (h : P≤Q) (a : Edge n) :
    bit E Q a=bit E P a+∑ S∈jumps P Q, (bit E S a-bit E P a) := by
  by_cases hp : P a.1 a.2
  · have he (S) (hs : S∈jumps P Q) : bit E S a-bit E P a=0 := by
      obtain ⟨b,_,rfl⟩ := jump_mem.mp hs
      simp [bit,hp,le_grow P b hp]
    rw [Finset.sum_eq_zero he,add_zero];simp [bit,hp,h hp]
  have hn : a.1 ≠ a.2 := fun e => hp (by rw [e])
  by_cases hq : Q a.1 a.2
  · rw [Finset.sum_eq_single_of_mem (grow P a) (jump_mem.mpr ⟨a,hq,rfl⟩)]
    · simp [bit,hp,hn,hq,grow_edge]
    intro S hs he
    obtain ⟨b,_,rfl⟩ := jump_mem.mp hs
    have hx : ¬ grow P b a.1 a.2 := fun e => he (grow_unique e hp)
    simp [bit,hp,hx]
  have he (S) (hs : S∈jumps P Q) : bit E S a-bit E P a=0 := by
    obtain ⟨b,hb,rfl⟩ := jump_mem.mp hs
    have hx : ¬ grow P b a.1 a.2 := fun e => hq (grow_le.mpr ⟨h,hb⟩ e)
    simp [bit,hp,hx]
  rw [Finset.sum_eq_zero he,add_zero];simp [bit,hp,hq]
set_option maxHeartbeats 1100000 in
noncomputable def detRow (M : Matrix (Fin r) (Fin r) E) (i : Fin r) : (Fin r → E) →ₗ[E] E where
  toFun v := (M.updateRow i v).det
  map_add' := Matrix.det_updateRow_add _ _
  map_smul' := Matrix.det_updateRow_smul _ _
set_option maxHeartbeats 1100000 in
theorem update_vol (E : Type) [Field E] (l : Word n r) (F : Flag n r) (i : Fin r) (P : Part n) :
    vol E l (Function.update F i P)=detRow (full E l F) i (fun j => bit E P (l j)) := by
  change _=(Matrix.updateRow _ _ _).det
  unfold vol;congr 1;ext a b
  by_cases h : a=i <;> simp [full,Matrix.updateRow_apply,h]
set_option maxHeartbeats 1100000 in
theorem old_zero (E : Type) [Field E] (l : Word n r) (F : Flag n r) (i : Fin r) (P : Part n)
    (hp : P=⊥ ∨ ∃ j, j≠i ∧ P=F j) :
    vol E l (Function.update F i P)=0 := by
  unfold vol
  rcases hp with rfl|⟨j,hj,rfl⟩
  · exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [full,bit_bot])
  exact Matrix.det_zero_of_row_eq hj (by funext a;simp [full,hj])
set_option maxHeartbeats 1100000 in
theorem vol_jump (E : Type) [Field E] (l : Word n r) (F : Flag n r) (i : Fin r) (P : Part n)
    (hp : P=⊥ ∨ ∃ j, j≠i ∧ P=F j) (hle : P≤F i) :
    vol E l F=∑ S∈jumps P (F i),vol E l (Function.update F i S) := by
  let v (Q : Part n) := fun j => bit E Q (l j)
  let L := detRow (full E l F) i
  have he : v (F i)=v P+∑ S∈jumps P (F i),(v S-v P) := by
    funext j;simpa only [v,Pi.add_apply,Finset.sum_apply,Pi.sub_apply] using bit_jump E hle (l j)
  have hz : L (v P)=0 := by rw [show L (v P)=_ from (update_vol E l F i P).symm];exact old_zero _ _ _ _ _ hp
  have hd : vol E l F=L (v (F i)) := by simpa using update_vol E l F i (F i)
  rw [hd,he,map_add,hz,zero_add,map_sum]
  apply Finset.sum_congr rfl;intro S _
  rw [map_sub,hz,sub_zero,update_vol]
end LiuCas
end

/- Refine -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {W : Type} [AddCommGroup W] {F : Flag n r} {i : Fin r}
set_option maxHeartbeats 950000 in
def Splits (x : Raw n r W) := ∀ (F : Flag n r) i P, (P=⊥ ∨ ∃ j, j≠i ∧ P=F j) → P≤F i →
  x F=∑ S∈jumps P (F i),x (Function.update F i S)
set_option maxHeartbeats 950000 in
theorem conn_update (f : Word n r) (i : Fin r) (a : Edge n) (j : ℕ) (hj : j ≤ i.val) :
    conn (Function.update f i a) j=conn f j := by
  have he (t : Fin r) (ht : t.val<j) : Function.update f i a t=f t :=
    Function.update_of_ne (by intro e;subst t;omega) _ _
  apply le_antisymm <;> apply conn_le.mpr <;> intro t ht
  · rw [he t ht];exact conn_le.mp le_rfl t ht
  rw [← he t ht];exact conn_le.mp le_rfl t ht
set_option maxHeartbeats 950000 in
def Prefix (F : Flag n r) (f : Word n r) (s : ℕ) := ∀ j : Fin r, j.val<s → F j=sat f j
set_option maxHeartbeats 950000 in
theorem prefix_extend (f : Word n r) (hp : Prefix F f i.val) (a : Edge n) :
    Prefix (Function.update F i (grow (conn f i.val) a)) (Function.update f i a) (i.val+1) := by
  intro j hj
  by_cases e : j=i
  · subst j;rw [Function.update_self,sat,conn_succ,conn_update _ _ _ _ le_rfl,Function.update_self]
  have hh : j.val < i.val := by omega
  rw [Function.update_of_ne e,hp j hh,sat,sat,conn_update _ _ _ _ hh]
set_option maxHeartbeats 950000 in
theorem prefix_previous (f : Word n r) (hp : Prefix F f i.val) :
    (conn f i.val=⊥ ∨ ∃ j, j < i ∧ conn f i.val=F j) ∧
    ∀ j, j < i → F j ≤ conn f i.val := by
  constructor
  · by_cases h : i.val=0
    · left;rw [h,conn_zero]
    let j : Fin r := ⟨i.val-1,by omega⟩
    have he : j.val+1=i.val := Nat.sub_add_cancel (by omega)
    right;refine ⟨j,by omega,?_⟩
    rw [hp j (by omega),sat,he]
  intro j hj
  rw [hp j hj,sat];exact conn_mono f hj
set_option maxHeartbeats 950000 in
theorem mono_update (hf : Monotone F) (S : Part n) (hl : ∀ j, j < i → F j≤S)
    (hu : S≤F i) : Monotone (Function.update F i S) := by
  intro a b h
  by_cases e : b=i
  · subst b
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    rw [Function.update_self,Function.update_of_ne h.ne];exact hl a h
  rw [Function.update_of_ne e]
  by_cases e' : a=i
  · subst a;rw [Function.update_self];exact hu.trans (hf h)
  rw [Function.update_of_ne e'];exact hf h
set_option maxHeartbeats 950000 in
theorem refine_zero {x : Raw n r W} (hx : Splits x) (hz : ∀ f, x (sat f)=0)
    (s : ℕ) (f : Word n r) (F : Flag n r) (hf : Monotone F) (hp : Prefix F f s) : x F=0 := by
  by_cases h : s<r
  · let i : Fin r := ⟨s,h⟩
    obtain ⟨hprev,hl⟩ := prefix_previous (i:=i) f hp
    have hu : conn f i.val≤F i := by
      rcases hprev with e|⟨j,hj,e⟩
      · rw [e];exact bot_le
      rw [e];exact hf hj.le
    have hp' : conn f i.val=⊥ ∨ ∃ j, j≠i ∧ conn f i.val=F j := by
      rcases hprev with e|⟨j,hj,e⟩
      · exact .inl e
      exact .inr ⟨j,hj.ne,e⟩
    rw [hx F i _ hp' hu]
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨a,ha,rfl⟩ := jump_mem.mp hS
    exact refine_zero hx hz (s+1) _ _
      (mono_update hf _ (fun j hj => (hl j hj).trans (le_grow _ _)) (grow_le.mpr ⟨hu,ha⟩))
      (prefix_extend (i:=i) f hp a)
  have he : F=sat f := funext (fun j => hp j (by omega))
  rw [he,hz]
termination_by r-s
decreasing_by omega
end LiuCas
end

/- Lift -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 900000 in
noncomputable def rawTerm (E : Type) [Field E] [Module E W] (l : Word n r) (w : W) :
    Raw n r W := fun F => vol E l F • w
set_option maxHeartbeats 900000 in
noncomputable def forms (E : Type) [Field E] (W : Type) [AddCommGroup W] [Module E W] (n r : ℕ) :=
  Submodule.span E {x : Raw n r W | ∃ l w, x=rawTerm E l w}
set_option maxHeartbeats 900000 in
def read (E : Type) [Field E] [Module E W] : Raw n r W →ₗ[E] T n r W where
  toFun x f := x (sat f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
set_option maxHeartbeats 900000 in
theorem read_term (l : Word n r) (w : W) : read E (rawTerm E l w)=term E l w := by
  funext f;change vol E l (sat f) • w=mon E l f • w;rw [sat_vol]
set_option maxHeartbeats 900000 in
theorem forms_os (E W : Type) [Field E] [AddCommGroup W] [Module E W] (n r : ℕ) :
    Submodule.map (read E) (forms E W n r)=os E W n r := by
  unfold forms os;rw [Submodule.map_span];congr 1;ext x
  constructor
  · rintro ⟨_,⟨l,w,rfl⟩,rfl⟩
    exact ⟨l,w,congrFun (read_term _ _)⟩
  rintro ⟨l,w,h⟩;exact ⟨_,⟨l,w,rfl⟩,(read_term _ _).trans (funext h).symm⟩
set_option maxHeartbeats 900000 in
theorem forms_split {x : Raw n r W} (hx : x ∈ forms E W n r) : Splits x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,w,rfl⟩ := h
    intro F i P hp hle
    simp only [rawTerm,vol_jump E l F i P hp hle,Finset.sum_smul]
  | zero => intro F i P _ _;simp
  | add x y _ _ hx hy =>
    intro F i P hp hle
    simp only [Pi.add_apply,Finset.sum_add_distrib,hx F i P hp hle,hy F i P hp hle]
  | smul a x _ hx =>
    intro F i P hp hle
    simp only [Pi.smul_apply,hx F i P hp hle,Finset.smul_sum]
set_option maxHeartbeats 900000 in
theorem read_forms {x : Raw n r W} (hx : x∈forms E W n r) : read E x∈os E W n r := by
  rw [← forms_os];exact ⟨x,hx,rfl⟩
set_option maxHeartbeats 900000 in
theorem rep_exists (E W : Type) [Field E] [AddCommGroup W] [Module E W] (n r : ℕ) :
    ∃ l : T n r W →ₗ[E] Raw n r W, ∀ x ∈ os E W n r, l x ∈ forms E W n r ∧ read E (l x)=x := by
  let a := forms E W n r
  let b := os E W n r
  let f : a →ₗ[E] b := ((read E).comp a.subtype).codRestrict b (fun x => read_forms x.property)
  have hf : Function.Surjective f := by
    intro y
    have h : (y:T n r W)∈os E W n r := y.property
    rw [← forms_os] at h
    obtain ⟨x,hx,he⟩ := h
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨l,hl⟩ := (a.subtype.comp g).exists_extend
  refine ⟨l,fun x hx => ?_⟩
  let y : b := ⟨x,hx⟩
  have he : l x=(g y).val := LinearMap.congr_fun hl y
  rw [he];exact ⟨(g y).property,congrArg Subtype.val (LinearMap.congr_fun hg y)⟩
set_option maxHeartbeats 900000 in
noncomputable def rep (E : Type) [Field E] [Module E W] : T n r W →ₗ[E] Raw n r W :=
  (rep_exists E W n r).choose
set_option maxHeartbeats 900000 in
theorem rep_spec {x : T n r W} (hx : x∈os E W n r) :
    rep E x ∈ forms E W n r ∧ read E (rep E x)=x := (rep_exists E W n r).choose_spec x hx
set_option maxHeartbeats 900000 in
theorem rep_read {x : Raw n r W} (hx : x∈forms E W n r) {F : Flag n r} (hf : Monotone F)
    (hn : 1≤n) : rep E (read E x) F=x F := by
  obtain ⟨hy,he⟩ := rep_spec (read_forms hx)
  have hz := forms_split ((forms E W n r).sub_mem hy hx)
  apply sub_eq_zero.mp
  exact refine_zero hz (fun f => sub_eq_zero.mpr (congrFun he f)) 0
    (fun _ => (⟨0,hn⟩,⟨0,hn⟩)) F hf (fun _ h => by omega)
end LiuCas
end

/- Residue -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 900000 in
theorem refine_mem {x : Raw n r W} (hx : Splits x) (P : Submodule E W) (a : Edge n) (j₀ : Fin r)
    (hz : ∀ f, f j₀=a → x (sat f) ∈ P)
    (s : ℕ) (f : Word n r) (F : Flag n r) (hf : Monotone F) (hp : Prefix F f s) (he : f j₀=a) (hj₀ : j₀.val<s) : x F∈P := by
  by_cases h : s<r
  · let i : Fin r := ⟨s,h⟩
    obtain ⟨hprev,hl⟩ := prefix_previous (i:=i) f hp
    have hu : conn f i.val≤F i := by
      rcases hprev with e|⟨j,hj,e⟩
      · rw [e];exact bot_le
      rw [e];exact hf hj.le
    have hp' : conn f i.val=⊥ ∨ ∃ j, j≠i ∧ conn f i.val=F j := by
      rcases hprev with e|⟨j,hj,e⟩
      · exact .inl e
      exact .inr ⟨j,hj.ne,e⟩
    rw [hx F i _ hp' hu]
    apply Submodule.sum_mem
    intro S hS
    obtain ⟨b,ha,rfl⟩ := jump_mem.mp hS
    exact refine_mem hx P a j₀ hz (s+1) _ _
      (mono_update hf _ (fun j hj => (hl j hj).trans (le_grow _ _)) (grow_le.mpr ⟨hu,ha⟩))
      (prefix_extend (i:=i) f hp b)
      (by rw [Function.update_of_ne (by exact ne_of_lt (show j₀ < i from hj₀)),he]) (by omega)
  have hh : F=sat f := funext (fun j => hp j (by omega))
  rw [hh];exact hz f he
termination_by r-s
decreasing_by omega
set_option maxHeartbeats 900000 in
noncomputable def atom (a : Edge n) := grow ⊥ a
set_option maxHeartbeats 900000 in
theorem sat_head (f : Word n (r+1)) : sat f 0=atom (f 0) := by
  rw [sat,conn_succ,Fin.val_zero,conn_zero];rfl
variable {B : Fin n → Fin n → Module.End E W}
set_option maxHeartbeats 900000 in
theorem residue {x : T n (r+1) W} (hx : x∈K B (r+1))
    {F : Flag n (r+1)} (hf : Monotone F) (a : Edge n) (ha : F 0=atom a) :
    rep E x F∈LinearMap.range (B a.1 a.2) := by
  obtain ⟨hg,he⟩ := rep_spec hx.1
  apply refine_mem (forms_split hg) _ a (0:Fin (r+1)) _ 1 (fun _ => a) F hf _ rfl (by simp)
  · intro f h
    change read E (rep E x) f∈_
    rw [he,← h];exact hx.2 f 0 rfl
  intro j hj
  rw [show j=0 by apply Fin.ext;change j.val=0;omega,ha,sat_head]
end LiuCas
end

/- Exterior -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1200000 in
abbrev Operator (E W : Type) [Field E] [AddCommGroup W] [Module E W] (n : ℕ) :=
  Part n → Module.End E W
set_option maxHeartbeats 1200000 in
def dropF (F : Flag n (r+1)) (i : Fin (r+1)) : Flag n r := F ∘ i.succAbove
set_option maxHeartbeats 1200000 in
theorem drop_mono {F : Flag n (r+1)} (h : Monotone F) (i : Fin (r+1)) :
    Monotone (dropF F i) := h.comp (Fin.strictMono_succAbove _).monotone
set_option maxHeartbeats 1200000 in
def capF (F : Flag n r) : Flag n (r+1) := Fin.snoc F ⊤
set_option maxHeartbeats 1200000 in
theorem cap_mono {F : Flag n r} (h : Monotone F) : Monotone (capF F) := by
  intro i j hij
  unfold capF
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last];exact le_top
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge hij) (Fin.castSucc_lt_last j))
    | cast i => rw [Fin.snoc_castSucc,Fin.snoc_castSucc];exact h (Fin.castSucc_le_castSucc_iff.mp hij)
set_option maxHeartbeats 1200000 in
noncomputable def wedge (A : Operator E W n) : Raw n r W →ₗ[E] Raw n (r+1) W where
  toFun x F := ∑ i : Fin (r+1), (-1:E)^i.val • A (F i) (x (dropF F i))
  map_add' x y := by funext F;simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext F
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
set_option maxHeartbeats 1200000 in
noncomputable def del (E : Type) [Field E] [Module E W] : Raw n (r+1) W →ₗ[E] Raw n r W where
  toFun x F := (-1:E)^r • x (capF F)
  map_add' x y := by funext F;simp [smul_add]
  map_smul' c x := by funext F;exact smul_comm _ _ _
set_option maxHeartbeats 1200000 in
theorem wedge_apply (A : Operator E W n) (x : Raw n r W) (F : Flag n (r+1)) :
    wedge A x F=∑ i : Fin (r+1), (-1:E)^i.val • A (F i) (x (dropF F i)) := rfl
set_option maxHeartbeats 1200000 in
theorem del_apply (x : Raw n (r+1) W) (F : Flag n r) :
    del E x F=(-1:E)^r • x (capF F) := rfl
set_option maxHeartbeats 1200000 in
def prepend (a : Edge n) (l : Word n r) : Word n (r+1) := Fin.cons a l
set_option maxHeartbeats 1200000 in
theorem vol_head (E : Type) [Field E] (a : Edge n) (l : Word n r) (F : Flag n (r+1)) :
    vol E (prepend a l) F=∑ i : Fin (r+1), (-1:E)^i.val*bit E (F i) a*vol E l (dropF F i) := by
  rw [vol,Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have he : (full E (prepend a l) F).submatrix i.succAbove Fin.succ=full E l (dropF F i) := by
    ext j k;simp [full,prepend,dropF]
  rw [he];simp [full,prepend,vol]
set_option maxHeartbeats 1200000 in
theorem del_term (E : Type) [Field E] [Module E W] (l : Word n (r+1)) (w : W) :
    del E (rawTerm E l w) = ∑ j : Fin (r+1),
      ((-1:E)^r*((-1:E)^(r+j.val)*bit E ⊤ (l j))) • rawTerm E (l ∘ j.succAbove) w := by
  funext F
  rw [del_apply,rawTerm,vol,Matrix.det_succ_row _ (Fin.last r),Finset.sum_smul,Finset.smul_sum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl;intro j _
  have he : (full E l (capF F)).submatrix (Fin.last r).succAbove j.succAbove=
      full E (l ∘ j.succAbove) F := by
    ext i k;simp [full,capF,Fin.succAbove_last]
  rw [he]
  simp [full,capF,rawTerm,vol,mul_smul]
end LiuCas
end

/- Internal -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W] {R : Part n}
set_option maxHeartbeats 1400000 in
def Inside (R : Part n) (l : Word n r) := ∀ i, R (l i).1 (l i).2
set_option maxHeartbeats 1400000 in
noncomputable def internal (E : Type) [Field E] (W : Type) [AddCommGroup W] [Module E W]
    (R : Part n) (r : ℕ) :=
  Submodule.span E {x : Raw n r W | ∃ l w, Inside R l ∧ x=rawTerm E l w}
set_option maxHeartbeats 1400000 in
theorem internal_forms (E : Type) [Field E] (W : Type) [AddCommGroup W] [Module E W]
    (R : Part n) (r : ℕ) : internal E W R r≤forms E W n r := by
  apply Submodule.span_mono
  rintro _ ⟨l,w,_,rfl⟩;exact ⟨l,w,rfl⟩
set_option maxHeartbeats 1400000 in
theorem internal_top (E : Type) [Field E] (W : Type) [AddCommGroup W] [Module E W]
    (n r : ℕ) : internal E W (⊤:Part n) r=forms E W n r := by
  apply le_antisymm (internal_forms _ _ _ _)
  apply Submodule.span_mono
  rintro _ ⟨l,w,rfl⟩;exact ⟨l,w,fun _ => trivial,rfl⟩
set_option maxHeartbeats 1400000 in
theorem inside_part (l : Word n r) : Inside R l ↔ conn l r≤R :=
  ⟨fun h => conn_le.mpr (fun i _ => h i),fun h i => conn_le.mp h i i.isLt⟩
set_option maxHeartbeats 1400000 in
theorem internal_term (E : Type) [Field E] [Module E W] {l : Word n r} (hl : Inside R l) (w : W) :
    rawTerm E l w∈internal E W R r := Submodule.subset_span ⟨l,w,hl,rfl⟩
set_option maxHeartbeats 1400000 in
theorem del_internal {x : Raw n (r+1) W} (hx : x∈internal E W R (r+1)) :
    del E x∈internal E W R r := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,w,hl,rfl⟩ := h
    rw [del_term]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (internal_term E (l:=l ∘ j.succAbove) (fun i => hl _) w)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add];exact Submodule.add_mem _ h g
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h
set_option maxHeartbeats 1400000 in
noncomputable def edgeOp (a : Edge n) (b : Module.End E W) : Operator E W n :=
  fun P => bit E P a • b
set_option maxHeartbeats 1400000 in
theorem wedge_edge (a : Edge n) (b : Module.End E W) (l : Word n r) (w : W) :
    wedge (edgeOp a b) (rawTerm E l w)=rawTerm E (prepend a l) (b w) := by
  funext F
  rw [wedge_apply,rawTerm,vol_head,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp [edgeOp,rawTerm,mul_smul];exact smul_comm _ _ _
set_option maxHeartbeats 1400000 in
theorem wedge_add (A B : Operator E W n) (x : Raw n r W) :
    wedge (A+B) x=wedge A x + wedge B x := by
  funext F;simp [wedge_apply,smul_add,Finset.sum_add_distrib]
set_option maxHeartbeats 1400000 in
theorem wedge_sum {ι : Type} (s : Finset ι) (A : ι → Operator E W n) (x : Raw n r W) :
    wedge (∑ i∈s,A i) x=∑ i∈s,wedge (A i) x := by
  induction s using Finset.induction_on with
  | empty => funext F;simp [wedge_apply]
  | insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,wedge_add,ih]
set_option maxHeartbeats 1400000 in
def InternalOp (R : Part n) (A : Operator E W n) :=
  ∀ {r} {x : Raw n r W}, x∈internal E W R r → wedge A x∈internal E W R (r+1)
set_option maxHeartbeats 1400000 in
theorem internal_edge {a : Edge n} (ha : R a.1 a.2) (b : Module.End E W) :
    InternalOp R (edgeOp a b) := by
  intro r x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,w,hl,rfl⟩ := h
    rw [wedge_edge]
    apply internal_term
    intro i;induction i using Fin.cases with
    | zero => exact ha
    | succ i => simpa [prepend] using hl i
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add];exact Submodule.add_mem _ h g
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h
set_option maxHeartbeats 1400000 in
theorem internal_sum {ι : Type} (s : Finset ι) (A : ι → Operator E W n)
    (h : ∀ i∈s, InternalOp R (A i)) : InternalOp R (∑ i∈s,A i) := by
  intro r x hx;rw [wedge_sum];exact Submodule.sum_mem _ (fun i hi => h i hi hx)
end LiuCas
end

/- Contra -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1400000 in
theorem cap_drop (F : Flag n (r+1)) (i : Fin (r+1)) :
    dropF (capF F) i.castSucc=capF (dropF F i) := by
  funext j;induction j using Fin.lastCases with
  | last =>
    have he : i.castSucc ≤ (Fin.last r).castSucc := by simpa using Fin.le_last i
    simp only [dropF,Function.comp_apply,Fin.succAbove_of_le_castSucc _ _ he,
      Fin.succ_last,capF,Fin.snoc_last]
  | cast j =>
    have he : i.castSucc.succAbove j.castSucc=(i.succAbove j).castSucc := by
      simp only [Fin.succAbove,Fin.castSucc_lt_castSucc_iff];split <;> simp
    simp only [dropF,Function.comp_apply,he,capF,Fin.snoc_castSucc]
set_option maxHeartbeats 1400000 in
theorem cap_last (F : Flag n r) : dropF (capF F) (Fin.last r)=F := by
  funext i;simp [dropF,capF,Fin.succAbove_last]
set_option maxHeartbeats 1400000 in
theorem sign_sq (E : Type) [Field E] (r : ℕ) : (-1:E)^r*(-1:E)^r=1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
set_option maxHeartbeats 1400000 in
theorem contra (A : Operator E W n) (x : Raw n (r+1) W) (F : Flag n (r+1)) :
    del E (wedge A x) F+wedge A (del E x) F=A ⊤ (x F) := by
  rw [del_apply,wedge_apply,Fin.sum_univ_castSucc,smul_add,cap_last,Fin.val_last,smul_smul,
    sign_sq,one_smul,show capF F (Fin.last (r+1))=⊤ from Fin.snoc_last _ _,wedge_apply,add_right_comm,Finset.smul_sum,← Finset.sum_add_distrib]
  suffices (∑ i : Fin (r+1), ((-1:E)^(r+1) • ((-1:E)^i.castSucc.val •
      A (capF F i.castSucc) (x (dropF (capF F) i.castSucc))) +
      (-1:E)^i.val • A (F i) (del E x (dropF F i))))=0 by rw [this,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  rw [cap_drop,show capF F i.castSucc=F i from Fin.snoc_castSucc _ _ _,del_apply,
    map_smul,Fin.val_castSucc,pow_succ,mul_neg_one,neg_smul,smul_comm,neg_add_cancel]
set_option maxHeartbeats 1400000 in
theorem contra0 (A : Operator E W n) (x : Raw n 0 W) (F : Flag n 0) :
    del E (wedge A x) F=A ⊤ (x F) := by
  rw [del_apply,wedge_apply,Fin.sum_univ_castSucc,cap_last,Fin.val_last,
    show capF F (Fin.last 0)=⊤ from Fin.snoc_last _ _]
  simp
set_option maxHeartbeats 1400000 in
theorem del_sq {x : Raw n (r+2) W} (hx : x∈forms E W n (r+2)) :
    del E (del E x)=0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => simp [h,g]
  | smul _ _ _ h => simp [h]
  | mem x h =>
    obtain ⟨l,w,rfl⟩ := h
    funext F
    have he : vol E l (capF (capF F))=0 := by
      apply Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last (Fin.last r)).ne
      funext j;simp [full,capF]
    simp [del_apply,rawTerm,he]
end LiuCas
end

/- Square -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1300000 in
theorem drop_swap (F : Flag n (r+2)) (i j : Fin (r+1)) (h : i≤j) :
    dropF (dropF F i.castSucc) j = dropF (dropF F j.succ) i := by
  funext k
  simp only [dropF,Function.comp_apply]
  congr 1;apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega
set_option maxHeartbeats 1300000 in
theorem double_cancel (u : Fin (r+2) → Fin (r+1) → W)
    (hu : ∀ i j : Fin (r+1), i≤j → u i.castSucc j+u j.succ i=0) :
    ∑ i, ∑ j, u i j=0 := by
  let f (i : Fin (r+2)) (j : Fin (r+1)) := if i≤j.castSucc then u i j else 0
  let g (i : Fin (r+2)) (j : Fin (r+1)) := if j.castSucc < i then u i j else 0
  have he : u=fun i j => f i j+g i j := by
    funext i j;unfold f g;split_ifs <;> first | omega | simp
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => ∑ j,g i j)]
  have hf : ∑ j, f (Fin.last (r+1)) j=0 :=
    Finset.sum_eq_zero (fun j _ => ite_eq_right (not_le.mpr (Fin.castSucc_lt_last j)))
  have hg : ∑ j, g 0 j=0 := Finset.sum_eq_zero (fun j _ => ite_eq_right (by simp))
  rw [hf,hg,add_zero,zero_add,show (∑ i : Fin (r+1),∑ j,g i.succ j)=∑ j,∑ i : Fin (r+1),g i.succ j from Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro i _
  rw [← Finset.sum_add_distrib];apply Finset.sum_eq_zero;intro j _
  have hh : i.castSucc < j.succ ↔ i≤j := by simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ,Nat.lt_succ_iff]
  unfold f g;simp only [Fin.castSucc_le_castSucc_iff,hh]
  split
  · exact hu _ _ (by assumption)
  simp
set_option maxHeartbeats 1300000 in
def Flat (A : Operator E W n) := ∀ P Q, P≤Q → Commute (A P) (A Q)
set_option maxHeartbeats 1300000 in
theorem square {A : Operator E W n} (hA : Flat A) (x : Raw n r W)
    (F : Flag n (r+2)) (hf : Monotone F) : wedge A (wedge A x) F=0 := by
  simp only [wedge_apply,map_sum,Finset.smul_sum]
  apply double_cancel
  intro i j h
  have h1 : i.castSucc < j.succ := by simp [Fin.lt_def];exact h
  have h2 : dropF F i.castSucc j=F j.succ := by
    rw [dropF,Function.comp_apply,Fin.succAbove_castSucc_of_le _ _ h]
  have h3 : dropF F j.succ i=F i.castSucc := by
    rw [dropF,Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ h1]
  have hc (v : W) : A (F i.castSucc) (A (F j.succ) v)=A (F j.succ) (A (F i.castSucc) v) :=
    LinearMap.congr_fun (hA _ _ (hf h1.le)).eq v
  rw [h2,h3,drop_swap _ _ _ h,map_smul,map_smul,hc,Fin.val_castSucc,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,smul_comm,add_neg_cancel]
end LiuCas
end

/- Cas -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
set_option maxHeartbeats 1100000 in
abbrev Coeff (n : ℕ) (E W : Type) [Field E] [AddCommGroup W] [Module E W] :=
  Fin n → Fin n → Module.End E W
set_option maxHeartbeats 1100000 in
noncomputable def cas (B : Coeff n E W) (s : Finset (Fin n)) := ∑ i∈s,∑ j∈s,B i j
set_option maxHeartbeats 1100000 in
structure Data (B : Coeff n E W) : Prop where
  diag : ∀ i, B i i=0
  sym : ∀ i j, B i j=B j i
  disj : ∀ i j k l, i≠k → i≠l → j≠k → j≠l → Commute (B i j) (B k l)
  braid : ∀ i j k, i≠k → j≠k → Commute (B i j) (B i k+B j k)
  split : ∀ s, IsCompl (LinearMap.ker (cas B s)) (LinearMap.range (cas B s)) ∧
    ∀ x, (cas B s x=0 ↔ ∀ i∈s,∀ j∈s,B i j x=0)
set_option maxHeartbeats 1100000 in
noncomputable def omegaOp (B : Coeff n E W) (s : Finset (Fin n)) : Operator E W n :=
  ∑ i∈s,∑ j∈s,edgeOp (i,j) (B i j)
variable {B : Coeff n E W} {s : Finset (Fin n)} {P Q : Part n} {i j : Fin n}
set_option maxHeartbeats 1100000 in
theorem edge_eval (h : Data B) (P : Part n) (i j : Fin n) :
    edgeOp (i,j) (B i j) P=if P i j then B i j else 0 := by
  by_cases e : i=j
  · subst j;simp [edgeOp,h.diag]
  simp [edgeOp,bit,e,ite_smul]
set_option maxHeartbeats 1100000 in
theorem omega_eval (h : Data B) (s : Finset (Fin n)) (P : Part n) :
    omegaOp B s P=∑ i∈s,∑ j∈s, if P i j then B i j else 0 := by
  simp only [omegaOp,Finset.sum_apply,edge_eval h]
set_option maxHeartbeats 1100000 in
theorem omega_top (h : Data B) (s : Finset (Fin n)) : omegaOp B s ⊤=cas B s := by
  rw [omega_eval h];simp [cas]
set_option maxHeartbeats 1100000 in
theorem commute_sum (a : Module.End E W) (f : Fin n → Module.End E W)
    (hne : i≠j) (hs : i∈s ↔ j∈s) (hp : Commute a (f i+f j))
    (hd : ∀ k∈s, i≠k → j≠k → Commute a (f k)) : Commute a (∑ k∈s,f k) := by
  by_cases hi : i∈s
  · have hj : j∈s.erase i := Finset.mem_erase.mpr ⟨hne.symm,hs.mp hi⟩
    rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hj,← add_assoc]
    apply hp.add_right;apply Commute.sum_right
    intro k hk
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hk
    obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h2
    exact hd _ h4 h3.symm h1.symm
  exact Commute.sum_right _ _ _ (fun k hk => hd k hk
    (by rintro rfl;contradiction) (by rintro rfl;exact hi (hs.mpr hk)))
set_option maxHeartbeats 1100000 in
theorem omega_pair (h : Data B) (hp : P i j) (hs : i∈s ↔ j∈s) :
    Commute (B i j) (omegaOp B s P) := by
  by_cases hne : i=j
  · subst j;rw [h.diag];exact Commute.zero_left _
  let f (k l : Fin n) := if P k l then B k l else 0
  have he (k : Fin n) : Commute (B i j) (f i k+f j k) := by
    by_cases hi : k=i
    · subst k;simp [f,h.diag,P.symm hp,h.sym j i,Commute.refl]
    by_cases hj : k=j
    · subst k;simp [f,h.diag,hp,Commute.refl]
    by_cases hk : P i k
    · simpa [f,hk,P.trans (P.symm hp) hk] using h.braid i j k (Ne.symm hi) (Ne.symm hj)
    have hh : ¬P j k := fun e => hk (P.trans hp e)
    simp only [f,ite_eq_right hk,ite_eq_right hh,add_zero];exact Commute.zero_right _
  rw [omega_eval h]
  apply commute_sum _ (fun k => ∑ l∈s,f k l) hne hs
  · rw [← Finset.sum_add_distrib]
    exact Commute.sum_right _ _ _ (fun k _ => he k)
  intro k hk hi hj
  apply commute_sum _ _ hne hs
  · have hsym (a b : Fin n) : f a b=f b a := by
      have hb : P a b ↔ P b a := ⟨P.symm,P.symm⟩
      simp [f,hb,h.sym a b]
    rw [hsym k i,hsym k j];exact he k
  intro l _ h₁ h₂
  unfold f;split
  · exact h.disj _ _ _ _ hi h₁ hj h₂
  exact Commute.zero_right _
set_option maxHeartbeats 1100000 in
theorem omega_flat (h : Data B) (s : Finset (Fin n)) : Flat (omegaOp B s) := by
  intro P Q hp
  rw [omega_eval h s P]
  apply Commute.sum_left;intro i hi
  apply Commute.sum_left;intro j hj
  split
  next he => exact omega_pair h (hp he) (iff_of_true hi hj)
  exact Commute.zero_left _
end LiuCas
end

/- Adm -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {P R : Part n}
set_option maxHeartbeats 1200000 in
def Resid (B : Coeff n E W) (x : T n r W) := ∀ f i, i.val=0 → x f∈LinearMap.range (B (f i).1 (f i).2)
set_option maxHeartbeats 1200000 in
def adm (B : Coeff n E W) (R : Part n) (r : ℕ) : Submodule E (T n r W) :=
  { carrier := {x | x∈Submodule.map (read E) (internal E W R r) ∧ Resid B x},
    zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => Submodule.zero_mem _⟩, add_mem' := fun ⟨h,h'⟩ ⟨g,g'⟩ => ⟨Submodule.add_mem _ h g,fun f i e =>
      Submodule.add_mem _ (h' f i e) (g' f i e)⟩,
    smul_mem' := fun c _ ⟨h,h'⟩ => ⟨Submodule.smul_mem _ c h,fun f i e =>
      Submodule.smul_mem _ c (h' f i e)⟩ }
set_option maxHeartbeats 1200000 in
theorem adm_K {x : T n r W} (hx : x∈adm B R r) : x∈K B r := by
  obtain ⟨⟨y,hy,rfl⟩,hr⟩ := hx
  exact ⟨read_forms (internal_forms _ _ _ _ hy),hr⟩
set_option maxHeartbeats 1200000 in
theorem adm_top (B : Coeff n E W) (r : ℕ) : (↑(adm B ⊤ r) : Set (T n r W))=K B r := by
  ext x
  change (x∈Submodule.map (read E) (internal E W (⊤:Part n) r) ∧ Resid B x) ↔ _
  rw [internal_top,forms_os];rfl
set_option maxHeartbeats 1200000 in
theorem adm_mono (B : Coeff n E W) (h : P≤R) : adm B P r≤adm B R r := by
  intro x hx
  have hm : internal E W P r ≤ internal E W R r := by
    apply Submodule.span_mono;rintro _ ⟨l,w,hl,rfl⟩;exact ⟨l,w,fun i => h (hl i),rfl⟩
  exact ⟨Submodule.map_mono hm hx.1,hx.2⟩
set_option maxHeartbeats 1200000 in
noncomputable def raiseT (A : Operator E W n) : T n r W →ₗ[E] T n (r+1) W :=
  (read E).comp ((wedge A).comp (rep E))
set_option maxHeartbeats 1200000 in
noncomputable def delT (E : Type) [Field E] [Module E W] : T n (r+1) W →ₗ[E] T n r W :=
  (read E).comp ((del E).comp (rep E))
set_option maxHeartbeats 1200000 in
theorem raise_read (hn : 1≤n) (A : Operator E W n) {x : Raw n r W} (hx : x∈forms E W n r) :
    raiseT A (read E x)=read E (wedge A x) := by
  funext f
  change wedge A (rep E (read E x)) (sat f) = wedge A x (sat f)
  rw [wedge_apply,wedge_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [rep_read hx (drop_mono (sat_mono f) i) hn])
set_option maxHeartbeats 1200000 in
theorem del_read (hn : 1≤n) {x : Raw n (r+1) W} (hx : x∈forms E W n (r+1)) :
    delT E (read E x)=read E (del E x) := by
  funext f
  change del E (rep E (read E x)) (sat f) = del E x (sat f)
  rw [del_apply,del_apply,rep_read hx (cap_mono (sat_mono f)) hn]
set_option maxHeartbeats 1200000 in
theorem read_residue {x : Raw n (r+1) W} (hx : x∈forms E W n (r+1)) (hr : Resid B (read E x))
    {F : Flag n (r+1)} (hf : Monotone F) (a : Edge n) (ha : F 0=atom a) :
    x F∈LinearMap.range (B a.1 a.2) := by
  have he := residue (B:=B) (x:=read E x) ⟨read_forms hx,hr⟩ hf a ha
  rwa [rep_read hx hf (by have := a.1.isLt;omega)] at he
set_option maxHeartbeats 1200000 in
theorem del_adm (hn : 1≤n) {x : T n (r+1) W} (hx : x∈adm B R (r+1)) :
    delT E x∈adm B R r := by
  obtain ⟨⟨y,hy,rfl⟩,hr⟩ := hx
  have hf := internal_forms _ _ _ _ hy
  rw [del_read hn hf]
  refine ⟨⟨_,del_internal hy,rfl⟩,?_⟩
  intro f i hi
  change (-1:E)^r • y (capF (sat f))∈_
  apply Submodule.smul_mem
  apply read_residue hf hr (cap_mono (sat_mono f))
  have e : i.castSucc=0 := Fin.ext hi
  rw [← e,capF,Fin.snoc_castSucc,sat,conn_succ,hi,conn_zero];rfl
end LiuCas
end

/- Keep -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {P Q R : Part n}
set_option maxHeartbeats 1400000 in
theorem atom_test {a b : Edge n} (h : atom a b.1 b.2) (hb : b.1≠b.2) :
    b=a ∨ b=a.swap := by
  rcases h with h|h|h
  · exact False.elim (hb h)
  · exact .inl (Prod.ext h.1 (Eq.symm h.2))
  exact .inr (Prod.ext h.1 (Eq.symm h.2))
set_option maxHeartbeats 1400000 in
theorem internal_zero {x : Raw n (r+1) W} (hx : x∈internal E W P (r+1))
    (F : Flag n (r+1)) (a : Edge n) (hf : F 0=atom a) (ha : ¬P a.1 a.2) : x F=0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,w,hl,rfl⟩ := h
    have hv : vol E l F=0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero 0
      intro j
      change bit E (F 0) (l j)=0
      rw [hf,bit];split
      next h =>
        have hp := hl j
        rcases atom_test h.2 h.1 with he|he <;> rw [he] at hp
        · exact False.elim (ha hp)
        exact False.elim (ha (P.symm hp))
      rfl
    rw [rawTerm,hv,zero_smul]
  | zero => rfl
  | add _ _ _ _ h g => simp [h,g]
  | smul _ _ _ h => simp [h]
set_option maxHeartbeats 1400000 in
def Hits (B : Coeff n E W) (A : Operator E W n) :=
  ∀ a : Edge n, ∀ w, A (atom a) w∈LinearMap.range (B a.1 a.2)
set_option maxHeartbeats 1400000 in
theorem hits_edge (h : Data B) (i j : Fin n) : Hits B (edgeOp (i,j) (B i j)) := by
  intro a w
  rw [edge_eval h]
  split
  next hr =>
    by_cases he : i=j
    · subst j;rw [h.diag];exact Submodule.zero_mem _
    rcases atom_test (b:=(i,j)) hr he with e|e
    · have hi : i=a.1 := congrArg Prod.fst e
      have hj : j=a.2 := congrArg Prod.snd e
      subst i;subst j;exact ⟨w,rfl⟩
    have hi : i=a.2 := congrArg Prod.fst e
    have hj : j=a.1 := congrArg Prod.snd e
    subst i;subst j;rw [h.sym];exact ⟨w,rfl⟩
  exact Submodule.zero_mem _
set_option maxHeartbeats 1400000 in
theorem hits_sum {ι : Type} (s : Finset ι) (A : ι → Operator E W n)
    (h : ∀ i∈s, Hits B (A i)) : Hits B (∑ i∈s,A i) := by
  intro a w;rw [Finset.sum_apply,LinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun i hi => h i hi a w)
set_option maxHeartbeats 1400000 in
theorem commute_range {b u : Module.End E W} (h : Commute b u) {x : W}
    (hx : x∈LinearMap.range b) : u x∈LinearMap.range b := by
  obtain ⟨w,rfl⟩ := hx;exact ⟨u w,LinearMap.congr_fun h.eq w⟩
set_option maxHeartbeats 1400000 in
def Compatible (B : Coeff n E W) (P : Part n) (A : Operator E W n) :=
  ∀ i j, P i j → ∀ Q : Part n, Q i j → Commute (B i j) (A Q)
set_option maxHeartbeats 1400000 in
theorem raise_adm (hn : 1≤n) {A : Operator E W n} (hp : P≤R)
    (ha : InternalOp R A) (hh : Hits B A) (hc : Compatible B P A)
    {x : T n r W} (hx : x∈adm B P r) : raiseT A x∈adm B R (r+1) := by
  obtain ⟨⟨y,hy,rfl⟩,hr⟩ := hx
  have hf := internal_forms _ _ _ _ hy
  rw [raise_read hn A hf]
  have hm : internal E W P r ≤ internal E W R r := by
    apply Submodule.span_mono
    rintro _ ⟨l,w,hl,rfl⟩;exact ⟨l,w,fun i => hp (hl i),rfl⟩
  refine ⟨⟨_,ha (hm hy),rfl⟩,?_⟩
  intro f i hi;rw [show i=0 from Fin.ext hi]
  change wedge A y (sat f) ∈ _
  rw [wedge_apply];apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  by_cases he : j=0
  · rw [he,sat_head];exact hh _ _
  cases r with
  | zero => exact False.elim (he (Fin.ext (by simp)))
  | succ r =>
    have hd : dropF (sat f) j 0=atom (f 0) := by
      rw [dropF,Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ (by simpa using Fin.pos_of_ne_zero he)]
      simpa using sat_head f
    by_cases hP : P (f 0).1 (f 0).2
    · have e : sat f j (f 0).1 (f 0).2 := conn_le.mp le_rfl 0 (by simp)
      exact commute_range (hc _ _ hP (sat f j) e)
        (read_residue hf hr (drop_mono (sat_mono f) j) _ hd)
    rw [internal_zero hy _ _ hd hP,map_zero];exact Submodule.zero_mem _
end LiuCas
end

/- Omega -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {R : Part n} {s : Finset (Fin n)}
set_option maxHeartbeats 1400000 in
theorem omega_internal (B : Coeff n E W) (hs : ∀ i∈s,∀ j∈s,R i j) :
    InternalOp R (omegaOp B s) :=
  internal_sum _ _ fun i hi => internal_sum _ _ fun j hj =>
    internal_edge (a:=(i,j)) (hs i hi j hj) _
set_option maxHeartbeats 1400000 in
theorem omega_adm (h : Data B) (hn : 1≤n) (hs : ∀ i∈s,∀ j∈s,R i j)
    (ht : ∀ i j,R i j → (i∈s ↔ j∈s)) {x : T n r W} (hx : x∈adm B R r) :
    raiseT (omegaOp B s) x∈adm B R (r+1) := by
  refine raise_adm hn le_rfl (omega_internal _ hs) ?_ ?_ hx
  · exact hits_sum _ _ fun i _ => hits_sum _ _ fun j _ => hits_edge h i j
  · exact fun i j hij Q hq => omega_pair h hq (ht i j hij)
set_option maxHeartbeats 1400000 in
theorem omega_forms (B : Coeff n E W) (s : Finset (Fin n)) {x : Raw n r W}
    (hx : x∈forms E W n r) : wedge (omegaOp B s) x∈forms E W n (r+1) := by
  rw [← internal_top] at *
  exact omega_internal B (fun _ _ _ _ => trivial) hx
set_option maxHeartbeats 1400000 in
theorem del_forms {x : Raw n (r+1) W} (hx : x∈forms E W n (r+1)) :
    del E x∈forms E W n r := by
  rw [← internal_top] at *
  exact del_internal hx
set_option maxHeartbeats 1400000 in
theorem omega_square (h : Data B) (hn : 1≤n) (s : Finset (Fin n))
    {x : T n r W} (hx : x∈os E W n r) :
    raiseT (omegaOp B s) (raiseT (omegaOp B s) x)=0 := by
  rw [← forms_os] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [raise_read hn _ hy,raise_read hn _ (omega_forms _ _ hy)]
  exact funext fun f => square (omega_flat h s) y _ (sat_mono f)
set_option maxHeartbeats 1400000 in
theorem delT_square (hn : 1≤n) {x : T n (r+2) W} (hx : x∈os E W n (r+2)) :
    delT E (delT E x)=0 := by
  rw [← forms_os] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [del_read hn hy,del_read hn (del_forms hy),del_sq hy,map_zero]
set_option maxHeartbeats 1400000 in
theorem anti (h : Data B) (hn : 1≤n) (s : Finset (Fin n))
    {x : T n (r+1) W} (hx : x∈os E W n (r+1)) (f : Word n (r+1)) :
    delT E (raiseT (omegaOp B s) x) f+raiseT (omegaOp B s) (delT E x) f=cas B s (x f) := by
  rw [← forms_os] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [raise_read hn _ hy,del_read hn (omega_forms _ _ hy),del_read hn hy,
    raise_read hn _ (del_forms hy),←omega_top h]
  exact contra _ y (sat f)
set_option maxHeartbeats 1400000 in
theorem anti0 (h : Data B) (hn : 1≤n) (s : Finset (Fin n))
    {x : T n 0 W} (hx : x∈os E W n 0) (f : Word n 0) :
    delT E (raiseT (omegaOp B s) x) f=cas B s (x f) := by
  rw [← forms_os] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [raise_read hn _ hy,del_read hn (omega_forms _ _ hy),←omega_top h]
  exact contra0 _ y (sat f)
end LiuCas
end

/- Ins -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {P R : Part n} {s : Finset (Fin n)} {v : Fin n}
set_option maxHeartbeats 1400000 in
noncomputable def ins (B : Coeff n E W) (s : Finset (Fin n)) (v : Fin n) : Operator E W n :=
  ∑ i∈s,edgeOp (i,v) (B i v)
set_option maxHeartbeats 1400000 in
theorem ins_compat (h : Data B) (hs : ∀ i j,P i j → (i∈s ↔ j∈s))
    (hv : ∀ i,P i v → i=v) : Compatible B P (ins B s v) := by
  intro i j hij Q hq
  by_cases he : i=j
  · subst j;rw [h.diag];exact Commute.zero_left _
  have hi : i≠v := by rintro rfl;exact he (hv j (P.symm hij)).symm
  have hj : j≠v := by rintro rfl;exact he (hv i hij)
  simp only [ins,Finset.sum_apply,edge_eval h]
  apply commute_sum _ _ he (hs i j hij)
  · have e : Q i v ↔ Q j v := ⟨Q.trans (Q.symm hq),Q.trans hq⟩
    rw [e];split
    · exact h.braid i j v hi hj
    · rw [zero_add];exact Commute.zero_right _
  · intro k _ hik hjk
    split
    · exact h.disj _ _ _ _ hik hi hjk hj
    · exact Commute.zero_right _
set_option maxHeartbeats 1400000 in
theorem ins_adm (h : Data B) (hn : 1≤n) (hp : P≤R) (hr : ∀ i∈s,R i v)
    (hs : ∀ i j,P i j → (i∈s ↔ j∈s)) (hv : ∀ i,P i v → i=v)
    {x : T n r W} (hx : x∈adm B P r) : raiseT (ins B s v) x∈adm B R (r+1) :=
  raise_adm hn hp (internal_sum _ _ fun i hi => internal_edge (a:=(i,v)) (hr i hi) _)
    (hits_sum _ _ fun i _ => hits_edge h i v) (ins_compat h hs hv) hx
set_option maxHeartbeats 1400000 in
theorem omega_insert (h : Data B) (hv : v∉s) :
    omegaOp B (insert v s)=omegaOp B s+ins B s v+ins B s v := by
  funext Q
  rw [Pi.add_apply,Pi.add_apply,omega_eval h,omega_eval h,Finset.sum_insert hv]
  simp only [Finset.sum_insert hv,Finset.sum_add_distrib,h.diag,ite_self,zero_add,
    Pi.add_apply,ins,Finset.sum_apply,edge_eval h]
  have he : (∑ i∈s,if Q v i then B v i else 0)=∑ i∈s,if Q i v then B i v else 0 := by
    apply Finset.sum_congr rfl;intro i _
    rw [h.sym v i,show Q v i ↔ Q i v from ⟨Q.symm,Q.symm⟩]
  rw [he];ac_rfl
set_option maxHeartbeats 1400000 in
theorem raise_sum {ι : Type} (s : Finset ι) (A : ι → Operator E W n) (x : T n r W) :
    raiseT (∑ i∈s,A i) x=∑ i∈s,raiseT (A i) x := by
  simp only [raiseT,LinearMap.comp_apply,wedge_sum,map_sum]
set_option maxHeartbeats 1400000 in
theorem raise_edge (hn : 1≤n) (a : Edge n) (b : Module.End E W) (l : Word n r) (w : W) :
    raiseT (edgeOp a b) (term E l w)=term E (prepend a l) (b w) := by
  have hm : rawTerm E l w∈forms E W n r := Submodule.subset_span ⟨l,w,rfl⟩
  rw [←read_term,raise_read hn _ hm,wedge_edge,read_term]
end LiuCas
end

/- Head -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable (B : Coeff n E W) (R : Part n) (g : Equiv.Perm (Fin n))
set_option maxHeartbeats 1400000 in
noncomputable def prior (t : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i => i<t ∧ R (g i) (g t)).image g
set_option maxHeartbeats 1400000 in
theorem mem_prior {i t : Fin n} : i∈prior R g t ↔ g.symm i<t ∧ R i (g t) := by
  simp [prior,Equiv.apply_eq_iff_eq_symm_apply]
set_option maxHeartbeats 1400000 in
def letters (p z : Fin r → Fin n) : Word n r := fun i => (g (z i),g (p i))
set_option maxHeartbeats 1400000 in
noncomputable def coeff (l : Word n r) (w : W) :=
  (List.ofFn fun i => B (l i).1 (l i).2).prod w
set_option maxHeartbeats 1400000 in
theorem gen_sum (p : Fin r → Fin n) (w : W) :
    gen B R.r g p w = ∑ z : Fin r → Fin n, if ∀ i, z i<p i ∧ R (g (z i)) (g (p i))
      then term E (letters g p z) (coeff B (letters g p z) w) else 0 := by
  funext f;rw [Finset.sum_apply];simp only [ite_apply,Pi.zero_apply];rfl
set_option maxHeartbeats 1400000 in
theorem gen_head (hn : 1≤n) (p : Fin (r+1) → Fin n) (w : W) :
    gen B R.r g p w = raiseT (ins B (prior R g (p 0)) (g (p 0)))
      (gen B R.r g (p ∘ Fin.succ) w) := by
  rw [gen_sum,← (Fin.consEquiv (fun _ : Fin (r+1) => Fin n)).sum_comp,
    Fintype.sum_prod_type,ins,prior,Finset.sum_image (g.injective.injOn),raise_sum,
    Finset.sum_filter,gen_sum]
  apply Finset.sum_congr rfl;intro i _
  simp only [map_sum]
  by_cases hi : i<p 0 ∧ R (g i) (g (p 0))
  · rw [if_pos hi]
    apply Finset.sum_congr rfl;intro z _
    change (if ∀ k, (Fin.cons i z : Fin (r+1) → Fin n) k<p k ∧
      R (g ((Fin.cons i z : Fin (r+1) → Fin n) k)) (g (p k)) then _ else _) = _
    simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,hi,true_and,Function.comp_apply]
    split
    · rw [raise_edge hn]
      have he : letters g p (Fin.cons i z) =
          prepend (g i,g (p 0)) (letters g (p ∘ Fin.succ) z) := by
        funext k;cases k using Fin.cases <;> simp [letters,prepend]
      change term E (letters g p (Fin.cons i z)) (coeff B (letters g p (Fin.cons i z)) w)=_
      rw [he];simp [coeff,prepend,List.ofFn_succ]
    · rw [map_zero]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero;intro z _
    apply if_neg;intro hz;exact hi (hz 0)
end LiuCas
end

/- Gen -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} (R : Part n) (g : Equiv.Perm (Fin n))
set_option maxHeartbeats 1400000 in
def truncP (t : ℕ) : Part n where
  r i j := i=j ∨ R i j ∧ (g.symm i).val<t ∧ (g.symm j).val<t
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro i j (rfl|⟨h,a,b⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨R.symm h,b,a⟩
    · rintro i j k (rfl|⟨h,a,b⟩) h'
      · exact h'
      rcases h' with rfl|⟨e,c,d⟩
      · exact Or.inr ⟨h,a,b⟩
      · exact Or.inr ⟨R.trans h e,a,d⟩
set_option maxHeartbeats 1400000 in
theorem trunc_mono {t u : ℕ} (h : t≤u) : truncP R g t≤truncP R g u := by
  intro i j e
  rcases e with rfl|⟨a,b,c⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a,b.trans_le h,c.trans_le h⟩
set_option maxHeartbeats 1400000 in
theorem trunc_le (t : ℕ) : truncP R g t≤R := by
  intro i j e
  rcases e with rfl|h
  · exact R.refl _
  exact h.1
set_option maxHeartbeats 1400000 in
theorem gen_trunc (h : Data B) (hn : 1≤n) (p : Fin r → Fin n) (w : W)
    (hp : StrictAnti p) (t : ℕ) (ht : ∀ i,(p i).val<t) :
    gen B R.r g p w∈adm B (truncP R g t) r := by
  induction r generalizing t with
  | zero =>
    rw [gen_sum];apply Submodule.sum_mem
    intro z _;split
    · refine ⟨⟨_,internal_term E (l:=letters g p z) (fun i => Fin.elim0 i) _, read_term _ _⟩,
        fun _ i => Fin.elim0 i⟩
    · exact Submodule.zero_mem _
  | succ r ih =>
    rw [gen_head B R g hn]
    apply ins_adm h hn (trunc_mono R g (ht 0).le)
    · intro i hi
      obtain ⟨a,b⟩ := (mem_prior R g).mp hi
      exact Or.inr ⟨b,lt_trans (show (g.symm i).val<(p 0).val from a) (ht 0),
        by simpa using ht 0⟩
    · intro i j e
      rcases e with rfl|⟨a,b,c⟩
      · rfl
      rw [mem_prior,mem_prior]
      exact ⟨fun hi => ⟨c,R.trans (R.symm a) hi.2⟩,fun hj => ⟨b,R.trans a hj.2⟩⟩
    · intro i e
      rcases e with e|⟨_,_,b⟩
      · exact e
      simp at b
    · exact ih _ (hp.comp_strictMono (fun _ _ e => Fin.succ_lt_succ_iff.mpr e)) _
        (fun i => hp (Fin.succ_pos i))
set_option maxHeartbeats 1400000 in
def slots (R : Part n) (a g : Equiv.Perm (Fin n)) := ∀ i,R (g i) (a i)
set_option maxHeartbeats 1400000 in
noncomputable def gens (B : Coeff n E W) (R : Part n) (a : Equiv.Perm (Fin n)) (r : ℕ) :=
  Submodule.span E {x : T n r W | ∃ g p w,slots R a g ∧ StrictAnti p ∧ x=gen B R.r g p w}
set_option maxHeartbeats 1400000 in
theorem gens_adm {a : Equiv.Perm (Fin n)} (h : Data B) (hn : 1≤n) : gens B R a r≤adm B R r := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,p,w,_,hp,rfl⟩
  exact adm_mono B (trunc_le R g n) (gen_trunc R g h hn p w hp n (fun i => (p i).isLt))
end LiuCas
end

/- Cross -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {s t : Finset (Fin n)} {v : Fin n}
set_option maxHeartbeats 1400000 in
theorem ins_forms (B : Coeff n E W) (s : Finset (Fin n)) (v : Fin n) {x : Raw n r W}
    (hx : x∈forms E W n r) : wedge (ins B s v) x∈forms E W n (r+1) := by
  rw [← internal_top] at *
  exact internal_sum _ _ (fun i _ => internal_edge (a:=(i,v)) trivial (B i v)) hx
set_option maxHeartbeats 1400000 in
theorem cross {A D : Operator E W n} (hc : ∀ P Q, Commute (A P) (D Q)) (x : Raw n r W)
    (F : Flag n (r+2)) : wedge A (wedge D x) F+wedge D (wedge A x) F=0 := by
  simp only [wedge_apply,map_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  apply double_cancel
  intro i j h
  have h1 : i.castSucc < j.succ := by simp [Fin.lt_def];exact h
  have h2 : dropF F i.castSucc j=F j.succ := by
    rw [dropF,Function.comp_apply,Fin.succAbove_castSucc_of_le _ _ h]
  have h3 : dropF F j.succ i=F i.castSucc := by
    rw [dropF,Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ h1]
  have e (P Q : Part n) (v : W) : A P (D Q v)=D Q (A P v) :=
    LinearMap.congr_fun (hc P Q).eq v
  simp only [h2,h3,drop_swap _ _ _ h,map_smul,e,Fin.val_castSucc,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul]
  rw [smul_comm ((-1:E)^i.val) ((-1:E)^j.val),smul_comm ((-1:E)^i.val) ((-1:E)^j.val)]
  abel
set_option maxHeartbeats 1400000 in
theorem omega_cross (h : Data B) (hn : 1≤n) (hv : v∉s) (hd : ∀ i∈t,i∉s)
    {x : T n r W} (hx : x∈os E W n r) :
    raiseT (omegaOp B s) (raiseT (ins B t v) x) = -raiseT (ins B t v) (raiseT (omegaOp B s) x) := by
  rw [← forms_os] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [raise_read hn _ hy,raise_read hn _ (ins_forms _ _ _ hy),raise_read hn _ hy,
    raise_read hn _ (omega_forms _ _ hy)]
  rw [eq_neg_iff_add_eq_zero];funext f
  refine cross (A:=omegaOp B s) (D:=ins B t v) ?_ y (sat f)
  intro P Q;rw [omega_eval h]
  simp only [ins,Finset.sum_apply,edge_eval h]
  apply Commute.sum_left;intro i hi;apply Commute.sum_left;intro j hj
  apply Commute.sum_right;intro k hk
  split
  · split
    · exact h.disj _ _ _ _ (fun e => hd k hk (e ▸ hi)) (fun e => hv (e ▸ hi))
        (fun e => hd k hk (e ▸ hj)) (fun e => hv (e ▸ hj))
    exact Commute.zero_right _
  exact Commute.zero_left _
set_option maxHeartbeats 1400000 in
theorem raise_add (A D : Operator E W n) (x : T n r W) :
    raiseT (A+D) x=raiseT A x+raiseT D x := by
  simp only [raiseT,LinearMap.comp_apply,wedge_add,map_add]
set_option maxHeartbeats 1400000 in
theorem omega_used [CharZero E] (h : Data B) (hn : 1≤n) (hv : v∉s)
    {x : T n r W} (hx : x∈os E W n r) :
    raiseT (omegaOp B (insert v s)) (raiseT (ins B s v) x) =
      -raiseT (ins B s v) (raiseT (omegaOp B s) x) := by
  have he := omega_square h hn (insert v s) hx
  rw [omega_insert h hv] at he ⊢
  simp only [raise_add,map_add,omega_square h hn s hx] at he ⊢
  rw [eq_neg_iff_add_eq_zero]
  have aux (z : T n (r+2) W) (hz : (2:E) • z=0) : z=0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  apply aux
  rw [two_smul];convert he using 1;abel
end LiuCas
end

/- Prefix -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [AddCommGroup W] [Module E W]
variable (B : Coeff n E W) (R : Part n) (g : Equiv.Perm (Fin n))
set_option maxHeartbeats 1400000 in
noncomputable def pg (t r : ℕ) :=
  Submodule.span E {x : T n r W | ∃ p w,StrictAnti p ∧ (∀ i,(p i).val<t) ∧ x=gen B R.r g p w}
set_option maxHeartbeats 1400000 in
theorem pg_le {a : Equiv.Perm (Fin n)} (hg : slots R a g) {t : ℕ} : pg B R g t r≤gens B R a r := by
  apply Submodule.span_mono;rintro _ ⟨p,w,hp,_,rfl⟩;exact ⟨g,p,w,hg,hp,rfl⟩
set_option maxHeartbeats 1400000 in
theorem pg_mono {t u : ℕ} (h : t≤u) : pg B R g t r≤pg B R g u r := by
  apply Submodule.span_mono;rintro _ ⟨p,w,hp,ht,rfl⟩;exact ⟨p,w,hp,fun i => (ht i).trans_le h,rfl⟩
set_option maxHeartbeats 1400000 in
theorem pg_ins (hn : 1≤n) (v : Fin n) {x : T n r W} (hx : x∈pg B R g v.val r) :
    raiseT (ins B (prior R g v) (g v)) x∈pg B R g (v.val+1) (r+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,w,hp,ht,rfl⟩ := hx
    let q : Fin (r+1) → Fin n := Fin.cons v p
    refine Submodule.subset_span ⟨q,w,?_,?_,?_⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [q] at hij ⊢
      · exact ht _
      exact hp hij
    · intro i;cases i using Fin.cases <;> simp [q]
      exact (ht _).le
    · rw [gen_head B R g hn]
      have he : q ∘ Fin.succ=p := by funext i;simp [q]
      rw [he];rfl
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx
set_option maxHeartbeats 1400000 in
noncomputable def pre (s : Finset (Fin n)) (t : ℕ) :=
  s.filter fun i => (g.symm i).val<t
set_option maxHeartbeats 1400000 in
theorem pre_step (s : Finset (Fin n)) (v : Fin n) :
    pre g s (v.val+1)=if g v∈s then insert (g v) (pre g s v.val) else pre g s v.val := by
  ext i
  by_cases e : i=g v
  · subst i;split <;> simp_all [pre]
  have h : (g.symm i).val≠v.val := fun he => e (by rw [←Fin.ext he,Equiv.apply_symm_apply])
  split <;> simp [pre,e] <;> omega
set_option maxHeartbeats 1400000 in
theorem pre_prior {s : Finset (Fin n)} (v : Fin n) (hs : ∀ i∈s,∀ j∈s,R i j)
    (ht : ∀ i j,R i j → (i∈s ↔ j∈s)) (hv : g v∈s) : pre g s v.val=prior R g v := by
  ext i;rw [mem_prior,pre,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,hs i h.1 _ hv⟩,fun h => ⟨(ht _ _ h.2).mpr hv,h.1⟩⟩
end LiuCas
end

/- Stable -/
section
namespace LiuCas
open Classical
variable {n r : ℕ} {E W : Type} [Field E] [CharZero E] [AddCommGroup W] [Module E W]
variable {B : Coeff n E W} {R : Part n} (g : Equiv.Perm (Fin n)) {s : Finset (Fin n)}
set_option maxHeartbeats 2000000 in
theorem pg_stable (h : Data B) (hn : 1≤n) (hs : ∀ i∈s,∀ j∈s,R i j)
    (ht : ∀ i j,R i j → (i∈s ↔ j∈s)) (t : ℕ) (htn : t≤n) {x : T n r W}
    (hx : x∈pg B R g t r) :
    raiseT (omegaOp B (pre g s t)) x∈pg B R g t (r+1) := by
  induction t generalizing r with
  | zero =>
    have e : pre g s 0=∅ := by simp [pre]
    rw [e,omegaOp,raise_sum,Finset.sum_empty];exact Submodule.zero_mem _
  | succ t ih =>
    let v : Fin n := ⟨t,htn⟩
    have hpre : g v∉pre g s t := by simp [pre,v]
    have hstep : pre g s (t+1)=if g v∈s then insert (g v) (pre g s t) else pre g s t :=
      pre_step g s v
    have skip {r} {x : T n r W} (hx : x∈pg B R g t r) :
        raiseT (omegaOp B (pre g s (t+1))) x∈pg B R g (t+1) (r+1) := by
      have hi := pg_mono B R g (Nat.le_succ t) (ih (Nat.le_of_succ_le htn) hx)
      rw [hstep];split
      · next hv =>
          rw [omega_insert h hpre,raise_add,raise_add]
          have e : raiseT (ins B (pre g s t) (g v)) x∈pg B R g (t+1) (r+1) := by
            rw [show pre g s t=prior R g v from pre_prior R g v hs ht hv]
            exact pg_ins B R g hn v hx
          exact Submodule.add_mem _ (Submodule.add_mem _ hi e) e
      · exact hi
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,w,hp,hu,rfl⟩ := hx
      by_cases hall : ∀ i,(p i).val<t
      · exact skip (Submodule.subset_span ⟨p,w,hp,hall,rfl⟩)
      cases r with
      | zero => exact False.elim (hall fun i => Fin.elim0 i)
      | succ r =>
        have ep : p 0=v := by
          apply Fin.ext
          apply le_antisymm (Nat.le_of_lt_succ (hu 0))
          by_contra! he;apply hall;intro i
          exact lt_of_le_of_lt (show (p i).val≤(p 0).val from hp.antitone (Fin.zero_le i)) he
        let y := gen B R.r g (p ∘ Fin.succ) w
        have hy : y∈pg B R g t r := by
          refine Submodule.subset_span ⟨_,w,hp.comp_strictMono (fun _ _ e => Fin.succ_lt_succ_iff.mpr e),?_,rfl⟩
          intro i;have e := hp (Fin.succ_pos i);rw [ep] at e;exact e
        have ho := (adm_K (gens_adm R h hn (pg_le B R g (a:=g) (fun i => R.refl _) hy))).1
        have he := pg_ins B R g hn v (ih (Nat.le_of_succ_le htn) hy)
        rw [gen_head B R g hn,ep,hstep]
        apply Eq.mpr (congrArg (fun z => z∈pg B R g (t+1) (r+2)) (show
          raiseT (omegaOp B (if g v∈s then insert (g v) (pre g s t) else pre g s t))
            (raiseT (ins B (prior R g v) (g v)) y)=
          -raiseT (ins B (prior R g v) (g v)) (raiseT (omegaOp B (pre g s t)) y) from ?_))
        · exact Submodule.neg_mem _ he
        split
        · next hv =>
            rw [←pre_prior R g v hs ht hv];exact omega_used h hn hpre ho
        · next hv =>
            refine omega_cross h hn hpre ?_ ho
            intro i hi he
            exact hv ((ht _ _ ((mem_prior R g).mp hi).2).mp (Finset.mem_filter.mp he).1)
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx
set_option maxHeartbeats 2000000 in
theorem gens_stable {a : Equiv.Perm (Fin n)} (h : Data B) (hn : 1≤n) (hs : ∀ i∈s,∀ j∈s,R i j)
    (ht : ∀ i j,R i j → (i∈s ↔ j∈s)) {x : T n r W} (hx : x∈gens B R a r) :
    raiseT (omegaOp B s) x∈gens B R a (r+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,p,w,hg,hp,rfl⟩ := hx
    have he : pre g s n=s := by ext i;simp [pre,(g.symm i).isLt]
    have hm : gen B R.r g p w∈pg B R g n r :=
      Submodule.subset_span ⟨p,w,hp,fun i => (p i).isLt,rfl⟩
    have hd := pg_stable g h hn hs ht n le_rfl hm
    rw [he] at hd;exact pg_le B R g hg hd
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx
end LiuCas
end
