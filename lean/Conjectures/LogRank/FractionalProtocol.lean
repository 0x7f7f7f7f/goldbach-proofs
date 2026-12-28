import Mathlib

/-!
# Deterministic depth from a fractional monochromatic cover

The public-coin motivation is the question following Theorem 5.1
of H. Hatami and P. Hatami, arXiv:2401.14623v2, page 15.
Compare Davis, Hatami, Pires, Tao and Usmani, IPL 178 (2022),
and the classical integral-cover simulation of Aho, Ullman and Yannakakis.

The argument below proves an asymmetric statement for all finite
input products, arbitrary answer types and nonnegative real weights.
The protocol restricts one side at a time, with an explicit bound on
the number of messages and a default answer that can change.
-/

namespace CommonTrace

open Finset

variable {X Y Z : Type}

/-- Deterministic binary communication with either owner at each node. -/
inductive Talk (f : X → Y → Z) : Finset X → Finset Y → ℕ → Prop
  | endAt {R C n} (z : Z) (h : ∀ i ∈ R, ∀ j ∈ C, f i j = z) : Talk f R C n
  | left {R C n} (P : X → Prop) [DecidablePred P]
      (l : Talk f (R.filter P) C n) (r : Talk f (R.filter (fun i => ¬P i)) C n) :
      Talk f R C (n+1)
  | right {R C n} (P : Y → Prop) [DecidablePred P]
      (l : Talk f R (C.filter P) n) (r : Talk f R (C.filter (fun j => ¬P j)) n) :
      Talk f R C (n+1)

namespace Talk

variable {R : Finset X} {C : Finset Y} {f : X → Y → Z} {n : ℕ}

theorem swap (h : Talk f R C n) : Talk (fun j i => f i j) C R n := by
  induction h with
  | endAt z e => exact endAt z (fun j hj i hi => e i hi j hj)
  | left P _ _ a b => exact right P a b
  | right P _ _ a b => exact left P a b

theorem map {W : Type} (a : Z → W) {g : X → Y → W}
    (h : Talk f R C n) (he : ∀ i ∈ R, ∀ j ∈ C, g i j = a (f i j)) :
    Talk g R C n := by
  induction h with
  | endAt z e =>
    exact endAt (a z) fun i hi j hj => (he i hi j hj).trans (congrArg a (e i hi j hj))
  | left P _ _ l r =>
    exact left P (l fun i hi => he i (mem_filter.mp hi).1)
      (r fun i hi => he i (mem_filter.mp hi).1)
  | right P _ _ l r =>
    exact right P (l fun i hi j hj => he i hi j (mem_filter.mp hj).1)
      (r fun i hi j hj => he i hi j (mem_filter.mp hj).1)

theorem empty [Inhabited Z] (h : ¬ R.Nonempty) : Talk f R C n :=
  endAt default fun i hi => absurd ⟨i,hi⟩ h

/-- A row can announce a symbol from a finite alphabet using d bits. -/
theorem group {ι : Type} [DecidableEq ι] [Inhabited Z]
    (K : Finset ι) (a : X → ι) {d : ℕ} (le : K.card ≤ 2^d)
    (ha : ∀ x ∈ R, a x ∈ K)
    (h : ∀ k ∈ K, Talk f (R.filter fun i => a i = k) C n) :
    Talk f R C (n+d) := by
  classical
  induction d generalizing R K with
  | zero =>
    rw [pow_zero] at le
    by_cases hr : R.Nonempty
    · obtain ⟨x,hx⟩ := hr
      have eq : (R.filter fun i => a i = a x) = R := by
        apply filter_true_of_mem
        exact fun i hi => card_le_one.mp le _ (ha i hi) _ (ha x hx)
      simpa only [eq,Nat.add_zero] using h (a x) (ha x hx)
    · exact empty hr
  | succ d ih =>
    obtain ⟨L,sub,sz⟩ := exists_subset_card_eq (min_le_right (2^d) K.card)
    rw [pow_succ] at le
    rw [← Nat.add_assoc]
    refine left (fun i => a i ∈ L) (ih L (by omega) ?_ ?_) (ih (K \ L) ?_ ?_ ?_)
    · exact fun _ hx => (mem_filter.mp hx).2
    · intro k hk
      have eq : ((R.filter fun i => a i ∈ L).filter fun i => a i = k) =
          R.filter fun i => a i = k := by
        ext i
        simp only [mem_filter]
        grind
      rw [eq]
      exact h k (sub hk)
    · rw [card_sdiff_of_subset sub]
      omega
    · intro i hi
      obtain ⟨ri,ni⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨ha _ ri,ni⟩
    · intro k hk
      obtain ⟨ku,kn⟩ := mem_sdiff.mp hk
      have eq : ((R.filter fun i => a i ∉ L).filter fun i => a i = k) =
          R.filter fun i => a i = k := by
        ext i
        simp only [mem_filter]
        grind
      rw [eq]
      exact h k ku

theorem restrict {R' : Finset X} {C' : Finset Y} (h : Talk f R C n) (s : R' ⊆ R)
    (t : C' ⊆ C) : Talk f R' C' n := by
  induction h generalizing R' C' with
  | endAt z e => exact endAt z (fun i hi j hj => e i (s hi) j (t hj))
  | left P _ _ l r =>
    exact left P (l (filter_subset_filter P s) t) (r (filter_subset_filter _ s) t)
  | right P _ _ l r =>
    exact right P (l s (filter_subset_filter P t)) (r s (filter_subset_filter _ t))

theorem pad (h : Talk f R C n) (d : ℕ) : Talk f R C (n+d) := by
  induction h with
  | endAt z e => exact endAt z e
  | left P _ _ l r =>
    rw [Nat.succ_add]
    exact left P l r
  | right P _ _ l r =>
    rw [Nat.succ_add]
    exact right P l r

end Talk

variable {R : Finset X} {C : Finset Y}

/-- A node asks one Boolean question of one of the two parties. -/
abbrev Ask (X Y : Type) := (X → Bool) ⊕ (Y → Bool)

def advance (a : List Bool → Ask X Y) (i : X) (j : Y) (l : List Bool) : List Bool :=
  l ++ [(a l).elim (fun g => g i) (fun g => g j)]

def branch {T : Type} (a : T) (l r : List Bool → T) : List Bool → T
  | [] => a
  | true :: s => l s
  | false :: s => r s

theorem branch_run {a : Ask X Y} {l r : List Bool → Ask X Y}
    {b : Bool} {i : X} {j : Y}
    (e : a.elim (fun g => g i) (fun g => g j) = b) (n : ℕ) :
    (advance (branch a l r) i j)^[n+1] [] =
      b :: (advance (if b then l else r) i j)^[n] [] := by
  induction n with
  | zero => exact congrArg (fun v => [v]) e
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    cases b <;> rfl

/-- Compile the proof tree to a protocol whose full transcript is public. -/
theorem Talk.run {f : X → Y → Z} {n : ℕ} (h : Talk f R C n) :
    ∃ (a : List Bool → Ask X Y) (out : List Bool → Z),
      ∀ i ∈ R, ∀ j ∈ C, f i j = out ((advance a i j)^[n] []) := by
  classical
  induction h with
  | endAt z e => exact ⟨fun _ => .inl (fun _ => true),fun _ => z,e⟩
  | @left R C n P dec _ _ hl hr =>
    obtain ⟨l,o,el⟩ := hl
    obtain ⟨r,p,er⟩ := hr
    let a : Ask X Y := .inl (fun i => decide (P i))
    refine ⟨branch a l r,branch (o []) o p,?_⟩
    intro i hi j hj
    by_cases h : P i
    · rw [branch_run (b := true) (show a.elim (fun g => g i) (fun g => g j) = true from
        decide_eq_true h)]
      exact el i (mem_filter.mpr ⟨hi,h⟩) j hj
    · rw [branch_run (b := false) (show a.elim (fun g => g i) (fun g => g j) = false from
        decide_eq_false h)]
      exact er i (mem_filter.mpr ⟨hi,h⟩) j hj
  | @right R C n P dec _ _ hl hr =>
    obtain ⟨l,o,el⟩ := hl
    obtain ⟨r,p,er⟩ := hr
    let a : Ask X Y := .inr (fun j => decide (P j))
    refine ⟨branch a l r,branch (o []) o p,?_⟩
    intro i hi j hj
    by_cases h : P j
    · rw [branch_run (b := true) (show a.elim (fun g => g i) (fun g => g j) = true from
        decide_eq_true h)]
      exact el i hi j (mem_filter.mpr ⟨hj,h⟩)
    · rw [branch_run (b := false) (show a.elim (fun g => g i) (fun g => g j) = false from
        decide_eq_false h)]
      exact er i hi j (mem_filter.mpr ⟨hj,h⟩)

end CommonTrace

namespace CommonTrace

open Finset

/-- Binary heap addresses, least recent answer last in the reversed list. -/
def path : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * path bs + (if b then 1 else 0)

theorem path_pos (s : List Bool) : 0 < path s := by
  induction s with
  | nil => exact Nat.one_pos
  | cons b s ih => rw [path]; omega

theorem path_injective : Function.Injective path := by
  intro s
  induction s with
  | nil =>
    rintro (_|⟨b,t⟩) eq
    · rfl
    simp only [path] at eq
    have := path_pos t
    omega
  | cons a s ih =>
    rintro (_|⟨b,t⟩) eq
    · simp only [path] at eq
      have := path_pos s
      omega
    simp only [path] at eq
    have h : a = b := by cases a <;> cases b <;> simp_all <;> omega
    subst b
    exact congrArg (a :: ·) (ih (by omega))

def node (s : List Bool) := path s.reverse

theorem recover (s : List Bool) : Function.invFun node (node s) = s :=
  Function.leftInverse_invFun
    (show Function.Injective node from path_injective.comp List.reverse_injective) s

variable {X Y Z : Type}

/-- The standard number-based model of deterministic binary communication. -/
def Protocol (f : X → Y → Z) (r : ℕ) : Prop :=
  ∃ (owner : ℕ → Bool) (row : ℕ → X → Bool) (col : ℕ → Y → Bool) (out : ℕ → Z),
    ∀ i j, let step := fun v : ℕ => 2*v + if (if owner v then row v i else col v j)
                                                 then 1 else 0
           f i j = out ((step^[r]) 1)

theorem compile {n : ℕ} {f : X → Y → Z} (a : List Bool → Ask X Y)
    (o : List Bool → Z) (eq : ∀ i j, f i j = o ((advance a i j)^[n] [])) :
    Protocol f n := by
  let w (v : ℕ) := a (Function.invFun node v)
  let owner (v) := (w v).isLeft
  let left (v) := (w v).elim id (fun _ _ => false)
  let right (v) := (w v).elim (fun _ _ => false) id
  refine ⟨owner,left,right,fun v => o (Function.invFun node v),?_⟩
  intro i j step
  have sim (l : List Bool) : step (node l) = node (advance a i j l) := by
    simp only [step,owner,left,right,w,recover]
    simp only [advance,node,List.reverse_append,
      List.reverse_singleton,List.singleton_append,path]
    cases a l <;> rfl
  have proof (k : ℕ) : (step^[k]) 1 = node ((advance a i j)^[k] []) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,sim,Function.iterate_succ_apply']
  dsimp only
  rw [proof,recover]
  exact eq i j

end CommonTrace


/-!
# Public zero-error protocols on total finite products

The cost of a fractional cover is the sum of both colours, or of
all colours in the many-valued case. A rectangle only needs to be
monochromatic. There is no requirement of disjointness or of a
common protocol partition.
-/
namespace Fractional

open Finset CommonTrace

variable {X Y Z I : Type} [DecidableEq X] [DecidableEq Y]
  {f : X → Y → Z} {R : Finset X} {C : Finset Y}

structure Cover (I : Type) (f : X → Y → Z) where
  pool : Finset I
  a : I → Finset X
  b : I → Finset Y
  tag : I → Z
  w : I → ℝ
  nonneg : ∀ i ∈ pool, 0 ≤ w i
  mono : ∀ i ∈ pool, ∀ x ∈ a i, ∀ y ∈ b i, f x y = tag i
  paid : ∀ x y, 1 ≤ ∑ i ∈ pool, if x ∈ a i ∧ y ∈ b i then w i else 0

namespace Cover

variable (p : Cover I f)

def mass := ∑ i ∈ p.pool, p.w i

def dual : Cover I (fun y x => f x y) where
  pool := p.pool
  a := p.b
  b := p.a
  tag := p.tag
  w := p.w
  nonneg := p.nonneg
  mono := fun i hi y hy x hx => p.mono i hi x hx y hy
  paid := by
    intro y x
    simpa only [and_comm] using p.paid x y

def rows (R : Finset X) : ℝ :=
  ∑ i ∈ p.pool, if (R ∩ p.a i).Nonempty then p.w i else 0

theorem rows_le (R : Finset X) : p.rows R ≤ p.mass := by
  apply sum_le_sum
  intro i hi
  split
  · exact le_rfl
  exact p.nonneg i hi

/-- Suppressing a single output class at a column costs a unit of mass. -/
theorem cut [DecidableEq Z] (x : X) (hx : x ∈ R) (y : Y) :
    p.rows (R.filter fun v => f v y ≠ f x y) + 1 ≤ p.rows R := by
  classical
  let S := R.filter fun v => f v y ≠ f x y
  apply le_trans (add_le_add_right (p.paid x y) _)
  unfold rows
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have pos := p.nonneg i hi
  by_cases active : x ∈ p.a i ∧ y ∈ p.b i
  · have gone : ¬ (S ∩ p.a i).Nonempty := by
      rintro ⟨u,hu⟩
      obtain ⟨us,ua⟩ := mem_inter.mp hu
      exact (mem_filter.mp us).2 ((p.mono i hi u ua y active.2).trans
        (p.mono i hi x active.1 y active.2).symm)
    have stay : (R ∩ p.a i).Nonempty := ⟨x,mem_inter.mpr ⟨hx,active.1⟩⟩
    rw [ite_eq_right gone,ite_eq_left active,ite_eq_left stay,zero_add]
  rw [ite_eq_right active,add_zero]
  by_cases h : (S ∩ p.a i).Nonempty
  · have sub : S ∩ p.a i ⊆ R ∩ p.a i :=
      inter_subset_inter (filter_subset _ _) (Subset.refl _)
    rw [ite_eq_left h,ite_eq_left (h.mono sub)]
  rw [ite_eq_right h]
  split <;> first | exact pos | exact le_rfl


theorem rows_pos [Nonempty Y] (e : R.Nonempty) : 1 ≤ p.rows R := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x,hx⟩ := e
  refine le_trans (p.paid x y) (sum_le_sum ?_)
  intro i hi
  have h := p.nonneg i hi
  by_cases b : x ∈ p.a i ∧ y ∈ p.b i
  · have t : (R ∩ p.a i).Nonempty := ⟨x,mem_inter.mpr ⟨hx,b.1⟩⟩
    rw [ite_eq_left b,ite_eq_left t]
  rw [ite_eq_right b]
  split <;> first | exact h | exact le_rfl

/-- Distinct rows require substantial weight, even for fractional covers. -/
theorem types [Nonempty Y] (inj : Set.InjOn f R) {k : ℕ}
    (cap : p.rows R ≤ k) : R.card < 2^k := by
  classical
  induction k generalizing R with
  | zero =>
    by_cases e : R.Nonempty
    · have w := p.rows_pos e
      norm_num at cap
      linarith
    simp [not_nonempty_iff_eq_empty.mp e]
  | succ k ih =>
    rw [pow_succ]
    by_cases e : 1 < R.card
    · obtain ⟨x,hx,u,hu,d⟩ := one_lt_card.mp e
      have ne : f x ≠ f u := fun z => d (inj hx hu z)
      obtain ⟨y,hy⟩ := Function.ne_iff.mp ne
      let L (w : X) := R.filter fun v => f v y ≠ f w y
      have small (w) (hw : w ∈ R) : (L w).card < 2^k := by
        have c := p.cut w hw y
        apply ih (fun _ a _ b => inj (mem_filter.mp a).1 (mem_filter.mp b).1)
        push_cast at cap
        linarith
      have sub : R ⊆ L x ∪ L u := by
        intro v hv
        by_cases t : f v y = f x y
        · exact mem_union_right _ (mem_filter.mpr ⟨hv,fun z => hy (t.symm.trans z)⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hv,t⟩)
      have bound := (card_le_card sub).trans (card_union_le _ _)
      have a := small x hx
      have b := small u hu
      omega
    have h : 0 < 2 ^ k := by positivity
    omega


def live (R : Finset X) (C : Finset Y) (i : I) : Prop :=
  (R ∩ p.a i).Nonempty ∧ (C ∩ p.b i).Nonempty

end Cover

section Greedy

variable {P : Finset X → Prop} {k : ℕ}

/-- After n choices, each piece paid for at least a 1/k fraction of
the final residue. Hence k choices suffice to halve the residue. -/
theorem peel (h : ∀ U ⊆ R, U.Nonempty → ∃ G ⊆ U, U.card ≤ k * G.card ∧ P G) (n : ℕ) :
    ∃ S ⊆ R, ∃ L : Finset (Finset X), L.card ≤ n ∧ (∀ G ∈ L, P G) ∧
      (∀ x ∈ R, x ∈ S ∨ ∃ G ∈ L, x ∈ G) ∧ (n+k)*S.card ≤ k*R.card := by
  induction n with
  | zero =>
    exact ⟨R,Subset.refl _,∅,by simp,by simp,fun x hx => Or.inl hx,by simp⟩
  | succ n ih =>
    obtain ⟨S,s,L,b,g,c,m⟩ := ih
    by_cases e : S.Nonempty
    · obtain ⟨G,t,u,v⟩ := h _ s e
      have w : (S \ G).card + G.card = S.card := by
        rw [card_sdiff_of_subset t,Nat.sub_add_cancel (card_le_card t)]
      refine ⟨S \ G,sdiff_subset.trans s,insert G L,
        (card_insert_le ..).trans (Nat.add_le_add_right b 1),?_,?_,?_⟩
      · intro A a
        rcases mem_insert.mp a with rfl|y
        · exact v
        exact g _ y
      · intro x hx
        rcases c x hx with z|⟨A,y,l⟩
        · by_cases a : x ∈ G
          · exact Or.inr ⟨G,mem_insert_self ..,a⟩
          exact Or.inl (mem_sdiff.mpr ⟨z,a⟩)
        exact Or.inr ⟨A,mem_insert_of_mem y,l⟩
      apply le_trans _ m
      rw [← w, mul_add]
      have add := Nat.mul_le_mul_right G.card (Nat.le_add_left k n)
      rw [show n+1+k=n+k+1 by omega,add_mul,one_mul]
      omega
    exact ⟨S,s,L,b.trans (Nat.le_succ _),g,c,by simp [not_nonempty_iff_eq_empty.mp e]⟩

theorem pack (h : ∀ U ⊆ R, U.Nonempty → ∃ G ⊆ U, U.card ≤ k * G.card ∧ P G)
    (pk : 0 < k) {n : ℕ} (small : R.card < 2^n) :
    ∃ L : Finset (Finset X), L.card ≤ n*k ∧ (∀ G ∈ L, P G) ∧
      ∀ x ∈ R, ∃ G ∈ L, x ∈ G := by
  induction n generalizing R with
  | zero =>
    have e := card_eq_zero.mp (show R.card = 0 by simpa using small)
    exact ⟨∅,by simp,by simp,by simp [e]⟩
  | succ n ih =>
    obtain ⟨S,s,L,b,g,c,m⟩ := peel h k
    rw [← mul_two, mul_assoc] at m
    have lo := Nat.le_of_mul_le_mul_left m pk
    rw [pow_succ] at small
    obtain ⟨K,d,z,a⟩ := ih (R := S) (fun U t => h U (t.trans s)) (by omega)
    rw [Nat.succ_mul]
    refine ⟨K ∪ L,(card_union_le ..).trans (Nat.add_le_add d b),?_,?_⟩
    · intro A y
      exact (mem_union.mp y).elim (z A) (g A)
    intro x hx
    rcases c x hx with i|⟨G,w,t⟩
    · obtain ⟨G,w,t⟩ := a x i
      exact ⟨G,mem_union_left _ w,t⟩
    exact ⟨G,mem_union_right _ w,t⟩

end Greedy


variable [Inhabited Z]

omit [DecidableEq Y] in
theorem announce {k u b n : ℕ} (pk : 0 < k) (size : R.card < 2^u)
    (bits : u*k ≤ 2^b)
    (h : ∀ U ⊆ R, U.Nonempty → ∃ G ⊆ U, U.card ≤ k * G.card ∧ Talk f G C n) :
    Talk f R C (n+b) := by
  classical
  obtain ⟨L,d,z,a⟩ := pack h pk size
  let code (x : X) := if e : x ∈ R then (a x e).choose else ∅
  have ok (x) (hx : x ∈ R) : code x ∈ L ∧ x ∈ code x := by
    rw [show code x = _ from dite_eq_left hx]
    exact (a x hx).choose_spec
  refine Talk.group L code (d.trans bits) (fun x hx => (ok x hx).1) ?_
  intro G hg
  refine (z G hg).restrict ?_ (Subset.refl _)
  intro x hx
  obtain ⟨hx,w⟩ := mem_filter.mp hx
  exact w ▸ (ok _ hx).2

omit [DecidableEq Y] [Inhabited Z] in
theorem representatives [Fintype X] (f : X → Y → Z) :
    ∃ a : X → X, (∀ x, f (a x) = f x) ∧ Set.InjOn f ↑(univ.image a) := by
  classical
  have e (x : X) : ∃ v, f v = f x := ⟨x,rfl⟩
  let a (x : X) := (e x).choose
  have t (x) : f (a x) = f x := (e x).choose_spec
  have same (x y : X) (p : f x = f y) : a x = a y := by
    unfold a
    unfold Exists.choose
    congr 1
    exact funext fun v => propext (by rw [p])
  refine ⟨a,t,?_⟩
  intro i hi j hj eq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  exact same x y ((t x).symm.trans (eq.trans (t y)))

omit [DecidableEq X] [DecidableEq Y] [Inhabited Z] in
theorem implement {n : ℕ} (a : X → X) (b : Y → Y) (va : ∀ x, a x ∈ R)
    (vb : ∀ y, b y ∈ C) (same : ∀ x y, f (a x) (b y) = f x y)
    (talk : Talk f R C n) : Protocol f n := by
  obtain ⟨q,out,e⟩ := talk.run
  let r (l : List Bool) : Ask X Y :=
    (q l).elim (fun h => Sum.inl (h ∘ a)) (fun h => Sum.inr (h ∘ b))
  refine compile r out ?_
  intro x y
  have eq : advance r x y = advance q (a x) (b y) := by
    funext l
    simp only [advance,r]
    cases q l <;> rfl
  rw [eq,← e _ (va x) _ (vb y),same]



/-!
# Fractional mass away from a single answer

At a stage keep one answer as a default. First try to halve the weight
of the other labels by naming a side of one default rectangle. Where
this fails, the default is absent. One of the two players can now name
a side to halve the same budget with a possibly different default.

The message bounds depend on the total mass and the numbers of distinct
rows and columns. They are independent of the number of rectangles.
-/
open scoped Classical


def score (L : Finset I) (a : I → Finset X) (w : I → ℝ) (x : X) :=
  ∑ i ∈ L, if x ∈ a i then w i else 0

def eligible (L : Finset I) (a : I → Finset X) (w : I → ℝ) (k : ℕ) (x : X) : Prop :=
  0 < score L a w x ∧ ∑ i ∈ L, w i ≤ k * score L a w x

theorem harvest {a : I → Finset X} {w : I → ℝ} {L : Finset I}
    (pos : ∀ i ∈ L, 0 ≤ w i) {k : ℕ} (ne : R.Nonempty)
    (good : ∀ x ∈ R, eligible L a w k x) :
    ∃ i ∈ L, R.card ≤ k * (R ∩ a i).card := by
  classical
  obtain ⟨x,hx⟩ := ne
  have pay : 0 < ∑ i ∈ L, w i := by
    apply (good x hx).1.trans_le
    refine sum_le_sum fun i hi => ?_
    split
    · exact le_rfl
    exact pos _ hi
  have has : L.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at pay
  obtain ⟨j,hj,top⟩ := exists_max_image L (fun i => (R ∩ a i).card) has
  refine ⟨j,hj,?_⟩
  have e : (R.card : ℝ) * (∑ i ∈ L, w i) ≤
      k * ((R ∩ a j).card : ℝ) * ∑ i ∈ L, w i := by
    calc
      _ = ∑ _ ∈ R, ∑ i ∈ L, w i := by simp
      _ ≤ ∑ v ∈ R, (k : ℝ) * score L a w v := sum_le_sum fun v hv => (good v hv).2
      _ = (k : ℝ) * ∑ i ∈ L, ((R ∩ a i).card : ℝ) * w i := by
        rw [← mul_sum]
        unfold score
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        have eq : R.filter (fun v => v ∈ a i) = R ∩ a i := by ext; simp
        rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_sum]
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (pos i hi)
        exact_mod_cast top _ hi
  exact_mod_cast (le_of_mul_le_mul_right e pay)


omit [DecidableEq Y] in
theorem oneSide {a : I → Finset X} {w : I → ℝ} {L : Finset I}
    (pos : ∀ i ∈ L, 0 ≤ w i) {k u b n : ℕ}
    (pk : 0 < k) (size : R.card < 2^u) (bits : u*k ≤ 2^b)
    (go : ∀ i ∈ L, Talk f (R ∩ a i) C n) :
    Talk f (R.filter (eligible L a w k)) C (n+b) := by
  refine announce pk ((card_filter_le ..).trans_lt size) bits ?_
  intro U sub ne
  obtain ⟨i,hi,h⟩ := harvest pos ne (fun x hx => (mem_filter.mp (sub hx)).2)
  refine ⟨U ∩ a i,inter_subset_left,h,(go i hi).restrict ?_ (Subset.refl _)⟩
  exact inter_subset_inter (sub.trans (filter_subset _ _)) (Subset.refl _)

theorem decline {a : I → Finset X} {w : I → ℝ} {L : Finset I}
    (pos : ∀ i ∈ L, 0 ≤ w i) {k : ℕ} {x : X} (no : ¬ eligible L a w k x) :
    score L a w x = 0 ∨ (k : ℝ) * score L a w x < ∑ i ∈ L, w i := by
  have low : 0 ≤ score L a w x := sum_nonneg fun i hi => by
    split
    · exact pos _ hi
    exact le_rfl
  rcases low.eq_or_lt with e|h
  · exact Or.inl e.symm
  exact Or.inr (lt_of_not_ge fun u => no ⟨h,u⟩)


namespace Cover

variable (p : Cover I f)

/-- Allocate rectangles to the two parties. Their own shares of the
mass determine the two thresholds. -/
theorem dispatch {k u b n : ℕ} (pk : 0 < k) (cap : p.mass ≤ k) (bits : u*k ≤ 2^b)
    (sr : R.card < 2^u) (sc : C.card < 2^u) (D : Finset I) (sub : D ⊆ p.pool)
    (ready : ∀ i ∈ D, Talk f (R ∩ p.a i) C n ∨ Talk f R (C ∩ p.b i) n) :
    ∃ (l : X → Prop) (r : Y → Prop),
      Talk f (R.filter l) C (n+b) ∧ Talk f R (C.filter r) (n+b) ∧
      ∀ x y, ¬l x → ¬r y →
        (∑ i ∈ D, if x ∈ p.a i ∧ y ∈ p.b i then p.w i else 0) < 1 := by
  let q (i : I) := Talk f (R ∩ p.a i) C n
  let L := D.filter q
  let J := D.filter fun i => ¬ q i
  have lp (i) (hi : i ∈ L) := p.nonneg i (sub (mem_filter.mp hi).1)
  have jp (i) (hi : i ∈ J) := p.nonneg i (sub (mem_filter.mp hi).1)
  have left (i) (hi : i ∈ L) : Talk f (R ∩ p.a i) C n := (mem_filter.mp hi).2
  have right (i) (hi : i ∈ J) : Talk (fun y x => f x y) (C ∩ p.b i) R n := by
    obtain ⟨h,hq⟩ := mem_filter.mp hi
    exact ((ready i h).resolve_left hq).swap
  refine ⟨eligible L p.a p.w k,eligible J p.b p.w k,oneSide lp pk sr bits left,
    (oneSide jp pk sc bits right).swap,?_⟩
  intro x y a d
  have dom : (∑ i ∈ D, if x ∈ p.a i ∧ y ∈ p.b i then p.w i else 0) ≤
      score L p.a p.w x + score J p.b p.w y := by
    rw [← sum_filter_add_sum_filter_not D q]
    apply add_le_add
    · apply sum_le_sum
      intro i hi
      have h := lp i hi
      split_ifs <;> first | exact h | exact le_rfl | tauto
    apply sum_le_sum
    intro i hi
    have h := jp i hi
    split_ifs <;> first | exact h | exact le_rfl | tauto
  have budget : (∑ i ∈ L, p.w i) + (∑ i ∈ J, p.w i) ≤ k := by
    rw [show (∑ i ∈ L, p.w i) + (∑ i ∈ J, p.w i) =
      ∑ i ∈ D, p.w i from sum_filter_add_sum_filter_not ..]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => p.nonneg i hi)).trans cap
  apply lt_of_le_of_lt dom
  have kl : (0 : ℝ) < k := by positivity
  have ll := sum_nonneg lp
  have jl := sum_nonneg jp
  apply lt_of_mul_lt_mul_left _ kl.le
  rw [mul_add,mul_one]
  rcases decline lp a with e|e <;> rcases decline jp d with z|z
  · rw [e,z,mul_zero,add_zero]
    exact kl
  · rw [e,mul_zero,zero_add]
    linarith
  · rw [z,mul_zero,add_zero]
    linarith
  linarith


noncomputable def outside (R : Finset X) (C : Finset Y) (c : Z) : ℝ :=
  ∑ i ∈ p.pool, if p.live R C i ∧ p.tag i ≠ c then p.w i else 0

omit [Inhabited Z] in
theorem minCost {x : X} {y : Y} (hx : x ∈ R) (hy : y ∈ C) {c : Z}
    (v : f x y ≠ c) : 1 ≤ p.outside R C c := by
  apply (p.paid x y).trans
  refine sum_le_sum fun i hi => ?_
  by_cases h : x ∈ p.a i ∧ y ∈ p.b i
  · have w : p.live R C i ∧ p.tag i ≠ c :=
      ⟨⟨⟨x,mem_inter.mpr ⟨hx,h.1⟩⟩,⟨y,mem_inter.mpr ⟨hy,h.2⟩⟩⟩,
        fun e => v ((p.mono i hi x h.1 y h.2).trans e)⟩
    rw [ite_eq_left h,ite_eq_left w]
  rw [ite_eq_right h]
  split <;> first | exact p.nonneg _ hi | exact le_rfl

omit [Inhabited Z] in
theorem fork (R : Finset X) (C : Finset Y) {i : I} (hi : i ∈ p.pool) :
    p.outside (R ∩ p.a i) C (p.tag i) + p.outside R (C ∩ p.b i) (p.tag i) ≤
      p.outside R C (p.tag i) := by
  unfold outside
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have n := p.nonneg _ hj
  have up {U : Finset X} {V : Finset Y} (s : U ⊆ R) (t : V ⊆ C)
      (h : p.live U V j) : p.live R C j :=
    ⟨h.1.mono (inter_subset_inter s (Subset.refl _)),h.2.mono (inter_subset_inter t (Subset.refl _))⟩
  split
  · rename_i l
    have off : ¬(p.live R (C ∩ p.b i) j ∧ p.tag j ≠ p.tag i) := by
      rintro ⟨r,_⟩
      obtain ⟨x,xh⟩ := l.1.1
      obtain ⟨y,yh⟩ := r.2
      obtain ⟨xl,xj⟩ := mem_inter.mp xh
      obtain ⟨yl,yj⟩ := mem_inter.mp yh
      exact l.2 ((p.mono j hj x xj y yj).symm.trans
        (p.mono i hi x (mem_inter.mp xl).2 y (mem_inter.mp yl).2))
    have t := up inter_subset_left (Subset.refl _) l.1
    rw [ite_eq_right off,add_zero,ite_eq_left (And.intro t l.2)]
  rw [zero_add]
  split
  · rename_i e
    rw [ite_eq_left (And.intro (up (Subset.refl _) inter_subset_left e.1) e.2)]
  split <;> first | exact n | exact le_rfl


omit [Inhabited Z] in
theorem missing {U : Finset X} {V : Finset Y} (s : U ⊆ R) (t : V ⊆ C)
    {c : Z} (absent : ∀ x ∈ U, ∀ y ∈ V, f x y ≠ c) (d : Z) :
    p.outside U V d ≤ p.outside R C c := by
  refine sum_le_sum fun i hi => ?_
  split
  · rename_i e
    have l : p.live R C i := ⟨e.1.1.mono (inter_subset_inter s (Subset.refl _)),
      e.1.2.mono (inter_subset_inter t (Subset.refl _))⟩
    obtain ⟨x,hx⟩ := e.1.1
    obtain ⟨y,hy⟩ := e.1.2
    obtain ⟨xu,xa⟩ := mem_inter.mp hx
    obtain ⟨yv,yb⟩ := mem_inter.mp hy
    have n : p.tag i ≠ c := fun k => absent x xu y yv ((p.mono i hi x xa y yb).trans k)
    rw [ite_eq_left (And.intro l n)]
  split <;> first | exact p.nonneg _ hi | exact le_rfl

omit [Inhabited Z] in
theorem onTag {x : X} {y : Y} {c : Z} (e : f x y = c) :
    1 ≤ ∑ i ∈ p.pool.filter (fun i => p.tag i = c),
      if x ∈ p.a i ∧ y ∈ p.b i then p.w i else 0 := by
  rw [sum_filter]
  apply (p.paid x y).trans
  refine sum_le_sum fun i hi => ?_
  by_cases h : x ∈ p.a i ∧ y ∈ p.b i
  · rw [ite_eq_left ((p.mono i hi x h.1 y h.2).symm.trans e)]
  simp [h]

omit [Inhabited Z] in
theorem splitCost {n j : ℕ} (recur : ∀ U ⊆ R, ∀ V ⊆ C, ∀ a,
    p.outside U V a < 2^n → Talk f U V j) {i : I} (hi : i ∈ p.pool)
    (bound : p.outside R C (p.tag i) < 2^(n+1)) :
    Talk f (R ∩ p.a i) C j ∨ Talk f R (C ∩ p.b i) j := by
  rw [pow_succ] at bound
  by_cases l : p.outside (R ∩ p.a i) C (p.tag i) < 2^n
  · exact Or.inl (recur _ inter_subset_left _ (Subset.refl _) _ l)
  exact Or.inr (recur _ (Subset.refl _) _ inter_subset_left (p.tag i)
    (by linarith [p.fork R C hi]))


/-- Each stage halves the permissible live weight outside one label.
That label may change at a stage, and does not need to be a maximizer. -/
theorem rounds {k u b : ℕ} (pk : 0 < k) (cap : p.mass ≤ k) (bits : u*k ≤ 2^b)
    (sr : R.card < 2^u) (sc : C.card < 2^u) (c : Z) {s : ℕ}
    (budget : p.outside R C c < 2^s) : Talk f R C (s*(b+2)) := by
  induction s generalizing R C c with
  | zero =>
    rw [pow_zero] at budget
    exact Talk.endAt c fun _ hx _ hy => by
      by_contra n
      exact budget.not_ge (p.minCost hx hy n)
  | succ s ih =>
    let j := s*(b+2)
    have recur (U) (ur : U ⊆ R) (V) (vc : V ⊆ C) (a : Z)
        (z : p.outside U V a < 2^s) : Talk f U V j :=
      ih ((card_le_card ur).trans_lt sr) ((card_le_card vc).trans_lt sc) a z
    let D := p.pool.filter fun i => p.tag i = c
    have first (i) (hi : i ∈ D) :
        Talk f (R ∩ p.a i) C j ∨ Talk f R (C ∩ p.b i) j := by
      obtain ⟨hi,t⟩ := mem_filter.mp hi
      exact p.splitCost recur hi (by rw [t]; exact budget)
    obtain ⟨l,r,left,right,nothing⟩ :=
      p.dispatch pk cap bits sr sc D (filter_subset _ _) first
    let U := R.filter fun x => ¬l x
    let V := C.filter fun y => ¬r y
    have ur : U ⊆ R := filter_subset _ _
    have vc : V ⊆ C := filter_subset _ _
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine Talk.left l (left.pad 1) (Talk.right r (right.restrict ur (Subset.refl _)) ?_)
    have absent (x) (hx : x ∈ U) (y) (hy : y ∈ V) : f x y ≠ c := fun e =>
      (nothing x y (mem_filter.mp hx).2 (mem_filter.mp hy).2).not_ge (p.onTag e)
    have second (i) (hi : i ∈ p.pool) :
        Talk f (U ∩ p.a i) V j ∨ Talk f U (V ∩ p.b i) j := by
      apply p.splitCost (n := s) _ hi ((p.missing ur vc absent _).trans_lt budget)
      exact fun _ du _ ev => recur _ (du.trans ur) _ (ev.trans vc)
    obtain ⟨m,q,a,d,no⟩ := p.dispatch pk cap bits
      ((card_le_card ur).trans_lt sr) ((card_le_card vc).trans_lt sc)
      p.pool (Subset.refl _) second
    by_cases pos : ∀ x ∈ U, m x
    · rw [filter_true_of_mem pos] at a
      exact a
    push Not at pos
    obtain ⟨x,_,nx⟩ := pos
    have all : ∀ y ∈ V, q y := fun y _ =>
      Classical.byContradiction fun ny => (no x y nx ny).not_ge (p.paid x y)
    rw [filter_true_of_mem all] at d
    exact d


noncomputable def other (c : Z) : ℝ :=
  ∑ i ∈ p.pool, if p.tag i ≠ c then p.w i else 0

omit [Inhabited Z] in
theorem allot (R : Finset X) (C : Finset Y) (c : Z) :
    p.outside R C c ≤ p.other c := by
  refine sum_le_sum fun i hi => ?_
  by_cases e : p.tag i ≠ c
  · rw [ite_eq_left e]
    split <;> first | exact p.nonneg _ hi | exact le_rfl
  simp [not_not.mp e]

omit [Inhabited Z] in
theorem save (x : X) (y : Y) : p.other (f x y) + 1 ≤ p.mass := by
  apply le_trans (add_le_add_right (p.paid x y) _)
  unfold other
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : x ∈ p.a i ∧ y ∈ p.b i
  · simp [e,(p.mono i hi x e.1 y e.2).symm]
  rw [ite_eq_right e,add_zero]
  split <;> first | exact p.nonneg _ hi | exact le_rfl

theorem simulate [Fintype X] [Fintype Y] {z s : ℕ}
    (cap : p.mass ≤ 2^z) (bound : p.mass ≤ 2^s ∨ ∃ c, p.other c < 2^s) :
    Protocol f (s*(2*z+2)) := by
  by_cases rx : Nonempty X
  case neg =>
    exact ⟨fun _ => false,fun _ _ => false,fun _ _ => false,fun _ => default,
      fun x _ => (rx ⟨x⟩).elim⟩
  by_cases cy : Nonempty Y
  case neg =>
    exact ⟨fun _ => false,fun _ _ => false,fun _ _ => false,fun _ => default,
      fun _ y => (cy ⟨y⟩).elim⟩
  have good : ∃ c, p.other c < 2^s := by
    rcases bound with h|h
    · obtain ⟨x⟩ := rx
      obtain ⟨y⟩ := cy
      exact ⟨f x y,by linarith [p.save x y]⟩
    exact h
  obtain ⟨tag,small⟩ := good
  obtain ⟨a,fa,ia⟩ := representatives f
  obtain ⟨b,fb,ib⟩ := representatives (fun y x => f x y)
  let R := univ.image a
  let C := univ.image b
  have w : p.mass ≤ ((2^z : ℕ) : ℝ) := by simpa using cap
  have r : R.card < 2^(2^z) := p.types ia ((p.rows_le R).trans w)
  have c : C.card < 2^(2^z) := p.dual.types ib ((p.dual.rows_le C).trans w)
  apply implement a b (R := R) (C := C)
    (fun x => mem_image_of_mem a (mem_univ x))
    (fun y => mem_image_of_mem b (mem_univ y))
  · intro x y
    exact (congrFun (fa x) _).trans (congrFun (fb y) x)
  exact p.rounds (by positivity) w (by rw [two_mul,pow_add]) r c tag
    ((p.allot R C _).trans_lt small)

end Cover

end Fractional

open Fractional in
theorem Conjectures.LogRank.FractionalProtocol : (by
  classical
  exact
    ∀ (X Y Z I : Type) [Fintype X] [Fintype Y] [Inhabited Z] [Fintype I]
      (f : X → Y → Z) (a : I → Finset X) (b : I → Finset Y)
      (c : I → Z) (w : I → ℝ) (d : Z) (z s : ℕ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ 2^z →
      (∑ i, if c i ≠ d then w i else 0) < 2^s →
      (∀ i, ∀ x ∈ a i, ∀ y ∈ b i, f x y = c i) →
      (∀ x y, 1 ≤ ∑ i, if x ∈ a i ∧ y ∈ b i then w i else 0) →
      ∃ (owner : ℕ → Bool) (row : ℕ → X → Bool) (col : ℕ → Y → Bool)
        (out : ℕ → Z),
        ∀ x y, let step := fun v : ℕ =>
                 2*v + (if (if owner v then row v x else col v y) then 1 else 0)
               f x y = out ((step^[min z s * (2*z+2)]) 1)) := by
  classical
  intro X Y Z I hx hy hz hi f a b c w d z s n cost other single paid
  let p : Cover I f := ⟨Finset.univ,a,b,c,w,fun i _ => n i,fun i _ => single i,paid⟩
  refine p.simulate cost ?_
  rcases le_total z s with e|e
  · rw [min_eq_left e]
    exact Or.inl cost
  rw [min_eq_right e]
  exact Or.inr ⟨d,other⟩
