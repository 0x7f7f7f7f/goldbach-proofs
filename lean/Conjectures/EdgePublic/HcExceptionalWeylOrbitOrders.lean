import Mathlib

/-!
# Exceptional reflection groups via two parabolic towers

A positive definite symmetrization gives a deletion argument directly
on integral covectors. This identifies the stabilizer at every step,
independently of the order in which the generators are added. We can
therefore count in a tower with small orbits and reason abstractly about
the traversal in the specified tower.
-/
noncomputable section
namespace WeylTower
open Finset

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Cart (n : ℕ) := Fin n → Vec n
variable {n : ℕ}

def dot (r x : Vec n) := ∑ k, r k * x k

def dual (C : Cart n) (d r : Vec n) : Vec n :=
  fun i => d i * dot r (C i)

def quad (C : Cart n) (d r : Vec n) := dot r (dual C d r)

def axis (i : Fin n) : Vec n := fun j => if j = i then 1 else 0

def refl (C : Cart n) (i : Fin n) (x : Vec n) : Vec n := fun j => x j - x i * C i j

def trim (r : Vec n) (i : Fin n) (a : ℤ) : Vec n := fun j => r j - a * axis i j

structure Datum (C : Cart n) (d h : Vec n) : Prop where
  diag : ∀ i, C i i = 2
  off : ∀ i j, i ≠ j → C i j ≤ 0
  pos : ∀ i, 0 < d i
  sym : ∀ i j, d i * C i j = d j * C j i
  pd : ∀ r, quad C d r ≤ 0 → r = 0
  ht : ∀ i, 0 < dot h (C i)

lemma dot_axis (i : Fin n) (x : Vec n) : dot (axis i) x = x i := by
  simp [dot,axis,ite_mul]

lemma dot_step (r x y : Vec n) (a : ℤ) :
    dot r (fun j => x j - a * y j) = dot r x - a * dot r y := by
  simp only [dot,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma dot_trim (r x : Vec n) (i : Fin n) (a : ℤ) :
    dot (trim r i a) x = dot r x - a * x i := by
  simp [dot,trim,sub_mul,Finset.sum_sub_distrib,axis,mul_ite,ite_mul]

variable {C : Cart n} {d h : Vec n} (H : Datum C d h)
include H

lemma twice (i : Fin n) (x : Vec n) : refl C i (refl C i x) = x := by
  funext j
  simp only [refl,H.diag]
  ring

lemma dual_axis (i : Fin n) (a : ℤ) (j : Fin n) :
    dual C d (fun k => a * axis i k) j = d i * C i j * a := by
  simp [dual,dot,axis,mul_ite,ite_mul]
  rw [H.sym]
  ring

lemma dual_trim (i : Fin n) (a : ℤ) (r : Vec n) (j : Fin n) :
    dual C d (trim r i a) j = dual C d r j - (d i * C i j) * a := by
  simp only [dual,dot_trim,H.sym i j]
  ring

lemma quad_trim (i : Fin n) (a : ℤ) (r : Vec n) :
    quad C d (trim r i a) = quad C d r + 2*d i*a*(a-dot r (C i)) := by
  have hd : dual C d (trim r i a) = fun j => dual C d r j - (d i*a) * C i j := by
    funext j
    rw [dual_trim H]
    ring
  rw [quad,hd,dot_trim,dot_step,quad,show dual C d r i = d i * dot r (C i) by rfl,H.diag]
  ring

structure Root (C : Cart n) (d : Vec n) (b : ℤ) (r : Vec n) : Prop where
  nonneg : ∀ j, 0 ≤ r j
  level : quad C d r = 2*b
  integral : ∀ j, b ∣ d j * r j

lemma changeRoot (i : Fin n) {b : ℤ} (_hb : 0 < b) {r : Vec n} (hr : Root C d b r) :
    Root C d b (trim r i (dot r (C i))) ∨ trim r i (r i) = 0 := by
  by_cases hi : 0 ≤ r i - dot r (C i)
  · left
    constructor
    · intro j
      by_cases hj : j = i
      · simpa [trim,axis,hj] using hi
      · simpa [trim,axis,hj] using hr.nonneg j
    · rw [quad_trim H,sub_self,mul_zero,add_zero,hr.level]
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [trim,axis,ite_true,mul_one,mul_sub]
        refine dvd_sub (hr.integral _) ?_
        rw [dot,Finset.mul_sum]
        apply Finset.dvd_sum
        intro l _
        rw [mul_left_comm, H.sym]
        convert dvd_mul_of_dvd_left (hr.integral l) (C l i) using 1
        ring
      · simpa [trim,axis,hj] using hr.integral j
  right
  have hp : 0 < r i := by
    by_contra! hp
    have hn : dot r (C i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases e : j = i
      · subst j
        rw [le_antisymm hp (hr.nonneg _),zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hr.nonneg j) (H.off i j (Ne.symm e))
    linarith [hr.nonneg i]
  have hu := Int.le_of_dvd (mul_pos (H.pos i) hp) (hr.integral i)
  apply H.pd
  rw [quad_trim H,hr.level]
  have hh : r i - dot r (C i) ≤ -1 := by omega
  nlinarith [mul_le_mul_of_nonneg_left hh (mul_pos (H.pos i) hp).le]

def Graph (C : Cart n) (d : Vec n) (b : ℤ) (r x y : Vec n) :=
  ∀ j, b * (x j - y j) = dot r x * dual C d r j

lemma transport (i : Fin n) (b : ℤ) (r x y : Vec n)
    (hr : Graph C d b (trim r i (dot r (C i))) x y) :
    Graph C d b r (refl C i x) (refl C i y) := by
  intro j
  have hi := hr i
  have hj := hr j
  rw [dot_trim,dual_trim H,H.diag] at hi
  rw [dot_trim,dual_trim H] at hj
  rw [show dual C d r i = d i * dot r (C i) by rfl] at hi
  unfold refl
  rw [dot_step]
  linear_combination hj - C i j * hi

lemma simple (i : Fin n) (b : ℤ) (r : Vec n) (hr : Root C d b r)
    (he : trim r i (r i) = 0) (x : Vec n) :
    Graph C d b r (refl C i x) x := by
  have er : r = fun k => r i * axis i k := by
    funext k
    exact sub_eq_zero.mp (congrFun he k)
  have hv (j) : dual C d r j = d i * C i j * r i := by
    conv_lhs => rw [er]
    exact dual_axis H _ _ _
  have ha (v : Vec n) : dot r v = r i * v i := by
    conv_lhs => rw [er]
    simp [dot,axis,mul_ite,ite_mul]
  have hq := hr.level
  rw [quad,ha,hv,H.diag] at hq
  intro j
  rw [ha,hv]
  unfold refl
  rw [H.diag]
  have hb : b = r i * d i * r i := by nlinarith
  rw [hb]
  ring

def act (C : Cart n) : List (Fin n) → Vec n → Vec n
  | [], x => x
  | i :: w, x => refl C i (act C w x)

def words (C : Cart n) (S : Set (Fin n)) : Set (Vec n → Vec n) :=
  {g | ∃ w : List (Fin n), (∀ i ∈ w, i ∈ S) ∧ g = act C w}

/-- A negative coordinate at the endpoint permits deleting a letter
instead of appending the corresponding simple reflection. -/
lemma delete (S : Set (Fin n)) (x : Vec n) (hx : ∀ j, 0 ≤ x j)
    (w : List (Fin n)) (hw : ∀ i ∈ w, i ∈ S) {r : Vec n} {b : ℤ} (hb : 0 < b)
    (hr : Root C d b r) (hneg : dot r (act C w x) < 0) :
    ∃ l : List (Fin n), (∀ i ∈ l, i ∈ S) ∧ l.length < w.length ∧
      ∀ z, Graph C d b r (act C w z) (act C l z) := by
  induction w generalizing r with
  | nil =>
    exact (hneg.not_ge (Finset.sum_nonneg (fun i _ => mul_nonneg (hr.nonneg i) (hx i)))).elim
  | cons i w ih =>
    have hw' := fun j hj => hw j (List.mem_cons_of_mem i hj)
    rcases changeRoot H i hb hr with h | e
    · have hn : dot (trim r i (dot r (C i))) (act C w x) < 0 := by
        rw [dot_trim,mul_comm]
        rw [act] at hneg
        unfold refl at hneg
        rw [dot_step] at hneg
        exact hneg
      obtain ⟨l,hl,hlw,he⟩ := ih hw' h hn
      refine ⟨i::l,?_,Nat.succ_lt_succ hlw,fun z => transport H i b r _ _ (he z)⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hw _ List.mem_cons_self
      exact hl _ hj
    exact ⟨w,hw',Nat.lt_succ_self _,fun z => simple H i b r hr e _⟩

lemma eraseLetter (S : Set (Fin n)) (x : Vec n) (hx : ∀ j, 0 ≤ x j)
    (w : List (Fin n)) (hw : ∀ i ∈ w, i ∈ S) (i : Fin n) (hi : act C w x i < 0) :
    ∃ l : List (Fin n), (∀ j ∈ l, j ∈ S) ∧ l.length < w.length ∧
      act C (i::w) = act C l := by
  have hv (j) : dual C d (axis i) j = d i * C i j := by
    rw [dual,dot_axis,H.sym]
  have hr : Root C d (d i) (axis i) := by
    refine ⟨fun j => by simp [axis]; split <;> norm_num,?_,?_⟩
    · rw [quad,dot_axis,hv,H.diag,mul_comm]
    · intro j
      by_cases hj : j = i <;> simp [axis,hj]
  obtain ⟨l,hl,hlt,he⟩ := delete H S x hx w hw (H.pos i) hr (by rw [dot_axis]; exact hi)
  refine ⟨l,hl,hlt,?_⟩
  funext z j
  have hf := he z j
  rw [dot_axis,hv] at hf
  apply mul_left_cancel₀ (H.pos i).ne'
  simp only [act,refl]
  linear_combination hf

omit H in
lemma fixes (i : Fin n) (w : List (Fin n)) (h : ∀ j ∈ w, j ≠ i) :
    act C w (axis i) = axis i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [act,ih (fun k hk => h k (List.mem_cons_of_mem j hk))]
    funext k
    simp [refl,axis,h _ List.mem_cons_self]

lemma descent (i : Fin n) (S : Set (Fin n)) (w : List (Fin n)) (hw : ∀ j ∈ w, j ∈ S) :
    dot h (act C w (axis i)) ≤ dot h (axis i) ∧
      (dot h (act C w (axis i)) = dot h (axis i) → act C w ∈ words C (S \ {i})) := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    cases w with
    | nil => exact ⟨le_rfl,fun _ => ⟨[],by simp,rfl⟩⟩
    | cons j w =>
      have ha := fun k hk => hw k (List.mem_cons_of_mem j hk)
      rcases lt_or_ge (act C w (axis i) j) 0 with hn | hp
      · have hx (k) : 0 ≤ axis i k := by simp [axis]; split <;> norm_num
        obtain ⟨l,hl,hle,he⟩ := eraseLetter H S (axis i) hx w ha j hn
        rw [he]
        exact ih l (show l.length < (j::w).length from Nat.lt_succ_of_lt hle) hl
      obtain ⟨ht,hw'⟩ := ih w (show w.length < (j::w).length from Nat.lt_succ_self _) ha
      have hd : dot h (act C (j::w) (axis i)) =
          dot h (act C w (axis i)) - act C w (axis i) j * dot h (C j) :=
        dot_step h _ _ _
      have hz := mul_nonneg hp (H.ht j).le
      refine ⟨by linarith,?_⟩
      intro hq
      have h0 : act C w (axis i) j = 0 := by
        by_contra e
        have := mul_pos (lt_of_le_of_ne hp (Ne.symm e)) (H.ht j)
        linarith
      obtain ⟨l,hl,he⟩ := hw' (by linarith)
      have hv := fixes (C := C) i l (fun k hk => (hl k hk).2)
      have hne : j ≠ i := by
        rw [he,hv] at h0
        intro hji
        simp [axis,hji] at h0
      refine ⟨j::l,?_,?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hw _ List.mem_cons_self,hne⟩
        exact hl k hk
      · funext z
        rw [act,act,he]

lemma stabilizer (i : Fin n) (S : Set (Fin n)) :
    {g ∈ words C S | g (axis i) = axis i} = words C (S \ {i}) := by
  ext g
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,he⟩
    exact (descent H i S w hw).2 (by rw [he])
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,fun j hj => (hw j hj).1,rfl⟩,fixes _ _ fun j hj => (hw j hj).2⟩

omit H in
lemma comp_words {S : Set (Fin n)} {f g} (hf : f ∈ words C S) (hg : g ∈ words C S) :
    f ∘ g ∈ words C S := by
  obtain ⟨w,hw,rfl⟩ := hf
  obtain ⟨l,hl,rfl⟩ := hg
  induction w with
  | nil => exact ⟨l,hl,rfl⟩
  | cons i w ih =>
    obtain ⟨u,hu,he⟩ := ih (fun k hk => hw k (List.mem_cons_of_mem _ hk))
    refine ⟨i::u,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hw _ List.mem_cons_self
      exact hu _ hk
    · funext x
      exact congrArg (refl C i) (congrFun he x)

omit H in
lemma gen {S : Set (Fin n)} {i : Fin n} (hi : i ∈ S) :
    refl C i ∈ words C S := ⟨[i],by simpa using hi,rfl⟩

omit H in
lemma identity (S : Set (Fin n)) : id ∈ words C S := ⟨[],by simp,rfl⟩

omit H in
lemma base (C : Cart n) : words C ∅ = {id} := by
  ext g
  constructor
  · rintro ⟨w,hw,rfl⟩
    cases w with
    | nil => rfl
    | cons i w => exact (hw _ List.mem_cons_self).elim
  · rintro rfl
    exact identity _

lemma inverse {S : Set (Fin n)} {f} (hf : f ∈ words C S) :
    ∃ g ∈ words C S, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  obtain ⟨w,hw,rfl⟩ := hf
  induction w with
  | nil => exact ⟨id,identity _,fun _ => rfl,fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨g,hg,hl,hr⟩ := ih (fun k hk => hw k (List.mem_cons_of_mem i hk))
    refine ⟨g ∘ refl C i,comp_words hg (gen (hw _ List.mem_cons_self)),?_,?_⟩
    · intro x
      rw [Function.comp_apply,act,twice H,hl]
    · intro x
      rw [Function.comp_apply,act,hr _,twice H]

def orbit (C : Cart n) (S : Set (Fin n)) (i : Fin n) :=
  (fun g : Vec n → Vec n => g (axis i)) '' words C S

lemma factor (i : Fin n) (S : Set (Fin n)) :
    Nonempty ((words C (S \ {i}) × orbit C S i) ≃ words C S) := by
  have chooseMap (x : orbit C S i) : ∃ f g, f ∈ words C S ∧ g ∈ words C S ∧
      f (axis i) = x.val ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
    obtain ⟨f,hf,hx⟩ := x.property
    obtain ⟨g,hg,h⟩ := inverse H hf
    exact ⟨f,g,hf,hg,hx,h⟩
  choose f g hf hg he hl hr using chooseMap
  let π := fun u : words C S => (⟨u.val (axis i),u.val,u.property,rfl⟩ : orbit C S i)
  have hs (t : words C (S \ {i})) : t.val ∈ words C S ∧ t.val (axis i) = axis i :=
    Set.mem_of_subset_of_mem (stabilizer H i S).ge t.property
  let pack : words C (S \ {i}) × orbit C S i → words C S :=
    fun z => ⟨f z.2 ∘ z.1.val,comp_words (hf _) (hs z.1).1⟩
  have hk (z) : π (pack z) = z.2 := by
    apply Subtype.ext
    change f z.2 (z.1.val (axis i)) = z.2.val
    rw [(hs z.1).2,he]
  refine ⟨Equiv.ofBijective pack ⟨?_,?_⟩⟩
  · rintro ⟨u,x⟩ ⟨v,y⟩ huv
    have hxy : x = y := (hk _).symm.trans ((congrArg π huv).trans (hk _))
    subst y
    suffices u = v from by rw [this]
    apply Subtype.ext
    funext z
    exact (hl x).injective (congrFun (congrArg Subtype.val huv) z)
  · intro u
    let x := π u
    have h : g x ∘ u.val ∈ words C (S \ {i}) := by
      rw [← stabilizer H]
      refine ⟨comp_words (hg x) u.property,?_⟩
      change g x x.val = _
      rw [← he x,hl]
    refine ⟨(⟨_,h⟩,x),Subtype.ext ?_⟩
    funext z
    exact hr x _

lemma multiply (i : Fin n) (S : Set (Fin n)) :
    (words C S).ncard = (words C (S \ {i})).ncard * (orbit C S i).ncard ∧
      ((words C (S \ {i})).Finite → (orbit C S i).Finite → (words C S).Finite) := by
  obtain ⟨e⟩ := factor H i S
  constructor
  · simpa only [Nat.card_coe_set_eq,Nat.card_prod] using Nat.card_congr e.symm
  · intro h f
    have := h.to_subtype
    have := f.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)

omit H

lemma reached (i : Fin n) (S : Set (Fin n)) : axis i ∈ orbit C S i :=
  ⟨id,identity _,rfl⟩

lemma orbit_step {i j : Fin n} {S : Set (Fin n)} {x : Vec n} (hj : j ∈ S)
    (hx : x ∈ orbit C S i) : refl C j x ∈ orbit C S i := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨_,comp_words (gen hj) hf,rfl⟩

lemma closed_orbit {i : Fin n} {S : Set (Fin n)} {U : Set (Vec n)}
    (ha : axis i ∈ U) (hc : ∀ x ∈ U, ∀ j ∈ S, refl C j x ∈ U) : orbit C S i ⊆ U := by
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  change act C w (axis i) ∈ U
  induction w with
  | nil => exact ha
  | cons j w ih =>
    exact hc _ (ih fun k hk => hw k (List.mem_cons_of_mem _ hk)) j (hw _ List.mem_cons_self)

abbrev Queue (n : ℕ) := List (Vec n) × Finset (Vec n)

def scan (C : Cart n) (i : Fin n) (x : Vec n) (z : Queue n) (j : Fin n) : Queue n :=
  let y := refl C j x
  if j.val ≤ i.val ∧ y ∉ z.2 then (y::z.1,insert y z.2) else z

def prior (i : Fin n) := {j : Fin n | j.val ≤ i.val}

lemma expand (C : Cart n) (i : Fin n) (x : Vec n) (w : List (Fin n)) (z : Queue n) :
    let r := w.foldl (scan C i x) z
    r.2.card + z.1.length = z.2.card + r.1.length ∧
    (∀ u, u ∈ r.2 ↔ u ∈ z.2 ∨ ∃ j ∈ w, j.val ≤ i.val ∧ u = refl C j x) ∧
    (∀ u ∈ z.1, u ∈ r.1) ∧
    (∀ u ∈ r.2, u ∉ r.1 → u ∈ z.2) ∧
    ∀ u ∈ r.1, u ∈ r.2 ∨ u ∈ z.1 := by
  induction w using List.reverseRecOn with
  | nil => simp; aesop
  | append_singleton w j ih =>
    obtain ⟨hs,hm,hp,hd,ht⟩ := ih
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize w.foldl (scan C i x) z = r at hs hm hp hd ht ⊢
    unfold scan
    dsimp only
    split
    next h =>
      refine ⟨by rw [Finset.card_insert_of_notMem h.2,List.length_cons]; omega,?_,?_,?_,?_⟩
      · intro u
        rw [Finset.mem_insert,hm]
        simp only [List.mem_append,List.mem_singleton]
        grind
      · exact fun u hu => List.mem_cons_of_mem _ (hp u hu)
      · intro u hu hn
        rw [List.mem_cons,not_or] at hn
        exact hd _ ((Finset.mem_insert.mp hu).resolve_left hn.1) hn.2
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl (Finset.mem_insert_self _ _)
        exact (ht _ hu).imp_left (Finset.mem_insert_of_mem)
    next h =>
      refine ⟨hs,?_,hp,hd,ht⟩
      intro u
      rw [hm]
      simp only [List.mem_append,List.mem_singleton]
      grind

def search (C : Cart n) (i : Fin n) (z : Queue n) :=
  match z.1 with
  | [] => z
  | x :: todo => (List.finRange n).foldl (scan C i x) (todo,z.2)

def run (C : Cart n) (i : Fin n) (m : ℕ) :=
  (search C i)^[m] ([axis i],({axis i} : Finset (Vec n)))

structure Valid (C : Cart n) (i : Fin n) (m : ℕ) (z : Queue n) : Prop where
  size : z.2.card = z.1.length + m
  seed : axis i ∈ z.2
  inside : (z.2 : Set _) ⊆ orbit C (prior i) i
  done : ∀ x ∈ z.2, x ∉ z.1 → ∀ j ∈ prior i, refl C j x ∈ z.2

lemma complete {i : Fin n} {z : Queue n} {m : ℕ} (hz : Valid C i m z) (he : z.1 = []) :
    (z.2 : Set _) = orbit C (prior i) i ∧ m = (orbit C (prior i) i).ncard := by
  have h : (z.2 : Set _) = orbit C (prior i) i :=
    Set.Subset.antisymm hz.inside (closed_orbit hz.seed fun x hx => hz.done _ hx (by simp [he]))
  exact ⟨h,by rw [← h,Set.ncard_coe_finset,hz.size,he,List.length_nil,zero_add]⟩

lemma advance {i : Fin n} {z : Queue n} {m : ℕ} (hz : Valid C i m z) (he : z.1 ≠ [])
    (hp : ∀ x ∈ z.1, x ∈ z.2) : Valid C i (m+1) (search C i z) ∧
    ∀ x ∈ (search C i z).1, x ∈ (search C i z).2 := by
  obtain ⟨todo,F⟩ := z
  cases todo with
  | nil => contradiction
  | cons x t =>
    obtain ⟨hs,hm,hp',hd,ht⟩ := expand C i x (List.finRange n) (t,F)
    simp only [List.mem_finRange,true_and] at hm
    change ∀ u ∈ x::t, u ∈ F at hp
    have hx := hz.inside (hp x List.mem_cons_self)
    refine ⟨⟨?_, (hm _).mpr (.inl hz.seed),?_,?_⟩,?_⟩
    · have hh := hz.size
      simp only [List.length_cons] at hh
      rw [search]
      dsimp only
      dsimp only at hs
      omega
    · intro u hu
      rcases (hm _).mp hu with ha | ⟨j,hj,rfl⟩
      · exact hz.inside ha
      exact orbit_step hj hx
    · intro u hu hn j hj
      by_cases hu' : u = x
      · subst u
        exact (hm _).mpr (.inr ⟨j,hj,rfl⟩)
      refine (hm _).mpr (.inl (hz.done u (hd _ hu hn) ?_ j hj))
      intro h
      exact hn (hp' _ ((List.mem_cons.mp h).resolve_left hu'))
    · intro u hu
      rcases ht u hu with h|h
      · exact h
      exact (hm _).mpr (.inl (hp _ (List.mem_cons_of_mem x h)))

lemma traverse (C : Cart n) (i : Fin n) (hf : (orbit C (prior i) i).Finite) :
    let k := (orbit C (prior i) i).ncard
    (run C i k).1 = [] ∧ ((run C i k).2 : Set _) = orbit C (prior i) i ∧
    ∀ m < k, (run C i m).1 ≠ [] := by
  intro k
  have valid (m : ℕ) (hm : m ≤ k) : Valid C i m (run C i m) ∧
      ∀ x ∈ (run C i m).1, x ∈ (run C i m).2 := by
    induction m with
    | zero =>
      change Valid C i 0 ([axis i],{axis i}) ∧ _
      refine ⟨⟨by simp,by simp,?_,by simp⟩,?_⟩
      · simpa using reached (C := C) i (prior i)
      · simp [run]
    | succ m ih =>
      obtain ⟨hz,hp⟩ := ih (by omega)
      rw [run,Function.iterate_succ_apply']
      exact advance hz (fun he => (Nat.ne_of_lt hm) (complete hz he).2) hp
  have hz := (valid k le_rfl).1
  have hc : (run C i k).2.card ≤ k := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hz.inside hf
  have ht := hz.size
  have he : (run C i k).1 = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨he,(complete hz he).1,fun m hm h => hm.ne (complete (valid m hm.le).1 h).2⟩

/-- Weighted diagonal dominance over the integers. A positive test vector
with strictly positive image supplies both the height and definiteness. -/
lemma definite (ha : ∀ i, 0 < d i) (hh : ∀ i, 0 < h i) (ht : ∀ i, 0 < dot h (C i))
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hs : ∀ i j, d i*C i j = d j*C j i)
    (r : Vec n) (hr : quad C d r ≤ 0) : r = 0 := by
  let B := ∏ i, h i
  have hb : 0 < B := Finset.prod_pos fun i _ => hh i
  let u := fun i => r i * ∏ j ∈ univ.erase i, h j
  have hu (i) : h i * u i = B * r i := by
    unfold B u
    rw [← mul_prod_erase _ _ (mem_univ i)]
    ring
  let T := fun i j => d i * C i j * h i * h j
  have sym (i j) : T i j = T j i := by unfold T; rw [hs i j]; ring
  have ht' (i) : 0 < ∑ j, T i j := by
    have he : (∑ j, T i j) = d i * h i * dot h (C i) := by
      rw [dot,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold T
      ring
    rw [he]
    exact mul_pos (mul_pos (ha i) (hh i)) (ht i)
  have hn : 0 ≥ ∑ i, ∑ j, 2*(T i j*u i*u j) := by
    apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*B^2 by positivity) hr)
    simp only [quad,dot,dual,Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold T
    linear_combination 2*d i*C i j*h j*u j * hu i + 2*d i*C i j*B*r i * hu j
  let P := fun i j => T i j * (u i)^2
  have he : (∑ i, ∑ j, (P i j + P j i)) ≤ 0 := by
    refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))) hn
    unfold P
    rw [sym j i]
    by_cases hne : i = j
    · subst j; exact le_of_eq (by ring)
    have hg : T i j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (ha i).le
        (hoff _ _ hne)) (hh i).le) (hh j).le
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hg (sq_nonneg (u i-u j))]
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f := fun i j => P j i)] at he
  have hz : (∑ i, ∑ j, P i j) ≤ 0 := by omega
  have hzero : ∑ i, (∑ j, T i j) * (u i)^2 ≤ 0 := by
    simp only [Finset.sum_mul]
    exact hz
  funext i
  have hj := Finset.single_le_sum (f := fun k => (∑ j, T k j) * (u k)^2)
    (fun k _ => mul_nonneg (ht' k).le (sq_nonneg _)) (mem_univ i)
  have heq : u i = 0 := by
    by_contra h
    exact (mul_pos (ht' i) (sq_pos_of_ne_zero h)).not_ge (hj.trans hzero)
  exact (mul_eq_zero.mp (show B * r i = 0 by rw [← hu,heq,mul_zero])).resolve_left hb.ne'

/-- A finite orbit table. Rows decrease strictly in an auxiliary linear
functional and every noninitial row has a predecessor. No group element
is enumerated. -/
def weight (n a i : ℕ) : Vec n :=
  fun k => ((((a >>> (3*(n*i+k.val))) &&& 7) : ℕ) : ℤ) - 3

def offset (n m z i j : ℕ) : Fin (m+1) :=
  Fin.ofNat (m+1) ((z >>> (8*(n*i+j))) &&& 255)

def certificate (C : Cart n) (i : Fin n) (L : List (Fin n)) (t : Vec n) (m a z : ℕ) :=
  let X := fun u : Fin (m+1) => weight n a u.val
  let T := fun (u : Fin (m+1)) (j : Fin n) => offset n m z u.val j.val
  X 0 = axis i ∧
  (∀ u : Fin m, dot t (X u.succ) < dot t (X u.castSucc)) ∧
  (∀ u : Fin (m+1), ∀ j ∈ L, refl C j (X u) = X (T u j)) ∧
  (∀ u : Fin m, ∃ j ∈ L, T u.succ j < u.succ)

instance (C : Cart n) (i : Fin n) (L : List (Fin n)) (t : Vec n) (m a z : ℕ) :
    Decidable (certificate C i L t m a z) := by unfold certificate; infer_instance

def nodes (L : List (Fin n)) : Set (Fin n) := {i | i ∈ L}

def Size (C : Cart n) (S : Set (Fin n)) (m : ℕ) :=
  (words C S).Finite ∧ (words C S).ncard = m

lemma empty_size (C : Cart n) : Size C (nodes []) 1 := by
  have he : nodes ([] : List (Fin n)) = ∅ := by ext; simp [nodes]
  simp [Size,he,base]

include H

lemma count (i : Fin n) (L : List (Fin n)) (t : Vec n) (m a z : ℕ)
    (hc : certificate C i L t m a z) :
    (orbit C (nodes L) i).Finite ∧ (orbit C (nodes L) i).ncard = m+1 := by
  let X := fun u : Fin (m+1) => weight n a u.val
  let T := fun (u : Fin (m+1)) (j : Fin n) => offset n m z u.val j.val
  obtain ⟨h0,h1,h2,h3⟩ := hc
  have hl : StrictAnti (fun u => dot t (X u)) := Fin.strictAnti_iff_succ_lt.mpr h1
  have hi : Function.Injective X := by
    intro x y hxy
    apply hl.injective
    exact congrArg (dot t) hxy
  have he : orbit C (nodes L) i = Set.range X := by
    refine Set.Subset.antisymm (closed_orbit ⟨0,h0⟩ ?_) ?_
    · rintro _ ⟨u,rfl⟩ j hj
      exact ⟨T u j,(h2 u j hj).symm⟩
    · rintro _ ⟨u,rfl⟩
      induction u using WellFounded.induction (wellFounded_lt (α := Fin (m+1))) with
      | h u ih =>
        cases u using Fin.cases with
        | zero =>
          exact (show X 0 = axis i from h0).symm ▸ reached i (nodes L)
        | succ k =>
          obtain ⟨j,hj,hk⟩ := h3 k
          have hf := orbit_step (C := C) (S := nodes L) hj (ih (T k.succ j) hk)
          rw [show X (T k.succ j) = refl C j (X k.succ) from (h2 k.succ j hj).symm,
            twice H] at hf
          exact hf
  rw [he,Set.ncard_range_of_injective hi]
  exact ⟨Set.finite_range _,by simp⟩

lemma grow (i : Fin n) (L : List (Fin n)) {r m : ℕ} (hi : i ∉ L)
    (hs : Size C (nodes L) r)
    (hc : (orbit C (nodes (i::L)) i).Finite ∧ (orbit C (nodes (i::L)) i).ncard = m) :
    Size C (nodes (i::L)) (r*m) := by
  have e : nodes (i::L) \ {i} = nodes L := by ext j; simp [nodes]; grind
  have ht := multiply H i (nodes (i::L))
  rw [e] at ht
  exact ⟨ht.2 hs.1 hc.1,by rw [ht.1,hs.2,hc.2]⟩

omit H

lemma universal (L : List (Fin n)) {m : ℕ} (hL : ∀ i, i ∈ L) (hs : Size C (nodes L) m) :
    Size C Set.univ m := by
  have hu : nodes L = Set.univ := Set.eq_univ_of_forall hL
  rwa [hu] at hs

def C8 : Cart 8 := fun i => weight 8 4259437957587969359146982349411485052493779597983755384533 i.val

def d8 : Vec 8 := ![1,1,1,1,1,1,1,1]
def h8 : Vec 8 := ![46,91,135,110,84,57,29,68]
def t8 : Vec 8 := ![49392123905,97710505992,144955146304,118111601152,90194317312,61203316736,31138775040,73016541184]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_7 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [6,5,4,3,7,2,1,0]) 6).Finite ∧ (orbit C8 (nodes [6,5,4,3,7,2,1,0]) 6).ncard = 240 := by
  apply count H 6 [6,5,4,3,7,2,1,0] t8 239 353727430858417135514919417246786486038465318437196365022280979409435595962019361059873562283154581177950968850120693861487454337584633911177234528374786912019051969408254411428403779519233922583661251315434643123947771363168728817290437981551434386128032877256072068708566604732232104806744914602835796214017336762024752979385708315021939582878453987807214460326246401750604813976785519808534311913185030056392678380676676980312084702269727534178157329067218352375238946764956605016682580085438527890827617125970659984080294841484933062349285604860406959124795974046740019700092094629459352132856524461551101424503718909494601828327847736697543166808785062526332653647943401117815521241448181500641622244931873808821808887391012043916052178992370689730933317162699133640007107584693177716875766308676273385259882646435794992916329403715768735422557036563383336328307300529641470728796541489088636905078796354916221552757961524978010232277848589116876245540863731790504306870333576670831440464279722396092410487220380966204371142794867746739942904874239846364018775858661873380746253681238613884213985020002935277199429255392550786193567743480945550233918209811171975894306829957282757435348053486402283552589822619596457654946340338306618832633607022008500176895308925863118091618430773708320492067063589032980883097715272966300043739203866162299797343892362067953927070332214163177357065906814161876743731724354505908449011033117891597162799738277426611810999753937971111879895795340157758304995025463338383025167925654441835374693241748916313570383947677977661706742494677210393277198274872416519100416917738302578913345620481869233040154704081748465827533134372269315516211706761686349746127299906807071818207904984305470320785115 6202746734437370272194264288606402767524007540355609188221834881183975236206662323685322169136658073542155070451108256143947522825502385574549842443914509174046196496217943804470481471081986219170439246868569059493562964270339063893051528753036955945566066913461699510154437745867008401120308371989127598897653164125749517616707136444527441022684330813817820504204531465746359256713826074894591091122154401188295944983809067569820225820412123682714094458442799048881511007719923056312950056680419038182469296046142973369788565926555929043787737173707560915489917879288874775038408803435043534749677871729826285013902986456192034003949309964917097413691894158736673970575051356812525901045870135916313558615599850274500830176002152006788902300321979093065207965319701897753228758492365728563850932518533031841995080392435444235785505012717510445858770007852977299485780175888434885476039860462828033964405022880973417243429157078226163821291595997755616743651193361515106039401742095730771926720512617306127290281125496884140874192124271505114484424302151020579329106662482531023886772327432996922052426692572556382653367854364858155010341825978484433552871180894612096546537177657013226408360704699783464668292943445762456374313556991016357203885723187974520684729166412177977111201966666401302219694532389970558061971933745311318303109849740814190073857602134888677078263196523648741238257072606526255596357459187502145756290749064909638576266363181541739608934524094613201996660689649988087420033754684282024498926756135074963911743299689428168201775241355722753953391351345509820964756204165499440675285488968178045562045671348046039999577071703504891061880487523701506412235344976703110478650036383101013573297274806416829169542051889127652555275830699981081261014065155088745017458229196114419137390614448917703632209793176989531029857231729104102188800437000818348010825644788070144463622541992210155331561398815914502001854339909091419736699476142466934206574758576563013997738217748807975216635965570839276704500998856916946081710157062673400399497854800820833767178277997515653763786288534499880564629228517176091577428859040885475674847196934793287444680586271259996635740763738835862285041401708819765785535662056630509570793279312095969092908169772355515300056941373322267477904895515796258886398575540886762318953243097230574853919794151706306592571197973164330700542070143689965249468721074696103146890443448448347876191756286644926424823091649563598648305809607542260237121367062915541314028856775587716139912400342935326586873431739170234313305393431324559127350897555675458875973356410435351407421915916474972269541968482839786369112302597252630024323859976555207733423212103853913647935036857976875156064520036275713285940664279359735726143510953061576681969445146294224816536011011603136184425318228180528131056559900527502610388590347716052878238411846492078672707682764777419184985609745594970230879724867515780594788411836084788334076640258267936725722314572084846354350073106573739676448463352863977759397361014784605332517752872396545671652292871200785802419594356462499734159097043950208321435467376901914810149086794711295032529433327287964175891227946950895329878594780532911490605008325686628756553691084289725714677482601189603841034018431644676317680712809013150091201317359307790609319648373005245599407486583811079512877701105680524259605652587956003038637313219143530673474449996172622432713857581136352696247748239479267326311560725104820883809619666078485233458108618277304013860630541041590816013457777419978479671034085303154329331884061310258451156961188184872422632116065257515990091688491890900932684694403252868195178518461894570516186805686943159158331677768485438076679347772772665129146926601042920480097972693973921293235110126446170488311464706945206256676667923993341858485192833675844870792882998584483419117873136891702891526613141379195542420011141084170136361190073381864341117604420657177110635703180713272624274119588821220006536621110726541965498621497840061623586065435527715482287525291341442452389049436377086130357965206580924514230240719203750517968052904464039359811307460190368173485977807704618039802373831198754907262085875771220300130878017145040377457024942958581736997917646985035203903734355029489918025330020129792802146668341122564546582730167553330393589288223932223852385521968284471045360423089051748674081932669588614391158684637288373845382989747896988313063750812540510918689155765856229623680218156232881272403267487976103839049445110013713247358506979634103621833736067590110325081994978954688349749312676770715785650581069813479524745284576870400
  decide +kernel

def reduced (C : Cart n) (a : ℕ) :=
  {g : Vec n → Vec n | ∃ w : List (Fin n), (∀ j ∈ w, j.val < a) ∧
    g = fun x => w.foldl (fun y j => refl C j y) x}

lemma list_action (C : Cart n) (w : List (Fin n)) (x : Vec n) :
    w.reverse.foldl (fun y j => refl C j y) x = act C w x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,ih,act]

def initials (n a : ℕ) := {j : Fin n | j.val < a}

lemma reversed (C : Cart n) (a : ℕ) : reduced C a = words C (initials n a) := by
  ext g
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w.reverse,fun j hj => hw j (List.mem_reverse.mp hj),?_⟩
    funext x
    simpa using list_action C w.reverse x
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.reverse,fun j hj => hw j (List.mem_reverse.mp hj),funext fun x => (list_action C w x).symm⟩

def slice (C : Cart n) (i : Fin n) :=
  (fun g : Vec n → Vec n => g (axis i)) '' reduced C (i.val+1)

lemma initial_step (i : Fin n) :
    initials n (i.val+1) = prior i ∧ prior i \ {i} = initials n i.val := by
  constructor
  · ext j
    exact Nat.lt_succ_iff
  · ext j
    simp [prior,initials,Fin.ext_iff]
    omega

lemma initial_last : initials n n = Set.univ := Set.eq_univ_of_forall fun j => j.isLt

lemma at_end : reduced C n = words C Set.univ := by rw [reversed,initial_last]

lemma first : reduced C 0 = {id} := by
  rw [reversed,show initials n 0 = ∅ by ext; simp [initials],base]

lemma subset (a : ℕ) : reduced C a ⊆ words C Set.univ := by
  rw [reversed]
  rintro _ ⟨w,_,rfl⟩
  exact ⟨w,fun _ _ => trivial,rfl⟩

include H in
lemma initial_count (i : Fin n) :
    (reduced C (i.val+1)).ncard = (reduced C i.val).ncard * (slice C i).ncard := by
  unfold slice
  rw [reversed,reversed,(initial_step i).1,← (initial_step i).2]
  exact (multiply H i (prior i)).1

include H in
lemma product :
    (reduced C n).ncard = ∏ i, (slice C i).ncard := by
  let N := fun k => (reduced C k).ncard
  let r := fun k : ℕ => if h : k < n then (slice C (⟨k,h⟩ : Fin n)).ncard else 0
  have hprod (k : ℕ) (hk : k ≤ n) : N k = ∏ j ∈ Finset.range k, r j := by
    induction k with
    | zero => simp [N,first]
    | succ k ih =>
      rw [Finset.prod_range_succ,← ih (by omega)]
      simpa only [r,dite_eq_left (show k < n by omega)] using initial_count H (⟨k,hk⟩ : Fin n)
  rw [show (reduced C n).ncard = _ from hprod n le_rfl,← Fin.prod_univ_eq_prod_range r]
  simp [r]

def graph (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) : Cart n := fun j k =>
  (if j = k then (2 : ℤ) else 0) -
  (edges.map (fun e =>
    if (j.val,k.val) = (e.1,e.2.1) then (e.2.2 : ℤ)
    else if (k.val,j.val) = (e.1,e.2.1) then 1 else 0)).sum

lemma primes (o b : ℕ) (h1 : o ∣ (Nat.factorial (b-1))^30)
    (h2 : ∀ p ∈ Finset.range b, Nat.Prime p → p ∣ o) (p : ℕ) (hp : p.Prime) :
    p ∣ o ↔ p < b := by
  refine ⟨fun h => ?_,fun h => h2 _ (Finset.mem_range.mpr h) hp⟩
  have := (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow (h.trans h1))
  have := hp.pos
  omega

lemma datum (C : Cart n) (d h : Vec n)
    (h0 : (∀ i, C i i = 2) ∧ (∀ i j, i ≠ j → C i j ≤ 0) ∧ (∀ i, 0 < d i) ∧
      (∀ i j, d i * C i j = d j * C j i) ∧ (∀ i, 0 < dot h (C i)) ∧ (∀ i, 0 < h i)) :
    Datum C d h :=
  let ⟨a,b,c,e,f,g⟩ := h0
  ⟨a,b,c,e,definite c g f b e,f⟩

lemma conclude (C : Cart n) (o b k : ℕ) (u : ℚ) {d h : Vec n}
    (H : Datum C d h) (hr : Size C Set.univ o)
    (hp : ∀ p : ℕ, p.Prime → (p ∣ o ↔ p < b))
    (he : 1 + 2/(k:ℚ) = u ∧ 2 * (1/2 + 1/(k:ℚ)) = u) :
    (∀ i x, refl C i (refl C i x) = x) ∧
    (∀ a : ℕ, a ≤ n → (reduced C a).Finite) ∧
    (reduced C 0 = {id}) ∧
    (∀ i : Fin n,
      {g ∈ reduced C (i.val+1) | g (axis i) = axis i} = reduced C i.val ∧
      (slice C i).Finite ∧
      (reduced C (i.val+1)).ncard = (reduced C i.val).ncard * (slice C i).ncard ∧
      (run C i (slice C i).ncard).1 = [] ∧
      ((run C i (slice C i).ncard).2 : Set _) = slice C i ∧
      (∀ m, m < (slice C i).ncard → (run C i m).1 ≠ [])) ∧
    (reduced C n).ncard = ∏ i, (slice C i).ncard ∧
    (reduced C n).ncard = o ∧
    (∀ p : ℕ, p.Prime → (p ∣ (reduced C n).ncard ↔ p < b)) ∧
    (∀ p : ℕ, (p = 0 ∨ p.Prime) →
      ((p = 0 ∨ ¬ p ∣ (reduced C n).ncard) ↔ (p = 0 ∨ b ≤ p))) ∧
    (1 + 2/(k:ℚ) = u) ∧ (2 * (1/2 + 1/(k:ℚ)) = u) := by
  have hf (a) := hr.1.subset (subset a)
  refine ⟨twice H,fun a _ => hf a,first,?_,product H,?_⟩
  · intro i
    have ho : (slice C i).Finite := (hf _).image _
    refine ⟨?_,ho,initial_count H i,?_⟩
    · rw [reversed,reversed,(initial_step i).1,stabilizer H,(initial_step i).2]
    · have hs : slice C i = orbit C (prior i) i := by
        rw [slice,reversed,(initial_step i).1]
        rfl
      rw [hs] at ho ⊢
      exact traverse C i ho
  · rw [at_end,hr.2]
    refine ⟨rfl,hp,?_,he⟩
    rintro p (h | h)
    · simp [h]
    · simp only [hp p h,not_lt]

def C2 : Cart 2 := fun i => weight 2 2693 i.val

def d2 : Vec 2 := ![1,3]
def h2 : Vec 2 := ![5,3]
def t2 : Vec 2 := ![20481,12296]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord2_0 (H : Datum C2 d2 h2) :
    (orbit C2 (nodes [0]) 0).Finite ∧ (orbit C2 (nodes [0]) 0).ncard = 2 := by
  apply count H 0 [0] t2 1 3228 1
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord2_1 (H : Datum C2 d2 h2) :
    (orbit C2 (nodes [1,0]) 1).Finite ∧ (orbit C2 (nodes [1,0]) 1).ncard = 6 := by
  apply count H 1 [1,0] t2 5 20974839075 1244008335701344380940058880
  decide +kernel

set_option maxRecDepth 8192 in
lemma positive2 : Datum C2 d2 h2 := by
  apply datum
  decide +kernel

lemma total2 : Size C2 Set.univ 12 := by
  have H := positive2
  have a0 := empty_size C2
  have a1 := grow H 0 [] (by decide) a0 (ord2_0 H)
  have a2 := grow H 1 [0] (by decide) a1 (ord2_1 H)
  exact universal [1,0] (by decide) a2

def C4 : Cart 4 := fun i => weight 4 186596253411029 i.val

def d4 : Vec 4 := ![1,1,2,2]
def h4 : Vec 4 := ![11,21,15,8]
def t4 : Vec 4 := ![2883585,5505032,3932224,2097664]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord4_0 (H : Datum C4 d4 h4) :
    (orbit C4 (nodes [0]) 0).Finite ∧ (orbit C4 (nodes [0]) 0).ncard = 2 := by
  apply count H 0 [0] t4 1 7218908 1
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord4_1 (H : Datum C4 d4 h4) :
    (orbit C4 (nodes [1,0]) 1).Finite ∧ (orbit C4 (nodes [1,0]) 1).ncard = 3 := by
  apply count H 1 [1,0] t4 2 31582406371 9463179709821589913856
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord4_2 (H : Datum C4 d4 h4) :
    (orbit C4 (nodes [2,1,0]) 2).Finite ∧ (orbit C4 (nodes [2,1,0]) 2).ncard = 8 := by
  apply count H 2 [2,1,0] t4 7 62432648966229827909281527579 10649583335612215307019581946180725635112647110207404056968216231739981824
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord4_3 (H : Datum C4 d4 h4) :
    (orbit C4 (nodes [3,2,1,0]) 3).Finite ∧ (orbit C4 (nodes [3,2,1,0]) 3).ncard = 24 := by
  apply count H 3 [3,2,1,0] t4 23 150986405706987088335144296284719756073758018895210230503901366041737422036992546420955 133966519821218932232020366087969949536351103419380996721010240361374444617795697617869987245630092571944263985657737183881686545524016576529253707045464437499173805470204395475161205211550335213256148455986014170347091795812286464
  decide +kernel

set_option maxRecDepth 8192 in
lemma positive4 : Datum C4 d4 h4 := by
  apply datum
  decide +kernel

lemma total4 : Size C4 Set.univ 1152 := by
  have H := positive4
  have a0 := empty_size C4
  have a1 := grow H 0 [] (by decide) a0 (ord4_0 H)
  have a2 := grow H 1 [0] (by decide) a1 (ord4_1 H)
  have a3 := grow H 2 [1,0] (by decide) a2 (ord4_2 H)
  have a4 := grow H 3 [2,1,0] (by decide) a3 (ord4_3 H)
  exact universal [3,2,1,0] (by decide) a4

def C6 : Cart 6 := fun i => weight 6 220129826659136250414531114284757 i.val

def d6 : Vec 6 := ![1,1,1,1,1,1]
def h6 : Vec 6 := ![8,15,21,15,8,11]
def t6 : Vec 6 := ![134217729,251658248,352321600,251658752,134221824,184582144]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord6_0 (H : Datum C6 d6 h6) :
    (orbit C6 (nodes [0]) 0).Finite ∧ (orbit C6 (nodes [0]) 0).ncard = 2 := by
  apply count H 0 [0] t6 1 29453039324 1
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord6_1 (H : Datum C6 d6 h6) :
    (orbit C6 (nodes [1,0]) 1).Finite ∧ (orbit C6 (nodes [1,0]) 1).ncard = 3 := by
  apply count H 1 [1,0] t6 2 7724785846040291 40644047369817605748437999943936
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord6_2 (H : Datum C6 d6 h6) :
    (orbit C6 (nodes [2,1,0]) 2).Finite ∧ (orbit C6 (nodes [2,1,0]) 2).ncard = 4 := by
  apply count H 2 [2,1,0] t6 3 2623374804310186374939 4401676485795587739543848162068653191710996758528
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord6_3 (H : Datum C6 d6 h6) :
    (orbit C6 (nodes [5,2,1,0]) 5).Finite ∧ (orbit C6 (nodes [5,2,1,0]) 5).ncard = 5 := by
  apply count H 5 [5,2,1,0] t6 4 532958869492354795600492251 27606987039113469512977544323472581033119492619488218064096799825592320
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord6_4 (H : Datum C6 d6 h6) :
    (orbit C6 (nodes [3,5,2,1,0]) 3).Finite ∧ (orbit C6 (nodes [3,5,2,1,0]) 3).ncard = 16 := by
  apply count H 3 [3,5,2,1,0] t6 15 166514772441284721925258383110816015209333559179273100871018671372392571637187071555803 84904726675405967535428846699071928078807897359545137860000922271394766967597997187032491262434414555294313334180515119077116003930162793109422506338068834959469043824731410576185408775519056539952087284994460810097635859806289920
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord6_5 (H : Datum C6 d6 h6) :
    (orbit C6 (nodes [4,3,5,2,1,0]) 4).Finite ∧ (orbit C6 (nodes [4,3,5,2,1,0]) 4).ncard = 27 := by
  apply count H 4 [4,3,5,2,1,0] t6 26 85624340928387227449735672722087290653807651740216652531508403701001515771710766072243695277415441210579415611310316183054523638530968599789422299 139093728251349467866337697406799194976416985267042349028472360593529484556204961307338581244845090609923825811777527657799262703372974766257561976768528795502552268438035760112581289536691183894501704259732280114158733918366956077045224473014550639522064508143658856551298552002091604635433765728532602517886357969401408531277494646928208409213666808777320281158954887809887965991074267136
  decide +kernel

set_option maxRecDepth 8192 in
lemma positive6 : Datum C6 d6 h6 := by
  apply datum
  decide +kernel

lemma total6 : Size C6 Set.univ 51840 := by
  have H := positive6
  have a0 := empty_size C6
  have a1 := grow H 0 [] (by decide) a0 (ord6_0 H)
  have a2 := grow H 1 [0] (by decide) a1 (ord6_1 H)
  have a3 := grow H 2 [1,0] (by decide) a2 (ord6_2 H)
  have a4 := grow H 5 [2,1,0] (by decide) a3 (ord6_3 H)
  have a5 := grow H 3 [5,2,1,0] (by decide) a4 (ord6_4 H)
  have a6 := grow H 4 [3,5,2,1,0] (by decide) a5 (ord6_5 H)
  exact universal [4,3,5,2,1,0] (by decide) a6

def C7 : Cart 7 := fun i => weight 7 121055746195026083148542849948303844791138005 i.val

def d7 : Vec 7 := ![1,1,1,1,1,1,1]
def h7 : Vec 7 := ![34,66,96,75,52,27,49]
def t7 : Vec 7 := ![4563402753,8858370056,12884901952,10066330112,6979325952,3623911424,6576930816]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_0 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [0]) 0).Finite ∧ (orbit C7 (nodes [0]) 0).ncard = 2 := by
  apply count H 0 [0] t7 1 1884891756252 1
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_1 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [1,0]) 1).Finite ∧ (orbit C7 (nodes [1,0]) 1).ncard = 3 := by
  apply count H 1 [1,0] t7 2 3953150807130355427 2663648288428366573580259804965765376
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_2 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [2,1,0]) 2).Finite ∧ (orbit C7 (nodes [2,1,0]) 2).ncard = 4 := by
  apply count H 2 [2,1,0] t7 3 10712342986269188573476635 73847877164313333466346506385677321842038214441945858048
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_3 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [6,2,1,0]) 6).Finite ∧ (orbit C7 (nodes [6,2,1,0]) 6).ncard = 5 := by
  apply count H 6 [6,2,1,0] t7 4 17394806699574691597944148309723 30354201448122093173394168398944203442358536294382701075326566672867357161317990400
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_4 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [3,6,2,1,0]) 3).Finite ∧ (orbit C7 (nodes [3,6,2,1,0]) 3).ncard = 16 := by
  apply count H 3 [3,6,2,1,0] t7 15 43041978222240172982378089568536941409039627574493454988939534608611277786599291828980418446269200603 28891109023764508753671870058157865147287735911490546811748309341120569963943807548445614640941460975261959403143870090785606239903124861421964372605737488330890507586724334492032854480050894186681760847270870096993651626129460067187617249804874691707975035977665085440
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_5 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [4,3,6,2,1,0]) 4).Finite ∧ (orbit C7 (nodes [4,3,6,2,1,0]) 4).ncard = 27 := by
  apply count H 4 [4,3,6,2,1,0] t7 26 222124422428321082369549943634654848377998246263105082376846990395087392025919042512489336101733486218870782433316384969221013732375300229407762904442953520459669088093915 14591282952944203039466065898924508381422541653471952978861899897522595415643102593898546922532736208955170994445041559023526559897329203216306825792403581041080828753802129505649415949220830604562779572259364704842894986062434093784086084175946169611821366524456780693367035972672705311716734845656148981640825165892127065003289547978935212663123907869485018005177145056599568347368555363888531851487311214549782598878954189127276980180203691921308123136
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord7_6 (H : Datum C7 d7 h7) :
    (orbit C7 (nodes [5,4,3,6,2,1,0]) 5).Finite ∧ (orbit C7 (nodes [5,4,3,6,2,1,0]) 5).ncard = 56 := by
  apply count H 5 [5,4,3,6,2,1,0] t7 55 423807484459681847362665176190706780100889954826218852317598536252293912089830952684485980367587595509842001553620685473086190426523145815256774330463588078310907170408110113777945010862480428074546964425999758937043459476141697543308069999735429944696371136355531477888976006671638888215151345151741955436408594409626501204516006051862224728208670865115 23113099341728163015758468158562652649582480519573260948302603154750898916196650085238217519141291584099560178973247120737953369764467801031742958772901193957160171345573843463788884111351196677223430219924553950010595636979444372479329864025238420623698413665557534564348513780829869411559761069926176462295832004094669425957219499327857111628230074528856369430948776998904233956057235345648965331594304356022215606718891815111590551632911680115239050232858574819258122711319153148035493652272724730158503301177564562247492700579818469815955479394429076654046468499264534757904074209018443364152520308593872921882597238432458831069450509747129097287591789963242221182124840530618209744939276817667802155757248460412363280410436572476196251354277489613072877031746651912267368377523752832663834854228524864063850661353384571458680909948221997056080943694013871463470255875331655985058180142010389832679574820255864926656694535797497885129441280
  decide +kernel

set_option maxRecDepth 8192 in
lemma positive7 : Datum C7 d7 h7 := by
  apply datum
  decide +kernel

lemma total7 : Size C7 Set.univ 2903040 := by
  have H := positive7
  have a0 := empty_size C7
  have a1 := grow H 0 [] (by decide) a0 (ord7_0 H)
  have a2 := grow H 1 [0] (by decide) a1 (ord7_1 H)
  have a3 := grow H 2 [1,0] (by decide) a2 (ord7_2 H)
  have a4 := grow H 6 [2,1,0] (by decide) a3 (ord7_3 H)
  have a5 := grow H 3 [6,2,1,0] (by decide) a4 (ord7_4 H)
  have a6 := grow H 4 [3,6,2,1,0] (by decide) a5 (ord7_5 H)
  have a7 := grow H 5 [4,3,6,2,1,0] (by decide) a6 (ord7_6 H)
  exact universal [5,4,3,6,2,1,0] (by decide) a7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_0 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [0]) 0).Finite ∧ (orbit C8 (nodes [0]) 0).ncard = 2 := by
  apply count H 0 [0] t8 1 120632250316508 1
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_1 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [1,0]) 1).Finite ∧ (orbit C8 (nodes [1,0]) 1).ncard = 3 := by
  apply count H 1 [1,0] t8 2 2023889082725765592803 174564854230441431756748067100644511580416
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_2 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [2,1,0]) 2).Finite ∧ (orbit C8 (nodes [2,1,0]) 2).ncard = 4 := by
  apply count H 2 [2,1,0] t8 3 43860860825821352256240203547 1238961786327152275849070068303976551222568626665753568065159168
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_3 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [7,2,1,0]) 7).Finite ∧ (orbit C8 (nodes [7,2,1,0]) 7).ncard = 5 := by
  apply count H 7 [7,2,1,0] t8 4 569709626644107815523165617995495131 33374797436294693158695826445116104922934478269157535238096822600550665146700527727809952481280
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_4 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [3,7,2,1,0]) 3).Finite ∧ (orbit C8 (nodes [3,7,2,1,0]) 3).ncard = 16 := by
  apply count H 3 [3,7,2,1,0] t8 15 11980562865163449100118489210020010332649040620987236948753920920325116542590722789824050474668290778274046384388315 9831134333740396294993196561763242200491514926053682837921935207118794577056099739273111972990711488236166465460687576626342116686676891121283268694569738282735161113397233494066499350442244952592582618231885073508305915847624827264615242672491525148619234923546732507851064150423250550737528114722384117760
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_5 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [4,3,7,2,1,0]) 4).Finite ∧ (orbit C8 (nodes [4,3,7,2,1,0]) 4).ncard = 27 := by
  apply count H 4 [4,3,7,2,1,0] t8 26 505127284748480526635771301883188221596719645057548957736527549303963813478082349580917494997250067958030557636552543897893533711318791188671781908631708306864900039542516133157597309052207875803 1536617999230389637751038432008608642018238391176527252279434542284066142095646500993498418482060724621656097081465125767836655662341602327285021900928013669074620170501307801291733011760628053040289765854567820279958884960904105283436015848260233993983465734779035476387777127062890884161727065053237950276943025977980327405423851605252944634980446086214540176590589357145121319140808443081763466018671037066749286887891686383828111434777102980334802271014754110366749189539276182574228896467547623572124541183764463616
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma ord8_6 (H : Datum C8 d8 h8) :
    (orbit C8 (nodes [5,4,3,7,2,1,0]) 5).Finite ∧ (orbit C8 (nodes [5,4,3,7,2,1,0]) 5).ncard = 56 := by
  apply count H 5 [5,4,3,7,2,1,0] t8 55 181814290497058957251411492429207320799685920122344554476384047510828007607514663557006357943024889924297737620804298722365403288425417487569887573266115211860701540567981855118180218373572200278121943677827639185642977001690937926355395212476880593081411242866137709313063868988562193156087564792234282565811007934574046046917998120078367204885151155081098714871921512223932224914837484211452521506289371 16735308251970010002067336616189370417900896248269013267925791089329327899281877854577252652376537588692494801382147623153645937258950688419345948519968469160426512200119376874563776305597258711593721324867943875977286196329394748978529323388930304272579798609089598280870575700682991826524980707722855006534135231478345850336504793990108167536540040050611366820932840871123210240294513925819633845098341949404543323613209345704320071155610771778552838968934318680709432805498192093315339883973007642765987100705958906879174025084757909573286077740925787478803721358968206888192366134750668324361079727751103941678283518315461535404292289969219689457883694158978829198421288813042171482907948081779558314588829752125843881420201229988146430457103907967635330635495557356067253289577920290881068789466323483636448916077736377058706475853469084327009253379628931962759631371382601266019306145785025825219747285142042067684614902384396776428067060617522706866235486167236121241425570726249986150692002214936359541480916292682339133310166510366326427790487572205955464775224619171840
  decide +kernel

set_option maxRecDepth 8192 in
lemma positive8 : Datum C8 d8 h8 := by
  apply datum
  decide +kernel

lemma total8 : Size C8 Set.univ 696729600 := by
  have H := positive8
  have a0 := empty_size C8
  have a1 := grow H 0 [] (by decide) a0 (ord8_0 H)
  have a2 := grow H 1 [0] (by decide) a1 (ord8_1 H)
  have a3 := grow H 2 [1,0] (by decide) a2 (ord8_2 H)
  have a4 := grow H 7 [2,1,0] (by decide) a3 (ord8_3 H)
  have a5 := grow H 3 [7,2,1,0] (by decide) a4 (ord8_4 H)
  have a6 := grow H 4 [3,7,2,1,0] (by decide) a5 (ord8_5 H)
  have a7 := grow H 5 [4,3,7,2,1,0] (by decide) a6 (ord8_6 H)
  have a8 := grow H 6 [5,4,3,7,2,1,0] (by decide) a7 (ord8_7 H)
  exact universal [6,5,4,3,7,2,1,0] (by decide) a8

end WeylTower

open WeylTower in
theorem Conjectures.EdgePublic.HcExceptionalWeylOrbitOrders : (by
  classical
  exact (let E := fun n : ℕ =>
      ((List.range (n-2)).map (fun i => (i,i+1,1))) ++ [(2,n-1,1)]
    let data : List (ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℚ) :=
      [(2,[(0,1,3)],12,5,6,4/3),
       (4,[(0,1,1),(1,2,2),(2,3,1)],1152,5,12,7/6),
       (6,E 6,51840,7,12,7/6),
       (7,E 7,2903040,11,18,10/9),
       (8,E 8,696729600,11,30,16/15)]
    ∀ n edges o b h u, (n,edges,o,b,h,u) ∈ data →
    let C := fun j k : Fin n =>
      (if j = k then (2 : ℤ) else 0) -
      (edges.map (fun e =>
        if (j.val,k.val) = (e.1,e.2.1) then (e.2.2 : ℤ)
        else if (k.val,j.val) = (e.1,e.2.1) then 1 else 0)).sum
    let X := Fin n → ℤ
    let s := fun (j : Fin n) (x : X) (k : Fin n) => x k - x j * C j k
    let v := fun (i k : Fin n) => if k = i then (1 : ℤ) else 0
    let W := fun a : ℕ => {g : X → X | ∃ w : List (Fin n),
      (∀ j ∈ w, j.val < a) ∧ g = fun x => w.foldl (fun y j => s j y) x}
    let O := fun i : Fin n => (fun g : X → X => g (v i)) '' W (i.val+1)
    let step := fun (i : Fin n) (z : List X × Finset X) =>
      match z.1 with
      | [] => z
      | x :: todo =>
        (List.finRange n).foldl (fun (a : List X × Finset X) j =>
          let y := s j x
          if j.val ≤ i.val ∧ y ∉ a.2 then (y :: a.1, insert y a.2) else a) (todo,z.2)
    let run := fun (i : Fin n) (m : ℕ) =>
      (step i)^[m] ([v i], ({v i} : Finset X))
    (∀ (j : Fin n) (x : X), s j (s j x) = x) ∧
    (∀ a : ℕ, a ≤ n → (W a).Finite) ∧
    (W 0 = {id}) ∧
    (∀ i : Fin n,
      {g ∈ W (i.val+1) | g (v i) = v i} = W i.val ∧
      (O i).Finite ∧
      (W (i.val+1)).ncard = (W i.val).ncard * (O i).ncard ∧
      (run i (O i).ncard).1 = [] ∧
      ((run i (O i).ncard).2 : Set X) = O i ∧
      (∀ m : ℕ, m < (O i).ncard → (run i m).1 ≠ [])) ∧
    (W n).ncard = ∏ i, (O i).ncard ∧
    (W n).ncard = o ∧
    (∀ p : ℕ, p.Prime → (p ∣ (W n).ncard ↔ p < b)) ∧
    (∀ p : ℕ, (p = 0 ∨ p.Prime) →
      ((p = 0 ∨ ¬ p ∣ (W n).ncard) ↔ (p = 0 ∨ b ≤ p))) ∧
    (1 + 2/(h:ℚ) = u) ∧ (2 * (1/2 + 1/(h:ℚ)) = u))) := by
  classical
  intro E data n edges o b h u hm C X s v W O step walk
  have hw : walk = run C := by
    have he : step = search C := by
      funext i z
      unfold step search
      cases z.1 <;> rfl
    unfold walk
    rw [he]
    rfl
  rw [hw]
  clear hw
  simp only [data,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have hc : C = C2 := by unfold C; decide +kernel
    have hd : Datum C d2 h2 := hc.symm ▸ positive2
    exact conclude _ 12 5 6 (4/3) hd
      (by rw [hc]; exact total2) (primes _ _ (by decide) (by decide)) (by norm_num)
  · have hc : C = C4 := by unfold C; decide +kernel
    have hd : Datum C d4 h4 := hc.symm ▸ positive4
    exact conclude _ 1152 5 12 (7/6) hd
      (by rw [hc]; exact total4) (primes _ _ (by decide) (by decide)) (by norm_num)
  · have hc : C = C6 := by unfold C E; decide +kernel
    have hd : Datum C d6 h6 := hc.symm ▸ positive6
    exact conclude _ 51840 7 12 (7/6) hd
      (by rw [hc]; exact total6) (primes _ _ (by decide) (by decide)) (by norm_num)
  · have hc : C = C7 := by unfold C E; decide +kernel
    have hd : Datum C d7 h7 := hc.symm ▸ positive7
    exact conclude _ 2903040 11 18 (10/9) hd
      (by rw [hc]; exact total7) (primes _ _ (by decide) (by decide)) (by norm_num)
  · have hc : C = C8 := by unfold C E; decide +kernel
    have hd : Datum C d8 h8 := hc.symm ▸ positive8
    exact conclude _ 696729600 11 30 (16/15) hd
      (by rw [hc]; exact total8) (primes _ _ (by decide) (by decide)) (by norm_num)
