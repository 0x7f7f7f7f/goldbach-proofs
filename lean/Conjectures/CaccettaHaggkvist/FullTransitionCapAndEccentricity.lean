import Mathlib

namespace WedgePath
open Finset
open scoped Classical
noncomputable section
def row {α : Type} [Fintype α] (D : α → α → Prop) (x : α) := Finset.univ.filter (D x)
def walk {α : Type} (D : α → α → Prop) (t : ℕ) (u v : α) : Prop :=
    ∃ f : ℕ → α, f 0 = u ∧ f t = v ∧ ∀ i < t, D (f i) (f (i + 1))
def exactDistance {α : Type} (D : α → α → Prop) (t : ℕ) (u v : α) : Prop :=
    walk D t u v ∧ ∀ s < t, ¬ walk D s u v
def cycleOfLength {α : Type} (D : α → α → Prop) (m : ℕ) : Prop :=
    ∃ f : Fin m → α, Function.Injective f ∧
      ∀ i, D (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
def qFree {α : Type} (D : α → α → Prop) (q : ℕ) : Prop :=
    ∀ m, 2 ≤ m → m ≤ q → ¬ cycleOfLength D m
def minDegBelow (q r : ℕ) : Prop :=
    ∀ (β : Type) [Fintype β] [Nonempty β] (E : β → β → Prop) (d : ℕ),
      1 ≤ d → d < r → (∀ x, ¬ E x x) → (∀ x, d ≤ (row E x).card) →
      Fintype.card β ≤ q * d → ¬ qFree E q

variable {α : Type} [Fintype α] {q r : ℕ} {D : α → α → Prop}
theorem sparse (minD : minDegBelow q r) (loop : ∀ x, ¬D x x) (free : qFree D q)
    {d : ℕ} (pos : 1 ≤ d) (lt : d < r) (S : Finset α) (ne : S.Nonempty)
    (sz : S.card ≤ q*d) : ∃ u ∈ S, (row D u ∩ S).card < d := by
  by_contra! bad
  letI : Nonempty ↥S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  let E (a b : S) := D a b
  have deg (u : S) : d ≤ (row E u).card := by
    have sub : row D u ∩ S ⊆ (row E u).image Subtype.val := by
      intro v h
      obtain ⟨m,n⟩ := mem_inter.mp h
      exact mem_image.mpr ⟨⟨v,n⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩,rfl⟩
    exact (bad u u.property).trans ((card_le_card sub).trans card_image_le)
  apply minD S E d pos lt (fun u => loop u) deg (by rwa [Fintype.card_coe])
  rintro m a b ⟨f,inj,e⟩
  exact free m a b ⟨Subtype.val ∘ f,Subtype.val_injective.comp inj,e⟩

theorem zeroWalk (D : α → α → Prop) (x : α) : walk D 0 x x :=
  ⟨fun _ => x,rfl,rfl,by simp⟩

theorem appendEdge {x y z : α} {n : ℕ} (h : walk D n x y) (e : D y z) :
    walk D (n+1) x z := by
  obtain ⟨f,l,r,k⟩ := h
  refine ⟨fun j => if j ≤ n then f j else z,by simp [l],by simp,?_⟩
  intro i hi
  by_cases a : i = n
  · subst i;simpa [r] using e
  simp only [ite_eq_left (by omega : i ≤ n),ite_eq_left (by omega : i+1 ≤ n)]
  exact k i (by omega)

theorem noBack (loop : ∀ x, ¬D x x) (free : qFree D q) {x y : α} {n : ℕ}
    (h : walk D n x y) (e : D y x) : q ≤ n := by
  by_contra! bad
  have ex : ∃ m, walk D m x y := ⟨n,h⟩
  let m := Nat.find ex
  have up : m ≤ n := Nat.find_min' ex h
  obtain ⟨f,l,r,ar⟩ := (show walk D m x y from Nat.find_spec ex)
  have mp : 0 < m := by
    by_contra! t
    have d : y = x := by rw [←r,show m=0 by omega,l]
    exact loop x (d ▸ e)
  have sep (a b : ℕ) (ab : a < b) (bm : b ≤ m) (eq : f a = f b) : False := by
    let t := b-a
    have ht : a+t=b := by unfold t;omega
    let g (i : ℕ) := if i < a then f i else f (i+t)
    have left (i) (hi : i ≤ a) : g i = f i := by
      rcases hi.eq_or_lt with rfl|lt
      · simp [g,ht,eq]
      simp [g,lt]
    have right (i) (hi : a ≤ i) : g i = f (i+t) := by simp [g,not_lt.mpr hi]
    apply Nat.find_min ex (show m-t < m by omega)
    refine ⟨g,(left 0 (by omega)).trans l,by rw [right _ (by omega),show m-t+t=m by omega,r],?_⟩
    intro i hi
    by_cases d : i < a
    · rw [left _ (by omega),left _ (by omega)]
      exact ar i (by omega)
    rw [right _ (by omega),right _ (by omega),show i+1+t=i+t+1 by omega]
    exact ar _ (by omega)
  apply free (m+1) (by omega) (by omega)
  refine ⟨fun i => f i,?_,?_⟩
  · intro i j t
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (sep _ _ a (by omega) t).elim
    · exact a
    exact (sep _ _ a (by omega) t.symm).elim
  intro i
  change D (f i.val) (f ((i.val+1) % (m+1)))
  by_cases a : i.val = m
  · rw [a,Nat.mod_self,l,r];exact e
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ar _ (by omega)
end
end WedgePath

namespace WedgePath
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] {q r : ℕ} {D : α → α → Prop} {x u y : α} {i j : ℕ}

theorem fullPredecessor (loop : ∀ v, ¬D v v) (free : qFree D q)
    (pos : 0 < i) (dy : exactDistance D i x y)
    (hit : ∀ w, exactDistance D (i+1) x w → D y w)
    (du : exactDistance D j x u) (small : j ≤ q)
    (e : D u y) : i ≤ j+1 ∧ j ≤ i := by
  refine ⟨le_of_not_gt (fun h => dy.2 _ h (appendEdge du.1 e)),?_⟩
  by_contra! bad
  obtain ⟨f,l,r,ar⟩ := du.1
  have dp : exactDistance D (i+1) x (f (i+1)) := by
    refine ⟨⟨f,l,rfl,fun k hk => ar k (by omega)⟩,?_⟩
    intro t ht w
    have adv (s : ℕ) (a : i+1+s ≤ j) : walk D (t+s) x (f (i+1+s)) := by
      induction s with
      | zero => exact w
      | succ s ih => exact appendEdge (ih (by omega)) (ar _ (by omega))
    have p := adv (j-(i+1)) (by omega)
    rw [show i+1+(j-(i+1))=j by omega,r] at p
    exact du.2 _ (by omega) p
  have z : walk D (j-i) y u := by
    let g (t : ℕ) := if t = 0 then y else f (i+t)
    refine ⟨g,by simp [g],by simp [g,show j-i ≠ 0 by omega,show i+(j-i)=j by omega,r],?_⟩
    intro k hk
    by_cases a : k = 0
    · subst k;simpa [g] using hit _ dp
    simpa [g,a,Nat.add_assoc] using ar (i+k) (by omega)
  have n := noBack loop free z e
  omega

def src (D : α → α → Prop) (x : α) (q : ℕ) (u : α) :=
  if ∃ t ≤ q, walk D t x u then u else x

def turn (D : α → α → Prop) (x : α) (q : ℕ) (u v : α) := D (src D x q u) v

theorem shortSrc (D : α → α → Prop) (x : α) (q : ℕ) (v : α) :
    ∃ t ≤ q, exactDistance D t x (src D x q v) := by
  have a : ∃ t ≤ q, walk D t x (src D x q v) := by
    unfold src
    split
    · assumption
    exact ⟨0,Nat.zero_le _,zeroWalk _ _⟩
  have b := Nat.find_spec a
  exact ⟨_,b.1,b.2,fun s lt h => Nat.find_min a lt ⟨lt.le.trans b.1,h⟩⟩

theorem turnSafe (loop : ∀ v, ¬D v v) (free : qFree D q) (hq : 3 ≤ q) (x : α) :
    (∀ v, ¬turn D x q v v) ∧ qFree (turn D x q) q := by
  constructor
  · intro v e
    unfold turn src at e
    split at e
    · exact loop v e
    rename_i h
    exact h ⟨1,by omega,appendEdge (zeroWalk D x) e⟩
  rintro k hk kq ⟨f,inj,edge⟩
  apply free k hk kq
  refine ⟨f,inj,?_⟩
  intro a
  have id : src D x q (f a) = f a := by
    by_contra ne
    let w (j : ℕ) := f ⟨(a.val+j) % k,Nat.mod_lt _ (by omega)⟩
    have arc (j : ℕ) : D (src D x q (w j)) (w (j+1)) := by
      simpa only [turn,w,Nat.mod_add_mod,Nat.add_assoc] using
        edge ⟨(a.val+j) % k,Nat.mod_lt _ (by omega)⟩
    have l : w 0 = f a := by simp [w,Nat.mod_eq_of_lt a.isLt]
    have last : w k = f a := by simp [w,Nat.mod_eq_of_lt a.isLt]
    have start : src D x q (f a) = x := by
      unfold src at ne ⊢
      split
      · rename_i h;exact (ne (ite_eq_left h)).elim
      rfl
    have path (j : ℕ) (up : j ≤ q) : walk D j x (src D x q (w j)) := by
      induction j with
      | zero => rw [l,start];exact zeroWalk _ _
      | succ j ih =>
        have b := appendEdge (ih (by omega)) (arc j)
        have eq : src D x q (w (j+1)) = w (j+1) := ite_eq_left ⟨_,up,b⟩
        rw [eq];exact b
    have p := appendEdge (path (k-1) (by omega)) (arc (k-1))
    rw [Nat.sub_add_cancel (by omega),last] at p
    exact ne (ite_eq_left ⟨k,kq,p⟩)
  have a' := edge a
  unfold turn at a'
  rw [id] at a'
  exact a'
end
end WedgePath

namespace WedgePath
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] {q r : ℕ} {D : α → α → Prop} {x : α}

def layer (D : α → α → Prop) (x : α) (i : ℕ) := univ.filter (exactDistance D i x)
def full (D : α → α → Prop) (x : α) (q i : ℕ) :=
  1 ≤ i ∧ i ≤ q-1 ∧ ∃ y ∈ layer D x i, layer D x (i+1) ⊆ row D y
def spaced (D : α → α → Prop) (x : α) (q : ℕ) (I : Finset ℕ) :=
  (∀ i ∈ I, full D x q i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i+1 < j ∨ j+1 < i
def far (D : α → α → Prop) (x : α) (k : ℕ) := univ.filter (fun v => ∀ j ≤ k+1, ¬ walk D j x v)

theorem lost (minD : minDegBelow q r) (loop : ∀ z, ¬ D z z) (free : qFree D q)
    (hq : 3 ≤ q) (hr : 2 ≤ r) (x : α) (Z : Finset α)
    (enough : Fintype.card α - q*(r-1) ≤ Z.card) :
    ∃ j ≤ q, ∃ u, exactDistance D j x u ∧ (row D u).card + 2 ≤ r + (row D u ∩ Z).card := by
  obtain ⟨a,b⟩ := turnSafe loop free hq x
  have ex : ∃ v : α, (row (turn D x q) v ∩ Zᶜ).card < r-1 := by
    by_cases ne : (Zᶜ : Finset α).Nonempty
    · obtain ⟨v,_,hv⟩ := sparse minD a b (by omega : 1 ≤ r-1) (by omega) Zᶜ ne
        (by rw [card_compl];omega)
      exact ⟨v,hv⟩
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨x,by simp;omega⟩
  obtain ⟨v,hv⟩ := ex
  let u := src D x q v
  obtain ⟨j,s,h⟩ := shortSrc D x q v
  refine ⟨j,s,u,h,?_⟩
  change (row D u ∩ Zᶜ).card < r-1 at hv
  have cover : row D u ⊆ (row D u ∩ Zᶜ) ∪ (row D u ∩ Z) := by
    intro y hy
    by_cases t : y ∈ Z <;> simp [t,hy]
  have l := (card_le_card cover).trans (card_union_le _ _)
  omega

theorem count (minD : minDegBelow q r) (loop : ∀ z, ¬ D z z)
    (floor : ∀ u, r ≤ (row D u).card) (free : qFree D q)
    (hq : 3 ≤ q) (hr : 2 ≤ r) {I : Finset ℕ} (good : spaced D x q I) :
    let p := Fintype.card α - q*(r-1)
    let k := I.sup (fun i => i)
    I.card+2 ≤ p ∧ (I.card+2=p → ∀ v ∈ far D x k,
      ∃ u ∈ layer D x q, D u x ∧ D u v ∧ (row D u).card = r) := by
  intro p k
  letI : Nonempty α := ⟨x⟩
  choose! y yl covers using (fun i hi => (good.1 i hi).2.2)
  have dist (i) (h : i ∈ I) := (mem_filter.mp (yl i h)).2
  have ne (i) (h : i ∈ I) : y i ≠ x := by
    intro a
    exact (dist i h).2 0 (good.1 i h).1 (a.symm ▸ zeroWalk D x)
  have inj : Set.InjOn y ↑I := by
    intro i hi j hj e
    have a := (dist i hi).1
    have b := (dist j hj).1
    rw [e] at a
    by_contra bad
    rcases lt_or_gt_of_ne bad with t|t
    · exact (dist j hj).2 _ t a
    rw [←e] at b
    exact (dist i hi).2 _ t b
  let Z := insert x (I.image y)
  have outside : x ∉ I.image y := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact ne i hi e
  have size : Z.card = I.card+1 := by unfold Z;rw [card_insert_of_notMem outside,card_image_of_injOn inj]
  have back (i) (hi : i ∈ I) {j u} (d : exactDistance D j x u) (s : j ≤ q)
      (e : D u (y i)) : i ≤ j+1 ∧ j ≤ i :=
    fullPredecessor loop free (good.1 i hi).1 (dist i hi)
      (fun w hw => (mem_filter.mp (covers i hi (mem_filter.mpr ⟨mem_univ _,hw⟩))).2) d s e
  have thin {j u} (d : exactDistance D j x u) (s : j ≤ q) : (row D u ∩ Z).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,za⟩ := mem_inter.mp ha
    obtain ⟨mb,zb⟩ := mem_inter.mp hb
    have ea := (mem_filter.mp ma).2
    have eb := (mem_filter.mp mb).2
    rcases mem_insert.mp za with rfl|a'
    · rcases mem_insert.mp zb with e|b'
      · exact e.symm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp b'
      have := noBack loop free d.1 ea
      have := back i hi d s eb
      have := (good.1 i hi).2.1
      omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a'
    have ai := back i hi d s ea
    rcases mem_insert.mp zb with e|b'
    · rw [e] at eb
      have := noBack loop free d.1 eb
      have := (good.1 i hi).2.1
      omega
    obtain ⟨l,hl,rfl⟩ := mem_image.mp b'
    have bl := back l hl d s eb
    have := good.2 i hi l hl
    exact congrArg y (by omega)
  constructor
  · by_contra! bad
    obtain ⟨j,s,u,d,a⟩ := lost minD loop free hq hr x Z (by change p ≤ _;omega)
    have := thin d s
    have := floor u
    omega
  intro eq v hv
  have farv := (mem_filter.mp hv).2
  have nv : v ∉ Z := by
    intro mem
    rcases mem_insert.mp mem with e|mem
    · rw [e] at farv;exact farv 0 (by omega) (zeroWalk D x)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    have ki : i ≤ k := le_sup (f := fun i => i) hi
    exact farv i (by omega) (dist i hi).1
  obtain ⟨j,s,u,d,a⟩ := lost minD loop free hq hr x (insert v Z)
    (by rw [card_insert_of_notMem nv];change p ≤ _;omega)
  have b := thin d s
  have c := floor u
  have vu : v ∈ row D u := by
    by_contra bad
    have h : row D u ∩ insert v Z ⊆ row D u ∩ Z := by
      intro w hw
      obtain ⟨w1,w2⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨w1,(mem_insert.mp w2).resolve_left (fun t => bad (t ▸ w1))⟩
    have := card_le_card h
    omega
  have sub : row D u ∩ insert v Z ⊆ insert v (row D u ∩ Z) := by
    intro w hw
    simp only [mem_inter,mem_insert] at hw ⊢
    tauto
  have ct := (card_le_card sub).trans (card_insert_le _ _)
  have uv := (mem_filter.mp vu).2
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (row D u ∩ Z).card by omega)
  obtain ⟨wu,wz⟩ := mem_inter.mp hw
  have uw := (mem_filter.mp wu).2
  rcases mem_insert.mp wz with e|wi
  · rw [e] at uw
    have back' := noBack loop free d.1 uw
    have eq : j=q := by omega
    rw [eq] at d
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,d⟩,uw,uv,by omega⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp wi
  have := back i hi d s uw
  have ki : i ≤ k := le_sup (f := fun i => i) hi
  exact (farv (j+1) (by omega) (appendEdge d.1 uv)).elim
end
end WedgePath

namespace WedgePath
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] {q r : ℕ} {D : α → α → Prop} {x : α}

theorem saturate (minD : minDegBelow q r) (loop : ∀ z, ¬ D z z)
    (floor : ∀ u, r ≤ (row D u).card) (free : qFree D q)
    (i h : ℕ) (lo : 1 ≤ i) (hi : i ≤ q-1) (lt : h+1 < r)
    (cap : (layer D x (i+1)).card ≤ r-h)
    (G : Finset α) (ne : G.Nonempty) (gs : G ⊆ layer D x i)
    (size : G.card ≤ q*(h+1)) (cover : ∀ u ∈ G, row D u ⊆ G ∪ layer D x (i+1)) :
    full D x q i := by
  obtain ⟨u,ug,low⟩ := sparse minD loop free (by omega : 1 ≤ h+1) lt G ne size
  have c : row D u ⊆ (row D u ∩ G) ∪ (row D u ∩ layer D x (i+1)) := by
    intro v hv
    have m := cover u ug hv
    simp only [mem_union,mem_inter] at m ⊢
    tauto
  have b := (floor u).trans ((card_le_card c).trans (card_union_le _ _))
  refine ⟨lo,hi,u,gs ug,?_⟩
  have e := eq_of_subset_of_card_le (inter_subset_right (s₁ := row D u) (s₂ := layer D x (i+1))) (by omega)
  exact e ▸ inter_subset_left

theorem finish (minD : minDegBelow q r) (loop : ∀ z, ¬ D z z)
    (floor : ∀ u, r ≤ (row D u).card) (free : qFree D q)
    (hq : 3 ≤ q) (hr : 2 ≤ r) {I : Finset ℕ} (good : spaced D x q I)
    (eq : I.card+2 = Fintype.card α - q*(r-1)) :
    let k := I.sup (fun i => i)
    let B := far D x k
    (∀ v ∈ B, ∃ u ∈ layer D x q, D u x ∧ D u v) ∧
    (∀ v : α, ∃ j ≤ q+1, walk D j x v) ∧
    B.card ≤ (r-1)*((layer D x q).filter (fun u => D u x)).card := by
  intro k B
  have prev := (WedgePath.count minD loop floor free hq hr good).2 eq
  refine ⟨?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,l,a,b,_⟩ := prev v hv
    exact ⟨u,l,a,b⟩
  · intro v
    by_cases hv : v ∈ B
    · obtain ⟨u,l,_,b,_⟩ := prev v hv
      exact ⟨q+1,le_rfl,appendEdge (mem_filter.mp l).2.1 b⟩
    have le : k ≤ q := Finset.sup_le_iff.mpr (fun i hi => (good.1 i hi).2.1.trans (Nat.sub_le _ _))
    by_contra! bad
    exact hv (mem_filter.mpr ⟨mem_univ _,fun j hj => bad j (by omega)⟩)
  let A := (layer D x q).filter (fun u => D u x)
  let R := A.filter (fun u => (row D u).card = r)
  let S (u) := (row D u).erase x
  have sub : B ⊆ R.biUnion S := by
    intro v hv
    obtain ⟨u,l,a,b,m⟩ := prev v hv
    have ne : v ≠ x := by
      intro e
      subst v
      exact (mem_filter.mp hv).2 0 (by omega) (zeroWalk D x)
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨l,a⟩,m⟩,
      mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,b⟩⟩⟩
  have up (u) (hu : u ∈ R) : (S u).card ≤ r-1 := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    have h : x ∈ row D u := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩
    unfold S
    rw [card_erase_of_mem h,b]
  refine ((card_le_card sub).trans (card_biUnion_le_card_mul R S _ up)).trans ?_
  rw [mul_comm (r-1)]
  exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
end
end WedgePath

set_option maxHeartbeats 1000000 in

theorem Conjectures.CaccettaHaggkvist.FullTransitionCapAndEccentricity : (by
  classical
  let row {α : Type} [Fintype α] (D : α → α → Prop) (x : α) := Finset.univ.filter (D x)
  let walk {α : Type} (D : α → α → Prop) (t : ℕ) (u v : α) : Prop :=
    ∃ f : ℕ → α, f 0 = u ∧ f t = v ∧ ∀ i < t, D (f i) (f (i + 1))
  let exactDistance {α : Type} (D : α → α → Prop) (t : ℕ) (u v : α) : Prop :=
    walk D t u v ∧ ∀ s < t, ¬ walk D s u v
  let cycleOfLength {α : Type} (D : α → α → Prop) (m : ℕ) : Prop :=
    ∃ f : Fin m → α, Function.Injective f ∧
      ∀ i, D (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  let qFree {α : Type} (D : α → α → Prop) (q : ℕ) : Prop :=
    ∀ m, 2 ≤ m → m ≤ q → ¬ cycleOfLength D m
  let minDegBelow (q r : ℕ) : Prop :=
    ∀ (β : Type) [Fintype β] [Nonempty β] (E : β → β → Prop) (d : ℕ),
      1 ≤ d → d < r → (∀ x, ¬ E x x) → (∀ x, d ≤ (row E x).card) →
      Fintype.card β ≤ q * d → ¬ qFree E q
  exact ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (q r : ℕ),
    3 ≤ q → 2 ≤ r → (∀ x, ¬ D x x) → (∀ x, r ≤ (row D x).card) → qFree D q →
    q * (r - 1) + 2 ≤ Fintype.card α → Fintype.card α ≤ q * r → minDegBelow q r →
    ∀ x : α,
      let p := Fintype.card α - q * (r - 1)
      let layer (j : ℕ) := Finset.univ.filter (exactDistance D j x)
      let isFull (i : ℕ) : Prop := 1 ≤ i ∧ i ≤ q - 1 ∧ ∃ y ∈ layer i, layer (i + 1) ⊆ row D y
      let nonconsec (I : Finset ℕ) : Prop :=
        (∀ i ∈ I, isFull i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 1 < j ∨ j + 1 < i
      (∀ I : Finset ℕ, nonconsec I → I.card + 2 ≤ p) ∧
      (∀ I : Finset ℕ, nonconsec I → I.card + 2 = p →
        let k := I.sup (fun i : ℕ => i)
        let B := Finset.univ.filter (fun v : α => ∀ j ≤ k + 1, ¬ walk D j x v)
        (∀ v ∈ B, ∃ u ∈ layer q, D u x ∧ D u v) ∧
        (∀ v : α, ∃ j ≤ q + 1, walk D j x v) ∧
        B.card ≤ (r - 1) * ((layer q).filter (fun u : α => D u x)).card) ∧
      ((∃ v : α, ∀ j ≤ q + 1, ¬ walk D j x v) → ∀ I : Finset ℕ, nonconsec I → I.card + 3 ≤ p) ∧
      (∀ i h : ℕ, 1 ≤ i → i ≤ q - 1 → h + 1 < r → (layer (i + 1)).card ≤ r - h →
        ∀ G : Finset α, G.Nonempty → G ⊆ layer i → G.card ≤ q * (h + 1) →
        (∀ u ∈ G, row D u ⊆ G ∪ layer (i + 1)) → isFull i)) := by
  classical
  intro row walk exactDistance cycleOfLength qFree minDegBelow α _ _ D q r hq hr loop floor free _ _ minD x p layer isFull nonconsec
  have leq : layer = WedgePath.layer D x := by
    funext i
    ext y
    simp only [layer,WedgePath.layer,Finset.mem_filter]
    rfl
  unfold nonconsec isFull
  rw [leq]
  have a (I) (h : WedgePath.spaced D x q I) : I.card + 2 ≤ p :=
    (WedgePath.count minD loop floor free hq hr (x := x) (I := I) h).1
  refine ⟨a,?_,?_,?_⟩
  · intro I hi eq
    exact WedgePath.finish minD loop floor free hq hr (x := x) (I := I) hi eq
  · rintro ⟨v,hv⟩ I hi
    have := a I hi
    by_contra! bad
    have eq : I.card+2=p := by omega
    obtain ⟨j,hj,w⟩ := (WedgePath.finish minD loop floor free hq hr (x := x) (I := I) hi eq).2.1 v
    exact hv j hj w
  exact WedgePath.saturate minD loop floor free (x := x)
