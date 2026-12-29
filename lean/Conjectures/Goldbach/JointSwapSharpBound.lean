import Mathlib

namespace Joint
open Finset
open scoped Classical
abbrev Pt := ℤ × ℤ × ℤ
def pos (x : Pt) : ℤ := x.1 + x.2.1
def room (x : Pt) : ℤ := x.2.2 - x.2.1
def tag (x : Pt) : ℤ × ℤ := (room x, x.2.2)
def gap (x : ℤ × ℤ) : ℤ := x.2 - x.1
def Pairs {I : Type} (a : I → ℤ) (s : Finset I) (xs : List (ℤ × ℤ)) :=
  ∀ R : Finset I → List (ℤ × ℤ) → Prop, (∀ S, R S []) →
  (∀ S zs i j, R S zs → i ∉ S → j ∉ insert i S → a i < a j →
    R (insert j (insert i S)) ((a i,a j) :: zs)) → R s xs
def nice (P : ℤ) (S X : Finset Pt) : Prop :=
  (∀ x ∈ S, x.2.1 = 0) ∧ (∀ x ∈ X, 0 < x.2.1) ∧
  (∀ x ∈ S ∪ X, 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ x.2.1 < x.2.2 ∧ x.1 + x.2.2 ≤ P) ∧
  (∀ x ∈ S ∪ X, ∀ y ∈ S ∪ X, x.1 < y.1 → x.1 + x.2.2 ≤ y.1) ∧
  Set.InjOn Prod.fst (S : Set Pt) ∧ Set.InjOn Prod.fst (X : Set Pt)
def info {I : Type} (a : I → ℤ) (s : Finset I) (xs : List (ℤ × ℤ)) (S X : Finset Pt) : Prop :=
  nice (∑ i ∈ s, a i) S X ∧
  (∀ f : ℤ → ℕ, (∑ x ∈ S, f x.2.2) = ∑ i ∈ s, f (a i)) ∧
  (∀ f : ℤ × ℤ → ℕ, (∑ x ∈ X, f (tag x)) = (xs.map f).sum) ∧
  (∀ x ∈ S ∪ X, ∃ v ⊆ s, (∑ i ∈ v, a i) = pos x) ∧
  (∀ x ∈ S ∪ X, ∀ y ∈ S ∪ X, x.1 < y.1 → ∃ v ⊆ s, (∑ i ∈ v, a i) = pos y - pos x)
def wrap (P : ℤ) (z : Pt × Pt) := (pos z.1 + pos z.2) % P
def clash (P : ℤ) (S X T Y : Finset Pt) : Prop :=
  ∀ x ∈ S ∪ X, ∀ y ∈ T ∪ Y, ∀ u ∈ S ∪ X, ∀ v ∈ T ∪ Y,
    wrap P (x,y) = wrap P (u,v) → (x,y) ≠ (u,v) →
      (x.1 = u.1 ∧ x ≠ u) ∨ (y.1 = v.1 ∧ y ≠ v)
abbrev testOK (z : Pt × Pt) := z.1.2.1 < room z.2 ∧ z.2.2.1 < room z.1
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
  {S X T Y : Finset Pt} {P : ℤ} {xs ys : List (ℤ × ℤ)}


theorem avgBegin (h : nice P S X) {x : Pt} (hx : x ∈ S ∪ X) : x.1 < P := by
  have := h.2.2.1 x hx
  omega

theorem avgDistinct {U V : Finset Pt} (hs : ∀ x ∈ U, x.1 < P)
    (ht : ∀ x ∈ V, P ≤ x.1) (hi : Set.InjOn Prod.fst (U : Set Pt))
    (hj : Set.InjOn Prod.fst (V : Set Pt)) :
    Set.InjOn Prod.fst (↑(U ∪ V) : Set Pt) := by
  intro x hx y hy he
  change x.1 = y.1 at he
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hi hx hy he
  · exact ((hs x hx).not_ge (he.symm ▸ ht y hy)).elim
  · exact ((hs y hy).not_ge (he ▸ ht x hx)).elim
  · exact hj hx hy he

theorem avgSplit {x : Pt} (hx : x ∈ (S ∪ T) ∪ (X ∪ Y)) :
    x ∈ S ∪ X ∨ x ∈ T ∪ Y := by
  simp only [mem_union] at *
  tauto

theorem avgNice {Q : ℤ} (h : nice P S X) (h' : nice Q T Y)
    (hle : P ≤ Q) (hstart : ∀ x ∈ T ∪ Y, P ≤ x.1) :
    nice Q (S ∪ T) (X ∪ Y) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (mem_union.mp hx).elim (h.1 x) (h'.1 x)
  · intro x hx
    exact (mem_union.mp hx).elim (h.2.1 x) (h'.2.1 x)
  · intro x hx
    rcases avgSplit hx with hx | hx
    · have := h.2.2.1 x hx
      omega
    · exact h'.2.2.1 x hx
  · intro x hx y hy hxy
    rcases avgSplit hx with hx | hx <;> rcases avgSplit hy with hy | hy
    · exact h.2.2.2.1 x hx y hy hxy
    · exact (h.2.2.1 x hx).2.2.2.trans (hstart y hy)
    · have := avgBegin h hy
      have := hstart x hx
      omega
    · exact h'.2.2.2.1 x hx y hy hxy
  · exact avgDistinct (fun _ hx => avgBegin h (mem_union_left _ hx))
      (fun x hx => hstart x (mem_union_left _ hx)) h.2.2.2.2.1 h'.2.2.2.2.1
  · exact avgDistinct (fun _ hx => avgBegin h (mem_union_right _ hx))
      (fun x hx => hstart x (mem_union_right _ hx)) h.2.2.2.2.2 h'.2.2.2.2.2

theorem avgJoin [DecidableEq ι] {V : Finset ι} (h : info a s xs S X)
    (hd : Disjoint s V) (hv : 0 ≤ ∑ i ∈ V, a i)
    (hN : nice ((∑ i ∈ s, a i)+(∑ i ∈ V, a i)) T Y)
    (hstart : ∀ x ∈ T ∪ Y, (∑ i ∈ s, a i) ≤ x.1)
    (ht : ∀ f : ℤ → ℕ, (∑ x ∈ T, f x.2.2) = ∑ i ∈ V, f (a i))
    (hy : ∀ f : ℤ × ℤ → ℕ, (∑ x ∈ Y, f (tag x)) = (ys.map f).sum)
    (hp : ∀ x ∈ T ∪ Y, ∃ v ⊆ V, (∑ i ∈ v, a i) = pos x - (∑ i ∈ s, a i))
    (hD : ∀ x ∈ T ∪ Y, ∀ y ∈ T ∪ Y, x.1 < y.1 →
      ∃ v ⊆ V, (∑ i ∈ v, a i) = pos y - pos x) :
    info a (s ∪ V) (ys ++ xs) (S ∪ T) (X ∪ Y) := by
  have hdis : Disjoint (S ∪ X) (T ∪ Y) :=
    disjoint_left.mpr fun x hx hx' => (avgBegin h.1 hx).not_ge (hstart x hx')
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [sum_union hd]
    exact avgNice h.1 hN (by omega) hstart
  · intro f
    rw [sum_union (hdis.mono subset_union_left subset_union_left),
      h.2.1, ht, sum_union hd]
  · intro f
    rw [sum_union (hdis.mono subset_union_right subset_union_right),
      h.2.2.1, hy, List.map_append, List.sum_append, add_comm]
  · intro x hx
    rcases avgSplit hx with hx | hx
    · obtain ⟨v,hv,he⟩ := h.2.2.2.1 x hx
      exact ⟨v,hv.trans subset_union_left,he⟩
    · obtain ⟨v,hv,he⟩ := hp x hx
      refine ⟨s ∪ v,union_subset_union (Subset.refl _) hv,?_⟩
      rw [sum_union (hd.mono_right hv)]
      omega
  · intro x hx y hy' hxy
    rcases avgSplit hx with hx | hx <;> rcases avgSplit hy' with hy' | hy'
    · obtain ⟨v,hv,he⟩ := h.2.2.2.2 x hx y hy' hxy
      exact ⟨v,hv.trans subset_union_left,he⟩
    · obtain ⟨v,hv,he⟩ := h.2.2.2.1 x hx
      obtain ⟨w,hw,he'⟩ := hp y hy'
      refine ⟨(s \ v) ∪ w,union_subset_union sdiff_subset hw,?_⟩
      rw [sum_union (hd.mono sdiff_subset hw)]
      have := sum_sdiff (f := a) hv
      omega
    · have := avgBegin h.1 hy'
      have := hstart x hx
      omega
    · obtain ⟨v,hv,he⟩ := hD x hx y hy' hxy
      exact ⟨v,hv.trans subset_union_right,he⟩

theorem avgBase (ha : ∀ i ∈ s, 0 < a i) : ∃ S X, info a s [] S X := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅,∅,by simp [info,nice]⟩
  | @insert i s hi ih =>
    have hi' := ha i (mem_insert_self _ _)
    have hs : ∀ j ∈ s, 0 < a j := fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨S,X,h⟩ := ih hs
    let M := ∑ j ∈ s, a j
    have hM : 0 ≤ M := sum_nonneg fun j hj => (hs j hj).le
    have hd : Disjoint s {i} := by simp [hi]
    let T : Finset Pt := {(M,0,a i)}
    refine ⟨S ∪ T,X ∪ ∅,?_⟩
    have he : insert i s = s ∪ {i} := by ext; simp
    rw [he]
    refine avgJoin (ys := []) h hd (by simpa using hi'.le) ?_ ?_ ?_ ?_ ?_ ?_
    · simp [nice,T,M,hi',hM]
    · simp [T,M]
    · simp [T]
    · simp
    · intro x hx
      have hx' : x = (M,0,a i) := by simpa [T] using hx
      subst x
      exact ⟨∅,empty_subset _,by simp [pos,M]⟩
    · simp [T]

theorem avgPair {i j : ι} (h : info a s xs S X) (hi : i ∉ s) (hj : j ∉ insert i s)
    (ha : 0 < a i) (hab : a i < a j) (hm : 0 ≤ ∑ l ∈ s, a l) :
    ∃ S' X', info a (insert j (insert i s)) ((a i,a j)::xs) S' X' := by
  let M := ∑ l ∈ s, a l
  let A : Pt := (M,0,a i)
  let B : Pt := (M+a i,0,a j)
  let C : Pt := (M+a i,a j-a i,a j)
  let T : Finset Pt := {A,B}
  let Y : Finset Pt := {C}
  have hM : 0 ≤ M := hm
  have hne : j ≠ i := (not_or.mp (mt mem_insert.mpr hj)).1
  have hj' : j ∉ s := fun h => hj (mem_insert_of_mem h)
  have hab' : A ≠ B := by
    intro eq
    have he : M = M+a i := congrArg Prod.fst eq
    omega
  have hd : Disjoint s {j,i} := by simp [hi,hj']
  have hsum : (∑ l ∈ ({j,i} : Finset ι), a l) = a j + a i := by simp [hne]
  have hu : insert j (insert i s) = s ∪ {j,i} := by ext; simp only [mem_insert,mem_union,mem_singleton]; tauto
  have ht (x : Pt) (hx : x ∈ T ∪ Y) : x = A ∨ x = B ∨ x = C := by
    simpa [T,Y,or_assoc] using hx
  rw [hu]
  refine ⟨S ∪ T,X ∪ Y,avgJoin (ys := [(a i,a j)]) h hd (by rw [hsum];omega) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hsum]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [T,A,B]
    · simp [Y,C,hab]
    · intro x hx
      rcases ht x hx with rfl | rfl | rfl  <;>
        simp only [A,B,C] <;> omega
    · intro x hx y hy
      rcases ht x hx with rfl | rfl | rfl <;>
        rcases ht y hy with rfl | rfl | rfl <;> simp only [A,B,C] <;> omega
    · intro x hx y hy he
      change x ∈ T at hx
      change y ∈ T at hy
      simp only [T,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | (simp only [A,B] at he; omega)
    · intro x hx y hy _
      have hx' : x = C := mem_singleton.mp hx
      have hy' : y = C := mem_singleton.mp hy
      exact hx'.trans hy'.symm
  · intro x hx
    rcases ht x hx with rfl | rfl | rfl <;> simp only [A,B,C,M] <;> omega
  · intro f
    rw [sum_pair hab',sum_pair hne,add_comm]
  · intro f
    simp [Y,C,tag,room]
  · intro x hx
    rcases ht x hx with rfl | rfl | rfl
    · exact ⟨∅,empty_subset _,by simp [pos,A,M]⟩
    · exact ⟨{i},by simp,by simp [pos,B,M]⟩
    · exact ⟨{j},by simp,by rw [sum_singleton]; simp only [pos,C,M]; omega⟩
  · intro x hx y hy he
    rcases ht x hx with rfl | rfl | rfl <;>
      rcases ht y hy with rfl | rfl | rfl <;> simp only [A,B,C] at he <;> try omega
    · exact ⟨{i},by simp,by simp [pos,A,B]⟩
    · exact ⟨{j},by simp,by rw [sum_singleton]; simp only [pos,A,C]; omega⟩

theorem build (ha : ∀ i ∈ s, 0 < a i) (hz : Pairs a s xs) : ∃ S X, info a s xs S X := by
  refine hz (fun V zs => (∀ i ∈ V, 0 < a i) → ∃ S X, info a V zs S X)
    (fun _ h => avgBase h) ?_ ha
  intro V zs i j ih hi hj hij hv
  have hV : ∀ l ∈ V, 0 < a l :=
    fun l hl => hv l (mem_insert_of_mem (mem_insert_of_mem hl))
  obtain ⟨S,X,h⟩ := ih hV
  exact avgPair h hi hj (hv i (mem_insert_of_mem (mem_insert_self _ _))) hij
    (sum_nonneg fun l hl => (hV l hl).le)



theorem wsDisj (h : nice P S X) : Disjoint S X := by
  refine disjoint_left.mpr fun x hx hy => ?_
  exact (h.2.1 x hy).ne (h.1 x hx).symm

theorem wsSame (h : nice P S X) {x y : Pt} (hx : x ∈ S ∪ X) (hy : y ∈ S ∪ X)
    (he : pos x ≡ pos y [ZMOD P]) : x = y := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := h.2.2.1 x hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := h.2.2.1 y hy
  have ep : x.1 + x.2.1 = y.1 + y.2.1 := by
    change (x.1 + x.2.1) % P = (y.1 + y.2.1) % P at he
    rwa [Int.emod_eq_of_lt (by omega : 0 ≤ x.1 + x.2.1) (by omega : x.1 + x.2.1 < P),
      Int.emod_eq_of_lt (by omega : 0 ≤ y.1 + y.2.1) (by omega : y.1 + y.2.1 < P)] at he
  have eq : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with hl | eq | hl
    · have := h.2.2.2.1 x hx y hy hl
      omega
    · exact eq
    · have := h.2.2.2.1 y hy x hx hl
      omega
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact h.2.2.2.2.1 hx hy eq
  · have := h.1 x hx
    have := h.2.1 y hy
    omega
  · have := h.2.1 x hx
    have := h.1 y hy
    omega
  · exact h.2.2.2.2.2 hx hy eq

theorem wsNoTriple (h : nice P S X) {x y z : Pt}
    (hx : x ∈ S ∪ X) (hy : y ∈ S ∪ X) (hz : z ∈ S ∪ X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : x.1 = y.1) (f : x.1 = z.1) : False := by
  have ha := h.2.2.2.2.1
  have hb := h.2.2.2.2.2
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hxy (ha hx hy e)
  · rcases mem_union.mp hz with hz | hz
    · exact hxz (ha hx hz f)
    · exact hyz (hb hy hz (e.symm.trans f))
  · rcases mem_union.mp hz with hz | hz
    · exact hyz (ha hy hz (e.symm.trans f))
    · exact hxz (hb hx hz f)
  · exact hxy (hb hx hy e)

theorem wsThin (hA : nice P S X) (hB : nice P T Y) (h : clash P S X T Y) (d : ℤ) :
    ((((S ∪ X) ×ˢ (T ∪ Y)).filter fun z => wrap P z = d).card ≤ 2) := by
  let D := (((S ∪ X) ×ˢ (T ∪ Y)).filter fun z => wrap P z = d)
  have hh {x y : Pt × Pt} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
      x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ (x.1.1 = y.1.1 ∨ x.2.1 = y.2.1) := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨h₃, h₄⟩ := mem_product.mp (mem_filter.mp hy).1
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have he : pos x.1 + pos x.2 ≡ pos y.1 + pos y.2 [ZMOD P] := eq
    refine ⟨fun e => hne (Prod.ext e (wsSame hB h₂ h₄ ?_)),
      fun e => hne (Prod.ext (wsSame hA h₁ h₃ ?_) e), ?_⟩
    · rw [e] at he
      exact Int.ModEq.add_left_cancel' _ he
    · rw [e] at he
      exact Int.ModEq.add_right_cancel' _ he
    · exact (h _ h₁ _ h₂ _ h₃ _ h₄ eq hne).imp And.left And.left
  by_contra! hc
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hc
  obtain ⟨e1, e2, e⟩ := hh hx hy hxy
  obtain ⟨f1, f2, f⟩ := hh hx hz hxz
  obtain ⟨g1, g2, g⟩ := hh hy hz hyz
  obtain ⟨ax, bx⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨ay, by'⟩ := mem_product.mp (mem_filter.mp hy).1
  obtain ⟨az, bz⟩ := mem_product.mp (mem_filter.mp hz).1
  have ha := wsNoTriple hA ax ay az e1 f1 g1
  have hb := wsNoTriple hB bx by' bz e2 f2 g2
  rcases e with e | e
  · rcases f with f | f
    · exact ha e f
    rcases g with g | g
    · exact ha e (e.trans g)
    · exact hb (f.trans g.symm) f
  · rcases f with f | f
    · rcases g with g | g
      · exact ha (f.trans g.symm) f
      · exact hb e (e.trans g)
    · exact hb e f

theorem wsSingle (h : Set.InjOn Prod.fst (S : Set Pt)) (X : Finset Pt) :
    ∃ U ⊆ S ∪ X, (S.card : ℤ) - X.card ≤ U.card ∧
      ∀ x ∈ U, ∀ y ∈ S ∪ X, x.1 = y.1 → x = y := by
  let p := fun x : Pt => x.1 ∈ X.image Prod.fst
  refine ⟨S.filter (fun x => ¬ p x), (filter_subset _ _).trans subset_union_left, ?_, ?_⟩
  · have he : (S.filter p).card ≤ X.card := by
      have hi : Set.InjOn Prod.fst (↑(S.filter p) : Set Pt) :=
        h.mono (by exact_mod_cast filter_subset p S)
      have hh : (S.filter p).image Prod.fst ⊆ X.image Prod.fst := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hx).2
      rw [← card_image_of_injOn hi]
      exact (card_le_card hh).trans card_image_le
    have := card_filter_add_card_filter_not (s := S) p
    omega
  · intro x hx y hy he
    obtain ⟨hh, hn⟩ := mem_filter.mp hx
    rcases mem_union.mp hy with hy | hy
    · exact h hh hy he
    · exact (hn (mem_image.mpr ⟨y, hy, he.symm⟩)).elim

theorem wsFree (h : nice P S X) :
    ∃ U ⊆ S ∪ X, |(S.card : ℤ) - X.card| ≤ U.card ∧
      ∀ x ∈ U, ∀ y ∈ S ∪ X, x.1 = y.1 → x = y := by
  rcases le_total (X.card : ℤ) S.card with hl | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact wsSingle h.2.2.2.2.1 X
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl), union_comm S X]
    exact wsSingle h.2.2.2.2.2 S

theorem crude (hP : 0 < P) (hA : nice P S X) (hB : nice P T Y) (h : clash P S X T Y) :
    (S.card:ℤ)*T.card + (X.card:ℤ)*Y.card ≤ P := by
  obtain ⟨U, hU, hu, ha⟩ := wsFree hA
  obtain ⟨V, hV, hv, hb⟩ := wsFree hB
  let D := (S ∪ X) ×ˢ (T ∪ Y)
  let E := U ×ˢ V
  let I := Ico (0 : ℤ) P
  have hs : E ⊆ D := by
    intro z hz
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨hU hx, hV hy⟩
  have hd : (D : Set (Pt × Pt)).MapsTo (wrap P) I := by
    intro z _
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have he : (E : Set (Pt × Pt)).MapsTo (wrap P) I := fun _ hz => hd (hs hz)
  have cnt : D.card + E.card ≤ I.card * 2 := by
    rw [card_eq_sum_card_fiberwise hd, card_eq_sum_card_fiberwise he, ← sum_add_distrib]
    suffices (∑ d ∈ I, ((D.filter fun z => wrap P z = d).card +
        (E.filter fun z => wrap P z = d).card)) ≤ ∑ _d ∈ I, 2 by
      simpa using this
    refine sum_le_sum fun d _ => ?_
    let F := D.filter fun z => wrap P z = d
    let G := E.filter fun z => wrap P z = d
    change F.card + G.card ≤ 2
    rcases G.eq_empty_or_nonempty with hg | ⟨z, hz⟩
    · rw [hg, card_empty, add_zero]
      exact wsThin hA hB h d
    have hf : F ⊆ {z} := by
      intro w hw
      obtain ⟨hz', ez⟩ := mem_filter.mp hz
      obtain ⟨hw', ew⟩ := mem_filter.mp hw
      obtain ⟨hz1, hz2⟩ := mem_product.mp hz'
      obtain ⟨hw1, hw2⟩ := mem_product.mp hw'
      apply mem_singleton.mpr
      by_contra ne
      rcases h _ (hU hz1) _ (hV hz2) _ hw1 _ hw2 (ez.trans ew.symm) (Ne.symm ne) with H | H
      · exact H.2 (ha _ hz1 _ hw1 H.1)
      · exact H.2 (hb _ hz2 _ hw2 H.1)
    have hfg : G ⊆ F := filter_subset_filter _ hs
    have hf' := card_le_card hf
    have hg' := card_le_card hfg
    rw [card_singleton] at hf'
    omega
  have hh : (D.card : ℤ) + E.card ≤ (I.card : ℤ) * 2 := by exact_mod_cast cnt
  unfold D E I at hh
  rw [card_product, card_product, card_union_of_disjoint (wsDisj hA),
    card_union_of_disjoint (wsDisj hB), Int.card_Ico_of_le 0 P hP.le, sub_zero] at hh
  push_cast at hh
  have lo : ((S.card : ℤ) - X.card) * ((T.card : ℤ) - Y.card) ≤ (U.card : ℤ) * V.card :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hu hv (abs_nonneg _) (by positivity))
  linarith only [hh, lo]



theorem occPairs (v : ℕ → ℤ) (S D : Finset ℕ) (hD : D ⊆ S)
    (hsize : 2 * D.card ≤ S.card)
    (hne : ∀ i ∈ D, ∀ j ∈ S, j ∉ D → v i ≠ v j) :
    ∃ xs : List (ℤ × ℤ), Pairs v S xs ∧ xs.length = D.card := by
  let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a=b)
  induction D using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨[],?_,by simp⟩
    exact fun _ base _ => base S
  | @insert i D hi ih =>
    have hiS := hD (mem_insert_self i D)
    have hcard := card_insert_of_notMem hi
    have hrest : (S \ insert i D).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hD]
      omega
    obtain ⟨j,hj⟩ := hrest
    obtain ⟨hjS,hj'⟩ := mem_sdiff.mp hj
    have hji : j ≠ i := fun e => hj' (mem_insert.mpr (.inl e))
    have hjD : j ∉ D := fun h => hj' (mem_insert_of_mem h)
    let T := (S.erase j).erase i
    have hi' : i ∈ S.erase j := mem_erase.mpr ⟨hji.symm,hiS⟩
    have hTS : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hiT : i ∉ T := notMem_erase _ _
    have hjT : j ∉ T := fun h => notMem_erase j S (erase_subset _ _ h)
    have hDT : D ⊆ T := by
      intro k hk
      exact mem_erase.mpr ⟨fun e => hi (e ▸ hk),mem_erase.mpr
        ⟨fun e => hjD (e ▸ hk),hD (mem_insert_of_mem hk)⟩⟩
    have hTsize : 2 * D.card ≤ T.card := by
      unfold T
      rw [card_erase_of_mem hi', card_erase_of_mem hjS]
      omega
    have hTne : ∀ p ∈ D, ∀ q ∈ T, q ∉ D → v p ≠ v q := by
      intro p hp q hq hqd
      apply hne p (mem_insert_of_mem hp) q (hTS hq)
      intro hqi
      exact hqd ((mem_insert.mp hqi).resolve_left (fun e => hiT (e ▸ hq)))
    obtain ⟨xs,hxs,hl⟩ := ih T hDT hTsize hTne
    have eq : insert j (insert i T) = S := by
      unfold T
      rw [insert_erase hi', insert_erase hjS]
    rcases lt_or_gt_of_ne (hne i (mem_insert_self _ _) j hjS hj') with h | h
    · refine ⟨(v i,v j)::xs, ?_, by simp [hl,hcard]⟩
      intro R base step
      have hx := step T xs i j (hxs R base step) hiT (by simp [hji,hjT]) h
      rwa [eq] at hx
    · refine ⟨(v j,v i)::xs, ?_, by simp [hl,hcard]⟩
      intro R base step
      have hx := step T xs j i (hxs R base step) hjT (by simp [Ne.symm hji,hiT]) h
      rwa [insert_comm,eq] at hx

theorem sharp : ∀ h k : ℕ, ∃ (s u : Finset ℕ) (a b : ℕ → ℤ) (xs ys : List (ℤ × ℤ)),
    Pairs a s xs ∧ Pairs b u ys ∧ xs.length = h ∧ ys.length = k ∧
    let P := (s.card:ℤ)*u.card+(h:ℤ)*k
    0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
    (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
    ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
      X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u := by
  intro h k
  let y : ℤ := 2*h + 2*k + 1
  let x : ℤ := y+1
  let s := range (2*h+3*k+1)
  let u := range (h+2*k+2)
  let a : ℕ → ℤ := fun i => x - if i ∈ range h then y else 0
  let b : ℕ → ℤ := fun j => y + if j ∈ range k then x else 0
  have hs : s.card = 2*h+3*k+1 := card_range _
  have hu : u.card = h+2*k+2 := card_range _
  have hds : range h ⊆ s := range_mono (by omega)
  have hdu : range k ⊆ u := range_mono (by omega)
  have hy : 0 < y := by unfold y; omega
  have hx : 0 < x := by unfold x; omega
  obtain ⟨xs,hxs,hl⟩ := occPairs a s (range h) hds (by rw [card_range]; omega) (by
    intro i hi j _ hj
    simp only [a,ite_eq_left hi,ite_eq_right hj]
    omega)
  obtain ⟨ys,hys,hr⟩ := occPairs b u (range k) hdu (by rw [card_range]; omega) (by
    intro i hi j _ hj
    simp only [b,ite_eq_left hi,ite_eq_right hj]
    omega)
  rw [card_range] at hl hr
  refine ⟨s,u,a,b,xs,ys,hxs,hys,hl,hr,?_⟩
  intro P
  have hsumA (X : Finset ℕ) :
      ∑ i ∈ X, a i = (X.card:ℤ)*x - ((X ∩ range h).card:ℤ)*y := by
    unfold a
    rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  have hsumB (Y : Finset ℕ) :
      ∑ j ∈ Y, b j = (Y.card:ℤ)*y + ((Y ∩ range k).card:ℤ)*x := by
    unfold b
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  have ha (i : ℕ) : 0 < a i := by unfold a x; split <;> omega
  have hb (i : ℕ) : 0 < b i := by unfold b; split <;> omega
  have haP : ∑ i ∈ s, a i = P := by
    unfold P
    rw [hsumA, inter_eq_right.mpr hds, card_range h, hs, hu]
    unfold x y
    push_cast
    ring
  have hbP : ∑ j ∈ u, b j = P := by
    unfold P
    rw [hsumB, inter_eq_right.mpr hdu, card_range k, hs, hu]
    unfold x y
    push_cast
    ring
  refine ⟨?_,fun i _ => ha i,fun i _ => hb i,haP,hbP,?_⟩
  · unfold P
    rw [hs,hu]
    positivity
  intro X hX Y hY he
  have hd : x ∣ (Y.card:ℤ) + (X ∩ range h).card := by
    refine ⟨(Y.card:ℤ) + (X ∩ range h).card - X.card + (Y ∩ range k).card,?_⟩
    rw [hsumA,hsumB] at he
    unfold x at he ⊢
    linear_combination he
  have hC : (X ∩ range h).card ≤ h :=
    (card_le_card inter_subset_right).trans_eq (card_range _)
  have hYc := card_le_card hY
  by_cases hz : Y = ∅
  · left
    refine ⟨?_,hz⟩
    rw [hz,sum_empty] at he
    by_contra hn
    exact (sum_pos (fun i _ => ha i) (nonempty_iff_ne_empty.mpr hn)).ne' he
  · right
    have hyc := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    have hle := Int.le_of_dvd (by omega : (0:ℤ) < (Y.card:ℤ) + (X ∩ range h).card) hd
    have hfull := eq_of_subset_of_card_le hY (by unfold x y at hle; omega)
    refine ⟨?_,hfull⟩
    rw [hfull, hbP] at he
    by_contra hne
    have hsub : (s \ X).Nonempty := sdiff_nonempty.mpr (fun h => hne (Subset.antisymm hX h))
    have hp := sum_pos (fun i _ => ha i) hsub
    have heq := sum_sdiff hX (f := a)
    rw [he,haP] at heq
    linarith only [hp,heq]


theorem coord (h : nice P S X) {x : Pt} (hx : x ∈ S ∪ X) : 0 ≤ pos x ∧ pos x < P := by
  have := h.2.2.1 x hx
  unfold pos
  omega

theorem rightOf (h : nice P S X) {x y : Pt} (hx : x ∈ S ∪ X) (hy : y ∈ S ∪ X)
    (lt : x.1 < y.1) : pos x < pos y := by
  have a := h.2.2.1 x hx
  have b := h.2.2.1 y hy
  have c := h.2.2.2.1 x hx y hy lt
  unfold pos
  omega

theorem plain (P z : ℤ) (lo : 0 ≤ z) (hi : z < P + P) :
    z % P = if z < P then z else z-P := by
  split
  · exact Int.emod_eq_of_lt lo (by omega)
  · have he : (z-P) % P = z % P := by simp
    rw [← he, Int.emod_eq_of_lt (by omega : 0 ≤ z-P) (by omega : z-P < P)]

def irreducible (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) :=
  ∀ V ⊆ s, ∀ W ⊆ u, (∑ i ∈ V, a i) = (∑ j ∈ W, b j) →
    V = ∅ ∧ W = ∅ ∨ V = s ∧ W = u

theorem noDifferent (aa : info a s xs S X) (bb : info b u ys T Y)
    (ha : (∑ i ∈ s, a i) = P) (hb : (∑ j ∈ u, b j) = P)
    (h : irreducible s a u b) {x z y v : Pt} (hx : x ∈ S ∪ X) (hy : y ∈ T ∪ Y)
    (hz : z ∈ S ∪ X) (hv : v ∈ T ∪ Y) (he : wrap P (x,y) = wrap P (z,v))
    (lt : x.1 < z.1) (hne : y.1 ≠ v.1) : False := by
  classical
  have a1 : nice P S X := ha ▸ aa.1
  have b1 : nice P T Y := hb ▸ bb.1
  have c1 := coord a1 hx
  have c2 := coord a1 hz
  have c3 := coord b1 hy
  have c4 := coord b1 hv
  have low := rightOf a1 hx hz lt
  change (pos x + pos y) % P = (pos z + pos v) % P at he
  rw [plain P _ (by omega) (by omega), plain P _ (by omega) (by omega)] at he
  obtain ⟨V,hV,eqV⟩ := aa.2.2.2.2 x hx z hz lt
  have got : ∃ W ⊆ u, (∑ i ∈ W, b i) = pos z - pos x := by
    rcases lt_or_gt_of_ne hne with k|k
    · have ylt := rightOf b1 hy hv k
      obtain ⟨W,hW,eq⟩ := bb.2.2.2.2 y hy v hv k
      refine ⟨u \ W,sdiff_subset,?_⟩
      have := sum_sdiff (f := b) hW
      split_ifs at he <;> omega
    · have ylt := rightOf b1 hv hy k
      obtain ⟨W,hW,eq⟩ := bb.2.2.2.2 v hv y hy k
      refine ⟨W,hW,?_⟩
      split_ifs at he <;> omega
  obtain ⟨W,hW,eqW⟩ := got
  rcases h V hV W hW (eqV.trans eqW.symm) with k|k
  · rw [k.1,sum_empty] at eqV
    omega
  · rw [k.1,ha] at eqV
    omega

theorem collide (aa : info a s xs S X) (bb : info b u ys T Y)
    (ha : (∑ i ∈ s, a i) = P) (hb : (∑ j ∈ u, b j) = P)
    (h : irreducible s a u b) : clash P S X T Y := by
  intro x hx y hy z hz v hv he hn
  have a1 : nice P S X := ha ▸ aa.1
  have b1 : nice P T Y := hb ▸ bb.1
  by_contra! bad
  have alt : x.1 = z.1 ∨ y.1 = v.1 := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne.1 with lt|gt
    · exact noDifferent aa bb ha hb h hx hy hz hv he lt ne.2
    · exact noDifferent aa bb ha hb h hz hv hx hy he.symm gt ne.2.symm
  have c1 := coord a1 hx
  have c2 := coord a1 hz
  have c3 := coord b1 hy
  have c4 := coord b1 hv
  change (pos x + pos y) % P = (pos z + pos v) % P at he
  rw [plain P _ (by omega) (by omega), plain P _ (by omega) (by omega)] at he
  apply hn
  rcases alt with l|l
  · have e : x = z := bad.1 l
    refine Prod.ext e (bad.2 ?_)
    have eq := congrArg pos e
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := rightOf b1 hy hv lt
      split_ifs at he <;> omega
    · have := rightOf b1 hv hy lt
      split_ifs at he <;> omega
  · have e : y = v := bad.2 l
    refine Prod.ext (bad.1 ?_) e
    have eq := congrArg pos e
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := rightOf a1 hx hz lt
      split_ifs at he <;> omega
    · have := rightOf a1 hz hx lt
      split_ifs at he <;> omega

theorem far (ha : nice P S X) (hb : nice P T Y)
    {x z y v : Pt} (hx : x ∈ S ∪ X) (hy : y ∈ T ∪ Y) (hz : z ∈ S ∪ X) (hv : v ∈ T ∪ Y)
    (h1 : x.2.1 < room y) (h2 : z.2.1 < room v)
    (he : wrap P (x,y) = wrap P (z,v)) (hxo : x.1 = z.1) :
    y.1 = v.1 ∧ x.2.1 + y.2.1 = z.2.1 + v.2.1 := by
  have lx := ha.2.2.1 x hx
  have ly := hb.2.2.1 y hy
  have lz := ha.2.2.1 z hz
  have lv := hb.2.2.1 v hv
  change (pos x + pos y) % P = (pos z + pos v) % P at he
  unfold room at h1 h2
  unfold pos at he
  rw [plain P _ (by omega) (by omega), plain P _ (by omega) (by omega)] at he
  have e : y.1 + (x.2.1 + y.2.1) = v.1 + (z.2.1 + v.2.1) := by
    split_ifs at he <;> omega
  rcases lt_trichotomy y.1 v.1 with a|a|a
  · have := hb.2.2.2.1 y hy v hv a
    omega
  · omega
  · have := hb.2.2.2.1 v hv y hy a
    omega

theorem nearEq (ha : nice P S X) (hb : nice P T Y) (h : clash P S X T Y)
    {x z y v : Pt} (hx : x ∈ S ∪ X) (hy : y ∈ T ∪ Y) (hz : z ∈ S ∪ X) (hv : v ∈ T ∪ Y)
    (h1 : testOK (x,y)) (h2 : testOK (z,v)) (he : wrap P (x,y) = wrap P (z,v))
    (ne : (x,y) ≠ (z,v)) :
    x.1 = z.1 ∧ y.1 = v.1 ∧ x.2.1 + y.2.1 = z.2.1 + v.2.1 := by
  rcases h x hx y hy z hz v hv he ne with ⟨e,_⟩|⟨e,_⟩
  · exact ⟨e,far ha hb hx hy hz hv h1.1 h2.1 he e⟩
  · have he' : wrap P (y,x) = wrap P (v,z) := by
      change (pos y + pos x) % P = (pos v + pos z) % P
      rw [add_comm (pos y),add_comm (pos v)]
      exact he
    obtain ⟨f,d⟩ := far hb ha hy hx hv hz h1.2 h2.2 he' e
    exact ⟨f,e,by omega⟩

def discard (X : Finset Pt) (p : Pt × Pt) : Prop :=
  p.1.2.1 = 0 ∧ ∃ x ∈ X, x.1 = p.1.1 ∧ x.2.1 = p.2.2.1
def good (S X T Y : Finset Pt) := ((S ∪ X) ×ˢ (T ∪ Y)).filter testOK
def collisions (X Y : Finset Pt) := (X ×ˢ Y).filter fun p => 0 < p.1.2.1 ∧ p.1.2.1 = p.2.2.1

theorem originEq (ha : nice P S X) {x z : Pt} (hx : x ∈ S ∪ X) (hz : z ∈ S ∪ X)
    (ho : x.1 = z.1) (hd : x.2.1 = z.2.1) : x = z := by
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hz with k|k
  · exact ha.2.2.2.2.1 h k ho
  · have := ha.1 x h
    have := ha.2.1 z k
    omega
  · have := ha.2.1 x h
    have := ha.1 z k
    omega
  · exact ha.2.2.2.2.2 h k ho

theorem lostOne (ha : nice P S X) (hb : nice P T Y) {x z y v : Pt}
    (hx : x ∈ S ∪ X) (hy : y ∈ T ∪ Y) (hz : z ∈ S ∪ X) (hv : v ∈ T ∪ Y)
    (e : x.1 = z.1) (f : y.1 = v.1)
    (d : x.2.1 + y.2.1 = z.2.1 + v.2.1) (lt : x.2.1 < z.2.1) : discard X (x,y) := by
  have h1 := ha.2.2.1 x hx
  have h2 := hb.2.2.1 v hv
  have hZ : z ∈ X := (mem_union.mp hz).resolve_left (fun h => by have := ha.1 z h; omega)
  have hY : y ∈ Y := (mem_union.mp hy).resolve_left (fun h => by have := hb.1 y h; omega)
  have a : x ∈ S := (mem_union.mp hx).resolve_right fun h =>
    (ne_of_lt lt) (congrArg (fun t : Pt => t.2.1) (ha.2.2.2.2.2 h hZ e))
  have b : v ∈ T := (mem_union.mp hv).resolve_right fun h => by
    have hz' : y = v := hb.2.2.2.2.2 hY h f
    subst v
    omega
  have := ha.1 x a
  have := hb.1 v b
  exact ⟨ha.1 x a,z,hZ,e.symm,by change z.2.1 = y.2.1; omega⟩

theorem uniqueGood (ha : nice P S X) (hb : nice P T Y) (h : clash P S X T Y) :
    Set.InjOn (wrap P) ↑((good S X T Y).filter fun p => ¬ discard X p) := by
  rintro ⟨x,y⟩ hxy ⟨z,v⟩ hzv he
  obtain ⟨h1,hx'⟩ := mem_filter.mp hxy
  obtain ⟨h2,hz'⟩ := mem_filter.mp hzv
  obtain ⟨xy,f⟩ := mem_filter.mp h1
  obtain ⟨zv,g⟩ := mem_filter.mp h2
  obtain ⟨hx,hy⟩ := mem_product.mp xy
  obtain ⟨hz,hv⟩ := mem_product.mp zv
  by_contra ne
  obtain ⟨e,t,d⟩ := nearEq ha hb h hx hy hz hv f g he ne
  rcases lt_trichotomy x.2.1 z.2.1 with lt|eq|gt
  · exact hx' (lostOne ha hb hx hy hz hv e t d lt)
  · exact ne (Prod.ext (originEq ha hx hz e eq) (originEq hb hy hv t (by rw [eq] at d; exact add_left_cancel d)))
  · exact hz' (lostOne ha hb hz hv hx hy e.symm t.symm d.symm gt)

theorem lostCount (ha : nice P S X) (hb : nice P T Y) :
    ((good S X T Y).filter (discard X)).card ≤ (collisions X Y).card := by
  let D := (good S X T Y).filter (discard X)
  have rep (z : Pt × Pt) (hz : z ∈ D) :
      ∃ x : Pt, (x,z.2) ∈ collisions X Y ∧ x.1 = z.1.1 ∧ z.1 ∈ S := by
    obtain ⟨t,hd⟩ := mem_filter.mp hz
    obtain ⟨h0,x,hx,ho,he⟩ := hd
    obtain ⟨hf,hg⟩ := mem_product.mp (mem_filter.mp t).1
    have h := ha.2.1 x hx
    have a : z.1 ∈ S := (mem_union.mp hf).resolve_right (fun hh => by
      have := ha.2.1 z.1 hh
      omega)
    have b : z.2 ∈ Y := (mem_union.mp hg).resolve_left (fun hh => by
      have := hb.1 z.2 hh
      omega)
    exact ⟨x, mem_filter.mpr ⟨mem_product.mpr ⟨hx,b⟩,h,he⟩,ho,a⟩
  choose! x h1 h2 h3 using rep
  apply card_le_card_of_injOn (fun z => (x z,z.2))
  · exact fun z hz => h1 z hz
  · intro z hz v hv e
    obtain ⟨h,g⟩ := Prod.mk.inj e
    exact Prod.ext (ha.2.2.2.2.1 (h3 z hz) (h3 v hv)
      ((h2 z hz).symm.trans ((congrArg Prod.fst h).trans (h2 v hv)))) g

theorem fine (hp : 0 < P) (ha : nice P S X) (hb : nice P T Y) (h : clash P S X T Y) :
    ((good S X T Y).card:ℤ) ≤ P + (collisions X Y).card := by
  let D := (good S X T Y).filter fun p => ¬ discard X p
  have sub : D.image (wrap P) ⊆ Ico 0 P := by
    intro z hz
    obtain ⟨q,_,rfl⟩ := mem_image.mp hz
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have size := card_le_card sub
  rw [card_image_of_injOn (uniqueGood ha hb h), Int.card_Ico, sub_zero] at size
  have dis := lostCount ha hb
  have cnt := card_filter_add_card_filter_not (s := good S X T Y) (discard X)
  omega

def charge (x y : Pt) : ℕ := if testOK (x,y) then 1 else 0
def countOK (x y : ℤ × ℤ) : ℕ :=
  if 0 < gap x ∧ 0 < gap y ∧ gap x < y.1 ∧ gap y < x.1 then 1 else 0
def sameGap (x y : ℤ × ℤ) : ℕ := if 0 < gap x ∧ gap x = gap y then 1 else 0
def bill (xs ys : List (ℤ × ℤ)) (f : (ℤ × ℤ) → (ℤ × ℤ) → ℕ) :=
  (xs.map fun x => (ys.map (f x)).sum).sum
def hits (u : Finset κ) (b : κ → ℤ) (xs : List (ℤ × ℤ)) :=
  ((xs.map gap).map fun d => (u.filter fun i => d < b i).card).sum

theorem asSum {D : Type} (F : Finset D) (p : D → Prop) [DecidablePred p] :
    (F.filter p).card = ∑ z ∈ F, if p z then (1 : ℕ) else 0 := by
  simp

theorem baseSize (aa : info a s xs S X) : S.card = s.card ∧ X.card = xs.length := by
  refine ⟨by simpa using aa.2.1 (fun _ => 1),?_⟩
  have h := aa.2.2.1 (fun _ => 1)
  have t (l : List (ℤ × ℤ)) : (l.map fun _ => (1:ℕ)).sum = l.length := by
    simp
  rw [t] at h
  simpa using h

theorem pairBill (aa : info a s xs S X) (bb : info b u ys T Y)
    (f : (ℤ × ℤ) → (ℤ × ℤ) → ℕ) :
    (∑ x ∈ X, ∑ y ∈ Y, f (tag x) (tag y)) = bill xs ys f := by
  have eq (x : Pt) := bb.2.2.1 (f (tag x))
  exact (sum_congr rfl (fun x _ => eq x)).trans
    (aa.2.2.1 (fun c => (ys.map (f c)).sum))

theorem oneBill (aa : info a s xs S X) (bb : info b u ys T Y) :
    (∑ x ∈ X, ∑ y ∈ T, charge x y) = hits u b xs := by
  let cost (p : ℤ × ℤ) := (u.filter fun i => gap p < b i).card
  have eq (x : Pt) (hx : x ∈ X) : (∑ y ∈ T, charge x y) = cost (tag x) := by
    unfold cost
    rw [asSum,← bb.2.1 (fun r => if gap (tag x) < r then 1 else 0)]
    apply sum_congr rfl
    intro y hy
    have h0 := bb.1.1 y hy
    have h1 : 0 < room x := sub_pos.mpr
      (aa.1.2.2.1 x (mem_union_right _ hx)).2.2.1
    have e : gap (tag x) = x.2.1 := by simp [gap,tag,room]
    simp [charge,testOK,e,h0,h1,show room y = y.2.2 by simp [room,h0]]
  rw [sum_congr rfl eq,aa.2.2.1 cost]
  simp only [hits,List.map_map]
  rfl

theorem tally (aa : info a s xs S X) (bb : info b u ys T Y) :
    (good S X T Y).card = s.card*u.card + hits u b xs + hits s a ys + bill xs ys countOK ∧
    (collisions X Y).card = bill xs ys sameGap := by
  have tg (x : Pt) : gap (tag x) = x.2.1 := by simp [gap,tag,room]
  constructor
  · have reg : (∑ x ∈ S, ∑ y ∈ T, charge x y) = s.card*u.card := by
      have h (x) (hx : x ∈ S) (y) (hy : y ∈ T) : charge x y = 1 := by
        have h1 : 0 < room x := sub_pos.mpr (aa.1.2.2.1 x (mem_union_left _ hx)).2.2.1
        have h2 : 0 < room y := sub_pos.mpr (bb.1.2.2.1 y (mem_union_left _ hy)).2.2.1
        simp [charge,testOK,aa.1.1 x hx,bb.1.1 y hy,h1,h2]
      have e : (∑ x ∈ S, ∑ y ∈ T, charge x y) = ∑ _x ∈ S, ∑ _y ∈ T, (1:ℕ) :=
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => h x hx y hy
      rw [e]
      simp [(baseSize aa).1,(baseSize bb).1]
    have sw : (∑ x ∈ S, ∑ y ∈ Y, charge x y) = hits s a ys := by
      rw [sum_comm,← oneBill bb aa]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [charge,testOK,and_comm]
    have zz : (∑ x ∈ X, ∑ y ∈ Y, charge x y) = bill xs ys countOK := by
      rw [← pairBill aa bb]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      simp [charge,countOK,testOK,tg,aa.1.2.1 x hx,bb.1.2.1 y hy,show (tag x).1 = room x from rfl,show (tag y).1 = room y from rfl]
    unfold good
    rw [asSum,sum_product]
    change (∑ x ∈ S ∪ X, ∑ y ∈ T ∪ Y, charge x y) = _
    have ds : Disjoint S X := disjoint_left.mpr fun x hx hx' =>
      (aa.1.2.1 x hx').ne (aa.1.1 x hx).symm
    have dt : Disjoint T Y := disjoint_left.mpr fun y hy hy' =>
      (bb.1.2.1 y hy').ne (bb.1.1 y hy).symm
    simp only [sum_union ds,sum_union dt,sum_add_distrib,reg,sw,oneBill aa bb,zz]
    omega
  · unfold collisions
    rw [asSum,sum_product,← pairBill aa bb]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [sameGap,tg]

end Joint

theorem Conjectures.Goldbach.JointSwapSharpBound : (by
  classical
  exact let pairs := fun (I : Type) (a : I → ℤ) (s : Finset I) (xs : List (ℤ × ℤ)) =>
      ∀ R : Finset I → List (ℤ × ℤ) → Prop, (∀ S, R S []) →
      (∀ S zs i j, R S zs → i ∉ S → j ∉ insert i S → a i < a j →
        R (insert j (insert i S)) ((a i,a j) :: zs)) → R s xs
    let gap := fun x : ℤ × ℤ => x.2-x.1
    (∀ (ι κ : Type) (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ),
    let m := (s.card : ℤ)
    let n := (u.card : ℤ)
    let irr := 0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u
    irr → ∀ xs ys, pairs ι a s xs → pairs κ b u ys →
      let hit := fun (I : Type) (S : Finset I) (c : I → ℤ) (zs : List (ℤ × ℤ)) =>
        ((zs.map gap).map fun d => (S.filter fun i => d < c i).card).sum
      let cost := fun w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ => (xs.map fun x => (ys.map (w x)).sum).sum
      m*n+(xs.length:ℤ)*ys.length ≤ P ∧
      m*n+hit κ u b xs+hit ι s a ys+
        cost (fun x y => if 0 < gap x ∧ 0 < gap y ∧ gap x < y.1 ∧ gap y < x.1 then 1 else 0) ≤
        P+cost (fun x y => if 0 < gap x ∧ gap x = gap y then 1 else 0)) ∧
    (∀ h k : ℕ, ∃ (s u : Finset ℕ) (a b : ℕ → ℤ) (xs ys : List (ℤ × ℤ)),
      pairs ℕ a s xs ∧ pairs ℕ b u ys ∧ xs.length = h ∧ ys.length = k ∧
      let P := (s.card:ℤ)*u.card+(h:ℤ)*k
      0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u)) := by
  classical
  intro pairs gap
  refine ⟨?_,Joint.sharp⟩
  intro ι κ s u a b P m n irr h xs ys hxs hys hit cost
  obtain ⟨hp,ha,hb,hs,hu,hi⟩ := h
  obtain ⟨S,X,aa⟩ := Joint.build ha hxs
  obtain ⟨T,Y,bb⟩ := Joint.build hb hys
  have cl := Joint.collide aa bb hs hu hi
  have an : Joint.nice P S X := hs ▸ aa.1
  have bn : Joint.nice P T Y := hu ▸ bb.1
  obtain ⟨sc,xc⟩ := Joint.baseSize aa
  obtain ⟨tc,yc⟩ := Joint.baseSize bb
  constructor
  · have q := Joint.crude hp an bn cl
    rw [sc,xc,tc,yc] at q
    exact q
  · have q := Joint.fine hp an bn cl
    obtain ⟨e,f⟩ := Joint.tally aa bb
    rw [e,f] at q
    push_cast at q
    exact q
