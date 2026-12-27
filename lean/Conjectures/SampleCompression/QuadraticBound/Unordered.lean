import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Sort

-- Jianghong Zhou, Hao Rong and Chen Lin, arXiv:2612.25653v1, https://github.com/hellocym/linear-sample-compression .

namespace TwoKeys
open Finset
abbrev Pattern := List (Option Bool)
abbrev Word := List Bool

def marks : Pattern → ℕ
  | [] => 0
  | none :: p => marks p
  | some _ :: p => marks p + 1

def expand : Pattern → Finset Word
  | [] => {[]}
  | some a :: p => (expand p).image (List.cons a)
  | none :: p => (expand p).image (List.cons false) ∪ (expand p).image (List.cons true)

def faces : Word → Finset Pattern
  | [] => {[]}
  | a :: w => (faces w).image (List.cons none) ∪ (faces w).image (List.cons (some a))

theorem disj {A : Type} [DecidableEq A] {a b : A} (h : a ≠ b) (s : Finset (List A)) :
    Disjoint (s.image (List.cons a)) (s.image (List.cons b)) := by
  simp [Finset.disjoint_left, Ne.symm h]

theorem inj {A : Type} (a : A) : Function.Injective (List.cons a) := by
  intro x y e
  exact (List.cons.inj e).2

theorem sizes (p : Pattern) : marks p ≤ p.length ∧ (expand p).card = 2^(p.length-marks p) := by
  induction p with
  | nil => simp [marks, expand]
  | cons a p ih =>
    obtain ⟨h,e⟩ := ih
    cases a with
    | some b => simp [marks, expand, card_image_of_injective _ (inj _), e, h]
    | none =>
      rw [expand, card_union_of_disjoint (disj (by decide) _)]
      simp only [List.length_cons, marks, card_image_of_injective _ (inj _), e]
      rw [show p.length + 1 - marks p = p.length - marks p + 1 by omega, pow_succ]
      exact ⟨by omega, by omega⟩

theorem compatible {p : Pattern} {w : Word} (h : w ∈ expand p) :
    p ∈ faces w ∧ w.length = p.length := by
  induction p generalizing w with
  | nil => simp [expand] at h; subst w; simp [faces]
  | cons a p ih =>
    cases a with
    | none =>
      simp only [expand, mem_union, mem_image] at h
      rcases h with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;>
        simp [faces,(ih hv).1,(ih hv).2]
    | some b =>
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      simp [faces,(ih hv).1,(ih hv).2]

def weight (p : Pattern) := 4^(p.length - marks p)

theorem mass (w : Word) : ∑ p ∈ faces w, weight p = 5^w.length := by
  induction w with
  | nil => simp [faces,weight,marks]
  | cons a w ih =>
    have add (p : Pattern) : weight (none :: p) = weight p * 4 := by
      have := (sizes p).1
      simp only [weight, List.length_cons, marks]
      rw [show p.length + 1 - marks p = p.length - marks p + 1 by omega, pow_succ]
    have keep (p : Pattern) : weight (some a :: p) = weight p := by
      simp [weight,marks]
    rw [faces, sum_union (disj (by simp) _), sum_image (inj _).injOn, sum_image (inj _).injOn]
    simp only [add,keep,← sum_mul,ih,List.length_cons,pow_succ]
    ring

abbrev Msg (b : ℕ) := Fin (2^b)
abbrev Left (M k b : ℕ) := { p : Pattern // p.length = M ∧ marks p ≤ k } × Msg b
variable {M k b : ℕ}

def proj (x : Left M k b) : Pattern × Msg b := (x.1.val, x.2)
def nbr (x : Left M k b) := expand x.1.val

theorem num (hm : 3*(3*k+b) ≤ 2*M) :
    5^M * 2^b ≤ 8^(M-k) := by
  have aux : 5^M * 2^(3*k+b) ≤ 8^M := by
    apply (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (3*k+b)]
    calc
      _ ≤ 5^(M*3) * 2^(2*M) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
      _ = (5^3 * 2^2)^M := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 3 M]
      _ ≤ (8^3)^M := Nat.pow_le_pow_left (by decide) _
      _ = 8^(M*3) := by rw [← pow_mul, Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8^k by positivity)
  rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ M)]
  calc
    _ = 5^M * 2^(3*k+b) := by rw [pow_add, pow_mul]; ring
    _ ≤ _ := aux

theorem degree (hm : 3*(3*k+b) ≤ 2*M) (A : Finset (Left M k b)) (w : Word) :
    (A.filter fun x => w ∈ nbr x).card ≤ 2^(M-k) := by
  let B := A.filter fun x => w ∈ nbr x
  by_cases he : B.Nonempty
  · have hh (x) (h : x ∈ B) := compatible (mem_filter.mp h).2
    obtain ⟨x,hx⟩ := he
    have hw := (hh x hx).2.trans x.1.property.1
    have hsub : B.image proj ⊆ faces w ×ˢ (univ : Finset (Msg b)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨(hh z hz).1,mem_univ _⟩
    have injp : Function.Injective (proj (M:=M) (k:=k) (b:=b)) := by
      intro x y h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (show (proj x).2 = (proj y).2 from congrArg Prod.snd h)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(M-k) by positivity)
    change B.card * _ ≤ _
    calc
      _ = ∑ _x ∈ B, 4^(M-k) := by simp
      _ ≤ ∑ x ∈ B, weight (proj x).1 := by
        apply sum_le_sum
        intro y _
        simp only [weight,proj,y.1.property.1]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left y.1.property.2 M)
      _ = ∑ x ∈ B.image proj, weight x.1 := by rw [sum_image injp.injOn]
      _ ≤ ∑ x ∈ faces w ×ˢ (univ : Finset (Msg b)), weight x.1 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 5^M * 2^b := by
        rw [sum_product]
        simp only [sum_const,card_univ,Msg,Fintype.card_fin,nsmul_eq_mul, ← mul_sum,mass,hw]
        exact Nat.mul_comm _ _
      _ ≤ 8^(M-k) := num hm
      _ = _ := by rw [← mul_pow]; rfl
  · simp [show A.filter (fun x => w ∈ nbr x) = ∅ from not_nonempty_iff_eq_empty.mp he]

theorem code (hm : 3*(3*k+b) ≤ 2*M) :
    ∃ f : Left M k b → Word, Function.Injective f ∧ ∀ x, f x ∈ nbr x := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp
  intro A
  let U := A.biUnion nbr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(M-k) by positivity)
  calc
    _ = ∑ _x ∈ A, 2^(M-k) := by simp
    _ ≤ ∑ x ∈ A, (nbr x).card := by
      apply sum_le_sum
      intro x _
      rw [nbr, (sizes _).2,x.1.property.1]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left x.1.property.2 M)
    _ = ∑ x ∈ A, ∑ w ∈ U, if w ∈ nbr x then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      have eq : U.filter (fun w => w ∈ nbr x) = nbr x := by
        ext w
        exact mem_filter.trans ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
      rw [← sum_filter,eq]; simp
    _ = ∑ w ∈ U, (A.filter fun x => w ∈ nbr x).card := by
      rw [sum_comm]; simp
    _ ≤ ∑ _w ∈ U, 2^(M-k) := sum_le_sum fun w _ => degree hm A w
    _ = _ := by simp [U]

end TwoKeys

namespace TwoKeys
variable {X : Type}
abbrev Sample (X : Type) := List (X × Bool)

def switches : Bool → Sample X → ℕ
  | _, [] => 0
  | z, a :: s => (if z = a.2 then 0 else 1) + switches a.2 s

def labels (s : Sample X) := s.map Prod.snd
def readKey : Pattern → Sample X → Sample X
  | [], _ => []
  | _, [] => []
  | none :: p, _ :: s => readKey p s
  | some _ :: p, a :: s => a :: readKey p s

def Can (s t : Sample X) (n : ℕ) :=
  ∃ p : Pattern, p.length = n ∧ marks p = t.length ∧
    ∀ w ∈ expand p, ∃ u : Sample X, u.Sublist s ∧ labels u = w ∧ readKey p u = t

theorem allMarks (t : Sample X) : Can t t t.length := by
  induction t with
  | nil =>
    refine ⟨[],rfl,rfl,?_⟩
    intro w hw
    simp [expand] at hw
    exact ⟨[],List.Sublist.refl _,hw.symm,rfl⟩
  | cons a t ih =>
    obtain ⟨p,h,e,hp⟩ := ih
    refine ⟨some a.2 :: p,by simp [h],by simp [marks,e],?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u,hu,rfl,hr⟩ := hp v hv
    exact ⟨a :: u,hu.cons_cons _,rfl,by rw [readKey,hr]⟩

theorem skip {s s' t : Sample X} {n} (h : Can s t n) (hs : s.Sublist s') : Can s' t n := by
  obtain ⟨p,hp,hq,h⟩ := h
  refine ⟨p,hp,hq,?_⟩
  intro w hw
  obtain ⟨u,hu,he,hr⟩ := h w hw
  exact ⟨u,hu.trans hs,he,hr⟩

theorem takeMark (a : X × Bool) {s t : Sample X} {n} (ih : Can s t n) :
    Can (a :: s) (a :: t) (n+1) := by
  obtain ⟨p,h,e,hp⟩ := ih
  refine ⟨some a.2 :: p,by simp [h],by simp [marks,e],?_⟩
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨u,hu,rfl,hr⟩ := hp v hv
  exact ⟨a :: u,hu.cons_cons _,rfl,by rw [readKey,hr]⟩

theorem free (a c : X × Bool) (hne : a.2 ≠ c.2) {s t : Sample X} {n}
    (ih : Can s t n) : Can (a :: c :: s) t (n+1) := by
  obtain ⟨p,h,e,hp⟩ := ih
  refine ⟨none :: p,by simp [h],e,?_⟩
  intro w hw
  have aux (b : Bool) (v : Word) (hv : v ∈ expand p) :
      ∃ u : Sample X, u.Sublist (a :: c :: s) ∧ labels u = b :: v ∧ readKey (none :: p) u = t := by
    obtain ⟨u,hu,rfl,hr⟩ := hp v hv
    have hc : b = a.2 ∨ b = c.2 := by
      cases b <;> cases ha : a.2 <;> cases hb : c.2 <;> simp_all
    rcases hc with rfl | rfl
    · exact ⟨a :: u,(hu.cons c).cons_cons a,rfl,hr⟩
    · exact ⟨c :: u,(hu.cons_cons c).cons a,rfl,hr⟩
  simp only [expand,Finset.mem_union,Finset.mem_image] at hw
  rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact aux false v hv
  · exact aux true v hv

theorem many (s t : Sample X) (z : Bool) (n : ℕ) (hs : t.Sublist s)
    (hc : t.length ≤ n) (hr : 2*n ≤ switches z s) : Can s t n := by
  by_cases he : t.length = n
  · subst n; exact skip (allMarks t) hs
  cases n with
  | zero => omega
  | succ n =>
    cases hs with
    | slnil => simp [switches] at hr
    | @cons_cons t s a ht =>
      simp only [switches] at hr
      simp only [List.length_cons] at hc
      exact takeMark a (many s t a.2 n ht (by omega) (by split at hr <;> omega))
    | @cons t s a ht =>
      cases ht with
      | slnil => simp [switches] at hr; split at hr <;> omega
      | @cons_cons t s c ht =>
        rw [switches,switches] at hr
        simp only [List.length_cons] at hc
        exact skip (takeMark c (many s t c.2 n ht (by omega) (by split_ifs at hr <;> omega)))
          ((List.Sublist.refl _).cons a)
      | @cons t s c ht =>
        by_cases ha : a.2 = c.2
        · rw [switches,switches,ha,ite_eq_left rfl] at hr
          apply skip (many (c :: s) t z (n+1) (ht.cons c) hc (by rw [switches]; omega))
          exact (List.Sublist.refl _).cons a
        · rw [switches,switches] at hr
          exact free a c ha (many s t c.2 n ht (by omega) (by split_ifs at hr <;> omega))
termination_by s.length

end TwoKeys

namespace TwoKeys
variable {X : Type} [LinearOrder X]

def Sorted (s : Sample X) := s.Pairwise fun a c => a.1 < c.1
def Fits (g : X → Bool) (s : Sample X) := ∀ a ∈ s, g a.1 = a.2
def scan : Bool → Sample X → X → Bool
  | z, [], _ => z
  | z, a :: u, x => if a.1 ≤ x then scan a.2 u x else z

theorem before (z : Bool) (u : Sample X) (x : X) (h : ∀ a ∈ u, x < a.1) :
    scan z u x = z := by
  cases u with
  | nil => rfl
  | cons a u => rw [scan,ite_eq_right (not_le.mpr (h a (by simp)))]

omit [LinearOrder X] in
theorem slen (s : Sample X) (z : Bool) : switches z s ≤ s.length := by
  induction s generalizing z with
  | nil => simp [switches]
  | cons a s ih =>
    have := ih a.2
    rw [switches,List.length_cons]
    split <;> omega

theorem few (s : Sample X) (z : Bool) (n : ℕ) (hs : Sorted s)
    (h1 : switches z s ≤ n) (h2 : n ≤ s.length) :
    ∃ u : Sample X, u.Sublist s ∧ u.length = n ∧ Fits (scan z u) s := by
  induction s generalizing n z with
  | nil =>
    have : n = 0 := by simpa using h2
    subst n
    exact ⟨[],List.Sublist.refl _,rfl,by simp [Fits]⟩
  | cons a s ih =>
    obtain ⟨hlt,hso⟩ := List.pairwise_cons.mp hs
    rw [switches] at h1
    rw [List.length_cons] at h2
    by_cases hh : z = a.2 ∧ n ≤ s.length
    · obtain ⟨hz, hn⟩ := hh
      obtain ⟨u,hu,hl,hf⟩ := ih z n hso (by rw [hz]; omega) hn
      refine ⟨u,hu.cons a,hl,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (before _ _ _ fun b hb => hlt b (hu.subset hb)).trans hz
      · exact hf c hc
    · have := slen s a.2
      have hd : switches a.2 s < n := by
        split_ifs at h1 with hz
        · have := mt (And.intro hz) hh
          omega
        · omega
      obtain ⟨u,hu,hl,hf⟩ := ih a.2 (n-1) hso (by omega) (by omega)
      refine ⟨a :: u,hu.cons_cons _,by simp only [List.length_cons]; omega,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [scan,ite_eq_left le_rfl]
        exact before _ _ _ fun b hb => hlt b (hu.subset hb)
      · rw [scan,ite_eq_left (hlt c hc).le]
        exact hf c hc

end TwoKeys

namespace TwoKeys
variable {X : Type}
abbrev Decoder (X : Type) := Sample X → X → Bool
noncomputable def write (u : Sample X) (g : X → Bool) (x : X) : Bool := by
  classical
  exact if (x,true) ∈ u then true else if (x,false) ∈ u then false else g x

theorem written (s u : Sample X) (hu : u.Sublist s) (g f : X → Bool) (hf : Fits f s)
    (hg : u = s ∨ Fits g s) : Fits (write u g) s := by
  intro a ha
  have he := hf a ha
  unfold write
  split
  · rename_i h
    have := hf _ (hu.subset h)
    exact this.symm.trans he
  · split
    · rename_i h
      have := hf _ (hu.subset h)
      exact this.symm.trans he
    · rename_i h1 h2
      rcases hg with rfl | ok
      · cases a with
        | mk x b => cases b <;> simp_all
      · exact ok a ha

variable {M k b : ℕ}

noncomputable def unpack (f : Left M k b → Word) (D : Sample X → Msg b → X → Bool)
    (u : Sample X) : X → Bool := by
  classical
  exact if h : ∃ x, f x = labels u then
    D (readKey (Classical.choose h).1.val u) (Classical.choose h).2
  else fun _ => false

theorem high (hm : 3*(3*k+b) ≤ 2*M) (f : Left M k b → Word)
    (hi : Function.Injective f) (hn : ∀ x, f x ∈ nbr x)
    (D : Sample X → Msg b → X → Bool) (s t : Sample X) (j : Msg b)
    (ht : t.Sublist s) (hk : t.length ≤ k) (hr : 2*M ≤ switches false s) :
    ∃ u : Sample X, u.Sublist s ∧ u.length = M ∧ unpack f D u = D t j := by
  obtain ⟨p,hp,e,h⟩ := many s t false M ht (by omega) hr
  let x : Left M k b := (⟨p,hp,by omega⟩,j)
  obtain ⟨u,hu,hw,he⟩ := h (f x) (hn x)
  have hl := (compatible (hn x)).2
  rw [← hw] at hl
  have hex : ∃ y, f y = labels u := ⟨x,hw.symm⟩
  have hx : Classical.choose hex = x := hi ((Classical.choose_spec hex).trans hw)
  refine ⟨u,hu,?_,?_⟩
  · simpa [labels,x,hp] using hl
  · rw [unpack,dite_eq_left hex,hx]
    exact congrArg (fun a => D a j) he

variable [LinearOrder X]
noncomputable def combine (M : ℕ) (d e : Decoder X) (u : Sample X) :=
  write u (if u.length = M then e u else if u.length = 2*M then scan false u else d u)

def Threshold (k b : ℕ) := 2*((3*(3*k+b)+3)/4)

theorem threshold_bounds (h : 0 < k+b) :
    0 < Threshold k b ∧ Threshold k b % 2 = 0 ∧
    3*(3*k+b) ≤ 2*Threshold k b ∧ 2*Threshold k b ≤ 9*k+3*b+3 := by
  unfold Threshold; omega

theorem reserve (hm : 3*(3*k+b) ≤ 2*M) (hp : 0 < M)
    (Q : Sample X → Prop) (a : Sample X → ℕ) (d : Decoder X)
    (D : Sample X → Msg b → X → Bool)
    (first : ∀ s, Q s → ∃ u : Sample X, u.Sublist s ∧ u.length = a s ∧
      (u = s ∨ (u.length ≠ M ∧ u.length ≠ 2*M)) ∧ Fits (d u) s)
    (second : ∀ s, Q s → ∃ t : Sample X, t.Sublist s ∧ t.length ≤ k ∧
      ∃ j : Msg b, Fits (D t j) s) :
    ∃ R : Decoder X, ∀ s, Q s → Sorted s → ∃ v : Sample X,
      v.Sublist s ∧ v.length ≤ min s.length (min (a s) (2*M)) ∧ Fits (R v) s := by
  obtain ⟨f,hi,hn⟩ := code hm
  refine ⟨combine M d (unpack f D),?_⟩
  intro s hq hs
  obtain ⟨u,hu,ha,hmode,hfit⟩ := first s hq
  have hlen := hu.length_le
  by_cases hh : a s ≤ 2*M
  · refine ⟨u,hu,by omega,written s u hu _ _ hfit ?_⟩
    rcases hmode with h | ⟨h1,h2⟩
    · exact Or.inl h
    · right
      rwa [ite_eq_right h1,ite_eq_right h2]
  · by_cases hr : 2*M ≤ switches false s
    · obtain ⟨t,ht,hk,j,hj⟩ := second s hq
      obtain ⟨v,hv,hsize,hout⟩ := high hm f hi hn D s t j ht hk hr
      refine ⟨v,hv,by omega,written s v hv _ _ hfit (Or.inr ?_)⟩
      rwa [ite_eq_left hsize,hout]
    · obtain ⟨v,hv,hsize,hout⟩ := few s false (2*M) hs (by omega) (by omega)
      refine ⟨v,hv,by omega,written s v hv _ _ hfit (Or.inr ?_)⟩
      rwa [ite_eq_right (show v.length ≠ M by omega),ite_eq_left hsize]

end TwoKeys

namespace TwoKeys
variable {X : Type} [LinearOrder X] {k b : ℕ}

theorem simultaneous {A : Type} [Fintype A] (ha : Fintype.card A ≤ 2^b)
    (hpos : 0 < k+b) (Q : Sample X → Prop)
    (a : Sample X → ℕ) (d : Decoder X) (D : Sample X → A → X → Bool)
    (first : ∀ s, Q s → ∃ u : Sample X, u.Sublist s ∧ u.length = a s ∧
      (u = s ∨ u.length % 4 = 3) ∧ Fits (d u) s)
    (second : ∀ s, Q s → ∃ t : Sample X, t.Sublist s ∧ t.length ≤ k ∧
      ∃ j : A, Fits (D t j) s) :
    2*Threshold k b ≤ 9*k+3*b+3 ∧
    ∃ (E : Sample X → Sample X) (R : Decoder X),
      ∀ s, Q s → Sorted s → (E s).Sublist s ∧
        (E s).length ≤ min s.length (min (a s) (2*Threshold k b)) ∧ Fits (R (E s)) s := by
  classical
  obtain ⟨hp,he,hm,hu⟩ := threshold_bounds hpos
  refine ⟨hu,?_⟩
  have hcard : Fintype.card A ≤ Fintype.card (Msg b) := by simpa [Msg] using ha
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hcard
  let B : Sample X → Msg b → X → Bool := fun u => Function.extend i (D u) (fun _ _ => false)
  have hD : ∀ s, Q s → ∃ t : Sample X, t.Sublist s ∧ t.length ≤ k ∧
      ∃ j : Msg b, Fits (B t j) s := by
    intro s h
    obtain ⟨t,ht,hk,j,hj⟩ := second s h
    refine ⟨t,ht,hk,i j,?_⟩
    simpa [B,i.injective.extend_apply] using hj
  obtain ⟨R,hR⟩ := reserve hm hp Q a d B (by
    intro s h
    obtain ⟨u,h1,h2,h3,h4⟩ := first s h
    refine ⟨u,h1,h2,?_,h4⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · right; omega) hD
  let E : Sample X → Sample X := fun s =>
    if h : Q s ∧ Sorted s then Classical.choose (hR s h.1 h.2) else []
  refine ⟨E,R,?_⟩
  intro s hs hsort
  simp only [E,dite_eq_left (And.intro hs hsort)]
  exact Classical.choose_spec (hR s hs hsort)

end TwoKeys

namespace TwoKeys
variable {X : Type} [LinearOrder X]
abbrev Bag (X : Type) := Finset (X × Bool)

def lexLE (x y : X × Bool) := toLex x ≤ toLex y
instance : DecidableRel (lexLE (X:=X)) := fun x y => inferInstanceAs (Decidable (toLex x ≤ toLex y))
instance : Std.Total (lexLE (X:=X)) := ⟨fun x y => le_total (toLex x) (toLex y)⟩
instance : Std.Antisymm (lexLE (X:=X)) :=
  ⟨fun _ _ h g => congrArg ofLex (le_antisymm h g)⟩
instance : IsTrans (X × Bool) lexLE := ⟨fun _ _ _ h g => le_trans h g⟩

def order (s : Bag X) : Sample X := s.sort lexLE
@[simp] theorem orderedSet (s : Bag X) : (order s).toFinset = s := Finset.sort_toFinset _ _
@[simp] theorem orderedLen (s : Bag X) : (order s).length = s.card := Finset.length_sort _
@[simp] theorem orderedMem {s : Bag X} {a : X × Bool} : a ∈ order s ↔ a ∈ s :=
  Finset.mem_sort _

theorem orderedSub {u s : Bag X} (h : u ⊆ s) : (order u).Sublist (order s) := by
  let v := (order s).filter (fun a => decide (a ∈ u))
  have hv : v.Sublist (order s) := List.filter_sublist
  have he : v.toFinset = u := by
    ext a
    simp [v, and_iff_right_of_imp (fun ha => h ha)]
  have hs : List.Pairwise lexLE v := List.Pairwise.sublist hv (Finset.pairwise_sort s lexLE)
  have hn : v.Nodup := (Finset.sort_nodup s lexLE).sublist hv
  have eq : order u = v := by rw [←he]; exact (List.toFinset_sort _ hn).mpr hs
  rwa [eq]

theorem reOrder {u : Sample X} {s : Bag X} (h : u.Sublist (order s)) :
    order u.toFinset = u :=
  (List.toFinset_sort _ ((Finset.sort_nodup s lexLE).sublist h)).mpr
    (List.Pairwise.sublist h (Finset.pairwise_sort s lexLE))

def Correct (g : X → Bool) (s : Bag X) := ∀ a ∈ s, g a.1 = a.2

theorem sortedOfFits {s : Bag X} {g} (h : Correct g s) : Sorted (order s) := by
  have ho : List.Pairwise lexLE (order s) := Finset.pairwise_sort _ _
  have hn : List.Pairwise (fun x y => x ≠ y) (order s) := Finset.sort_nodup _ _
  apply (ho.and hn).imp_of_mem
  intro a c ha hc hp
  rcases Prod.Lex.le_iff.mp hp.1 with hh | ⟨hh,_⟩
  · exact hh
  · change a.1 = c.1 at hh
    exact (hp.2 (Prod.ext hh ((h a (orderedMem.mp ha)).symm.trans
      ((congrArg g hh).trans (h c (orderedMem.mp hc)))))).elim

theorem asList {s : Sample X} {g : X → Bool} : Correct g s.toFinset ↔ Fits g s := by
  simp [Correct,Fits]

theorem unordered {A : Type} [Fintype A] {k b : ℕ} (ha : Fintype.card A ≤ 2^b)
    (hpos : 0 < k+b) (Q : Bag X → Prop) (a : Bag X → ℕ)
    (d : Bag X → X → Bool) (D : Bag X → A → X → Bool)
    (first : ∀ s, Q s → ∃ u : Bag X, u ⊆ s ∧ u.card = a s ∧
      (u = s ∨ u.card % 4 = 3) ∧ Correct (d u) s)
    (second : ∀ s, Q s → ∃ t : Bag X, t ⊆ s ∧ t.card ≤ k ∧
      ∃ j : A, Correct (D t j) s) :
    2*Threshold k b ≤ 9*k+3*b+3 ∧
    ∃ (E : Bag X → Bag X) (R : Bag X → X → Bool), ∀ s, Q s →
      E s ⊆ s ∧ (E s).card ≤ min s.card (min (a s) (2*Threshold k b)) ∧
      Correct (R (E s)) s := by
  let P := fun s : Sample X => Q s.toFinset ∧ order s.toFinset = s
  obtain ⟨hnum,E,R,hscheme⟩ := simultaneous ha hpos P
    (fun s => a s.toFinset) (fun u => d u.toFinset) (fun t => D t.toFinset)
    (by
      intro s h
      obtain ⟨u,hu,hl,hm,hc⟩ := first _ h.1
      have hsub := orderedSub hu
      rw [h.2] at hsub
      refine ⟨order u,hsub,by simpa using hl,?_,?_⟩
      · rcases hm with eq | e
        · exact Or.inl (eq ▸ h.2)
        · exact Or.inr (by simpa using e)
      · simpa only [orderedSet] using (asList.mp hc))
    (by
      intro s h
      obtain ⟨t,ht,hl,j,hc⟩ := second _ h.1
      have hsub := orderedSub ht
      rw [h.2] at hsub
      refine ⟨order t,hsub,by simpa using hl,j,?_⟩
      simpa only [orderedSet] using (asList.mp hc))
  refine ⟨hnum,fun s => (E (order s)).toFinset,fun v => R (order v),?_⟩
  intro s h
  obtain ⟨u,_,_,_,hf⟩ := first s h
  obtain ⟨hv,hl,hr⟩ := hscheme (order s) (by simp [P,h]) (sortedOfFits hf)
  have he := reOrder hv
  refine ⟨?_,?_,?_⟩
  · intro y hy
    exact orderedMem.mp (hv.subset (List.mem_toFinset.mp hy))
  · have hh := congrArg List.length he
    rw [orderedLen] at hh
    simpa only [hh,orderedLen,orderedSet] using hl
  · simpa only [orderedSet,he] using (asList.mpr hr)

end TwoKeys
