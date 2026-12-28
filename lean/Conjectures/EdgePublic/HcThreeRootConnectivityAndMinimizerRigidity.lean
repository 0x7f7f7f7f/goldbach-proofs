import Mathlib

namespace EH
def ok (n d t : ℕ) := 0 < n ∧ ((t = 1 ∧ (d = n-2 ∨ (4 ≤ n ∧ d = n-3) ∨
        (n ∈ [6,7,8] ∧ d = 2))) ∨ ((n,t) ∈ [(2,3),(4,2)] ∧ d = n-2))
variable {n : ℕ}
def eligible (t : ℕ) (b : Bool) (i : Fin n) := t = 1 ∨ (i.val < n / 2 ↔ b = true)
def edge (d : ℕ) (i j : Fin n) :=
  (j.val+1 < n ∧ i.val+1 = j.val) ∨ (j.val+1 = n ∧ i.val = d)
open Classical in
noncomputable def C (d t : ℕ) (i j : Fin n) : ℤ :=
  let short := fun i : Fin n => i.val < n / 2
  let edge := fun i j : Fin n =>
    (j.val+1 < n ∧ i.val+1 = j.val) ∨ (j.val+1 = n ∧ i.val = d)
  if i = j then 2 else
    if edge i j ∨ edge j i then if short i ∧ ¬short j then -(t:ℤ) else -1 else 0
def e (i : Fin n) : Fin n → ℤ := Pi.single i 1
noncomputable def s (d t : ℕ) (v : Fin n → ℤ) (i : Fin n) :=
  v - Pi.single i (∑ j, C d t i j * v j)
def roots (n d t : ℕ) (b : Bool) : Set (Fin n → ℤ) :=
  {x | ∃ i, eligible t b i ∧ ∃ l : List (Fin n), l.foldl (s d t) (e i) = x}

variable {d t : ℕ} {b : Bool}
lemma base (i : Fin n) (h : eligible t b i) : e i ∈ roots n d t b :=
  ⟨i,h,[],rfl⟩
lemma step {x} (h : x ∈ roots n d t b) (i : Fin n) : s d t x i ∈ roots n d t b := by
  obtain ⟨j,hj,l,rfl⟩ := h
  exact ⟨j,hj,l ++ [i], by simp⟩

lemma sadd (x y : Fin n → ℤ) (i : Fin n) :
    s d t (x+y) i = s d t x i + s d t y i := by
  ext j
  simp [s, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  split <;> ring
lemma sneg (x : Fin n → ℤ) (i : Fin n) : s d t (-x) i = -s d t x i := by
  ext j
  simp [s, Pi.single_apply, Finset.sum_neg_distrib]
  split <;> ring
lemma se (i j : Fin n) : s d t (e j) i = e j - Pi.single i (C d t i j) := by
  simp [s,e,Pi.single_apply]
lemma self (i : Fin n) : s d t (e i) i = -e i := by
  rw [se]
  ext j
  simp [e,C,Pi.single_apply]
  split <;> norm_num

def good {J : Type} (R : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → J) :=
  (∀ x ∈ R, f (-x) = f x) ∧
  (∀ x ∈ R, ∀ y ∈ R, x+y ∈ R → f x = f y ∧ f y = f (x+y))
variable {J : Type} {f : (Fin n → ℤ) → J}
lemma shift (hf : good (roots n d t b) f) (i : Fin n) :
    good (roots n d t b) (fun x => f (s d t x i)) := by
  constructor
  · intro x hx
    dsimp only
    rw [sneg]
    exact hf.1 _ (step hx i)
  · intro x hx y hy h
    dsimp only
    rw [sadd]
    exact hf.2 _ (step hx i) _ (step hy i) (by rw [← sadd]; exact step h i)

set_option maxHeartbeats 3000000 in
lemma simple (ho : ok n d t) (hf : good (roots n d t b) f)
    (i j : Fin n) (hi : eligible t b i) (hj : eligible t b j) : f (e i) = f (e j) := by
  have link (a z : Fin n) (ha : eligible t b a) (hz : eligible t b z)
      (haz : a.val < z.val) (hed : edge d a z) : f (e a) = f (e z) := by
    have hne : z ≠ a := by omega
    have hc : C d t z a = -1 := by
      unfold edge at hed
      simp only [C, ite_eq_right hne, hed, or_true, ↓reduceIte]
      rw [ite_eq_right (by omega)]
    apply (hf.2 _ (base a ha) _ (base z hz) ?_).1
    have h := step (d := d) (base a ha) z
    rw [se,hc] at h
    convert h using 1
    ext k
    simp [e,Pi.single_apply]
    split_ifs <;> norm_num
  obtain ⟨hn,hh⟩ := ho
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  let m := if t = 1 ∨ b = true then 0 else n/2
  have aux (z : Fin n) (hz : eligible t b z) : f (e z) = f (e (⟨m,by unfold m; split <;> omega⟩ : Fin n)) := by
    induction z using WellFounded.induction (measure (fun a : Fin n => a.val)).wf with
    | h z ih =>
      by_cases he : z.val = m
      · rw [show z = (⟨m,by omega⟩ : Fin n) from Fin.ext he]
      let k := if z.val+1 = n then d else z.val-1
      unfold eligible at hz
      unfold m at he
      have pair : k < z.val ∧ (t = 1 ∨ (k < n/2 ↔ b = true)) := by
        cases b <;> by_cases ht : t = 1 <;>
          simp [ht,k] at he hz ⊢ <;> split_ifs <;> omega
      let a : Fin n := ⟨k,lt_trans pair.1 z.isLt⟩
      have ha : eligible t b a := pair.2
      have hed : edge d a z := by
        change (_ ∧ k+1 = z.val) ∨ (_ ∧ k = d)
        have hk := pair.1
        unfold k at hk ⊢
        split_ifs at * <;> omega
      exact (link a z ha hz pair.1 hed).symm.trans (ih a pair.1 ha)
  exact (aux i hi).trans (aux j hj).symm

set_option maxHeartbeats 4000000 in
lemma stable (ho : ok n d t) (hf : good (roots n d t b) f)
    (j i : Fin n) (hj : eligible t b j) : f (s d t (e j) i) = f (e j) := by
  by_cases hi : eligible t b i
  · exact (simple ho (shift hf i) j i hj hi).trans (by
      rw [self,hf.1 _ (base i hi),simple ho hf i j hi hj])
  have ht : t ≠ 1 := fun h => hi (.inl h)
  obtain ⟨_,hh⟩ := ho
  simp only [ht,false_and,false_or,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,rfl⟩
  · apply (hf.2 _ (base j hj) _ (step (base j hj) i) ?_).1.symm
    have hr := step (d := 2-2) (step (base j hj) i) j
    convert hr using 1
    ext k
    fin_cases i <;> fin_cases j <;> cases b <;>
      norm_num [eligible] at hi <;> norm_num [eligible] at hj <;> fin_cases k <;>
      norm_num [s,e,C,edge,Fin.sum_univ_two,Pi.single_apply]
  · let a : Fin 4 := if b then 0 else 3
    have ha : eligible 2 b a := by cases b <;> norm_num [eligible,a]
    have hc : C (4-2) 2 i a = 0 := by
      fin_cases i <;> cases b <;> norm_num [eligible] at hi <;> norm_num [a,C,edge]
    exact (simple ⟨by decide,by decide⟩ (shift hf i) j a hj ha).trans (by
      rw [se,hc,Pi.single_zero,sub_zero]
      exact simple ⟨by decide,by decide⟩ hf a j ha hj)

lemma connected (ho : ok n d t) (hf : good (roots n d t b) f) :
    ∀ x ∈ roots n d t b, ∀ y ∈ roots n d t b, f x = f y := by
  have aux (j : Fin n) (hj : eligible t b j) (l : List (Fin n)) :
      f (l.foldl (s d t) (e j)) = f (e j) := by
    induction l using List.reverseRecOn generalizing f with
    | nil => rfl
    | append_singleton l i ih =>
      rw [List.foldl_append]
      exact (ih (shift hf i)).trans (stable ho hf j i hj)
  rintro _ ⟨i,hi,l,rfl⟩ _ ⟨j,hj,m,rfl⟩
  exact (aux i hi l).trans ((simple ho hf i j hi hj).trans (aux j hj m).symm)
end EH
namespace EH
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
def cone (P : (I → ℝ) → Prop) (k : ℕ) :=
  ∃ u : Fin k → I → ℕ,
    let lin := fun (s : Fin k → ℝ) i => ∑ j, s j * (u j i : ℝ)
    Function.Injective lin ∧ (∀ s : Fin k → ℝ, (∀ j, 0 ≤ s j) → P (lin s))
def ord (P : (I → ℝ) → Prop) (a : ℕ) := cone P a ∧ ∀ k, cone P k → k ≤ a
variable {P : (I → ℝ) → Prop}
omit [Fintype I] [Nonempty I] [DecidableEq I] in
lemma unique {a : ℕ} (h : ord P a) : ∀ m, ord P m → m = a :=
  fun m hm => le_antisymm (h.2 m hm.1) (hm.2 a h.1)

omit [Fintype I] [Nonempty I] [DecidableEq I] in
lemma bound {a k : ℕ} (r : Fin a → I)
    (hr : ∀ i, ∃ j, ∀ x, P x → x i = x (r j)) (hk : cone P k) : k ≤ a := by
  obtain ⟨u,hin,hp⟩ := hk
  let F : (Fin k → ℝ) →ₗ[ℝ] (Fin a → ℝ) :=
    { toFun := fun x j => ∑ l, x l * (u l (r j) : ℝ)
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  have inj : Function.Injective F := by
    intro x y h
    apply hin
    funext i
    obtain ⟨j,hj⟩ := hr i
    have eq (l : Fin k) : (u l i : ℝ) = u l (r j) := by
      have hu := hp (Pi.single l 1) (by intro z; simp [Pi.single_apply]; split <;> norm_num)
      simpa [Pi.single_apply] using hj _ hu
    simpa only [eq] using (show (∑ l, x l * (u l i : ℝ)) = ∑ l, y l * (u l i : ℝ) by
      simp only [eq]
      exact congrFun h j)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

omit [Fintype I] [DecidableEq I] in
lemma one (hc : ∀ x, P x → ∀ i j, x i = x j)
    (hl : ∀ s : ℝ, 0 ≤ s → P (fun _ => s)) : ord P 1 := by
  let i := Classical.arbitrary I
  constructor
  · refine ⟨fun _ _ => 1, ?_, ?_⟩
    · intro x y h
      funext j
      fin_cases j
      simpa using congrFun h i
    · intro x hx
      simpa using hl (x 0) (hx 0)
  · exact fun _ => bound (fun _ : Fin 1 => i) (fun z => ⟨0,fun x h => hc x h z i⟩)

omit [Fintype I] [Nonempty I] in
lemma two (S : Finset I) (i j : I) (hi : i ∈ S) (hj : j ∉ S)
    (hc : ∀ u, P u → ∀ z w, (z ∈ S ↔ w ∈ S) → u z = u w)
    (hl : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2*x → P (fun z => if z ∈ S then x else y)) :
    ord P 2 := by
  constructor
  · refine ⟨fun l z => if l = 0 then 1 else if z ∈ S then 1 else 2, ?_, ?_⟩
    · intro x y h
      have h₁ := congrFun h i
      have h₂ := congrFun h j
      simp [Fin.sum_univ_two,hi,hj] at h₁ h₂
      funext l
      fin_cases l <;> simp <;> linarith
    · intro x hx
      have h := hl (x 0 + x 1) (x 0 + x 1 * 2) (add_nonneg (hx 0) (hx 1))
        (by linarith [hx 1]) (by linarith [hx 0])
      convert h using 1
      ext z
      by_cases hz : z ∈ S <;> simp [Fin.sum_univ_two,hz]
  · refine fun k => bound (fun l : Fin 2 => if l = 0 then i else j) ?_
    intro z
    by_cases hz : z ∈ S
    · exact ⟨0,fun x h => hc x h _ _ (by simp [hz,hi])⟩
    · exact ⟨1,fun x h => hc x h _ _ (by simp [hz,hj])⟩
end EH
namespace EH
lemma colors {E K : Type} [AddCommGroup E] [DecidableEq K]
    (p : K → E →+ E) (x y z : E) (a b c : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (px : ∀ k, p k x = if k = a then x else 0)
    (py : ∀ k, p k y = if k = b then y else 0)
    (pz : ∀ k, p k z = if k = c then z else 0)
    (he : z = x+y) : a = b ∧ b = c := by
  have eq (k : K) : (if k = c then z else 0) =
      (if k = a then x else 0) + (if k = b then y else 0) := by
    rw [← pz,← px,← py,he,map_add]
  by_cases h : a = b
  · subst a
    refine ⟨rfl,Classical.byContradiction fun hn => ?_⟩
    exact hz (by simpa [Ne.symm hn] using eq c)
  have ha : a = c := by
    by_contra hn
    exact hx (by simpa [h,hn] using (eq a).symm)
  have hb : b = c := by
    by_contra hn
    exact hy (by simpa [Ne.symm h,hn] using (eq b).symm)
  exact (h (ha.trans hb.symm)).elim

variable {I : Type} [Fintype I] [DecidableEq I]
omit [Fintype I] in
lemma margin (u x : I → ℝ) (A : Finset I) (ha : ∀ i ∈ A, x i < u i)
    (hx : ∀ i, 0 ≤ x i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ i ∈ A, (1+e)*x i ≤ u i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨δ,hδ,h⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hp := ha i (Finset.mem_insert_self ..)
    have hb : 0 < x i + 1 := by linarith [hx i]
    refine ⟨min δ ((u i-x i)/(x i+1)),lt_min hδ (div_pos (sub_pos.mpr hp) hb),?_⟩
    intro ε hε he j hj
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
    rcases Finset.mem_insert.mp hj with rfl|hj
    · linarith [(lt_div_iff₀ hb).mp h₂]
    exact h ε hε h₁ j hj

omit [DecidableEq I] in
lemma avoid (u v : I → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ l : ℝ, a < l ∧ l < b ∧ ∀ i, 0 < v i → u i ≠ l * v i := by
  obtain ⟨l,⟨ha,hb⟩,hl⟩ := (Set.Ioo_infinite hab).exists_notMem_finset
    (Finset.univ.image (fun i => u i / v i))
  exact ⟨l,ha,hb,fun i hi he => hl (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,(div_eq_iff hi.ne').mpr he⟩)⟩
end EH
set_option maxHeartbeats 12000000 in
theorem Conjectures.EdgePublic.HcThreeRootConnectivityAndMinimizerRigidity : (by
  classical
  exact (let ok := fun n d t : ℕ =>
      0 < n ∧ ((t = 1 ∧ (d = n-2 ∨ (4 ≤ n ∧ d = n-3) ∨
        (n ∈ [6,7,8] ∧ d = 2))) ∨ ((n,t) ∈ [(2,3),(4,2)] ∧ d = n-2))
    let roots := fun (n d t : ℕ) (b : Bool) =>
      let short := fun i : Fin n => i.val < n / 2
      let edge := fun i j : Fin n =>
        (j.val+1 < n ∧ i.val+1 = j.val) ∨ (j.val+1 = n ∧ i.val = d)
      let C := fun i j : Fin n => if i = j then (2 : ℤ) else
        if edge i j ∨ edge j i then if short i ∧ ¬short j then -(t:ℤ) else -1 else 0
      let s := fun (v : Fin n → ℤ) (i : Fin n) =>
        v - Pi.single i (∑ j, C i j * v j)
      {x : Fin n → ℤ | ∃ i : Fin n, (t = 1 ∨ (short i ↔ b = true)) ∧
        ∃ l : List (Fin n), l.foldl s (Pi.single i 1) = x}
    (∀ (n d t : ℕ) (b : Bool), ok n d t →
      let R := roots n d t b
      ∀ (J : Type) (f : (Fin n → ℤ) → J),
        (∀ x ∈ R, f (-x) = f x) →
        (∀ x ∈ R, ∀ y ∈ R, x+y ∈ R → f x = f y ∧ f y = f (x+y)) →
        ∀ x ∈ R, ∀ y ∈ R, f x = f y) ∧
    ∀ (I G : Type) [Fintype I] [Nonempty I] [DecidableEq I] [Group G]
      [Fintype G] [MulAction G I] (w : I → ℝ) (c : ℝ) (H : (I → ℝ) → ℝ),
    let L := fun x : I → ℝ => ∑ i, w i * x i
    let Q := {x : I → ℝ | ∀ i, 0 ≤ x i}
    let opt := fun x => x ∈ Q ∧ H x = c * L x
    let inv := fun x : I → ℝ => ∀ (g : G) i, x (g • i) = x i
    let scale := fun (s : ℝ) (x : I → ℝ) i => s * x i
    let up := fun (x : I → ℝ) (A : Finset I) (e : ℝ) i =>
      if i ∈ A then (1+e)*x i else x i
    let top := fun x : I → ℝ => fun i =>
      (Finset.univ : Finset G).sup' Finset.univ_nonempty (fun g => x (g • i))
    0 < c → (∀ i, 0 < w i) → inv w →
    (∀ x ∈ Q, ∀ s : ℝ, 0 ≤ s → H (scale s x) = s * H x) →
    (∀ x ∈ Q, ∀ g : G, H (fun i => x (g • i)) = H x) →
    (∀ x y, opt x → opt y → opt (x ⊔ y) ∧ opt (x ⊓ y)) →
    let tight := fun (v : I → ℝ) (A : Finset I) =>
      (∀ i ∈ A, 0 < v i) ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ e : ℝ, 0 < e → e < δ → opt (up v A e)
    (∀ v, opt v → inv v → ∀ i, 0 < v i →
      ∃ (n d t : ℕ) (b : Bool), ok n d t ∧
      let R := roots n d t b
      ∃ (f : (Fin n → ℤ) → I) (B : I → Finset I)
        (E : Type) (_ : AddCommGroup E) (z : (Fin n → ℤ) → E)
        (proj : Finset I → E →+ E),
        (∀ j, (∃ x ∈ R, f x = j) ↔ (∃ g : G, g • i = j)) ∧
        (∀ x ∈ R, f (-x) = f x ∧ z x ≠ 0 ∧ f x ∈ B (f x) ∧
          (∀ A, tight v A → f x ∈ A → B (f x) ⊆ A) ∧
          ∀ A, proj A (z x) = if A = B (f x) then z x else 0) ∧
        (∀ x ∈ R, ∀ y ∈ R, x+y ∈ R → z (x+y) = z x + z y)) →
    (∀ v, opt v → inv v → ∀ A, tight v A → ∀ i ∈ A, ∀ g : G, g • i ∈ A) ∧
    (∀ u, opt u →
      let v := top u
      opt v ∧ inv v ∧
      (∀ l : ℝ, 0 < l → l < 1 →
        (∀ i, 0 < v i → u i ≠ l * v i) →
        let A := Finset.univ.filter (fun i => l * v i < u i)
        (∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
          ((scale l v ⊔ u) ⊓ scale (1+e) (scale l v)) = scale l (up v A e) ∧
          opt (scale l (up v A e))) ∧ tight v A) ∧ inv u) ∧
    (∀ u, opt u → (∀ i j : I, ∃ g : G, g • i = j) → ∀ i j, u i = u j) ∧

    let cone := fun k : ℕ =>
      ∃ u : Fin k → I → ℕ,
        let lin := fun (s : Fin k → ℝ) i => ∑ j, s j * (u j i : ℝ)
        Function.Injective lin ∧
        (∀ s : Fin k → ℝ, (∀ j, 0 ≤ s j) → opt (lin s))
    let order := fun a : ℕ => cone a ∧ ∀ k, cone k → k ≤ a
    ((∀ i j : I, ∃ g : G, g • i = j) → (∃ u, opt u ∧ u ≠ 0) →
      order 1 ∧ (∀ a, order a → a = 1)) ∧
    ((∀ i, w i = 1) → ∀ (p t : ℕ) (S : Finset I), p.Prime → t ∈ [2,3] →
      S.Nonempty → (∃ i, i ∉ S) →
      (∀ i j, ((∃ g : G, g • i = j) ↔ (i ∈ S ↔ j ∈ S))) →
      let a := if p = t then (p : ℝ) else 1
      let vec := fun (x y : ℝ) i => if i ∈ S then x else y
      (∀ x y : ℝ, (opt (vec x y) ↔ 0 ≤ x ∧ x ≤ y ∧ y ≤ a*x)) →
      (∀ u, opt u → ∃ x y, u = vec x y ∧ 0 ≤ x ∧ x ≤ y ∧ y ≤ a*x) ∧
      ((∃ u v, opt u ∧ opt v ∧ ∃ i j, u i * v j ≠ u j * v i) ↔ p = t) ∧
      order (if p = t then 2 else 1) ∧
      (∀ m, order m → m = if p = t then 2 else 1)))) := by
  classical
  intro ok roots
  constructor
  · intro n d t b ho R J f hn ha
    exact EH.connected (n := n) (d := d) (t := t) (b := b) (f := f) ho ⟨hn,ha⟩
  intro I G fi ni di gg fg ac w c H L Q opt inv scale up top hc hw hwi hh hg hlat tight model
  have sc (x) (hx : opt x) (r : ℝ) (hr : 0 ≤ r) : opt (scale r x) := by
    refine ⟨fun i => mul_nonneg hr (hx.1 i),?_⟩
    rw [hh x hx.1 r hr,hx.2]
    simp only [L,scale,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have move (x) (hx : opt x) (g : G) : opt (fun i => x (g • i)) := by
    refine ⟨fun i => hx.1 _,?_⟩
    rw [hg x hx.1 g,hx.2]
    congr 1
    exact (Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm I) (fun i => w i * x i)).symm.trans
      (Finset.sum_congr rfl (fun i _ => by change w (g • i) * _ = _; rw [hwi g i]; rfl))
  have rigid : ∀ v, opt v → inv v → ∀ A, tight v A → ∀ i ∈ A, ∀ g : G, g • i ∈ A := by
    intro v hv iv A ht i hi g
    obtain ⟨n,d,t,b,ho,f,B,E,addE,z,p,cover,data,add⟩ := model v hv iv i (ht.1 i hi)
    have col : EH.good (EH.roots n d t b) (fun x => B (f x)) := by
      constructor
      · exact fun x hx => congrArg B (data x hx).1
      intro x hx y hy hs
      exact EH.colors p _ _ _ _ _ _ (data x hx).2.1 (data y hy).2.1 (data _ hs).2.1
        (data x hx).2.2.2.2 (data y hy).2.2.2.2 (data _ hs).2.2.2.2 (add x hx y hy hs)
    obtain ⟨x,hx,ex⟩ := (cover i).2 ⟨1,one_smul G i⟩
    obtain ⟨y,hy,ey⟩ := (cover (g • i)).2 ⟨g,rfl⟩
    have eq : B (f x) = B (f y) := EH.connected ho col x hx y hy
    rw [← ey]
    apply (data x hx).2.2.2.1 A ht (ex.symm ▸ hi)
    rw [eq]
    exact (data y hy).2.2.1
  refine ⟨rigid,?_⟩
  have tops (u) (hu : opt u) : opt (top u) ∧ inv (top u) ∧ u ≤ top u := by
    have le (i) (g : G) : u (g • i) ≤ top u i :=
      Finset.le_sup' (fun a : G => u (a • i)) (Finset.mem_univ g)
    refine ⟨?_,?_,fun i => by simpa using le i 1⟩
    · have h := Finset.sup'_mem {x | opt x} (fun x hx y hy => (hlat x y hx hy).1)
        Finset.univ Finset.univ_nonempty (fun g : G => fun i => u (g • i)) (fun g _ => move u hu g)
      have eq : top u = Finset.univ.sup' Finset.univ_nonempty (fun g : G => fun i => u (g • i)) := by
        ext i
        simp [top,Finset.sup'_apply]
      rw [eq]
      exact h
    · intro g i
      apply le_antisymm
      · apply Finset.sup'_le
        intro a _
        simpa [mul_smul] using le i (a*g)
      · apply Finset.sup'_le
        intro a _
        simpa [mul_smul] using le (g • i) (a*g⁻¹)
  have cut (u) (hu : opt u) (l : ℝ) (hl : 0 < l) (_ : l < 1)
      (_ : ∀ i, 0 < top u i → u i ≠ l * top u i) :
      let v := top u
      let A := Finset.univ.filter (fun i => l * v i < u i)
      (∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
        ((scale l v ⊔ u) ⊓ scale (1+e) (scale l v)) = scale l (up v A e) ∧
        opt (scale l (up v A e))) ∧ tight v A := by
    intro v A
    obtain ⟨hv,iv,uv⟩ := tops u hu
    have ha (i) : i ∈ A ↔ l * v i < u i := by simp [A]
    have hs : opt (scale l v) := sc v hv l hl.le
    obtain ⟨δ,hδ,hm⟩ := EH.margin u (scale l v) A (fun i hi => (ha i).mp hi) hs.1
    have h (e : ℝ) (he : 0 < e) (hd : e < δ) :
        ((scale l v ⊔ u) ⊓ scale (1+e) (scale l v)) = scale l (up v A e) ∧
        opt (scale l (up v A e)) := by
      have eq : ((scale l v ⊔ u) ⊓ scale (1+e) (scale l v)) = scale l (up v A e) := by
        funext i
        change min (max (l*v i) (u i)) ((1+e)*(l*v i)) = l * (if i ∈ A then (1+e)*v i else v i)
        split
        next hi =>
          rw [max_eq_right ((ha i).mp hi).le,min_eq_right (hm e he hd i hi)]
          ring
        next hi =>
          rw [max_eq_left (le_of_not_gt (mt (ha i).mpr hi)),min_eq_left]
          nlinarith [show 0 ≤ l*v i from hs.1 i]
      exact ⟨eq,eq ▸ (hlat _ _ (hlat _ _ hs hu).1 (sc _ hs (1+e) (by linarith))).2⟩
    refine ⟨⟨δ,hδ,h⟩,fun i hi => lt_of_le_of_lt (hs.1 i) ((ha i).mp hi) |>.trans_le (uv i),
      δ,hδ,?_⟩
    intro e he hd
    have hh' := sc _ (h e he hd).2 l⁻¹ (inv_pos.mpr hl).le
    simpa [scale,← mul_assoc,hl.ne'] using hh'
  have iu (u) (hu : opt u) : inv u := by
    obtain ⟨hv,iv,uv⟩ := tops u hu
    have eq : u = top u := by
      funext i
      apply le_antisymm (uv i)
      by_contra! h
      have hp : 0 < top u i := lt_of_le_of_lt (hu.1 i) h
      obtain ⟨l,ha,hb,hl⟩ := EH.avoid u (top u) ((div_lt_one hp).mpr h)
      have pl := lt_of_le_of_lt (div_nonneg (hu.1 i) hp.le) ha
      let A := Finset.univ.filter (fun j => l * top u j < u j)
      have ht : tight (top u) A := (cut u hu l pl hb hl).2
      obtain ⟨g,_,hg'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun g : G => u (g • i))
      have hi : g • i ∈ A := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [iv g i,← show top u i = u (g • i) from hg']
        exact mul_lt_of_lt_one_left hp hb
      have hi' : i ∈ A := by simpa using rigid _ hv iv A ht _ hi g⁻¹
      exact (not_lt_of_ge ((div_lt_iff₀ hp).mp ha).le) (Finset.mem_filter.mp hi').2
    exact eq.symm ▸ iv
  refine ⟨fun u hu => ⟨(tops _ hu).1,(tops _ hu).2.1,cut u hu,iu u hu⟩,?_⟩
  have trans (u) (hu : opt u) (ht : ∀ i j : I, ∃ g : G, g • i = j) (i j : I) : u i = u j := by
    obtain ⟨g,rfl⟩ := ht i j
    exact (iu u hu g i).symm
  refine ⟨trans,?_⟩
  intro cone order
  constructor
  · rintro ht ⟨u,hu,hne⟩
    have h : EH.ord opt 1 := by
      apply EH.one (fun x hx => trans x hx ht)
      intro r hr
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      have hp : 0 < u i := lt_of_le_of_ne (hu.1 i) (Ne.symm hi)
      have he : scale (r / u i) u = fun _ => r := by
        funext j
        change r / u i * u j = r
        rw [trans u hu ht j i,div_mul_cancel₀ _ hp.ne']
      rw [← he]
      exact sc _ hu _ (div_nonneg hr hp.le)
    exact ⟨h,EH.unique h⟩
  · intro _ p t S hp _ hS hSc orbit a vec spec
    obtain ⟨i,hi⟩ := hS
    obtain ⟨j,hj⟩ := hSc
    have same (u) (hu : opt u) (z w : I) (hz : z ∈ S ↔ w ∈ S) : u z = u w := by
      obtain ⟨g,rfl⟩ := (orbit z w).mpr hz
      exact (iu u hu g z).symm
    have rep (u) (hu : opt u) : u = vec (u i) (u j) := by
      funext z
      by_cases hz : z ∈ S
      · simpa [vec,hz] using same u hu z i (by simp [hz,hi])
      · simpa [vec,hz] using same u hu z j (by simp [hz,hj])
    refine ⟨fun u hu => ⟨u i,u j,rep u hu,(spec _ _).mp ((rep u hu) ▸ hu)⟩,?_⟩
    by_cases h : p = t
    · have ha : 2 ≤ a := by
        simp only [a,ite_eq_left h]
        exact_mod_cast hp.two_le
      have low (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 2*x) : opt (vec x y) :=
        (spec x y).mpr ⟨hx,hy,hz.trans (mul_le_mul_of_nonneg_right ha hx)⟩
      have ho : EH.ord opt 2 := EH.two S i j hi hj same low
      rw [ite_eq_left h]
      refine ⟨⟨fun _ => h,fun _ => ⟨vec 1 1,vec 1 2,low _ _ (by norm_num) (by norm_num)
        (by norm_num),low _ _ (by norm_num) (by norm_num) (by norm_num),i,j,?_⟩⟩,ho,EH.unique ho⟩
      norm_num [vec,hi,hj]
    · have ha : a = 1 := ite_eq_right h
      have const (u) (hu : opt u) (z w : I) : u z = u w := by
        obtain ⟨_,h₁,h₂⟩ := (spec _ _).mp (show opt (vec (u i) (u j)) by rw [← rep u hu]; exact hu)
        have eq : u i = u j := le_antisymm h₁ (by simpa [ha] using h₂)
        rw [rep u hu]
        simp [vec,eq]
      have ho : EH.ord opt 1 := by
        apply EH.one const
        intro r hr
        simpa [vec] using (spec r r).mpr ⟨hr,le_rfl,by simp [ha]⟩
      rw [ite_eq_right h]
      refine ⟨⟨?_,fun he => (h he).elim⟩,ho,EH.unique ho⟩
      rintro ⟨u,v,hu,hv,z,w,hne⟩
      exact (hne (by rw [const u hu z w,const v hv z w])).elim
