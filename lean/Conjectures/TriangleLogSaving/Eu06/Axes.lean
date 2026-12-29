import Conjectures.TriangleLogSaving.Eu06.Cost

open Finset Real
open scoped Classical
noncomputable section
namespace EU6.Cost
variable {α : Type} {d : ℕ}

lemma median (A : Finset α) (ha : 2 ≤ A.card) (f : α → ℝ) :
    ∃ p : α → Bool, (∀ b, 3*(fiber A p b).card ≤ 2*A.card) ∧
      ∀ x ∈ A, ∀ y ∈ A, f x < f y → p x ≠ p y → p y = true := by
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (Nat.div_le_self A.card 2)
  obtain ⟨T,ht,hmin⟩ := exists_min_image (A.powersetCard (A.card/2)) (fun U => ∑ x ∈ U, f x)
    ⟨B,mem_powersetCard.mpr ⟨hb,hc⟩⟩
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ht
  let p : α → Bool := fun x => decide (x ∉ T)
  refine ⟨p,?_,?_⟩
  · intro b
    cases b
    · have h : fiber A p false = T := by
        ext i
        simp [fiber,p,and_iff_right_of_imp (show i ∈ T → i ∈ A from fun hi => hs hi)]
      rw [h,he]
      omega
    have h : fiber A p true = A \ T := by ext i; simp [fiber,p]
    rw [h,card_sdiff_of_subset hs,he]
    omega
  intro x hx y _ hlt hn
  by_contra hh
  have hy : y ∈ T := by simpa [p] using hh
  have hn' : x ∉ T := by intro h; simp [p,h,hy] at hn
  have hk : (T.erase y).card + 1 = T.card := card_erase_add_one hy
  have hnx : x ∉ T.erase y := fun h => hn' (mem_of_mem_erase h)
  have hm := hmin (insert x (T.erase y)) (mem_powersetCard.mpr
    ⟨insert_subset hx ((erase_subset _ _).trans hs),by rw [card_insert_of_notMem hnx,hk,he]⟩)
  rw [sum_insert hnx,← add_sum_erase T f hy] at hm
  exact hlt.not_ge (le_of_add_le_add_right hm)

def agrees (v a b : Color d) : Prop := ∀ j, a j ≠ b j → b j = v j
def votes (v a : Color d) := univ.filter fun j => a j = v j
def diff (a b : Color d) := univ.filter fun j => a j ≠ b j
def amount (d : ℕ) : ℝ := Fintype.card (Color d)
lemma amount_pos (d : ℕ) : 0 < amount d := by unfold amount; positivity

lemma agrees_lt {v a b : Color d} (h : agrees v a b) (hne : a ≠ b) :
    (votes v a).card < (votes v b).card := by
  refine card_lt_card ⟨?_,?_⟩
  · intro j hj
    have hu := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by
      by_cases he : a j = b j
      · exact he.symm.trans hu
      exact h j he⟩
  intro hs
  apply hne
  ext j
  by_contra hj
  have hv := h j hj
  exact hj (((mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,hv⟩))).2).trans hv.symm)

def monot (A : Finset α) (f : Fin d → α → ℝ) (p : α → Color d) :=
  ∀ j, ∀ x ∈ A, ∀ y ∈ A, f j x < f j y → p x j ≠ p y j → p y j = true

variable {A S : Finset α} {f : Fin d → α → ℝ} {p : α → Color d} {v : Color d}

lemma comp (hm : monot A f p) {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (h : orient v f x y) : agrees v (p x) (p y) := by
  intro j hn
  specialize h j
  cases hv : v j
  · rw [hv] at h
    have hs := hm j y hy x hx h hn.symm
    cases hb : p y j
    · rfl
    exact (hn (hs.trans hb.symm)).elim
  rw [hv] at h
  exact hm j x hx y hy h hn

lemma narrow (hm : monot A f p) (hc : Chain v f S) :
    ((A ∩ S).image p).card ≤ d+1 := by
  let q := fun a : Color d => (votes v a).card
  have h : Set.InjOn q ↑((A ∩ S).image p) := by
    intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨hx,sx⟩ := mem_inter.mp hx
    obtain ⟨hy,sy⟩ := mem_inter.mp hy
    by_contra hne
    rcases hc x sx y sy (fun he => hne (congrArg p he)) with h|h
    · exact (agrees_lt (comp hm hx hy h) hne).ne he
    exact (agrees_lt (comp hm hy hx h) (Ne.symm hne)).ne he.symm
  have hb : Set.MapsTo q ↑((A ∩ S).image p) ↑(range (d+1)) := by
    intro a _
    have hs := card_filter_le (univ : Finset (Fin d)) (fun j => a j = v j)
    rw [card_univ,Fintype.card_fin] at hs
    exact mem_range.mpr (Nat.lt_succ_of_le hs)
  simpa using card_le_card_of_injOn q hb h

def cone (a b : Color d) := univ.filter fun v => agrees v a b

lemma cone_card (a b : Color d) :
    (cone a b).card * 2^(diff a b).card ≤ Fintype.card (Color d) := by
  let S := (univ : Finset (Fin d)) \ diff a b
  let q := fun v : Color d => S.filter fun j => v j = true
  have hi : Set.InjOn q ↑(cone a b) := by
    intro v hv w hw he
    ext j
    by_cases ht : a j = b j
    · have hj : j ∈ S := by simp [S,diff,ht]
      have h : j ∈ q v ↔ j ∈ q w := he ▸ Iff.rfl
      simp only [q,mem_filter,hj,true_and] at h
      cases h₁ : v j <;> cases h₂ : w j <;> simp_all
    exact ((mem_filter.mp hv).2 j ht).symm.trans ((mem_filter.mp hw).2 j ht)
  have hl := card_le_card_of_injOn (s:=cone a b) (t:=S.powerset) q
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) hi
  rw [card_powerset] at hl
  have hk : S.card + (diff a b).card = d := by
    unfold S
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ hl).trans ?_
  rw [← pow_add,hk]
  simp [Color]

def rare (H : Finset (Color d)) (k : ℕ) :=
  H.biUnion fun a => H.biUnion fun b => if 4*k < (diff a b).card then cone a b else ∅

lemma rare_count {H : Finset (Color d)} {k : ℕ} (hk : 100 ≤ k) (hH : H.card ≤ 2^k) :
    100000000000000 * (rare H k).card ≤ Fintype.card (Color d) := by
  let G := fun a b : Color d => if 4*k < (diff a b).card then cone a b else ∅
  have ht (a b) : (G a b).card * 2^(4*k) ≤ Fintype.card (Color d) := by
    unfold G
    split
    · rename_i h
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.le)).trans (cone_card _ _)
    simp
  have hh : (rare H k).card ≤ ∑ a ∈ H, ∑ b ∈ H, (G a b).card :=
    card_biUnion_le.trans (sum_le_sum fun a _ => card_biUnion_le)
  have ha := (Nat.mul_le_mul_right (2^(4*k)) hh)
  simp_rw [sum_mul] at ha
  have hb := ha.trans (sum_le_sum fun a _ => sum_le_sum fun b _ => ht a b)
  simp only [sum_const,smul_eq_mul] at hb
  have hm := hb.trans ((Nat.mul_le_mul hH (Nat.mul_le_mul_right _ hH)))
  have hpow : 100000000000000 ≤ 2^(2*k) :=
    le_trans (by decide : 100000000000000 ≤ 2^100) (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*k) by positivity)
  calc
    _ ≤ (rare H k).card * 2^(4*k) := by
      rw [show 4*k = 2*k+2*k by omega,pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)).trans_eq (by ring)
    _ ≤ _ := hm.trans_eq (by rw [show 2*k=k+k by omega,pow_add];ring)

end EU6.Cost
