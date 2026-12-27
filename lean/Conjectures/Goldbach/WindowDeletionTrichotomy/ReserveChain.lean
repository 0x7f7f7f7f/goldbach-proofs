import Conjectures.Goldbach.WindowDeletionTrichotomy.ReserveCut

/-!
一行可要求多个位置，可以在看到全部先前选择后再删。先给出精确的一步判据，
再处理任意历史下的计数。最后证明在给定行序、每行可用嵌套子表时的最短选择规则。
-/

open Finset WindowDeletionTrichotomyReserveCut
noncomputable section
namespace WindowDeletionTrichotomyReserveChain

variable {V : Type} [DecidableEq V]

theorem erase (S : Finset V) (k d : ℕ) (hk : 0 < k) :
    k + d ≤ S.card ↔ ∀ E : Finset V, E.card ≤ d → k ≤ (S \ E).card := by
  constructor
  · intro h E he
    have := le_card_sdiff E S
    omega
  · intro h
    obtain ⟨E,he,hm⟩ := small (min_le_right d S.card)
    have hv := h E (hm.trans_le (min_le_left _ _))
    have hc := card_sdiff_add_card_eq_card he
    omega

theorem criterion {I : Type} [Fintype I] [Fintype V] (A : I → Finset V)
    (T : Finset V) (k d : ℕ) (hk : 0 < k) (h : ∃ f, filled A f) :
    bound A T (k+d) ↔ ∀ f, filled A f →
      ∀ E : Finset V, E.card ≤ d → k ≤ ((T \ univ.image f) \ E).card := by
  rw [exact_bound A T _ h]
  simp only [← erase _ k d hk]

structure Request (V : Type) where
  pools : Finset (Finset V)
  demand : ℕ
  spare : ℕ
  nested : ∀ S ∈ pools, ∀ T ∈ pools, S ⊆ T ∨ T ⊆ S

variable (P : Set (Finset V)) (r : Request V) (T : Finset V)

def ready := T ∈ r.pools ∧ ∀ S ∈ P, r.demand + r.spare ≤ (T \ S).card

def nextState : Set (Finset V) :=
  {W | ∃ S ∈ P, ∃ X ∈ (T \ S).powersetCard r.demand, W = S ∪ X}

def plan (P : Set (Finset V)) : List (Request V) → List (Finset V) → Prop
  | [], [] => True
  | r :: rs, T :: ts => ready P r T ∧ plan (nextState P r T) rs ts
  | _, _ => False

def least (P : Set (Finset V)) : List (Request V) → List (Finset V) → Prop
  | [], [] => True
  | r :: rs, T :: ts =>
    ready P r T ∧ (∀ U, ready P r U → T ⊆ U) ∧ least (nextState P r T) rs ts
  | _, _ => False

variable {P Q : Set (Finset V)} {r : Request V} {T U : Finset V}

theorem monotone (hp : P ⊆ Q) (hu : T ⊆ U) :
    nextState P r T ⊆ nextState Q r U := by
  rintro _ ⟨S,hs,X,hx,rfl⟩
  obtain ⟨hx,hk⟩ := mem_powersetCard.mp hx
  exact ⟨S,hp hs,X,mem_powersetCard.mpr ⟨hx.trans (sdiff_subset_sdiff hu (Subset.refl S)),hk⟩,rfl⟩

theorem first (h : ready P r T) : ∃ U, ready P r U ∧ (∀ W, ready P r W → U ⊆ W) := by
  classical
  let A := r.pools.filter (ready P r)
  obtain ⟨U,hu,hm⟩ := A.exists_min_image card ⟨T,mem_filter.mpr ⟨h.1,h⟩⟩
  refine ⟨U,(mem_filter.mp hu).2,fun W hw => ?_⟩
  rcases r.nested U (mem_filter.mp hu).1 W hw.1 with hs | hs
  · exact hs
  · exact (eq_of_subset_of_card_le hs (hm _ (mem_filter.mpr ⟨hw.1,hw⟩))).symm.subset

/-- 若有任意一份可行的嵌套子表方案，则逐行取最小可行子表一定能走到底。 -/
theorem exists_least (rs : List (Request V)) {ts : List (Finset V)}
    (hp : P ⊆ Q) (h : plan Q rs ts) : ∃ us, least P rs us := by
  induction rs generalizing P Q ts with
  | nil => exact ⟨[],trivial⟩
  | cons r rs ih =>
    cases ts with
    | nil => exact False.elim h
    | cons T ts =>
      obtain ⟨ht,hs⟩ := h
      have ht' : ready P r T := ⟨ht.1,fun S hx => ht.2 S (hp hx)⟩
      obtain ⟨U,hu,hm⟩ := first ht'
      obtain ⟨us,h'⟩ := ih (monotone hp (hm _ ht')) hs
      exact ⟨U :: us,hu,hm,h'⟩

theorem compare (rs : List (Request V)) {ts us : List (Finset V)}
    (hp : P ⊆ Q) (h : least P rs ts) (h' : plan Q rs us) :
    List.Forall₂ (· ⊆ ·) ts us := by
  induction rs generalizing P Q ts us with
  | nil =>
    cases ts <;> cases us <;> simp_all [least,plan]
  | cons r rs ih =>
    cases ts with
    | nil => exact False.elim h
    | cons T ts =>
      cases us with
      | nil => exact False.elim h'
      | cons U us =>
        obtain ⟨_,hm,hs⟩ := h
        obtain ⟨hu,hv⟩ := h'
        have he := hm U ⟨hu.1,fun S hx => hu.2 S (hp hx)⟩
        exact .cons he (ih (monotone hp he) hs hv)

/-- 删除规则可以看申请行和此前所有选项。 -/
def ways (E : Request V → List (Finset V) → Finset V) (S : Finset V)
    (past : List (Finset V)) : List (Request V) → List (Finset V) → ℕ
  | [], [] => 1
  | r :: rs, T :: ts => ∑ X ∈ ((T \ S) \ E r past).powersetCard r.demand,
      ways E (S ∪ X) (X :: past) rs ts
  | _, _ => 0

theorem count (E : Request V → List (Finset V) → Finset V) (d : Request V → ℕ)
    (he : ∀ r hist, (E r hist).card ≤ d r)
    (S : Finset V) (hist : List (Finset V)) (rs : List (Request V)) {ts : List (Finset V)}
    (h : plan P rs ts) (hs : S ∈ P) :
    (rs.map fun u => (u.demand + u.spare - d u).choose u.demand).prod ≤ ways E S hist rs ts := by
  induction rs generalizing P S hist ts with
  | nil => cases ts <;> simp_all [plan,ways]
  | cons r rs ih =>
    cases ts with
    | nil => exact False.elim h
    | cons T ts =>
      obtain ⟨hr,ht⟩ := h
      have hk : r.demand + r.spare - d r ≤ ((T \ S) \ E r hist).card := by
        have h1 := hr.2 _ hs
        have h2 := he r hist
        have h3 := le_card_sdiff (E r hist) (T \ S)
        omega
      have hn := Nat.choose_le_choose r.demand hk
      rw [← card_powersetCard] at hn
      rw [List.map_cons,List.prod_cons,ways]
      refine (Nat.mul_le_mul_right _ hn).trans ?_
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro X hx
      refine ih _ _ ht ⟨S,hs,X,?_,rfl⟩
      obtain ⟨hx,hc⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨hx.trans sdiff_subset,hc⟩

theorem survives (E : Request V → List (Finset V) → Finset V)
    (he : ∀ r hist, (E r hist).card ≤ r.spare)
    (S : Finset V) (hist : List (Finset V)) (rs : List (Request V)) {ts : List (Finset V)}
    (h : plan P rs ts) (hs : S ∈ P) : 0 < ways E S hist rs ts := by
  apply lt_of_lt_of_le _ (count E Request.spare he S hist rs h hs)
  simp

end WindowDeletionTrichotomyReserveChain
