import Mathlib.Tactic

section
open Finset
noncomputable section
namespace MenuLoss

variable {V L : Type} [Fintype V] [DecidableEq V]
variable (A : Finset L) (T : L → Finset V) (f : ℕ)
variable (H : Finset V) (w : V → ℕ)

def bounded := ∀ x, (A.filter fun i => x ∈ T i).card ≤ f

def charge (i : L) := ∑ x ∈ T i, w x

def hit (i : L) := (T i ∩ H).Nonempty

instance (i : L) : Decidable (hit T H i) := by unfold hit; infer_instance

theorem total (hf : bounded A T f) : (∑ i ∈ A, charge T w i) ≤ f * ∑ x, w x := by
  calc
    _ = ∑ i ∈ A, ∑ x, if x ∈ T i then w x else 0 := by
      simp [sum_ite_mem,charge]
    _ = ∑ x, (A.filter fun i => x ∈ T i).card * w x := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,smul_eq_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun x _ => Nat.mul_le_mul_right _ (hf x))

omit [Fintype V] in
theorem collisions (hf : bounded A T f) : (A.filter (hit T H)).card ≤ f * H.card := by
  classical
  have hs : A.filter (hit T H) ⊆ H.biUnion (fun x => A.filter fun i => x ∈ T i) := by
    intro i hi
    obtain ⟨ha,x,hx⟩ := mem_filter.mp hi
    obtain ⟨ht,hh⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,hh,mem_filter.mpr ⟨ha,ht⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => hf x

def reject (c : ℕ) (i : L) := hit T H i ∨ c < charge T w i

instance (c : ℕ) (i : L) : Decidable (reject T H w c i) := by unfold reject; infer_instance

omit [Fintype V] in
theorem paid {b : ℕ} (hb : ∀ x ∈ H, b ≤ w x) {i : L} (hi : hit T H i) :
    b ≤ charge T w i := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨ht,hh⟩ := mem_inter.mp hx
  exact (hb x hh).trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) ht)

theorem loss {b c : ℕ} (hf : bounded A T f) (hb : ∀ x ∈ H, b ≤ w x) :
    (A.filter (reject T H w c)).card ≤
      (f * (∑ x, w x) + (c + 1 - b) * (f * H.card)) / (c + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    _ ≤ (∑ i ∈ A, charge T w i) + (c + 1 - b) * (A.filter (hit T H)).card := by
      rw [card_filter,card_filter,sum_mul,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases hi : hit T H i
      · have hh := paid T H w hb hi
        have hr : reject T H w c i := Or.inl hi
        simp only [hr,hi,↓reduceIte,one_mul,mul_one]
        omega
      · simp only [reject,hi,false_or,↓reduceIte,mul_zero,add_zero]
        split <;> simp
        omega
    _ ≤ _ := Nat.add_le_add (total A T f w hf) (Nat.mul_le_mul_left _ (collisions A T f H hf))

end MenuLoss
end
end

section
open Finset MenuLoss
noncomputable section
namespace DoublePacking

variable {V L : Type} [Fintype V] [DecidableEq V]

structure Row (V L : Type) [DecidableEq V] where
  options : Finset L
  uses : L → Finset V
  size : ℕ
  freq : ℕ
  cap : ℕ
  small : ∀ i ∈ options, (uses i).card ≤ size
  sparse : bounded options uses freq

variable (R : Row V L) (u : V → ℕ) (s d : ℕ)

def hot := univ.filter fun x => u x = 2

def state := (∀ x, u x ≤ 2) ∧ (∑ x, u x) ≤ s ∧ (hot u).card ≤ d

def bump (i : L) (x : V) := u x + if x ∈ R.uses i then 1 else 0

def bad (i : L) := hit R.uses (hot u) i ∨ (R.cap < R.size ∧ R.cap < charge R.uses u i)

instance (i : L) : Decidable (bad R u i) := by unfold bad; infer_instance

def fee :=
  if R.size ≤ R.cap then R.freq * d
  else (R.freq * s + (R.cap-1) * (R.freq * d)) / (R.cap+1)

def bound := min ((s + R.size) / 2) (d + R.cap)

omit [DecidableEq V] in
theorem twice : (hot u).card * 2 ≤ ∑ x, u x := by
  rw [hot,card_filter,sum_mul]
  apply sum_le_sum
  intro x _
  split <;> omega

theorem update {i : L} (hi : i ∈ R.options) (h : state u s d) (ha : ¬bad R u i) :
    state (bump R u i) (s + R.size) (bound R s d) := by
  obtain ⟨hh,hs,hd⟩ := h
  have hs' : (∑ x, bump R u i x) ≤ s + R.size := by
    unfold bump
    rw [sum_add_distrib,sum_boole]
    simpa using Nat.add_le_add hs (R.small i hi)
  have hu (x : V) (hx : x ∈ R.uses i) : u x < 2 := by
    have hp : u x ≠ 2 := fun he => ha (Or.inl ⟨x,mem_inter.mpr
      ⟨hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩)
    exact lt_of_le_of_ne (hh x) hp
  refine ⟨?_,hs',le_min ((Nat.le_div_iff_mul_le (by decide)).mpr
    ((twice _).trans hs')) ?_⟩
  · intro x
    unfold bump
    split
    · next hx => exact hu x hx
    · exact (Nat.add_zero _).le.trans (hh x)
  have hc : charge R.uses u i ≤ R.cap := by
    by_cases ht : R.cap < R.size
    · exact le_of_not_gt fun he => ha (Or.inr ⟨ht,he⟩)
    · have h1 := sum_le_card_nsmul (R.uses i) u 1 (fun x hx => Nat.le_of_lt_succ (hu x hx))
      simp only [smul_eq_mul,mul_one] at h1
      exact h1.trans ((R.small i hi).trans (le_of_not_gt ht))
  refine le_trans ?_ (Nat.add_le_add hd hc)
  rw [hot,hot,card_filter,card_filter,charge,← univ_inter (R.uses i),← sum_ite_mem,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [bump]
  split_ifs <;> omega

theorem estimate (h : state u s d) :
    (R.options.filter (bad R u)).card ≤ fee R s d := by
  have hh : ∀ x ∈ hot u, 2 ≤ u x := fun x hx => (mem_filter.mp hx).2.ge
  have hc := Nat.mul_le_mul_left R.freq h.2.2
  rw [fee]
  split
  · next ht =>
    refine le_trans (card_le_card ?_) ((collisions _ _ _ (hot u) R.sparse).trans hc)
    intro i hi
    obtain ⟨hi',hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',hb.resolve_right (fun ha => (not_lt_of_ge ht) ha.1)⟩
  · refine le_trans (card_le_card ?_) ((loss _ _ _ _ _ (c := R.cap) R.sparse hh).trans ?_)
    · intro i hi
      obtain ⟨hi',hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi',hb.imp_right And.right⟩
    · rw [show R.cap + 1 - 2 = R.cap - 1 by omega]
      exact Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ h.2.1)
        (Nat.mul_le_mul_left _ hc))

def ways : List (Row V L) → (V → ℕ) → ℕ
  | [], _ => 1
  | R :: rest, v =>
    ∑ i ∈ R.options, if ∀ x, bump R v i x ≤ 2 then ways rest (bump R v i) else 0

def lower : List (Row V L) → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | R :: rest, a, b =>
    (R.options.card - fee R a b) * lower rest (a + R.size) (bound R a b)

theorem count (rs : List (Row V L)) (h : state u s d) : lower rs s d ≤ ways rs u := by
  induction rs generalizing u s d with
  | nil => simp [lower,ways]
  | cons U rest ih =>
    let good := U.options.filter fun i => ¬bad U u i
    have hn : U.options.card - fee U s d ≤ good.card := by
      have hx := card_filter_add_card_filter_not (s := U.options) (bad U u)
      have hy := estimate U u s d h
      unfold good
      omega
    rw [lower,ways]
    refine (Nat.mul_le_mul_right _ hn).trans ?_
    rw [← smul_eq_mul,← sum_const]
    apply le_trans (b := ∑ i ∈ good, if ∀ x, bump U u i x ≤ 2 then ways rest (bump U u i) else 0)
    · refine sum_le_sum fun i hi => ?_
      obtain ⟨hi',ha⟩ := mem_filter.mp hi
      have ht := update U u s d hi' h ha
      rw [ite_eq_left ht.1]
      exact ih _ _ _ ht
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem initial (rs : List (Row V L)) : lower rs 0 0 ≤ ways rs (fun _ => 0) := by
  apply count
  simp [state,hot]

end DoublePacking
end
end

theorem Conjectures.Goldbach.CapacityTwoMenus :
  (by
  classical
  exact ∀ (V L I : Type) [Fintype V] [DecidableEq V] (A : I → Finset L)
    (T : I → L → Finset V) (k f c : I → ℕ) (rows : List I),
    (∀ j, ∀ i ∈ A j, (T j i).card ≤ k j) →
    (∀ j x, ((A j).filter fun i => x ∈ T j i).card ≤ f j) →
    let inc := fun j (u : V → ℕ) i x => u x + if x ∈ T j i then 1 else 0
    let cost := fun j (s d : ℕ) => if k j ≤ c j then f j * d
      else (f j * s + (c j - 1) * (f j * d)) / (c j + 1)
    let cnt := rows.foldr (fun j (h : (V → ℕ) → ℕ) u =>
      ∑ i ∈ A j, if ∀ x, inc j u i x ≤ 2 then h (inc j u i) else 0) (fun _ => 1)
    let floor := rows.foldr (fun j (h : ℕ → ℕ → ℕ) s d =>
      ((A j).card - cost j s d) * h (s + k j) (min ((s + k j)/2) (d + c j))) (fun _ _ => 1)
    floor 0 0 ≤ cnt (fun _ => 0)) := by
  classical
  intro V L I _ _ A T k f c rows small sparse inc cost cnt floor
  let R : I → DoublePacking.Row V L := fun j => ⟨A j,T j,k j,f j,c j,small j,sparse j⟩
  have hc (rs : List I) : (rs.foldr (fun j (h : (V → ℕ) → ℕ) u =>
      ∑ i ∈ A j, if ∀ x, inc j u i x ≤ 2 then h (inc j u i) else 0) (fun _ => 1)) =
      DoublePacking.ways (rs.map R) := by
    induction rs with
    | nil => funext u; rfl
    | cons j rs ih =>
      rw [List.foldr_cons, ih, List.map_cons]
      funext u
      rw [DoublePacking.ways]
      rfl
  have hf (rs : List I) : (rs.foldr (fun j (h : ℕ → ℕ → ℕ) s d =>
      ((A j).card - cost j s d) * h (s + k j) (min ((s + k j)/2) (d + c j))) (fun _ _ => 1)) =
      DoublePacking.lower (rs.map R) := by
    induction rs with
    | nil => funext s d; rfl
    | cons j rs ih =>
      rw [List.foldr_cons, ih, List.map_cons]
      funext s d
      rw [DoublePacking.lower]
      rfl
  dsimp only [floor,cnt]
  rw [hc,hf]
  exact DoublePacking.initial _
