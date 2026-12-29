import Mathlib

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.TrialityThickLevelFamilyFraming : (by
  classical
  exact
    let I := Fin 3
    let V := Fin 4 → ℤ
    let C := fun x : V =>
      (![2*x 0-x 1-x 2-x 3,2*x 1-x 0,2*x 2-x 0,2*x 3-x 0] : V)
    let high := fun x : V => (∀ i, 0 ≤ x i) ∧ 2 ≤ (∑ i, x i) ∧
      (∑ i, x i * C x i) = 2
    let a := fun i : I => (![1,if i = 0 then 1 else 0,
      if i = 1 then 1 else 0,if i = 2 then 1 else 0] : V)
    let c := (![1,1,1,1] : V)
    let d := (![2,1,1,1] : V)
    let b := fun i => d - a i
    let N := fun R : Type => (I → R) × (I → R) × R × R
    let mul := fun (R : Type) [CommRing R] (x y : N R) =>
      ((x.1+y.1, x.2.1+y.2.1, x.2.2.1+y.2.2.1,
        x.2.2.2+y.2.2.2+∑ i, x.1 i*y.2.1 i) : N R)
    let map := fun (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : N R) =>
      ((fun i => f (x.1 i), fun i => f (x.2.1 i), f x.2.2.1, f x.2.2.2) : N S)
    let act := fun (R : Type) (σ : Equiv.Perm I) (x : N R) =>
      ((x.1 ∘ σ, x.2.1 ∘ σ, x.2.2.1, x.2.2.2) : N R)
    (∀ i, C ![5,3,3,3] i = 1) ∧
    (∀ x : V, (high x ↔ x = c ∨ x = d ∨ ∃ i, x = a i ∨ x = b i)) ∧
    (∀ x y : V, (high x → high y →
      (high (x+y) ↔ ∃ i, (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i)))) ∧
    ∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
      (f : R →+* T) (g : S →+* T),
      (∀ z : T, ∃ r s, f r - g s = z) →
      ∃ (L : N T → N R) (U : N T → N S),
        (∀ x, map R T f (L x) = mul T x (map S T g (U x))) ∧
        (∀ σ x, L (act T σ x) = act R σ (L x) ∧ U (act T σ x) = act S σ (U x)) ∧
        (∀ (G J K H : Type) [Group G] [Group J] [Group K] [Group H]
          (e : G →* J) (r : G →* K) (s : J →* H) (i : K →* H)
          (A : Subgroup H) (n : N T → K),
          (∀ z, s (e z) = i (r z)) →
          n 0 = 1 → (∀ x y, n (mul T x y) = n x * n y) →
          (∀ x, i (n x) ∈ A) →
          ∀ l : List G, (∀ z ∈ l, ∃ x, r z = n x) →
            ∃ (z : G) (x : N T),
              z = l.prod ∧ e z = (l.map e).prod ∧ r z = n x ∧
              n (map R T f (L x)) = r z * n (map S T g (U x)) ∧
              i (n (map R T f (L x))) = s (e z) * i (n (map S T g (U x))) ∧
              i (n (map R T f (L x))) ∈ A ∧ i (n (map S T g (U x))) ∈ A)) := by
  classical
  intro I V C high a c d b N mul map act
  have classif (x : V) : high x ↔ x = c ∨ x = d ∨ ∃ i, x = a i ∨ x = b i := by
    constructor
    · rintro ⟨hp,hs,hq⟩
      simp only [Fin.sum_univ_four] at hs hq
      norm_num [C] at hq
      have e : x 0 ^ 2 + (2 * x 1 - x 0)^2 + (2 * x 2 - x 0)^2 +
          (2 * x 3 - x 0)^2 = 4 := by linarith
      have h0 := hp 0
      have h1 := hp 1
      have h2 := hp 2
      have h3 := hp 3
      have s1 := sq_nonneg (2*x 1 - x 0)
      have s2 := sq_nonneg (2*x 2 - x 0)
      have s3 := sq_nonneg (2*x 3 - x 0)
      have hi : x 0 ≤ 2 := by nlinarith
      have lo : 1 ≤ x 0 := by
        by_contra! h
        rw [show x 0 = 0 by omega] at hs hq
        have aux (t : ℤ) : t ≤ t^2 := by
          rcases le_or_gt t 0 with h|h <;> nlinarith
        nlinarith [aux (x 1),aux (x 2),aux (x 3)]
      have box (z : ℤ) (hz : x 0 ^ 2 + (2*z-x 0)^2 ≤ 4) :
          z ≤ 1 ∧ (x 0 = 2 → z = 1) := by
        have q : (2*z-x 0)^2 ≤ 3 := by nlinarith
        have u : -1 ≤ 2*z-x 0 ∧ 2*z-x 0 ≤ 1 := by constructor <;> nlinarith
        omega
      have b1 := box (x 1) (by linarith)
      have b2 := box (x 2) (by linarith)
      have b3 := box (x 3) (by linarith)
      norm_num [funext_iff,Fin.forall_fin_succ,Fin.exists_fin_succ,c,d,a,b,I,V]
      omega
    · rintro (rfl|rfl|⟨i,rfl|rfl⟩)
      · decide
      · decide
      · fin_cases i <;> decide
      · fin_cases i <;> decide
  refine ⟨?_,classif,?_,?_⟩
  · intro i
    fin_cases i <;> decide
  · intro x y hx hy
    rcases (classif x).mp hx with rfl|rfl|⟨i,rfl|rfl⟩ <;>
      rcases (classif y).mp hy with rfl|rfl|⟨j,rfl|rfl⟩
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals decide
  · intro R S T _ _ _ f g hs
    choose l u hu using hs
    let h (x : N T) := x.2.2.2 + ∑ j, x.1 j * g (u (x.2.1 j))
    let lift (A : Type) (v : T → A) (x : N T) : N A :=
      (v ∘ x.1,v ∘ x.2.1,v x.2.2.1,v (h x))
    let L := lift R l
    let U := lift S u
    have eq (x : N T) : map R T f (L x) = mul T x (map S T g (U x)) := by
      have e (z : T) : f (l z) = z + g (u z) := sub_eq_iff_eq_add.mp (hu z)
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext j; exact e _
      · funext j; exact e _
      · exact e _
      · change f (l (h x)) = x.2.2.2 + g (u (h x)) + ∑ j, x.1 j * g (u (x.2.1 j))
        rw [e]
        unfold h
        abel
    refine ⟨L,U,eq,?_,?_⟩
    · intro σ x
      have he : h (act T σ x) = h x := by
        unfold h
        exact congrArg (x.2.2.2 + ·) (Equiv.sum_comp σ
          (fun i => (x.1 i * g (u (x.2.1 i)))))
      dsimp only [L,U,lift]
      rw [he]
      exact ⟨rfl,rfl⟩
    · intro G J K H _ _ _ _ e r s i A n comm h0 hm ha z hz
      have aux (w : List G) (hw : ∀ t ∈ w, ∃ x, r t = n x) : ∃ x, r w.prod = n x := by
        induction w with
        | nil => exact ⟨0,by simp [h0]⟩
        | cons t w ih =>
          obtain ⟨x,hx⟩ := hw t (by simp)
          obtain ⟨y,hy⟩ := ih (fun a h => hw a (List.mem_cons_of_mem _ h))
          exact ⟨mul T x y,by rw [List.prod_cons,map_mul,hx,hy,hm]⟩
      obtain ⟨x,hx⟩ := aux z hz
      have hh : n (map R T f (L x)) = r z.prod * n (map S T g (U x)) := by
        rw [eq,hm,hx]
      exact ⟨z.prod,x,rfl,map_list_prod _ _,hx,hh,by rw [hh,map_mul,comm],ha _,ha _⟩
