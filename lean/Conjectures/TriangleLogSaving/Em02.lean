import Mathlib

private theorem degSum {E V : Type} [DecidableEq V] (F : Finset E) (r : E → V) (A : Finset V) :
    (∑ x ∈ A, (F.filter fun e => r e = x).card) = (F.filter fun e => r e ∈ A).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private theorem cutBound {E V : Type} [DecidableEq V] (F : Finset E) (r c : E → V)
    (a b : V → ℕ) (X : Finset E) (hx : X ⊆ F)
    (hr : ∀ x, (X.filter fun e => r e = x).card ≤ a x)
    (hc : ∀ y, (X.filter fun e => c e = y).card ≤ b y) (A B : Finset V) :
    X.card ≤ (∑ x ∈ A, a x) + (∑ y ∈ B, b y) +
      (F.filter fun e => r e ∉ A ∧ c e ∉ B).card := by
  have ha := Finset.sum_le_sum (s := A) (fun i _ => hr i)
  have hb := Finset.sum_le_sum (s := B) (fun i _ => hc i)
  rw [degSum] at ha hb
  have hu := Finset.card_le_card (Finset.filter_subset_filter (fun e => r e ∉ A ∧ c e ∉ B) hx)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add ha hb) hu)
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  rw [show X.card = ∑ _ ∈ X, 1 from by simp]
  exact Finset.sum_le_sum fun i _ => by
    by_cases hi : r i ∈ A <;> by_cases hj : c i ∈ B <;> simp [hi,hj]



private theorem capBound {E V D : Type} [DecidableEq V] [DecidableEq D]
    (F : Finset E) (r c : E → V) (a b : V → ℕ) (d : E → D) (k : ℕ) :
    let ok := fun X : Finset E => X ⊆ F ∧ (∀ x, (X.filter fun e => r e = x).card ≤ a x) ∧
      (∀ y, (X.filter fun e => c e = y).card ≤ b y)
    let cap := fun X => ok X ∧ ∀ z, (X.filter fun e => d e = z).card ≤ k
    ∃ X, cap X ∧ (∀ U, cap U → U.card ≤ X.card) ∧
      ∃ C : Finset D, ∀ Y, ok Y → (∀ e ∈ Y, d e ∉ C) → k * C.card + Y.card ≤ 3 * X.card := by
  classical
  intro ok cap
  have hn : (F.powerset.filter cap).Nonempty := ⟨∅, by simp [cap,ok]⟩
  obtain ⟨X,hx,hm⟩ := Finset.exists_max_image _ Finset.card hn
  have hc := (Finset.mem_filter.mp hx).2
  have hmax (U) (hu : cap U) := hm U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu.1.1,hu⟩)
  let sat := fun {W : Type} [DecidableEq W] (p : E → W) (u : W → ℕ) =>
    (F.image p).filter fun w => (X.filter fun e => p e = w).card = u w
  let A := sat r a
  let B := sat c b
  let C := sat d (fun _ => k)
  have count {W : Type} [DecidableEq W] (p : E → W) (u : W → ℕ) :
      (∑ x ∈ sat p u, u x) = (X.filter fun e => p e ∈ sat p u).card := by
    rw [← degSum]
    exact Finset.sum_congr rfl fun x h => (Finset.mem_filter.mp h).2.symm
  have hC : k * C.card ≤ X.card := by
    have h := (count d (fun _ => k)).trans_le (Finset.card_filter_le _ _)
    simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm, C] using h
  refine ⟨X,hc,hmax,C,fun Y hy hd => ?_⟩
  have hrest : Y.filter (fun e => r e ∉ A ∧ c e ∉ B) ⊆ X.filter (fun e => r e ∉ A) := by
    intro e he
    obtain ⟨hey,ha,hb⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_,ha⟩
    by_contra hne
    have step {W : Type} [DecidableEq W] (p : E → W) (u : W → ℕ)
        (hok : ∀ w, (X.filter fun f => p f = w).card ≤ u w) (hs : p e ∉ sat p u) (w : W) :
        ((insert e X).filter fun f => p f = w).card ≤ u w := by
      by_cases hw : p e = w
      · subst w
        have hn : (X.filter fun f => p f = p e).card ≠ u (p e) :=
          fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hy.1 hey),h⟩)
        simp only [Finset.filter_insert, ↓reduceIte, Finset.card_insert_of_notMem
          (show e ∉ X.filter (fun f => p f = p e) from fun h => hne (Finset.mem_filter.mp h).1)]
        exact Nat.lt_of_le_of_ne (hok _) hn
      simpa [Finset.filter_insert,hw] using hok w
    have hh : cap (insert e X) :=
      ⟨⟨Finset.insert_subset (hy.1 hey) hc.1.1,step r a hc.1.2.1 ha,
        step c b hc.1.2.2 hb⟩,step d _ hc.2 (hd e hey)⟩
    have hv := hmax _ hh
    rw [Finset.card_insert_of_notMem hne] at hv
    omega
  have hY := cutBound Y r c a b Y (Finset.Subset.refl _) hy.2.1 hy.2.2 A B
  unfold A B at *
  rw [count r a,count c b] at hY
  have h1 := Finset.card_le_card hrest
  have h2 := Finset.card_filter_add_card_filter_not (s := X) (fun e => r e ∈ sat r a)
  have h3 := Finset.card_filter_le X (fun e => c e ∈ sat c b)
  omega

theorem Conjectures.TriangleLogSaving.Em02 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
∀ H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))), (∀ e ∈ H, allowed e) →
let pp := pick H fun e => pos e.1.1 ∧ pos e.1.2
let pn := pick H fun e => pos e.1.1 ∧ neg e.1.2
let np := pick H fun e => neg e.1.1 ∧ pos e.1.2
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
let F := pp.filter fun e => 0 < dr pn (sr e) ∧ 0 < dc np (sc e)
let ok := fun X : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => X ⊆ F ∧ (∀ x, dr X x ≤ dr pn x) ∧ (∀ y, dc X y ≤ dc np y)
let colr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (sig e.1.1, sig e.1.2)
∀ k : ℕ, 1 ≤ k →
 let capped := fun X : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => ok X ∧ ∀ z, (X.filter fun e => colr e = z).card ≤ k
 ∃ X, capped X ∧ (∀ U, capped U → U.card ≤ X.card) ∧
 ∃ C : Finset (Finset ℕ × Finset ℕ), ∀ Y, ok Y → (∀ e ∈ Y, colr e ∉ C) → k * C.card + Y.card ≤ 3 * X.card) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed pick H _ pp pn np dr dc F ok colr k _ capped
  exact capBound F sr sc (dr pn) (dc np) colr k
