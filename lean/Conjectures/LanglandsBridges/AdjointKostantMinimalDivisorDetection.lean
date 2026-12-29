import Mathlib

set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.AdjointKostantMinimalDivisorDetection : (by
  classical
  exact
    ∀ (X O I P J G : Type*) [Group G] [Fintype O] [Fintype I] [TopologicalSpace X]
      (g r u : ℕ) (d : X → O → ℕ) (w : O → ℕ)
      (π : P → I → O) (S : Set X) (dim : Set X → ℤ)
      (box : ℕ → Finset (O → ℕ)),
      let L := I → ℕ
      let N : ℤ := ((g : ℤ)-1) * (r + 2*(u : ℤ))
      let wt := fun t : O → ℕ => ∑ o, w o * t o
      let row := fun t : O → ℕ => {x : X | d x = t}
      let dist := fun (p : P) (l : L) (o : O) =>
        ∑ i : I, if π p i = o then l i else 0
      let small := fun m => {x : X | wt (d x) ≤ m}
      2 ≤ g → (∀ o, 0 < w o) → (∀ p, Function.Surjective (π p)) →
      (∀ m t, ((∀ o, t o ≤ m) → t ∈ box m)) →
      IsClosed S → S.Nonempty → (∀ m, IsOpen (small m)) →
      (∀ (U : Set X), (IsOpen U → (S ∩ U).Nonempty → dim (S ∩ U) = N)) →
      (∀ (T : Finset (O → ℕ)) (Z : (O → ℕ) → Set X),
        ((∀ t ∈ T, dim (Z t) < N) → dim (⋃ t ∈ T, Z t) < N)) →
      (∀ t, IsIrreducible (row t)) →
      (∀ t, dim (row t) = (∑ o, (t o : ℤ)) + 2*((g : ℤ)-1)*((u : ℤ)-(r : ℤ))
        + 3*((g : ℤ)-1)*r - (∑ o, (t o : ℤ))) →
      (∀ t (B : Set X), (IsIrreducible (row t) → IsClosed B → ¬ row t ⊆ B →
        dim (B ∩ row t) < dim (row t))) →
      ∀ (Y : P → L → Type*) (can : ∀ p l, Y p l)
        (src : ∀ p l, Y p l → X) (μ : ∀ p l, Y p l → L)
        (v : ∀ p l, Y p l → G) (intG : Subgroup G)
        (h : L → I → ℤ) (k : ℕ)
        (line : G → I → J → LaurentSeries ℂ) (head : I → J)
        (out : P → L → ℕ),
        let cost := fun p l => wt (dist p l)
        let reg := fun a : LaurentSeries ℂ => ∀ n : ℤ, (n < 0 → a.coeff n = 0)
        let mono := fun n : ℤ => (HahnSeries.single n (1 : ℂ) : LaurentSeries ℂ)
        let cand := fun p l => {y : Y p l | src p l y ∈ S}
        0 < k → Function.Injective h →
        (∀ p l, 2 * (∑ i, h l i) = (k : ℤ) * (cost p l : ℤ)) →
        (∀ x i, line x i (head i) = 1) →
        (∀ x, (x ∈ intG ↔ ∀ i j, reg (line x i j))) →
        (∀ p l, μ p l (can p l) = l) →
        (∀ p l y, d (src p l y) = dist p (μ p l y)) →
        (∀ p l y, (μ p l y = l → v p l y ∈ intG → y = can p l)) →
        (∀ p l y i j,
          reg (mono (h l i - h (μ p l y) i) * line (v p l y) i j)) →
        (∀ p l, ∀ F : Finset (Y p l), (cand p l ⊆ (F : Set (Y p l)) →
          ∃ (z : Y p l → ℕ) (A : Finset ℕ) (m e : ℕ → ℕ),
            out p l = (∑ y ∈ F, z y) ∧
            (A.Nonempty ↔ src p l (can p l) ∈ S) ∧
            (∀ i ∈ A, 0 < m i ∧ 0 < e i) ∧
            z (can p l) = ∑ i ∈ A, m i * e i)) →
        ∃ t : O → ℕ, (∃ x ∈ S, d x = t) ∧
          (∀ x ∈ S, wt t ≤ wt (d x)) ∧ row t ⊆ S ∧
          ∀ p : P, (∃ l, dist p l = t ∧ 0 < out p l) ∧
            ∀ l, (dist p l = t → cand p l = {can p l} ∧ 0 < out p l)) := by
  classical
  intro X O I P J G _ _ _ _ g r u d w π S dim box L N wt row dist small hg hw onto
    enoughBox closed ne op pure un ir dimr drop Y can src μ v intG h k line head out cost reg mono cand
    hk hin sum headOne integral fixed degree uniq pole trace
  have ex : ∃ m, ∃ x ∈ S, wt (d x) = m := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨_,x,hx,rfl⟩
  let m := Nat.find ex
  obtain ⟨x₀,s₀,h₀⟩ : ∃ x ∈ S, wt (d x) = m := Nat.find_spec ex
  have least (x) (hx : x ∈ S) : m ≤ wt (d x) := Nat.find_min' ex ⟨x,hx,rfl⟩
  let T := (box m).filter (fun t => wt t = m)
  have cover : (⋃ t ∈ T, S ∩ row t) = S ∩ small m := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hT,hs,hd⟩ := Set.mem_iUnion.mp ht
      change d x = t at hd
      exact ⟨hs, show wt (d x) ≤ m from hd.symm ▸ (Finset.mem_filter.mp hT).2.le⟩
    · rintro ⟨hs,hx⟩
      change wt (d x) ≤ m at hx
      have mem : d x ∈ box m := by
        apply enoughBox
        intro o
        have hmul := Nat.le_mul_of_pos_left (d x o) (hw o)
        have hsum : w o * d x o ≤ wt (d x) := Finset.single_le_sum
          (f := fun i => w i * d x i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
        exact hmul.trans (hsum.trans hx)
      exact Set.mem_iUnion.mpr ⟨d x,Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨mem,le_antisymm hx (least x hs)⟩,hs,rfl⟩⟩
  have full : ∃ t ∈ T, row t ⊆ S := by
    by_contra! bad
    have hh := un T (fun t => S ∩ row t) (by
      intro t ht
      have hlt := drop t S (ir t) closed (bad t ht)
      have he : dim (row t) = N := by rw [dimr]; dsimp [N]; ring
      exact hlt.trans_eq he)
    rw [cover, pure _ (op m) ⟨x₀,s₀,h₀.le⟩] at hh
    exact lt_irrefl _ hh
  obtain ⟨t,ht,sub⟩ := full
  obtain ⟨x,hx⟩ := (ir t).nonempty
  have eq : wt t = m := (Finset.mem_filter.mp ht).2
  refine ⟨t,⟨x,sub hx,hx⟩,fun y hy => eq.trans_le (least y hy),sub,?_⟩
  intro p
  have main (l : L) (hl : dist p l = t) :
      cand p l = {can p l} ∧ 0 < out p l := by
    have hcan : src p l (can p l) ∈ S := by
      apply sub
      change d _ = t
      rw [degree,fixed,hl]
    have hset : cand p l = {can p l} := by
      ext y
      constructor
      · intro hy
        change src p l y ∈ S at hy
        have hcost : cost p l ≤ cost p (μ p l y) := by
          have hh := least _ hy
          rw [degree] at hh
          dsimp only [cost]
          rw [hl,eq]
          exact hh
        have hlower (i : I) : h (μ p l y) i ≤ h l i := by
          have hp := pole p l y i (head i)
          rw [headOne,mul_one] at hp
          by_contra! hb
          have hz := hp _ (sub_neg.mpr hb)
          simpa [mono] using hz
        have hsum : (∑ i, h l i) ≤ (∑ i, h (μ p l y) i) := by
          have hh := mul_le_mul_of_nonneg_left (show (cost p l : ℤ) ≤ (cost p (μ p l y) : ℤ)
            by exact_mod_cast hcost) (Int.natCast_nonneg k)
          rw [← sum, ← sum] at hh
          omega
        have he : μ p l y = l := by
          apply hin
          funext i
          by_contra hn
          exact (not_lt_of_ge hsum) (Finset.sum_lt_sum (fun j _ => hlower j)
            ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hlower i) hn⟩)
        apply uniq p l y he
        apply (integral _).mpr
        intro i j
        have hp := pole p l y i j
        rw [he,sub_self] at hp
        simpa [mono] using hp
      · rintro rfl
        exact hcan
    refine ⟨hset,?_⟩
    obtain ⟨z,A,b,e,ho,hne,pos,hz⟩ := trace p l {can p l} (by simpa [hset])
    rw [ho,Finset.sum_singleton,hz]
    exact Finset.sum_pos (fun i hi => Nat.mul_pos (pos i hi).1 (pos i hi).2) (hne.mpr hcan)
  refine ⟨?_,main⟩
  choose f hf using onto p
  let l : L := fun i => if i = f (π p i) then t (π p i) else 0
  have hl : dist p l = t := by
    funext o
    dsimp only [dist]
    rw [Finset.sum_eq_single (f o)]
    · simp [hf,l]
    · intro i _ hne
      by_cases hi : π p i = o
      · simp [l,hi,hne]
      · simp [hi]
    · simp
  exact ⟨l,hl,(main l hl).2⟩
