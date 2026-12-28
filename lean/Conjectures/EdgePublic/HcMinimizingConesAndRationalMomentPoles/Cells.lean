import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs

namespace ConeGF

namespace CellsAux

variable {r : ℕ} {ι : Type}

private theorem partition (P : Set (N r) → Prop)
    (fin : ∀ S, Set.Finite S → P S)
    (join : ∀ S T, Disjoint S T → P S → P T → P (S ∪ T))
    [Fintype ι] (S : Set (N r)) (g : N r → ι)
    (h : ∀ a, {n ∈ S | g n = a}.Nonempty → P {n ∈ S | g n = a}) : P S := by
  classical
  have aux (t : Finset ι) : P {n ∈ S | g n ∈ t} := by
    induction t using Finset.induction_on with
    | empty =>
      simpa using fin ∅ Set.finite_empty
    | @insert a t ha ih =>
      have e : {n ∈ S | g n ∈ insert a t} =
          {n ∈ S | g n = a} ∪ {n ∈ S | g n ∈ t} := by
        ext n
        simp [and_or_left]
      rw [e]
      apply join _ _ _ _ ih
      · exact Set.disjoint_left.mpr fun n hn hn' => ha (hn.2 ▸ hn'.2)
      · rcases Set.eq_empty_or_nonempty {n ∈ S | g n = a} with he | he
        · rw [he]
          exact fin _ Set.finite_empty
        exact h a he
  simpa using aux Finset.univ

private def region (f : ι → N r →+ ℤ) (W : Finset ι) (b : ι → ℤ) : Set (N r) :=
  {n | ∀ i, b i ≤ f i n ∧ (i ∉ W → f i n = b i)}

private theorem direction [Finite ι] (f : ι → N r →+ ℤ)
    (dom : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y)
    (W : Finset ι) (b : ι → ℤ) (p K : ℕ) (hp : 2 ≤ p)
    (hs : (region f W b).Infinite) :
    ∃ v : N r, v ≠ 0 ∧ (∀ i, p^K ∣ v i) ∧
      ∀ i, 0 ≤ f i v ∧ (i ∉ W → f i v = 0) := by
  let a := hs.natEmbedding _
  obtain ⟨j, k, hjk, he⟩ := wellQuasiOrdered_le
    (fun j i => (f i (a j).val - b i).toNat)
  let x := (a j).val
  let y := (a k).val
  have hx : x ∈ region f W b := (a j).property
  have hy : y ∈ region f W b := (a k).property
  have cmp (i : ι) : f i x ≤ f i y := by
    have hi : (f i x - b i).toNat ≤ (f i y - b i).toNat := he i
    have := (hx i).1
    have hyb := (hy i).1
    omega
  have hxy : y - x + x = y := tsub_add_cancel_of_le (dom x y cmp)
  refine ⟨p^K • (y - x), ?_, ?_, ?_⟩
  · intro hv
    have hz : y - x = 0 := by
      ext i
      have h := congrFun hv i
      rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_id, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    rw [hz, zero_add] at hxy
    exact hjk.ne (a.injective (Subtype.ext hxy))
  · intro i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_id]
    exact dvd_mul_right _ _
  intro i
  have hi : f i (y - x) + f i x = f i y := by rw [← map_add, hxy]
  rw [map_nsmul, nsmul_eq_mul]
  refine ⟨mul_nonneg (by positivity) (by have := cmp i; omega), ?_⟩
  intro hn
  have hz : f i (y - x) = 0 := by rw [(hx i).2 hn, (hy i).2 hn] at hi; omega
  rw [hz, mul_zero]

private theorem outside (f : ι → N r →+ ℤ)
    (dom : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y)
    (W : Finset ι) (b : ι → ℤ) (hb : ∀ i, 0 ≤ b i)
    (v : N r) (hv : ∀ i, 0 ≤ f i v ∧ (i ∉ W → f i v = 0))
    (n : N r) (hn : n ∈ region f W b \ ((fun m => m+v) '' region f W b)) :
    ∃ i, f i n < b i + f i v := by
  by_contra! h
  have hsub : n - v + v = n := tsub_add_cancel_of_le
    (dom v n fun i => by have := hb i; have hi := h i; omega)
  refine hn.2 ⟨n - v, ?_, hsub⟩
  intro i
  have hi : f i (n - v) + f i v = f i n := by rw [← map_add, hsub]
  have := h i
  refine ⟨by omega, fun hz => ?_⟩
  rw [(hv i).2 hz, (hn.1 i).2 hz] at hi
  omega

private def clip (f : ι → N r →+ ℤ) (b : ι → ℤ) (v n : N r) (i : ι) :
    Fin ((f i v).toNat + 1) :=
  ⟨min (f i v).toNat (f i n - b i).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem boundary [DecidableEq ι] (f : ι → N r →+ ℤ)
    (dom : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y)
    (W : Finset ι) (b : ι → ℤ) (hb : ∀ i, 0 ≤ b i)
    (v : N r) (hv : ∀ i, 0 ≤ f i v ∧ (i ∉ W → f i v = 0))
    (t : ∀ i, Fin ((f i v).toNat + 1))
    (ht : {n ∈ region f W b \ ((fun m => m+v) '' region f W b) |
      clip f b v n = t}.Nonempty) :
    ∃ W' : Finset ι, W' ⊂ W ∧ ∃ b' : ι → ℤ, (∀ i, 0 ≤ b' i) ∧
      {n ∈ region f W b \ ((fun m => m+v) '' region f W b) |
        clip f b v n = t} = region f W' b' := by
  let W' := W.filter fun i => (t i).val = (f i v).toNat
  let b' := fun i => b i + ((t i).val : ℤ)
  obtain ⟨x, hx, htx⟩ := ht
  obtain ⟨j, hj⟩ := outside f dom W b hb v hv x hx
  have hjlo := (hx.1 j).1
  have hjW : j ∈ W := by
    by_contra h
    have := (hv j).2 h
    omega
  have hjt : (t j).val < (f j v).toNat := by
    rw [← htx]
    change min _ _ < _
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hjs : j ∉ W' := fun h => hjt.ne (Finset.mem_filter.mp h).2
  refine ⟨W', (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨j, hjW, hjs⟩, b', fun i => add_nonneg (hb i) (by positivity), ?_⟩
  ext n
  constructor
  · rintro ⟨⟨hn, _⟩, ht'⟩ i
    have he : min (f i v).toNat (f i n - b i).toNat = (t i).val :=
      congrArg Fin.val (congrFun ht' i)
    have hlo := (hn i).1
    dsimp only [b']
    refine ⟨by omega, fun h => ?_⟩
    by_cases hi : i ∈ W
    · have hne : (t i).val ≠ (f i v).toNat := fun h' => h (Finset.mem_filter.mpr ⟨hi,h'⟩)
      omega
    have := (hn i).2 hi
    omega
  · intro hn
    have data (i : ι) : b i + ((t i).val : ℤ) ≤ f i n ∧
        (i ∉ W' → f i n = b i + ((t i).val : ℤ)) := hn i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      have := (data i).1
      refine ⟨by omega, fun hi => ?_⟩
      have he := (data i).2 (fun h => hi (Finset.mem_filter.mp h).1)
      have hz := (hv i).2 hi
      have ht' := (t i).isLt
      omega
    · rintro ⟨m, hm, rfl⟩
      have h := (data j).2 hjs
      rw [map_add] at h
      have := (hm j).1
      omega
    · funext i
      apply Fin.ext
      change min (f i v).toNat (f i n - b i).toNat = (t i).val
      have ht' := (t i).isLt
      by_cases h : i ∈ W'
      · have he : (t i).val = (f i v).toNat := (Finset.mem_filter.mp h).2
        have := (data i).1
        omega
      have := (data i).2 h
      omega

private theorem regions [Fintype ι] (f : ι → N r →+ ℤ)
    (dom : ∀ x y, (∀ i, f i x ≤ f i y) → x ≤ y)
    (p K : ℕ) (hp : 2 ≤ p) (P : Set (N r) → Prop)
    (fin : ∀ S, Set.Finite S → P S)
    (join : ∀ S T, Disjoint S T → P S → P T → P (S ∪ T))
    (step : ∀ (S : Set (N r)) (v : N r), S.Nonempty → v ≠ 0 → (∀ n ∈ S, dirOK p K n v) →
      (∀ n ∈ S, n+v ∈ S) → P (S \ ((fun n => n+v) '' S)) → P S)
    (W : Finset ι) (b : ι → ℤ) (hb : ∀ i, 0 ≤ b i)
    (ok : ∀ n ∈ region f W b, ∀ v : N r, (∀ i, p^K ∣ v i) →
      (∀ i, 0 ≤ f i v) → dirOK p K n v) : P (region f W b) := by
  classical
  induction W using Finset.strongInductionOn generalizing b with
  | _ W ih =>
    by_cases h : (region f W b).Finite
    · exact fin _ h
    obtain ⟨v, hv, hd, hvf⟩ := direction f dom W b p K hp h
    apply step _ v (Set.Infinite.nonempty h) hv
      (fun n hn => ok n hn v hd fun i => (hvf i).1)
    · intro n hn i
      rw [map_add]
      refine ⟨le_add_of_le_of_nonneg (hn i).1 (hvf i).1, fun hi => ?_⟩
      rw [(hn i).2 hi, (hvf i).2 hi, add_zero]
    apply partition P fin join _ (clip f b v)
    intro t ht
    obtain ⟨W', hw', b', hb', eq⟩ := boundary f dom W b hb v hvf t ht
    rw [eq]
    apply ih W' hw' b' hb'
    intro n hn
    rw [← eq] at hn
    exact ok n hn.1.1

private def coord (i : Fin r) : N r →+ ℤ where
  toFun n := n i
  map_zero' := by simp
  map_add' := by intros; simp

private abbrev Tests (r K : ℕ) :=
  Fin r ⊕ ((Fin r × Fin K) × (Fin r × Fin K))

private def test (p K : ℕ) : Tests r K → N r →+ ℤ
  | .inl i => -coord i
  | .inr (i,j) => p^i.2.val • coord j.1 - p^j.2.val • coord i.1

private theorem cmp_test (p K : ℕ) (hp : 2 ≤ p) (n : N r)
    (i j : Fin r × Fin K) :
    0 ≤ test p K (.inr (i,j)) n ↔ B p K (X n) i ≤ B p K (X n) j := by
  simp only [test, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, nsmul_eq_mul,
    coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_nonneg, B, X]
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (n i.1 : ℝ),
    mul_comm (n j.1 : ℝ)]
  norm_cast

private def oriented (p K : ℕ) (c : Tests r K → Bool) :
    Fin r ⊕ Tests r K → N r →+ ℤ
  | .inl i => coord i
  | .inr i => if c i then test p K i else -test p K i

private def lower {K : ℕ} (c : Tests r K → Bool) : Fin r ⊕ Tests r K → ℤ
  | .inl _ => 0
  | .inr i => if c i then 0 else 1

private theorem classify (p K : ℕ) (c : Tests r K → Bool) (n : N r) :
    (fun i => decide (0 ≤ test p K i n)) = c ↔
      n ∈ region (oriented p K c) Finset.univ (lower c) := by
  constructor
  · intro h i
    refine ⟨?_, by simp⟩
    cases i with
    | inl i => exact Int.natCast_nonneg _
    | inr i =>
      have he := congrFun h i
      cases hi : c i <;> simp [hi] at he <;> simp [lower, oriented, hi] <;> omega
  intro h
  funext i
  have h' := (h (.inr i)).1
  cases hi : c i <;> simp [lower, oriented, hi] at h' <;> simp <;> omega

private theorem test_ok (p K : ℕ) (hp : 2 ≤ p) (c : Tests r K → Bool) (n : N r)
    (hn : n ∈ region (oriented p K c) Finset.univ (lower c))
    (v : N r) (hd : ∀ i, p^K ∣ v i)
    (hv : ∀ i, 0 ≤ oriented p K c i v) : dirOK p K n v := by
  have transfer (i : Tests r K) (h : 0 ≤ test p K i n) : 0 ≤ test p K i v := by
    have hc : c i = true := by rw [← (classify p K c n).mpr hn]; simp [h]
    simpa [oriented, hc] using hv (.inr i)
  refine ⟨?_, ?_, hd⟩
  · intro i hi
    have h := transfer (.inl i) (by simp [test, coord, hi])
    simpa [test, coord] using h
  intro i j h
  exact (cmp_test p K hp v i j).mp (transfer (.inr (i,j)) ((cmp_test p K hp n i j).mpr h))

end CellsAux

open CellsAux

theorem cells : ∀ (r p K : ℕ), 2 ≤ p → 0 < K → ∀ P : Set (N r) → Prop,
 (∀ S, Set.Finite S → P S) →
 (∀ S T, Disjoint S T → P S → P T → P (S ∪ T)) →
 (∀ (S : Set (N r)) (v : N r), S.Nonempty → v ≠ 0 → (∀ n ∈ S, dirOK p K n v) →
   (∀ n ∈ S, n+v ∈ S) → P (S \ ((fun n => n+v) '' S)) → P S) →
 P Set.univ := by
  classical
  intro r p K hp _ P fin join step
  apply partition P fin join _ (fun n (i : Tests r K) => decide (0 ≤ test p K i n))
  intro c _
  have he : {n : N r | n ∈ Set.univ ∧ (fun i => decide (0 ≤ test p K i n)) = c} =
      region (oriented p K c) Finset.univ (lower c) := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, classify p K c n]
  rw [he]
  apply regions _ _ p K hp P fin join step _ _ _ (test_ok p K hp c)
  · intro x y h i
    exact_mod_cast (show (x i : ℤ) ≤ y i from h (.inl i))
  · rintro (i | i)
    · exact le_rfl
    simp [lower]
    split <;> simp

end ConeGF
