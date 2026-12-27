import Conjectures.Goldbach.MixedSumGapPacking.RainbowPairs

/-!
把定向参数的选择定理还原为无序的真配对。自然数上的减法只在下标合法时转到整数。
两条应用分别对应研究台的间距婚配与指定和值的配对。
-/

open Finset MixedSumGapPackingReciprocalSelection
noncomputable section
namespace MixedSumGapPackingRainbowPairs

variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- 和值表的两个端点都能作参数。间距表只允许以起点作参数。 -/
def orient (s : Bool) (b : R) (A : Finset R) : Finset R :=
  if s then A ∪ A.image (fun x => b-x) else A

theorem orient_card {s : Bool} {b : R} {A : Finset R}
    (h : ∀ x ∈ A, x < mate s b x) :
    (orient s b A).card = if s then 2*A.card else A.card := by
  cases s
  · simp [orient]
  · have hd : Disjoint A (A.image (fun x => b-x)) := by
      rw [disjoint_left]
      intro x hx hmem
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hmem
      have h₁ := h y hy
      have h₂ := h _ hx
      simp only [mate, ↓reduceIte] at h₁ h₂
      linarith
    have hi : Function.Injective (fun x : R => b-x) := by
      intro x y hxy
      exact sub_right_inj.mp hxy
    simp only [orient, ↓reduceIte, card_union_of_disjoint hd, card_image_of_injective _ hi,
      two_mul]

omit [IsStrictOrderedRing R] in
theorem orient_back {s : Bool} {b x : R} {A : Finset R} (h : x ∈ orient s b A) :
    ∃ y ∈ A, pair s b y = pair s b x := by
  cases s
  · exact ⟨x, h, rfl⟩
  · simp only [orient, ↓reduceIte, mem_union, mem_image] at h
    rcases h with h | ⟨y, hy, rfl⟩
    · exact ⟨x, h, rfl⟩
    · refine ⟨y, hy, ?_⟩
      simp only [pair, mate, ↓reduceIte, sub_sub_cancel]
      exact Finset.pair_comm _ _

/-- 实际表长的局部门槛。和值行只需度数加一，间距行需两倍度数加一。 -/
theorem mixed_graph [Finite V] {E : Type} (edges : Finset E) (l r : E → V)
    (hne : ∀ e ∈ edges, l e ≠ r e) (s : V → Bool) (b : V → R) (A : V → Finset R)
    (h : ∀ i, ∀ x ∈ A i, x < mate (s i) (b i) x)
    (hs : ∀ i, let d := (∑ e ∈ edges, incidence (l e) (r e)) i
               (if s i then d else 2*d) < (A i).card) :
    ∃ x : V → R, (∀ i, x i ∈ A i) ∧ ∀ e ∈ edges,
      Disjoint (pair (s (l e)) (b (l e)) (x (l e))) (pair (s (r e)) (b (r e)) (x (r e))) := by
  obtain ⟨x, hx, he⟩ := on_graph edges l r hne s b (fun i => orient (s i) (b i) (A i))
    (fun i => by
      rw [orient_card (h i)]
      specialize hs i
      dsimp only at hs
      cases heq : s i <;> simp [heq] at hs ⊢ <;> omega)
  choose y hy heq using fun i => orient_back (hx i)
  refine ⟨y, hy, ?_⟩
  intro e hmem
  rw [heq, heq]
  exact he e hmem

/-- 允许重复和值、重复间距、混合请求及任意删减后的各自候选表。 -/
theorem mixed [Fintype V] (s : V → Bool) (b : V → R) (A : V → Finset R)
    (h : ∀ i, ∀ x ∈ A i, x < mate (s i) (b i) x)
    (hs : ∀ i, if s i then Fintype.card V ≤ (A i).card
               else 2 * (Fintype.card V - 1) < (A i).card) :
    ∃ x : V → R, (∀ i, x i ∈ A i) ∧ ∀ i j, i ≠ j →
      Disjoint (pair (s i) (b i) (x i)) (pair (s j) (b j) (x j)) := by
  obtain ⟨x, hx, he⟩ := complete s b (fun i => orient (s i) (b i) (A i))
    (fun i => by
      have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩)
      rw [orient_card (h i)]
      specialize hs i
      cases heq : s i <;> simp [heq] at hs ⊢ <;> omega)
  choose y hy heq using fun i => orient_back (hx i)
  refine ⟨y, hy, ?_⟩
  intro i j hij
  rw [heq, heq]
  exact he i j hij

/-- 每张表只写小端点。 -/
theorem sum_lists [Fintype V] (b : V → R) (A : V → Finset R)
    (h : ∀ i, ∀ x ∈ A i, x < b i-x) (hs : ∀ i, Fintype.card V ≤ (A i).card) :
    ∃ x : V → R, (∀ i, x i ∈ A i) ∧ ∀ i j, i ≠ j →
      Disjoint ({x i, b i-x i} : Finset R) {x j, b j-x j} := by
  simpa only [pair, mate, ↓reduceIte] using
    (mixed (fun _ => true) b A h (by simpa using hs))

/-- 对任意指定间距表，起点可以来自完全不同的集合。 -/
theorem gap_lists [Fintype V] (b : V → R) (A : V → Finset R)
    (hs : ∀ i, 2 * (Fintype.card V - 1) < (A i).card) :
    ∃ x : V → R, (∀ i, x i ∈ A i) ∧ ∀ i j, i ≠ j →
      Disjoint ({x i, x i+b i} : Finset R) {x j, x j+b j} := by
  simpa only [pair, mate, Bool.false_eq_true, ↓reduceIte] using (complete (fun _ => false) b A hs)

private theorem nat_disjoint {x y z t : ℕ}
    (h : Disjoint ({(x : ℤ), (y : ℤ)} : Finset ℤ) {(z : ℤ), (t : ℤ)}) :
    Disjoint ({x, y} : Finset ℕ) {z, t} := by
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
    not_or] at h ⊢
  omega

/-- 间距婚配的自然数版本。应用到任意有限集合时，只要把候选表取成有该间距的起点。 -/
theorem gap_nat (H : Finset ℕ) (E : ℕ → Finset ℕ)
    (h : ∀ d ∈ H, 2 * H.card ≤ (E d).card + 1) :
    ∃ f : ℕ → ℕ, (∀ d ∈ H, f d ∈ E d) ∧
      ∀ d ∈ H, ∀ e ∈ H, d ≠ e → Disjoint ({f d, f d+d} : Finset ℕ) {f e, f e+e} := by
  let A : H → Finset ℤ := fun d => (E d).image Nat.cast
  obtain ⟨x, hx, he⟩ := gap_lists (fun d : H => (d.val : ℤ)) A (fun d => by
    have hn := h d d.property
    have hm : 0 < H.card := card_pos.mpr ⟨d, d.property⟩
    rw [Fintype.card_coe, show (A d).card = (E d).card from
        card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
    omega)
  choose y hy heq using fun i => mem_image.mp (hx i)
  let f := fun d => if hd : d ∈ H then y ⟨d,hd⟩ else 0
  refine ⟨f, fun d hd => by simpa [f, hd] using hy ⟨d,hd⟩, ?_⟩
  intro d hd e he' hne
  have hp := he ⟨d,hd⟩ ⟨e,he'⟩ (fun hh => hne (congrArg Subtype.val hh))
  apply nat_disjoint
  simpa only [f, dite_eq_left hd, dite_eq_left he', Nat.cast_add, heq] using hp

/-- 指定自然数和值的配对。只要求每表逐项合法，允许重复和值。 -/
theorem sum_nat [Fintype V] (b : V → ℕ) (A : V → Finset ℕ)
    (h : ∀ i, ∀ x ∈ A i, x < b i-x) (hs : ∀ i, Fintype.card V ≤ (A i).card) :
    ∃ x : V → ℕ, (∀ i, x i ∈ A i) ∧ ∀ i j, i ≠ j →
      Disjoint ({x i, b i-x i} : Finset ℕ) {x j, b j-x j} := by
  let B : V → Finset ℤ := fun i => (A i).image Nat.cast
  obtain ⟨x, hx, he⟩ := sum_lists (fun i => (b i : ℤ)) B (fun i u hu => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    have := h i v hv
    omega) (fun i => by
      rw [show (B i).card = (A i).card from
        card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
      exact hs i)
  choose y hy heq using fun i => mem_image.mp (hx i)
  have hle (i : V) : y i ≤ b i := by have := h i _ (hy i); omega
  refine ⟨y, hy, ?_⟩
  intro i j hij
  apply nat_disjoint
  rw [Nat.cast_sub (hle i), Nat.cast_sub (hle j), heq, heq]
  exact he i j hij

/-- 研究台同一组素数起点上的加强。规模与奇偶性无需额外限制。 -/
theorem reflected_prime_gaps (N : ℕ) :
    let G := (range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime)
    let E := fun d => G.filter (fun x => x+d ∈ G)
    ∀ H : Finset ℕ, (∀ d ∈ H, 0 < d ∧ 2 * H.card ≤ (E d).card + 1) →
    ∃ f : ℕ → ℕ, (∀ d ∈ H, f d ∈ E d) ∧
      ∀ d ∈ H, ∀ e ∈ H, d ≠ e → Disjoint ({f d, f d+d} : Finset ℕ) {f e, f e+e} := by
  intro G E H h
  exact gap_nat H E fun d hd => (h d hd).2

/-- 只用逐行表示数的有限引理，不需要关于真素数分布的假设。 -/
theorem prime_sums [Fintype V] (b : V → ℕ) :
    let good := fun i => (range (b i+1)).filter (fun p =>
      p.Prime ∧ (b i-p).Prime ∧ p < b i-p)
    (∀ i, Fintype.card V ≤ (good i).card) →
    ∃ f : V → ℕ × ℕ,
      (∀ i, (f i).1.Prime ∧ (f i).2.Prime ∧ (f i).1 < (f i).2 ∧ (f i).1 + (f i).2 = b i) ∧
      ∀ i j, i ≠ j → Disjoint ({(f i).1,(f i).2} : Finset ℕ) {(f j).1,(f j).2} := by
  intro good hs
  obtain ⟨x,hx,he⟩ := sum_nat b good (fun _ _ hp => (mem_filter.mp hp).2.2.2) hs
  refine ⟨fun i => (x i, b i-x i), ?_, he⟩
  intro i
  obtain ⟨hp,hq,hlt⟩ := (mem_filter.mp (hx i)).2
  exact ⟨hp,hq,hlt,by dsimp only; omega⟩

end MixedSumGapPackingRainbowPairs
