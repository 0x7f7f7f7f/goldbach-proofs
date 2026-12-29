import Mathlib

namespace ZephyrCobble

-- The first factor stores pairs of coordinates, the other three store singletons.
private abbrev Blocks (P S : Type) :=
  (((Fin 16 → P) × (Fin 21 → S)) × (Fin 14 → S)) × (Fin 17 → S)

private abbrev Word := Blocks (ZMod 7 × ZMod 7) (ZMod 7)
private abbrev Messages := Blocks (Fin 10) (Fin 3)
private abbrev Bits := Blocks (Fin 2 × Fin 2) (Fin 2)

private theorem card_blocks (P S : Type) [Fintype P] [Fintype S] :
    Fintype.card (Blocks P S) = Fintype.card P ^ 16 * Fintype.card S ^ 52 := by
  simp only [Blocks, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]

private abbrev Near (x y : ZMod 7) := y - x ∈ ({0, 1, 6} : Finset (ZMod 7))

private def Close (a b : Word) : Prop :=
  (((∀ i, Near (a.1.1.1 i).1 (b.1.1.1 i).1 ∧ Near (a.1.1.1 i).2 (b.1.1.1 i).2) ∧
    (∀ j, Near (a.1.1.2 j) (b.1.1.2 j))) ∧ (∀ k, Near (a.1.2 k) (b.1.2 k))) ∧
    (∀ l, Near (a.2 l) (b.2 l))

private def Separated (K : Finset Word) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ Close a b

-- The ten points from the heptagon square, checked here for the ZMod difference test.
private def pair : Fin 10 → ZMod 7 × ZMod 7 :=
  ![(0,0), (0,2), (1,4), (2,0), (2,2), (3,4), (4,1), (4,6), (5,3), (6,5)]

private def single : Fin 3 → ZMod 7 := ![0,2,4]

private theorem pair_unique : ∀ i j : Fin 10,
    Near (pair i).1 (pair j).1 ∧ Near (pair i).2 (pair j).2 → i = j := by
  decide +kernel

private theorem single_unique : ∀ i j : Fin 3, Near (single i) (single j) → i = j := by
  decide +kernel

private def bit : Fin 2 → ZMod 7 := ![0,1]

private theorem bit_inj : Function.Injective bit := by
  decide +kernel

private theorem overlap (x y : ZMod 7) (u v : Fin 2) (h : x + bit u = y + bit v) :
    Near x y := by
  have he : y - x = bit u - bit v := by
    rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  have hd : ∀ i j : Fin 2, bit i - bit j ∈ ({0, 1, 6} : Finset (ZMod 7)) := by
    decide +kernel
  unfold Near
  rw [he]
  exact hd u v

private def encode (x : Messages) : Word :=
  (((fun i => pair (x.1.1.1 i), fun j => single (x.1.1.2 j)),
    fun k => single (x.1.2 k)), fun l => single (x.2 l))

-- Confusable codewords necessarily have the same message in every block.
private theorem decode (x y : Messages) (h : Close (encode x) (encode y)) : x = y := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · exact funext fun i => pair_unique _ _ (h.1.1.1 i)
  · exact funext fun j => single_unique _ _ (h.1.1.2 j)
  · exact funext fun k => single_unique _ _ (h.1.2 k)
  · exact funext fun l => single_unique _ _ (h.2 l)

private theorem encode_inj : Function.Injective encode := by
  intro x y h
  apply decode
  rw [h]
  simp [Close, Near]

-- Prove separation abstractly, without reducing the finite set of all messages.
private theorem image_separated {I W : Type} [Fintype I] [DecidableEq W]
    (f : I → W) (R : W → W → Prop) (recover : ∀ x y, R (f x) (f y) → x = y) :
    ∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f, a ≠ b → ¬ R a b := by
  intro a ha b hb hab h
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  exact hab (congrArg f (recover x y h))

private theorem lower : ∃ K : Finset Word,
    64610818892266732989322410000000000000000 ≤ K.card ∧ Separated K := by
  classical
  refine ⟨Finset.univ.image encode, ?_, image_separated encode Close decode⟩
  rw [Finset.card_image_of_injective _ encode_inj, Finset.card_univ, card_blocks]
  norm_num

-- Translate by the full binary cube, retaining the same coordinate grouping.
private def offset (u : Bits) : Word :=
  (((fun i => (bit (u.1.1.1 i).1, bit (u.1.1.1 i).2), fun j => bit (u.1.1.2 j)),
    fun k => bit (u.1.2 k)), fun l => bit (u.2 l))

private theorem offset_inj : Function.Injective offset := by
  intro u v h
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · funext i
    exact Prod.ext (bit_inj (congrArg (fun w : Word => (w.1.1.1 i).1) h))
      (bit_inj (congrArg (fun w : Word => (w.1.1.1 i).2) h))
  · exact funext fun j => bit_inj (congrArg (fun w : Word => w.1.1.2 j) h)
  · exact funext fun k => bit_inj (congrArg (fun w : Word => w.1.2 k) h)
  · exact funext fun l => bit_inj (congrArg (fun w : Word => w.2 l) h)

private theorem meet (a b : Word) (u v : Bits) (h : a + offset u = b + offset v) :
    Close a b := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    exact ⟨overlap _ _ (u.1.1.1 i).1 (v.1.1.1 i).1
        (congrArg (fun w : Word => (w.1.1.1 i).1) h),
      overlap _ _ (u.1.1.1 i).2 (v.1.1.1 i).2
        (congrArg (fun w : Word => (w.1.1.1 i).2) h)⟩
  · exact fun j => overlap _ _ (u.1.1.2 j) (v.1.1.2 j)
      (congrArg (fun w : Word => w.1.1.2 j) h)
  · exact fun k => overlap _ _ (u.1.2 k) (v.1.2 k) (congrArg (fun w : Word => w.1.2 k) h)
  · exact fun l => overlap _ _ (u.2 l) (v.2 l) (congrArg (fun w : Word => w.2 l) h)

private theorem upper (K : Finset Word) (hK : Separated K) :
    K.card ≤ 5031711420462137479808924431151257688835392171 := by
  let pack : ↥K × Bits → Word := fun p => p.1.val + offset p.2
  have hi : Function.Injective pack := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    change a.val + offset u = b.val + offset v at h
    have hab : a = b := by
      apply Subtype.ext
      by_contra hn
      exact hK _ a.property _ b.property hn (meet _ _ u v h)
    subst b
    exact Prod.ext rfl (offset_inj (add_left_cancel h))
  have hc : K.card * Fintype.card Bits ≤ Fintype.card Word := by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective pack hi
  have hb : Fintype.card Bits = 2 ^ 84 := by
    rw [card_blocks, Fintype.card_prod]
    norm_num
  have hw : Fintype.card Word = 7 ^ 84 := by
    rw [card_blocks, Fintype.card_prod, ZMod.card]
    norm_num
  rw [hb, hw] at hc
  calc
    K.card ≤ 7 ^ 84 / 2 ^ 84 := (Nat.le_div_iff_mul_le (by positivity)).mpr hc
    _ = 5031711420462137479808924431151257688835392171 := by norm_num

end ZephyrCobble

theorem Conjectures.ZeroErrorCodes.ZephyrCobbleCertificate : ((∃ K : Finset ((((Fin 16 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 14 → ZMod 7)) × (Fin 17 → ZMod 7)), 64610818892266732989322410000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((∀ i : Fin 16, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 14, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 17, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset ((((Fin 16 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 14 → ZMod 7)) × (Fin 17 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((∀ i : Fin 16, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 14, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 17, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 5031711420462137479808924431151257688835392171) ∧ 3 ^ 84 < 64610818892266732989322410000000000000000 ∧ 64610818892266732989322410000000000000000 ≤ 5031711420462137479808924431151257688835392171) := by
  exact ⟨ZephyrCobble.lower, ZephyrCobble.upper, by norm_num, by norm_num⟩
