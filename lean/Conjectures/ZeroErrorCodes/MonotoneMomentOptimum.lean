import Mathlib.Tactic

namespace PartitionCuts.Orthogonal

open Finset

noncomputable section

variable {I V J : Type} [Fintype J]

def dot (a b : J → ℝ) : ℝ := ∑ q, a q * b q

lemma dot_swap (a b : J → ℝ) : dot a b = dot b a := by
  simp [dot, mul_comm]

lemma dot_minus (a b c : J → ℝ) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_linear (T : Finset I) (w : I → J → ℝ) (c : I → ℝ) (a : J → ℝ) :
    dot (fun q => ∑ i ∈ T, c i * w i q) a = ∑ i ∈ T, c i * dot (w i) a := by
  simp only [dot, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma energy (T : Finset I) (h : J → ℝ) (w : I → J → ℝ) (c : I → ℝ)
    (hh : dot h h = 1) :
    (∑ i ∈ T, c i * dot (w i) h)^2 ≤
      ∑ i ∈ T, ∑ j ∈ T, c i * c j * dot (w i) (w j) := by
  let y := fun q => ∑ i ∈ T, c i * w i q
  have e : (dot y h)^2 ≤ dot y y := by
    have hpos : 0 ≤ ∑ q, (y q - dot y h * h q)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ (dot y h)^2 + ∑ q, (y q - dot y h * h q)^2 := le_add_of_nonneg_right hpos
      _ = dot y y := by
        have hsum (t : ℝ) : ∑ q, (y q - t * h q)^2 =
            dot y y - 2 * t * dot y h + t^2 * dot h h := by
          unfold dot
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun q _ => by ring
        rw [hsum, hh]
        ring
  have a : dot y h = ∑ i ∈ T, c i * dot (w i) h := dot_linear T w c h
  rw [← a]
  refine e.trans_eq ?_
  change dot (fun q => ∑ i ∈ T, c i * w i q) y = _
  rw [dot_linear]
  apply sum_congr rfl
  intro i _
  rw [dot_swap, show dot y (w i) = _ from dot_linear T w c (w i), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [dot_swap (w j), mul_assoc]

variable [Fintype V]

def tensor (u : V → J → ℝ) (x : V → J) : ℝ := ∏ v, u v (x v)

theorem factor [DecidableEq V] (u w : V → J → ℝ) :
    dot (tensor u) (tensor w) = ∏ v, dot (u v) (w v) := by
  unfold dot tensor
  rw [Fintype.prod_sum (fun v q => u v q * w v q)]
  simp only [prod_mul_distrib]

theorem product_energy (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ)
    (c : I → ℝ) (hh : ∀ v, dot (h v) (h v) = 1) :
    (∑ i ∈ T, c i * ∏ v, dot (u i v) (h v))^2 ≤
      ∑ i ∈ T, ∑ j ∈ T, c i * c j * ∏ v, dot (u i v) (u j v) := by
  classical
  have unit : dot (tensor h) (tensor h) = 1 := by simp [factor, hh]
  simpa only [factor] using energy T (tensor h) (fun i => tensor (u i)) c unit

theorem product_bound (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ)
    (hh : ∀ v, dot (h v) (h v) = 1)
    (hu : ∀ i ∈ T, ∀ v, dot (u i v) (u i v) = dot (u i v) (h v))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ v, dot (u i v) (u j v) = 0) :
    (∑ i ∈ T, ∏ v, dot (u i v) (h v)) ≤ 1 := by
  classical
  have e := product_energy T h u (fun _ => 1) hh
  simp only [one_mul] at e
  have diag (i) (hi : i ∈ T) :
      ∑ j ∈ T, ∏ v, dot (u i v) (u j v) = ∏ v, dot (u i v) (h v) := by
    rw [sum_eq_single_of_mem i hi]
    · exact prod_congr rfl (fun v _ => hu i hi v)
    · intro j hj hji
      obtain ⟨v,hv⟩ := sep i hi j hj (Ne.symm hji)
      exact prod_eq_zero (mem_univ v) hv
  rw [sum_congr rfl diag] at e
  nlinarith

section Branches

variable [DecidableEq V]

def piece (h u : V → J → ℝ) (E : Finset V) (v : V) : J → ℝ :=
  if v ∈ E then h v - u v else u v

def mass (p : V → ℝ) (E : Finset V) : ℝ :=
  ∏ v, if v ∈ E then 1 - p v else p v

omit [Fintype V] in
lemma piece_dot (h u : V → J → ℝ) (E : Finset V) (v : V)
    (hu : dot (u v) (u v) = dot (u v) (h v)) :
    dot (piece h u E v) (piece h u E v) = dot (piece h u E v) (h v) := by
  by_cases hv : v ∈ E
  · simp only [piece, ite_eq_left hv]
    have hz : dot (h v - u v) (u v) = 0 := by
      rw [dot_minus, dot_swap (h v), hu, sub_self]
    have right (w : J → ℝ) : dot w (h v - u v) = dot w (h v) - dot w (u v) := by
      simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [right, hz, sub_zero]
  · simpa only [piece, ite_eq_right hv] using hu

lemma piece_mass (h u : V → J → ℝ) (E : Finset V)
    (hh : ∀ v, dot (h v) (h v) = 1) :
    (∏ v, dot (piece h u E v) (h v)) = mass (fun v => dot (u v) (h v)) E := by
  apply prod_congr rfl
  intro v _
  by_cases hv : v ∈ E <;> simp [piece, hv, dot_minus, hh]

omit [Fintype V] in
lemma piece_separate (h u : V → J → ℝ) (E F : Finset V) (hne : E ≠ F)
    (hu : ∀ v, dot (u v) (u v) = dot (u v) (h v)) :
    ∃ v, dot (piece h u E v) (piece h u F v) = 0 := by
  have aux (D G : Finset V) (n : ¬D ⊆ G) :
      ∃ v, dot (piece h u D v) (piece h u G v) = 0 := by
    obtain ⟨v,hd,hg⟩ := not_subset.mp n
    refine ⟨v, ?_⟩
    simp only [piece, ite_eq_left hd, ite_eq_right hg, dot_minus, hu, dot_swap (h v), sub_self]
  by_cases hef : E ⊆ F
  · obtain ⟨v,hv⟩ := aux F E (fun hfe => hne (Subset.antisymm hef hfe))
    exact ⟨v, (dot_swap _ _).trans hv⟩
  exact aux E F hef

theorem error_families (T : Finset I) (h : V → J → ℝ) (u : I → V → J → ℝ)
    (A : I → Finset (Finset V)) (hh : ∀ v, dot (h v) (h v) = 1)
    (hu : ∀ i ∈ T, ∀ v, dot (u i v) (u i v) = dot (u i v) (h v))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ E ∈ A i, ∀ F ∈ A j,
      ∃ v, v ∉ E ∧ v ∉ F ∧ dot (u i v) (u j v) = 0) :
    (∑ i ∈ T, ∑ E ∈ A i, mass (fun v => dot (u i v) (h v)) E) ≤ 1 := by
  let w := fun x : Σ _i : I, Finset V => piece h (u x.1) x.2
  have b : ∀ x ∈ T.sigma A, ∀ v, dot (w x v) (w x v) = dot (w x v) (h v) := by
    intro x hx v
    exact piece_dot h (u x.1) x.2 v (hu x.1 (mem_sigma.mp hx).1 v)
  have c : ∀ x ∈ T.sigma A, ∀ y ∈ T.sigma A, x ≠ y → ∃ v, dot (w x v) (w y v) = 0 := by
    rintro ⟨i,E⟩ hi ⟨j,F⟩ hj hne
    obtain ⟨hit,he⟩ := mem_sigma.mp hi
    obtain ⟨hjt,hf⟩ := mem_sigma.mp hj
    by_cases hij : i = j
    · subst j
      exact piece_separate h (u i) E F (fun heq => hne (by rw [heq])) (hu i hit)
    obtain ⟨v,ve,vf,vz⟩ := sep i hit j hjt hij E he F hf
    exact ⟨v, by simpa only [w, piece, ite_eq_right ve, ite_eq_right vf] using vz⟩
  have result := product_bound (T.sigma A) h w hh b c
  rw [sum_sigma] at result
  simpa only [w, piece_mass h _ _ hh] using result

end Branches
end
end PartitionCuts.Orthogonal

namespace PartitionCuts.Rule

open Finset Orthogonal
noncomputable section
variable {X Y V I J : Type}

def Gram (w : X → X → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (u : X → J → ℝ), ∀ x y, w x y = dot (u x) (u y)

lemma gram_vectors [Fintype J] (u : X → J → ℝ) :
    Gram (fun x y => dot (u x) (u y)) := ⟨J, inferInstance, u, fun _ _ => rfl⟩

lemma gram_const (a : ℝ) (ha : 0 ≤ a) : Gram (fun _ _ : X => a) := by
  refine ⟨Unit, inferInstance, fun _ _ => Real.sqrt a, fun x y => ?_⟩
  simp [dot, ← sq, Real.sq_sqrt ha]

lemma Gram.pull {w : X → X → ℝ} (h : Gram w) (g : Y → X) :
    Gram (fun x y => w (g x) (g y)) := by
  obtain ⟨J, inst, u, hu⟩ := h
  exact ⟨J, inst, fun x => u (g x), fun x y => hu _ _⟩

lemma Gram.plus {w z : X → X → ℝ} (h : Gram w) (hz : Gram z) :
    Gram (fun x y => w x y + z x y) := by
  obtain ⟨J, inst, u, hu⟩ := h
  obtain ⟨K, ins, v, hv⟩ := hz
  refine ⟨J ⊕ K, inferInstance, fun x => Sum.elim (u x) (v x), ?_⟩
  intro x y
  dsimp only
  rw [hu, hv]
  simp [dot, Fintype.sum_sum_type]

lemma Gram.scale {w : X → X → ℝ} (h : Gram w) {a : ℝ} (ha : 0 ≤ a) :
    Gram (fun x y => a * w x y) := by
  obtain ⟨J, inst, u, hu⟩ := h
  refine ⟨J, inst, fun x j => Real.sqrt a * u x j, ?_⟩
  intro x y
  dsimp only
  rw [hu]
  unfold dot
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt ha]

lemma Gram.hadamard {w z : X → X → ℝ} (h : Gram w) (hz : Gram z) :
    Gram (fun x y => w x y * z x y) := by
  obtain ⟨J, inst, u, hu⟩ := h
  obtain ⟨K, ins, v, hv⟩ := hz
  refine ⟨J × K, inferInstance, fun x a => u x a.1 * v x a.2, ?_⟩
  intro x y
  dsimp only
  rw [hu, hv]
  unfold dot
  rw [sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma gram_prod (s : Finset V) (w : V → X → X → ℝ) (h : ∀ v, Gram (w v)) :
    Gram (fun x y => ∏ v ∈ s, w v x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (gram_const (X := X) 1 zero_le_one)
  | @insert v s hv ih => simpa only [prod_insert hv] using (h v).hadamard ih

lemma gram_sum (s : Finset I) (w : I → X → X → ℝ) (h : ∀ i, Gram (w i)) :
    Gram (fun x y => ∑ i ∈ s, w i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (gram_const (X := X) 0 le_rfl)
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).plus ih

lemma Gram.total [Fintype X] {w : X → X → ℝ} (h : Gram w) :
    0 ≤ ∑ x, ∑ y, w x y := by
  obtain ⟨J, inst, u, hu⟩ := h
  simp_rw [hu, dot]
  have swap (x : X) : ∑ y, ∑ j, u x j * u y j = ∑ j, ∑ y, u x j * u y j := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_nonneg
  intro j _
  rw [← sum_mul_sum, ← sq]
  exact sq_nonneg _

theorem Gram.pair [Fintype X] {w z : X → X → ℝ} (h : Gram w) (hz : Gram z) :
    0 ≤ ∑ x, ∑ y, w x y * z x y := (h.hadamard hz).total

end
end PartitionCuts.Rule

namespace PartitionCuts.Rule

open Finset
noncomputable section

variable {V X : Type}

def Increases (F : (V → Bool) → Prop) : Prop :=
  ∀ a b, (∀ v, a v = true → b v = true) → F a → F b

def GoodSign (positive : Bool) (x : ℝ) : Prop := positive = true → 0 ≤ x

structure Feasible [Fintype X] (positive : Bool) (allowed : X → X → Prop)
    (W : X → X → ℝ) : Prop where
  gram : Gram W
  trace : (∑ x, W x x) = 1
  zero : ∀ x y, x ≠ y → ¬allowed x y → W x y = 0
  sign : ∀ x y, GoodSign positive (W x y)

def mix (t z : ℝ) (b : Bool) : ℝ :=
  if b then (1-z)/(1-t) else (z-t)/(1-t)

def coord (t : ℝ) (a b : Bool) : ℝ :=
  if a && b then t else 1

lemma mix_one (t : ℝ) : mix t 1 true = 0 := by simp [mix]

lemma mix_end (t : ℝ) : mix t t false = 0 := by simp [mix]

lemma mix_sum (t z : ℝ) (ht : t < 1) : ∑ b, mix t z b = 1 := by
  have ne : 1-t ≠ 0 := sub_ne_zero.mpr ht.ne'
  rw [Fintype.sum_bool]
  simp [mix]
  field_simp
  ring

lemma mix_moment (t z : ℝ) (ht : t < 1) (a : Bool) :
    ∑ b, mix t z b * coord t a b = if a then z else 1 := by
  have ne : 1-t ≠ 0 := sub_ne_zero.mpr ht.ne'
  cases a <;> rw [Fintype.sum_bool] <;> simp [mix, coord] <;> field_simp <;> ring

lemma mix_nn {t z : ℝ} (ht : t < 1) (l : t ≤ z) (r : z ≤ 1) (b : Bool) :
    0 ≤ mix t z b := by
  cases b
  · exact div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr ht.le)
  · exact div_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ht.le)

variable [Fintype V] [DecidableEq V]

def moment (t : V → ℝ) (a b : V → Bool) : ℝ := ∏ v, coord (t v) (a v) (b v)

def mixture (t z : V → ℝ) (b : V → Bool) : ℝ := ∏ v, mix (t v) (z v) (b v)

structure Table (positive : Bool) (t : V → ℝ) (F : (V → Bool) → Prop)
    (p : (V → Bool) → ℝ) : Prop where
  unit : p (fun _ => false) = 1
  zero : ∀ b, b ≠ (fun _ => false) → ¬F b → p b = 0
  sign : ∀ b, GoodSign positive (p b)
  moments : ∀ a, 0 ≤ ∑ b, p b * moment t a b

lemma mixture_sum (t z : V → ℝ) (ht : ∀ v, t v < 1) :
    (∑ b, mixture t z b) = 1 := by
  unfold mixture
  rw [← Fintype.prod_sum (fun v b => mix (t v) (z v) b)]
  exact prod_eq_one fun v _ => mix_sum _ _ (ht v)

lemma mixture_moment (t z : V → ℝ) (ht : ∀ v, t v < 1) (a : V → Bool) :
    ∑ b, mixture t z b * moment t a b = ∏ v, if a v then z v else 1 := by
  simp only [mixture, moment, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v b => mix (t v) (z v) b * coord (t v) (a v) b)]
  exact prod_congr rfl fun v _ => mix_moment _ _ (ht v) _

structure Test (positive : Bool) (t : V → ℝ) (D : X → X → V → Bool)
    (z : X → X → V → ℝ) : Prop where
  lt : ∀ v, t v < 1
  diag : ∀ x v, z x x v = 1
  edge : ∀ x y v, D x y v = true → z x y v = t v
  bound : positive = true → ∀ x y v, t v ≤ z x y v ∧ z x y v ≤ 1
  gram : ∀ v, Gram (fun x y => z x y v)

variable [Fintype X]

def compress (t : V → ℝ) (z : X → X → V → ℝ) (W : X → X → ℝ) (b : V → Bool) : ℝ :=
  ∑ x, ∑ y, W x y * mixture t (z x y) b

lemma compress_sum (t : V → ℝ) (z : X → X → V → ℝ) (W : X → X → ℝ)
    (ht : ∀ v, t v < 1) :
    ∑ b, compress t z W b = ∑ x, ∑ y, W x y := by
  unfold compress
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← mul_sum, mixture_sum t _ ht, mul_one]

variable {positive : Bool} {t : V → ℝ} {F : (V → Bool) → Prop}
variable {D : X → X → V → Bool} {z : X → X → V → ℝ} {W : X → X → ℝ}

omit [DecidableEq V] [Fintype X] in

lemma Test.keeps (hs : Test positive t D z) (x y : X) (b : V → Bool)
    (nz : mixture t (z x y) b ≠ 0) (v : V) (hv : D x y v = true) : b v = true := by
  cases h : b v with
  | true => rfl
  | false =>
    exfalso
    apply nz
    unfold mixture
    exact prod_eq_zero (mem_univ v) (by rw [h, hs.edge _ _ _ hv, mix_end])

theorem down (hF : Increases F) (h0 : ¬F (fun _ => false))
    (hs : Test positive t D z) (hw : Feasible positive (fun x y => F (D x y)) W) :
    Table positive t F (compress t z W) := by
  have edge (x y : X) (b) (ne : x ≠ y) (bad : ¬F b) :
      W x y * mixture t (z x y) b = 0 := by
    by_cases nz : mixture t (z x y) b = 0
    · exact mul_eq_zero_of_right _ nz
    rw [hw.zero x y ne (fun h => bad (hF _ _ (hs.keeps x y b nz) h)), zero_mul]
  constructor
  · unfold compress
    refine Eq.trans ?_ hw.trace
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · have hh : mixture t (z x x) (fun _ => false) = 1 := by
        apply prod_eq_one
        intro v _
        simp [mix, hs.diag, sub_ne_zero.mpr (hs.lt v).ne']
      rw [hh, mul_one]
    · exact fun y _ ne => edge x y _ (Ne.symm ne) h0
  · intro b ne bad
    unfold compress
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    by_cases h : x = y
    · subst y
      obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
      have ht : b v = true := by simpa using hv
      have miss : mixture t (z x x) b = 0 := by
        unfold mixture
        exact prod_eq_zero (mem_univ v) (by rw [ht, hs.diag, mix_one])
      rw [miss, mul_zero]
    exact edge x y b h bad
  · intro b hp
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hw.sign x y hp) ?_
    exact prod_nonneg fun v _ =>
      mix_nn (hs.lt v) (hs.bound hp x y v).1 (hs.bound hp x y v).2 _
  · intro a
    let K := fun v x y => if a v then z x y v else (1 : ℝ)
    have hk (v : V) : Gram (K v) := by
      cases hv : a v
      · simpa [K,hv] using (gram_const (X := X) 1 zero_le_one)
      · simpa [K,hv] using hs.gram v
    have nonneg := hw.gram.pair (gram_prod univ K hk)
    refine le_of_le_of_eq nonneg ?_
    unfold compress
    simp only [sum_mul, mul_assoc]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← mul_sum, mixture_moment _ _ hs.lt]

end
end PartitionCuts.Rule

namespace PartitionCuts.Rule

open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

def difference (f : Finset V → ℝ) (s : Finset V) : ℝ :=
  f s - ∑ b ∈ (s.powerset.erase s).attach, difference f b.val
termination_by s.card
decreasing_by
  obtain ⟨ne,sub⟩ := mem_erase.mp b.property
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub, ne⟩)

theorem difference_sum (f : Finset V → ℝ) (s : Finset V) :
    ∑ b ∈ s.powerset, difference f b = f s := by
  have h : difference f s = f s - ∑ b ∈ s.powerset.erase s, difference f b := by
    rw [difference, sum_attach _ (difference f)]
  have mem : s ∈ s.powerset := mem_powerset.mpr (Subset.refl s)
  rw [sum_erase_eq_sub mem] at h
  linarith

lemma proper_sum_le (p : Finset V → ℝ) (s : Finset V) (hn : ∀ b, b ⊂ s → 0 ≤ p b) :
    ∑ b ∈ s.powerset.erase s, p b ≤ ∑ i ∈ s, ∑ b ∈ (s.erase i).powerset, p b := by
  let r := s.powerset.erase s
  have sub (b : Finset V) (hb : b ∈ r) : b ⊂ s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩
  calc
    _ ≤ ∑ b ∈ r, ∑ i ∈ s, if i ∉ b then p b else 0 := by
      apply sum_le_sum
      intro b hb
      obtain ⟨i, hi, hm⟩ := not_subset.mp (sub b hb).2
      have ht := single_le_sum (f := fun i => if i ∉ b then p b else 0)
        (fun j (_ : j ∈ s) => by split <;> [exact hn b (sub b hb); exact le_rfl]) hi
      simpa only [ite_eq_left hm] using ht
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      have e : r.filter (fun b => i ∉ b) = (s.erase i).powerset := by
        ext b
        simp only [r, mem_filter, mem_erase, mem_powerset, subset_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun he => h.2 (he.symm ▸ hi),h.1⟩,h.2⟩⟩
      rw [e]

theorem difference_nonneg_of_cover (p : Finset V → ℝ) (s : Finset V)
    (cover : ∀ a, a ⊆ s →
      (∑ i ∈ a, ∑ b ∈ (a.erase i).powerset, p b) ≤ ∑ b ∈ a.powerset, p b) :
    0 ≤ p s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have pos (b : Finset V) (h : b ⊂ s) : 0 ≤ p b :=
      ih b h fun a ha => cover a (Subset.trans ha h.1)
    have e := (proper_sum_le _ _ pos).trans (cover s (Subset.refl s))
    rw [sum_erase_eq_sub (mem_powerset.mpr (Subset.refl s))] at e
    linarith

def bulk (q : V → ℝ) (s : Finset V) : ℝ := ∏ i ∈ s, q i

omit [DecidableEq V] in
lemma bulk_mono {q : V → ℝ} (hq : ∀ i, 1 < q i) {s t : Finset V} (sub : s ⊆ t) :
    bulk q s ≤ bulk q t := by
  have pos (i : V) : 0 < q i := lt_trans zero_lt_one (hq i)
  classical
  unfold bulk
  rw [← prod_sdiff sub]
  exact le_mul_of_one_le_left (prod_nonneg fun i _ => (pos i).le)
    (by
      suffices hh : ∀ u : Finset V, 1 ≤ ∏ i ∈ u, q i from hh _
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | @insert i u hi ih =>
        rw [prod_insert hi]
        exact one_le_mul_of_one_le_of_one_le (hq i).le ih)

omit [DecidableEq V] in
lemma bulk_one {q : V → ℝ} (hq : ∀ i, 1 < q i) (s : Finset V) : 1 ≤ bulk q s :=
  by simpa [bulk] using bulk_mono hq (empty_subset s)

omit [DecidableEq V] in
lemma bulk_pos {q : V → ℝ} (hq : ∀ i, 1 < q i) (s : Finset V) : 0 < bulk q s :=
  lt_of_lt_of_le zero_lt_one (bulk_one hq s)

omit [DecidableEq V] in

lemma clip_step {x y c r : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hc : 0 ≤ c) (hr : 1 ≤ r) :
    (max c (r*x) - max c x) * y ≤ max c (r*(x*y)) - max c (x*y) := by
  rw [sub_mul, max_mul_of_nonneg _ _ (by linarith : 0 ≤ y),
    max_mul_of_nonneg _ _ (by linarith : 0 ≤ y), mul_assoc]
  have h1 : c ≤ c*y := le_mul_of_one_le_right hc hy
  have h2 : x*y ≤ r*(x*y) :=
    le_mul_of_one_le_left (mul_nonneg hx (by linarith)) hr
  rcases le_total (r*(x*y)) (c*y) with h|h
  · rw [max_eq_left h, max_eq_left (h2.trans h), sub_self]
    exact sub_nonneg.mpr (max_le_max le_rfl h2)
  · rw [max_eq_right h, max_eq_right (h1.trans h)]
    exact sub_le_sub_left (max_le_max h1 le_rfl) _

lemma clip_residual {q : V → ℝ} (hq : ∀ i, 1 < q i) {c : ℝ} (hc : 0 ≤ c)
    (r : ℝ) (hr : 1 ≤ r) (s : Finset V) (small : ∑ i ∈ s, (q i)⁻¹ ≤ 1)
    (p : Finset V → ℝ)
    (sums : ∀ a, a ⊆ s →
      ∑ b ∈ a.powerset, p b = max c (r * bulk q a) - max c (bulk q a)) :
    0 ≤ p s := by
  apply difference_nonneg_of_cover
  intro a ha
  have inv : (∑ i ∈ a, (q i)⁻¹) ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg ha
      (fun i _ _ => inv_nonneg.mpr (zero_le_one.trans (hq i).le))) small
  let gain (u : Finset V) := max c (r * bulk q u) - max c (bulk q u)
  have ng : 0 ≤ gain a := sub_nonneg.mpr (max_le_max le_rfl
      (le_mul_of_one_le_left (bulk_pos hq a).le hr))
  rw [sums a ha]
  calc
    _ ≤ ∑ i ∈ a, gain a * (q i)⁻¹ := by
      apply sum_le_sum
      intro i hi
      rw [sums _ (Subset.trans (erase_subset i a) ha), ← div_eq_mul_inv,
        le_div_iff₀ (zero_lt_one.trans (hq i))]
      have eq : bulk q (a.erase i) * q i = bulk q a := prod_erase_mul a q hi
      have h := clip_step (bulk_pos hq (a.erase i)).le (hq i).le hc hr
      rw [eq] at h
      exact h
    _ ≤ gain a := by rw [← mul_sum]; exact mul_le_of_le_one_right ng inv

def Affordable (q : V → ℝ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, ∑ j ∈ s.erase i, (q j)⁻¹ ≤ 1

theorem affordable_erase [Fintype V] {q : V → ℝ} (hq : ∀ i, 1 < q i)
    (v : V) (small : ∑ j ∈ univ.erase v, (q j)⁻¹ ≤ 1) : Affordable q := by
  intro s hs
  have go (i : V) (sub : s.erase i ⊆ univ.erase v) : ∑ j ∈ s.erase i, (q j)⁻¹ ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => inv_nonneg.mpr (zero_le_one.trans (hq j).le))) small
  by_cases hv : v ∈ s
  · exact ⟨v,hv,go _ (erase_subset_erase v (subset_univ s))⟩
  obtain ⟨i,hi⟩ := hs
  exact ⟨i,hi,go _ (Subset.trans (erase_subset i s) (subset_erase.mpr ⟨subset_univ s,hv⟩))⟩

theorem clipped_nonneg {q : V → ℝ} (hq : ∀ i, 1 < q i) (small : Affordable q)
    {c : ℝ} (hc : 0 ≤ c) (p : Finset V → ℝ)
    (sums : ∀ a, ∑ b ∈ a.powerset, p b = max c (bulk q a)) (s : Finset V) : 0 ≤ p s := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    have hp : p ∅ = max c (bulk q ∅) := by simpa using sums ∅
    exact hp ▸ le_max_of_le_left hc
  obtain ⟨i,hi,hs⟩ := small s h
  have key := clip_residual hq hc (q i) (hq i).le (s.erase i) hs (fun b => p (insert i b))
  rw [← insert_erase hi]
  apply key
  intro a ha
  have hi' : i ∉ a := fun he => notMem_erase i s (ha he)
  have eq := sums (insert i a)
  rw [sum_powerset_insert hi', sums a, show bulk q (insert i a) = q i * bulk q a from
    prod_insert hi'] at eq
  linarith

end
end PartitionCuts.Rule

namespace PartitionCuts.Rule

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {X : V → Type} [∀ v, Fintype (X v)]

structure Supply (positive : Bool) (t : V → ℝ)
    (E : ∀ v, X v → X v → Bool) (w : ∀ v, Bool → X v → X v → ℝ)
    (P : ∀ v, Bool → X v → X v → ℝ) : Prop where
  gram : ∀ v a, Gram (P v a)
  expand : ∀ v b x y, w v b x y = ∑ a, P v a x y * coord (t v) a b
  total : ∀ v b, (∑ x, ∑ y, w v b x y) = 1
  trace : ∀ v, (∑ x, w v false x x) = 1
  diag : ∀ v x y, x ≠ y → w v false x y = 0
  diff : ∀ v x, w v true x x = 0
  edge : ∀ v x y, E v x y ≠ true → w v true x y = 0
  sign : ∀ v b x y, GoodSign positive (w v b x y)

def marks (E : ∀ v, X v → X v → Bool) (x y : ∀ v, X v) : V → Bool :=
  fun v => E v (x v) (y v)

def block (w : ∀ v, Bool → X v → X v → ℝ) (b : V → Bool)
    (x y : ∀ v, X v) : ℝ := ∏ v, w v (b v) (x v) (y v)

def inflate (w : ∀ v, Bool → X v → X v → ℝ) (p : (V → Bool) → ℝ)
    (x y : ∀ v, X v) : ℝ := ∑ b, p b * block w b x y

variable {positive : Bool} {t : V → ℝ} {F : (V → Bool) → Prop} {p : (V → Bool) → ℝ}
variable {E : ∀ v, X v → X v → Bool} {w P : ∀ v, Bool → X v → X v → ℝ}

lemma block_sum (hs : Supply positive t E w P) (b : V → Bool) :
    (∑ x, ∑ y, block w b x y) = 1 := by
  have part (x : ∀ v, X v) :
      (∑ y, block w b x y) = ∏ v, ∑ y : X v, w v (b v) (x v) y := by
    unfold block
    rw [Fintype.prod_sum (fun v (y : X v) => w v (b v) (x v) y)]
  simp_rw [part]
  rw [← Fintype.prod_sum (fun v (x : X v) => ∑ y : X v, w v (b v) x y)]
  exact prod_eq_one fun v _ => hs.total _ _

lemma inflate_sum (hs : Supply positive t E w P) (p : (V → Bool) → ℝ) :
    (∑ x, ∑ y, inflate w p x y) = ∑ b, p b := by
  unfold inflate
  have swap (x : ∀ v, X v) :
      (∑ y, ∑ b, p b * block w b x y) = ∑ b, ∑ y, p b * block w b x y := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← mul_sum]
  rw [block_sum hs, mul_one]

lemma block_expand (hs : Supply positive t E w P) (b : V → Bool) (x y : ∀ v, X v) :
    block w b x y = ∑ a, moment t a b * block P a x y := by
  unfold block moment
  simp_rw [hs.expand]
  rw [Fintype.prod_sum (fun v a => P v a (x v) (y v) * coord (t v) a (b v))]
  simp only [prod_mul_distrib]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem inflate_gram (hs : Supply positive t E w P) (hp : Table positive t F p) :
    Gram (inflate w p) := by
  let c := fun a => ∑ b, p b * moment t a b
  have repr : inflate w p = fun x y => ∑ a, c a * block P a x y := by
    funext x y
    unfold inflate c
    simp_rw [block_expand hs, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by simp only [sum_mul, mul_assoc]
  rw [repr]
  apply gram_sum univ (fun a x y => c a * block P a x y)
  intro a
  have hb : Gram (block P a) := by
    apply gram_prod univ (fun v (x y : ∀ v, X v) => P v (a v) (x v) (y v))
    intro v
    exact (hs.gram v (a v)).pull (fun (x : ∀ i, X i) => x v)
  exact hb.scale (hp.moments a)

theorem up (hF : Increases F) (hs : Supply positive t E w P) (hp : Table positive t F p) :
    Feasible positive (fun x y => F (marks E x y)) (inflate w p) := by
  classical
  constructor
  · exact inflate_gram hs hp
  · unfold inflate
    rw [sum_comm, sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
    · simp only [hp.unit, one_mul, block]
      rw [← Fintype.prod_sum (fun v (x : X v) => w v false x x)]
      exact prod_eq_one fun v _ => hs.trace v
    · intro b _ ne
      obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
      have hv' : b v = true := by simpa using hv
      apply sum_eq_zero
      intro x _
      apply mul_eq_zero_of_right
      unfold block
      exact prod_eq_zero (mem_univ v) (by rw [hv', hs.diff])
  · intro x y ne bad
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : b = fun _ => false
    · subst b
      obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v) (hs.diag v _ _ hv))
    by_cases far : F b
    · apply mul_eq_zero_of_right
      by_contra nz
      apply bad
      apply hF b _ _ far
      intro v hv
      by_contra he
      apply nz
      unfold block
      exact prod_eq_zero (mem_univ v) (by rw [hv]; exact hs.edge v _ _ he)
    exact mul_eq_zero_of_left (hp.zero b hb far) _
  · intro x y hpos
    refine sum_nonneg fun b _ => mul_nonneg (hp.sign b hpos) ?_
    exact prod_nonneg fun v _ => hs.sign v _ _ _ hpos

theorem attainable_iff (hF : Increases F) (h0 : ¬F (fun _ => false))
    (hs : Supply positive t E w P)
    {z : (∀ v, X v) → (∀ v, X v) → V → ℝ}
    (hz : Test positive t (marks E) z) (a : ℝ) :
    (∃ W, Feasible positive (fun x y => F (marks E x y)) W ∧ (∑ x, ∑ y, W x y) = a) ↔
    (∃ p, Table positive t F p ∧ (∑ b, p b) = a) := by
  constructor
  · rintro ⟨W,hw,rfl⟩
    exact ⟨_, down hF h0 hz hw, compress_sum t z W hz.lt⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_, up hF hs hq, inflate_sum hs q⟩

end
end PartitionCuts.Rule

namespace PartitionCuts.Rule

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def setMask : Finset V ≃ (V → Bool) where
  toFun s v := decide (v ∈ s)
  invFun a := univ.filter fun i => a i
  left_inv s := by ext; simp
  right_inv b := by funext i; simp

@[simp] lemma setMask_mem (b : Finset V) (v : V) : setMask b v = true ↔ v ∈ b := by
  simp [setMask]

@[simp] lemma setMask_empty : setMask (∅ : Finset V) = fun _ => false := by
  funext i
  simp [setMask]

def endpoint (q : V → ℝ) (i : V) : ℝ := -1 / (q i - 1)

def rowMass (q : V → ℝ) (p : (V → Bool) → ℝ) (s : Finset V) : ℝ :=
  ∑ b, p b * moment (endpoint q) (setMask s) b

def weight (q : V → ℝ) (s : Finset V) : ℝ := ∏ v ∈ s, (q v - 1)

lemma row_empty (q : V → ℝ) (p : (V → Bool) → ℝ) :
    rowMass q p ∅ = ∑ b, p b := by simp [rowMass, moment, coord]

lemma weight_row (q : V → ℝ) (s b : Finset V) :
    weight q s * moment (endpoint q) (setMask s) (setMask b) =
    ∏ v ∈ s, ((q v - 1) * (if v ∈ b then endpoint q v else 1)) := by
  rw [prod_mul_distrib]
  congr 1
  unfold moment
  symm
  calc
    _ = ∏ v ∈ s, coord (endpoint q v) (setMask s v) (setMask b v) := by
      refine prod_congr rfl fun i hi => ?_
      simp [coord, setMask, hi]
    _ = _ := by
      apply prod_subset (subset_univ s)
      intro i _ hi
      simp [coord, setMask, hi]

lemma weight_delta {q : V → ℝ} (hq : ∀ i, 1 < q i) (s b : Finset V) :
    ∑ a ∈ s.powerset, weight q a * moment (endpoint q) (setMask a) (setMask b) =
    if b ⊆ sᶜ then bulk q s else 0 := by
  simp_rw [weight_row]
  rw [← prod_one_add]
  split
  next h =>
    apply prod_congr rfl
    intro i hi
    have h' : i ∉ b := fun hh => mem_compl.mp (h hh) hi
    simp [h']
  next h =>
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    have hm : i ∈ s := by simpa using hn
    apply prod_eq_zero hm
    simp only [ite_eq_left hi, endpoint]
    have ne : q i - 1 ≠ 0 := sub_ne_zero.mpr (hq i).ne'
    field_simp
    ring

theorem complement_identity {q : V → ℝ} (hq : ∀ i, 1 < q i)
    (p : (V → Bool) → ℝ) (s : Finset V) :
    (∑ a ∈ s.powerset, weight q a * rowMass q p a) =
      bulk q s * ∑ b ∈ (sᶜ).powerset, p (setMask b) := by
  simp only [rowMass, mul_sum]
  rw [sum_comm, ← Equiv.sum_comp (setMask (V := V))]
  calc
    _ = ∑ b : Finset V, if b ⊆ sᶜ then bulk q s * p (setMask b) else 0 := by
      refine sum_congr rfl fun b _ => ?_
      simp_rw [mul_left_comm (weight q _) (p (setMask b)) _, ← mul_sum, weight_delta hq]
      split <;> simp [mul_comm]
    _ = _ := by
      rw [← sum_filter]
      have eq : univ.filter (fun b => b ⊆ sᶜ) = (sᶜ).powerset := by ext; simp
      rw [eq]

variable {q : V → ℝ} {F : (V → Bool) → Prop} {positive : Bool}

lemma rejected_sum (hF : Increases F) {p : (V → Bool) → ℝ}
    (hp : Table positive (endpoint q) F p) {s : Finset V} (bad : ¬F (setMask s)) :
    (∑ b ∈ s.powerset, p (setMask b)) = 1 := by
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset s)), setMask_empty, hp.unit]
  intro b hb ne
  apply hp.zero
  · rw [← setMask_empty]
    exact setMask.injective.ne ne
  · exact fun h => bad (hF _ _ (fun i hi => (setMask_mem _ _).mpr
      ((mem_powerset.mp hb) ((setMask_mem _ _).mp hi))) h)

theorem singleton_bound (hq : ∀ i, 1 < q i) (hF : Increases F) {p : (V → Bool) → ℝ}
    (hp : Table positive (endpoint q) F p) {s : Finset V} (bad : ¬F (setMask s)) :
    (∑ b, p b) ≤ bulk q sᶜ := by
  have total := complement_identity hq p sᶜ
  rw [compl_compl, rejected_sum hF hp bad, mul_one] at total
  have h := single_le_sum (s := (sᶜ).powerset) (f := fun a => weight q a * rowMass q p a)
    (fun a _ => mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (hq i).le)
      (hp.moments (setMask a))) (mem_powerset.mpr (empty_subset sᶜ))
  rw [total] at h
  simpa only [row_empty, weight, prod_empty, one_mul] using h

def clipped (q : V → ℝ) (r : ℝ) (b : V → Bool) : ℝ :=
  difference (fun s => max r (bulk q s)) (setMask.symm b) / r

lemma clipped_sum (q : V → ℝ) (r : ℝ) (a : Finset V) :
    ∑ b ∈ a.powerset, clipped q r (setMask b) = max r (bulk q a) / r := by
  simp only [clipped, Equiv.symm_apply_apply, ← sum_div, difference_sum]

lemma bulk_compl (q : V → ℝ) (s : Finset V) :
    bulk q s * bulk q sᶜ = bulk q univ := prod_mul_prod_compl s q

lemma clipped_total (hq : ∀ i, 1 < q i) (s : Finset V) :
    ∑ b, clipped q (bulk q s) b = bulk q sᶜ := by
  have h := clipped_sum q (bulk q s) univ
  rw [powerset_univ, Equiv.sum_comp, max_eq_right (bulk_mono hq (subset_univ s)),
    ← bulk_compl q s, mul_div_cancel_left₀ _ (bulk_pos hq s).ne'] at h
  exact h

lemma clipped_moment_sum (hq : ∀ i, 1 < q i) (s a : Finset V) :
    ∑ b ∈ a.powerset, weight q b * rowMass q (clipped q (bulk q s)) b =
      max (bulk q sᶜ) (bulk q a) := by
  rw [complement_identity hq, clipped_sum, ← mul_div_assoc,
    mul_max_of_nonneg _ _ (bulk_pos hq a).le, bulk_compl, ← bulk_compl q s]
  have r := bulk_pos hq s
  apply (div_eq_iff r.ne').mpr
  rw [max_mul_of_nonneg _ _ r.le, max_comm, mul_comm (bulk q s)]

lemma clipped_pos (hq : ∀ i, 1 < q i) (small : Affordable q) (s : Finset V) (b : V → Bool) :
    0 ≤ clipped q (bulk q s) b := by
  apply div_nonneg _ (bulk_pos hq s).le
  exact clipped_nonneg hq small (bulk_pos hq s).le _ (difference_sum _) _

theorem clipped_table (hq : ∀ i, 1 < q i) (small : Affordable q) (s : Finset V)
    (maximal : ∀ a, ¬F (setMask a) → bulk q a ≤ bulk q s) :
    Table positive (endpoint q) F (clipped q (bulk q s)) := by
  have unit0 : clipped q (bulk q s) (fun _ => false) = 1 := by
    have h := clipped_sum q (bulk q s) ∅
    rw [max_eq_left (bulk_mono hq (empty_subset s)), div_self (bulk_pos hq s).ne'] at h
    simpa using h
  constructor
  · exact unit0
  · intro b ne bad
    obtain ⟨a,rfl⟩ := setMask.surjective b
    have mass := clipped_sum q (bulk q s) a
    rw [max_eq_left (maximal a bad), div_self (bulk_pos hq s).ne'] at mass
    have total : ∑ b ∈ a.powerset.erase ∅, clipped q (bulk q s) (setMask b) = 0 := by
      rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset a)), mass, setMask_empty, unit0,
        sub_self]
    have nn := (sum_eq_zero_iff_of_nonneg
      (fun b _ => clipped_pos hq small s (setMask b))).mp total
    exact nn a (mem_erase.mpr ⟨fun h => ne (h ▸ setMask_empty),mem_powerset.mpr (Subset.refl a)⟩)
  · exact fun b _ => clipped_pos hq small s b
  · intro a
    obtain ⟨c,rfl⟩ := setMask.surjective a
    have hn := clipped_nonneg hq small (bulk_pos hq sᶜ).le
      (fun b => weight q b * rowMass q (clipped q (bulk q s)) b) (clipped_moment_sum hq s) c
    have hw : 0 < weight q c := prod_pos fun i _ => sub_pos.mpr (hq i)
    exact nonneg_of_mul_nonneg_right hn hw

theorem singleton_exact (hq : ∀ i, 1 < q i) (small : Affordable q)
    (hF : Increases F) (s : Finset V) (bad : ¬F (setMask s))
    (maximal : ∀ a, ¬F (setMask a) → bulk q a ≤ bulk q s) (pos : Bool) :
    IsGreatest {a : ℝ | ∃ p, Table pos (endpoint q) F p ∧ (∑ b, p b) = a} (bulk q sᶜ) := by
  constructor
  · exact ⟨_, clipped_table hq small s maximal, clipped_total hq s⟩
  · rintro a ⟨p,hp,rfl⟩
    exact singleton_bound hq hF hp bad

variable {X : V → Type} [∀ v, Fintype (X v)]
variable {E : ∀ v, X v → X v → Bool} {w P : ∀ v, Bool → X v → X v → ℝ}

theorem graph_singleton (hq : ∀ i, 1 < q i) (small : Affordable q)
    (hF : Increases F) (h0 : ¬F (fun _ => false)) (s : Finset V) (bad : ¬F (setMask s))
    (maximal : ∀ a, ¬F (setMask a) → bulk q a ≤ bulk q s)
    (hs : Supply positive (endpoint q) E w P)
    {z : (∀ v, X v) → (∀ v, X v) → V → ℝ}
    (hz : Test positive (endpoint q) (marks E) z) :
    IsGreatest {a : ℝ | ∃ W, Feasible positive (fun x y => F (marks E x y)) W ∧
      (∑ x, ∑ y, W x y) = a} (bulk q sᶜ) := by
  simp_rw [attainable_iff hF h0 hs hz]
  exact singleton_exact hq small hF s bad maximal positive

end
end PartitionCuts.Rule

theorem Conjectures.ZeroErrorCodes.MonotoneMomentOptimum :
  (by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (q : V → ℝ) (F : (V → Bool) → Prop)
    (s : Finset V) (pos : Bool),
    let mask := fun (a : Finset V) (v : V) => decide (v ∈ a)
    (∀ i, 1 < q i) →
    (∀ a : Finset V, a.Nonempty → ∃ i ∈ a, ∑ j ∈ a.erase i, (q j)⁻¹ ≤ 1) →
    (∀ a b, (∀ v, a v = true → b v = true) → F a → F b) → ¬F (mask s) →
    (∀ a, ¬F (mask a) → ∏ i ∈ a, q i ≤ ∏ i ∈ s, q i) →
    IsGreatest {z : ℝ | ∃ p : (V → Bool) → ℝ,
      (p (fun _ => false) = 1 ∧
       (∀ b, b ≠ (fun _ => false) → ¬F b → p b = 0) ∧
       (∀ b, pos = true → 0 ≤ p b) ∧
       (∀ a : V → Bool, 0 ≤ ∑ b, p b * ∏ v, if a v && b v then -1 / (q v - 1) else 1)) ∧
      (∑ b, p b) = z} (∏ i ∈ sᶜ, q i)) := by
  intro V _ _ q F s pos
  dsimp only
  intro hq small hF bad maximal
  have base := PartitionCuts.Rule.singleton_exact (F:=F) hq small hF s bad maximal pos
  constructor
  · obtain ⟨p,hp,hs⟩ := base.1
    exact ⟨p,⟨hp.unit,hp.zero,hp.sign,hp.moments⟩,hs⟩
  · rintro a ⟨p,⟨h1,h2,h3,h4⟩,h⟩
    exact base.2 ⟨p,⟨h1,h2,h3,h4⟩,h⟩
