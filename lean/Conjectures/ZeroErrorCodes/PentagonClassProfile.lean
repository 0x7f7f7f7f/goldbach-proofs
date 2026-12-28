import Mathlib.Tactic

section
namespace PartitionCuts

open Finset

variable {V Q I : Type} [LinearOrder V]

def Initial (P S : Finset V) : Prop :=
  P ⊆ S ∧ ∀ u ∈ P, ∀ v ∈ S, v ≤ u → v ∈ P

theorem initial_exists (S : Finset V) (t : ℕ) (ht : t ≤ S.card) :
    ∃ P, Initial P S ∧ P.card = t := by
  induction t generalizing S with
  | zero => exact ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  | succ t ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hs
    have ha : a ∈ S := min'_mem S hs
    have hx : (S.erase a).card = S.card - 1 := card_erase_of_mem ha
    obtain ⟨P,⟨sub,low⟩,hc⟩ := ih (S.erase a) (by omega)
    have ha' : a ∉ P := fun h => notMem_erase a S (sub h)
    refine ⟨insert a P,⟨insert_subset ha (sub.trans (erase_subset _ _)),?_⟩,?_⟩
    · intro u hu v hv hle
      by_cases he : v = a
      · exact mem_insert.mpr (.inl he)
      have hlt : a < v := lt_of_le_of_ne (min'_le S v hv) (Ne.symm he)
      have hu' : u ∈ P := (mem_insert.mp hu).resolve_left (ne_of_gt (hlt.trans_le hle))
      exact mem_insert_of_mem (low u hu' v (mem_erase.mpr ⟨he,hv⟩) hle)
    · rw [card_insert_of_notMem ha', hc]

theorem initial_nested {P R S T : Finset V} (hp : Initial P S) (hr : Initial R T) :
    S ∩ R ⊆ P ∨ T ∩ P ⊆ R := by
  by_cases h : S ∩ R ⊆ P
  · exact Or.inl h
  right
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  obtain ⟨vs,vr⟩ := mem_inter.mp hv
  intro u hu
  obtain ⟨ut,up⟩ := mem_inter.mp hu
  exact hr.2 v vr u ut (le_of_not_ge fun hle => hv' (hp.2 u up v vs hle))

variable [DecidableEq Q]

def conflicts (S T : Finset V) (a b : V → Q) : Finset V :=
  (S ∩ T).filter fun v => a v ≠ b v

def errors (S : Finset V) (a x : V → Q) : Finset V :=
  S.filter fun v => x v ≠ a v

theorem initial_conflict_bound {P R S T : Finset V} (hp : Initial P S) (hr : Initial R T)
    (a b x : V → Q) :
    (conflicts S T a b).card ≤ max P.card R.card +
      (errors (S \ P) a x).card + (errors (T \ R) b x).card := by
  let D := (S ∩ T) ∩ (P ∪ R)
  have size : D.card ≤ max P.card R.card := by
    rcases initial_nested hp hr with h|h
    · refine (card_le_card (s := D) (t := P) ?_).trans (le_max_left _ _)
      intro u hu
      obtain ⟨hst,hur⟩ := mem_inter.mp hu
      exact (mem_union.mp hur).elim id (fun k => h (mem_inter.mpr ⟨(mem_inter.mp hst).1,k⟩))
    · refine (card_le_card (s := D) (t := R) ?_).trans (le_max_right _ _)
      intro u hu
      obtain ⟨hst,hur⟩ := mem_inter.mp hu
      exact (mem_union.mp hur).elim (fun k => h (mem_inter.mpr ⟨(mem_inter.mp hst).2,k⟩)) id
  have sub : conflicts S T a b ⊆ D ∪ errors (S \ P) a x ∪ errors (T \ R) b x := by
    intro u hu
    obtain ⟨hst,hne⟩ := mem_filter.mp hu
    obtain ⟨hs,ht⟩ := mem_inter.mp hst
    by_cases h : u ∈ P ∪ R
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hst,h⟩))
    have np : u ∉ P := fun he => h (mem_union_left _ he)
    have nr : u ∉ R := fun he => h (mem_union_right _ he)
    by_cases hx : x u = a u
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,nr⟩,fun he => hne (hx.symm.trans he)⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,np⟩,hx⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add size (le_refl _))) (le_refl _)))

variable [Fintype V] [Fintype Q]

def errorBall (S : Finset V) (a : V → Q) (r : ℕ) : Finset (V → Q) :=
  univ.filter fun x => (errors S a x).card ≤ r

theorem error_fiber (S E : Finset V) (a : V → Q) (he : E ⊆ S) :
    #{x | errors S a x = E} =
      (Fintype.card Q - 1) ^ E.card * Fintype.card Q ^ (Fintype.card V - S.card) := by
  classical
  let W := ((v : ↥E) → {z : Q // z ≠ a v.val}) × ({v // v ∉ S} → Q)
  let make (w : W) := fun v => if h : v ∈ S then
    (if k : v ∈ E then (w.1 ⟨v,k⟩).val else a v) else w.2 ⟨v,h⟩
  have ok (w : W) : errors S a (make w) = E := by
    ext v
    by_cases hv : v ∈ E
    · have h := (w.1 ⟨v,hv⟩).property
      simp [errors,make,he hv,hv,h]
    by_cases hs : v ∈ S <;> simp [errors,make,hv,hs]
  have good (x : {x // errors S a x = E}) (v : ↥E) : x.val v.val ≠ a v.val := by
    have h : v.val ∈ errors S a x.val := x.property.symm ▸ v.property
    exact (mem_filter.mp h).2
  let e : {x // errors S a x = E} ≃ W :=
    { toFun := fun x => ⟨fun v => ⟨x.val v.val, good x v⟩, fun v => x.val v.val⟩
      invFun := fun w => ⟨make w,ok w⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        by_cases hs : v ∈ S
        · by_cases hv : v ∈ E
          · simp [make,hs,hv]
          have hx : x.val v = a v := by
            by_contra h
            exact hv (x.property ▸ (show v ∈ errors S a x.val from mem_filter.mpr ⟨hs,h⟩))
          simp [make,hs,hv,hx]
        simp [make,hs]
      right_inv := by
        intro w
        apply Prod.ext
        · funext v
          apply Subtype.ext
          simp [make,v.property,he v.property]
        · funext v
          simp [make,v.property] }
  have count (v : ↥E) : Fintype.card {z : Q // z ≠ a v.val} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl (· = a v.val)]
    simp
  rw [← Fintype.card_subtype (fun x => errors S a x = E), Fintype.card_congr e]
  dsimp [W]
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun]
  simp only [count,prod_const,card_univ,Fintype.card_coe,Fintype.card_subtype_compl]

def volume (q n r : ℕ) : ℕ :=
  ∑ k ∈ range (r+1), n.choose k * (q-1)^k

theorem errorBall_card (S : Finset V) (a : V → Q) (r : ℕ) :
    (errorBall S a r).card = volume (Fintype.card Q) S.card r *
      Fintype.card Q ^ (Fintype.card V - S.card) := by
  classical
  let Z := S.powerset.filter fun E => E.card ≤ r
  have f (x : V → Q) : errors S a x ∈ Z ↔ (errors S a x).card ≤ r := by
    have sub : errors S a x ⊆ S := filter_subset _ _
    simp [Z,sub]
  have divide : (errorBall S a r).card = ∑ E ∈ Z, #{x | errors S a x = E} := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg card (filter_congr (fun x _ => (f x).symm))
  rw [divide]
  let q := Fintype.card Q
  calc
    _ = ∑ E ∈ Z, (q-1)^E.card * q^(Fintype.card V - S.card) := by
      exact sum_congr rfl fun E he => error_fiber S E a (mem_powerset.mp (mem_filter.mp he).1)
    _ = (∑ k ∈ range (r+1), S.card.choose k * (q-1)^k) * q^(Fintype.card V - S.card) := by
      rw [← sum_mul]
      congr 1
      dsimp [Z]
      rw [sum_filter, sum_powerset_apply_card (fun n => if n ≤ r then (q-1)^n else 0)]
      let g (k : ℕ) := S.card.choose k * (q-1)^k
      have lhs : ∀ k, S.card.choose k • (if k ≤ r then (q-1)^k else 0) =
          if k ≤ r then g k else 0 := by
        intro k
        by_cases h : k ≤ r <;> simp [g,h]
      simp_rw [lhs]
      rw [← sum_filter]
      refine sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)) ?_
      intro k hk hn
      have hl : S.card < k := by
        by_contra! hh
        exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.le_of_lt_succ (mem_range.mp hk)⟩)
      simp [g,Nat.choose_eq_zero_of_lt hl]

theorem flexible_packing (T : Finset I) (S : I → Finset V) (a : I → V → Q)
    (t r : I → ℕ) (ht : ∀ i, t i ≤ (S i).card)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      max (t i) (t j) + r i + r j < (conflicts (S i) (S j) (a i) (a j)).card) :
    ∑ i ∈ T, volume (Fintype.card Q) ((S i).card - t i) (r i) *
        Fintype.card Q ^ (Fintype.card V - ((S i).card - t i)) ≤
      Fintype.card Q ^ Fintype.card V := by
  classical
  choose P low size using fun i => initial_exists (S i) (t i) (ht i)
  let U := fun i => errorBall (S i \ P i) (a i) (r i)
  have dis : (↑T : Set I).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun x hx hy => ?_
    have ha := (mem_filter.mp hx).2
    have hb := (mem_filter.mp hy).2
    have hz := initial_conflict_bound (low i) (low j) (a i) (a j) x
    rw [size, size] at hz
    exact (not_le.mpr (sep i hi j hj hij)) (hz.trans
      (Nat.add_le_add (Nat.add_le_add (le_refl _) ha) hb))
  have sz (i : I) : (U i).card = volume (Fintype.card Q) ((S i).card - t i) (r i) *
        Fintype.card Q ^ (Fintype.card V - ((S i).card - t i)) := by
    dsimp [U]
    rw [errorBall_card, card_sdiff_of_subset (low i).1, size]
  have h := card_le_univ (T.biUnion U)
  rw [card_biUnion dis,Fintype.card_fun] at h
  simpa only [sz] using h

theorem flexible_prefixes (T : Finset I) (S : I → Finset V) (a : I → V → Q)
    (k : ℕ) (ht : ∀ i, k ≤ (S i).card)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      k < (conflicts (S i) (S j) (a i) (a j)).card) :
    ∑ i ∈ T, Fintype.card Q ^ (Fintype.card V - ((S i).card - k)) ≤
      Fintype.card Q ^ Fintype.card V := by
  have h := flexible_packing T S a (fun _ => k) (fun _ => 0) ht
    (fun i hi j hj hij => by simpa using sep i hi j hj hij)
  simpa [volume] using h

end PartitionCuts
end

section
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
end

section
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
end

section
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
end

section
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
end

section
namespace PartitionCuts.Rule

open Finset Orthogonal
noncomputable section

variable {K V X : Type} [Fintype X]

lemma Gram.collect {w : (K × X) → (K × X) → ℝ} (h : Gram w) :
    Gram (fun i j => ∑ x, ∑ y, w (i,x) (j,y)) := by
  obtain ⟨J, inst, u, hu⟩ := h
  refine ⟨J, inst, fun i a => ∑ x, u (i,x) a, ?_⟩
  intro i j
  dsimp only
  simp_rw [hu, dot]
  have inner (x : X) : ∑ y, ∑ k, u (i,x) k * u (j,y) k =
      ∑ k, ∑ y, u (i,x) k * u (j,y) k := sum_comm
  simp_rw [inner, ← mul_sum]
  rw [sum_comm]
  simp only [← sum_mul]

variable [Fintype K] [Fintype V] [DecidableEq V]

def labelled (F : K → K → (V → Bool) → Prop) (D : X → X → V → Bool)
    (x y : K × X) : Prop := F x.1 y.1 (D x.2 y.2)

structure Grid (positive : Bool) (t : V → ℝ) (F : K → K → (V → Bool) → Prop)
    (p : (V → Bool) → K → K → ℝ) : Prop where
  unit : (∑ i, p (fun _ => false) i i) = 1
  zero : ∀ b i j, (i ≠ j ∨ b ≠ (fun _ => false)) → ¬F i j b → p b i j = 0
  sign : ∀ b i j, GoodSign positive (p b i j)
  moments : ∀ a, Gram (fun i j => ∑ b, p b i j * moment t a b)

def reduceGrid (t : V → ℝ) (z : X → X → V → ℝ) (W : K × X → K × X → ℝ)
    (b : V → Bool) (i j : K) : ℝ :=
  compress t z (fun x y => W (i,x) (j,y)) b

def value (p : (V → Bool) → K → K → ℝ) : ℝ := ∑ i, ∑ j, ∑ b, p b i j

lemma reduce_sum (t : V → ℝ) (z : X → X → V → ℝ) (W : K × X → K × X → ℝ)
    (ht : ∀ v, t v < 1) : value (reduceGrid t z W) = ∑ x, ∑ y, W x y := by
  simp only [value, reduceGrid, compress_sum t z _ ht, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_comm

variable {positive : Bool} {t : V → ℝ} {F : K → K → (V → Bool) → Prop}
variable {D : X → X → V → Bool} {z : X → X → V → ℝ} {W : K × X → K × X → ℝ}

theorem down_grid (hF : ∀ i j, Increases (F i j)) (h0 : ∀ i, ¬F i i (fun _ => false))
    (hs : Test positive t D z) (hw : Feasible positive (labelled F D) W) :
    Grid positive t F (reduceGrid t z W) := by
  have edge (i j : K) (x y : X) (b) (ne : (i,x) ≠ (j,y)) (bad : ¬F i j b) :
      W (i,x) (j,y) * mixture t (z x y) b = 0 := by
    by_cases nz : mixture t (z x y) b = 0
    · exact mul_eq_zero_of_right _ nz
    rw [hw.zero _ _ ne (fun h => bad (hF i j _ _ (hs.keeps x y b nz) h)), zero_mul]
  constructor
  · have tr := hw.trace
    rw [Fintype.sum_prod_type] at tr
    refine Eq.trans ?_ tr
    apply sum_congr rfl
    intro i _
    unfold reduceGrid compress
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · have hh : mixture t (z x x) (fun _ => false) = 1 := by
        apply prod_eq_one
        intro v _
        simp [mix, hs.diag, sub_ne_zero.mpr (hs.lt v).ne']
      rw [hh, mul_one]
    · exact fun y _ ne => edge i i x y _ (fun h => ne (congrArg Prod.snd h.symm)) (h0 i)
  · intro b i j nz bad
    unfold reduceGrid compress
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    by_cases eq : (i,x) = (j,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have nb := nz.resolve_left (not_not.mpr rfl)
      obtain ⟨v,hv⟩ := Function.ne_iff.mp nb
      have ht : b v = true := by simpa using hv
      apply mul_eq_zero_of_right
      unfold mixture
      exact prod_eq_zero (mem_univ v) (by rw [ht, hs.diag, mix_one])
    exact edge i j x y b eq bad
  · intro b i j hp
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hw.sign _ _ hp) ?_
    exact prod_nonneg fun v _ =>
      mix_nn (hs.lt v) (hs.bound hp x y v).1 (hs.bound hp x y v).2 _
  · intro a
    let A := fun v (x y : K × X) => if a v then z x.2 y.2 v else (1 : ℝ)
    have hk (v : V) : Gram (A v) := by
      cases hv : a v
      · simpa [A,hv] using (gram_const (X := K × X) 1 zero_le_one)
      · simpa [A,hv] using (hs.gram v).pull (Prod.snd : K × X → X)
    have pos := (hw.gram.hadamard (gram_prod univ A hk)).collect
    refine Eq.mp (congrArg Gram ?_) pos
    funext i j
    symm
    dsimp only [reduceGrid, compress, A]
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← mul_sum, mixture_moment _ _ hs.lt]

end
noncomputable section

variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq V]
variable {X : V → Type} [∀ v, Fintype (X v)]
variable {positive : Bool} {t : V → ℝ} {F : K → K → (V → Bool) → Prop}
variable {E : ∀ v, X v → X v → Bool} {w P : ∀ v, Bool → X v → X v → ℝ}
variable {p : (V → Bool) → K → K → ℝ}

def grow (w : ∀ v, Bool → X v → X v → ℝ) (p : (V → Bool) → K → K → ℝ)
    (x y : K × (∀ v, X v)) : ℝ := inflate w (fun b => p b x.1 y.1) x.2 y.2

lemma grow_sum (hs : Supply positive t E w P) (p : (V → Bool) → K → K → ℝ) :
    (∑ x, ∑ y, grow w p x y) = value p := by
  simp only [value, grow, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => inflate_sum hs (fun b => p b i j)

lemma grow_gram (hs : Supply positive t E w P) (hp : Grid positive t F p) :
    Gram (grow w p) := by
  let C := fun (a : V → Bool) (i j : K) => ∑ b, p b i j * moment t a b
  let H := fun a (x y : K × (∀ v, X v)) => C a x.1 y.1 * block P a x.2 y.2
  have eq : grow w p = fun x y => ∑ a, H a x y := by
    funext x y
    unfold grow inflate H C
    simp_rw [block_expand hs, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by simp only [sum_mul, mul_assoc]
  rw [eq]
  apply gram_sum univ H
  intro a
  have hb : Gram (block P a) := by
    apply gram_prod univ (fun v (x y : ∀ v, X v) => P v (a v) (x v) (y v))
    intro v
    exact (hs.gram v (a v)).pull (fun (x : ∀ i, X i) => x v)
  exact ((hp.moments a).pull Prod.fst).hadamard (hb.pull Prod.snd)

theorem up_grid (hF : ∀ i j, Increases (F i j)) (hs : Supply positive t E w P)
    (hp : Grid positive t F p) :
    Feasible positive (labelled F (marks E)) (grow w p) := by
  classical
  constructor
  · exact grow_gram hs hp
  · rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ hp.unit
    apply sum_congr rfl
    intro i _
    simp only [grow, inflate]
    rw [sum_comm, sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
    · rw [← mul_sum]
      unfold block
      rw [← Fintype.prod_sum (fun v (x : X v) => w v false x x)]
      have eq : (∏ v, ∑ x : X v, w v false x x) = 1 := prod_eq_one fun v _ => hs.trace v
      rw [eq, mul_one]
    · intro b _ ne
      obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
      have hv' : b v = true := by simpa using hv
      apply sum_eq_zero
      intro x _
      apply mul_eq_zero_of_right
      unfold block
      exact prod_eq_zero (mem_univ v) (by rw [hv', hs.diff])
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne bad
    dsimp only [labelled] at bad
    dsimp only [grow, inflate]
    refine sum_eq_zero fun b _ => ?_
    by_cases nz : (i ≠ j ∨ b ≠ (fun _ => false))
    · by_cases far : F i j b
      · apply mul_eq_zero_of_right
        by_contra miss
        apply bad
        apply hF i j b _ _ far
        intro v hv
        by_contra he
        apply miss
        unfold block
        exact prod_eq_zero (mem_univ v) (by rw [hv]; exact hs.edge v _ _ he)
      exact mul_eq_zero_of_left (hp.zero b i j nz far) _
    push Not at nz
    obtain ⟨rfl,rfl⟩ := nz
    have diff : x ≠ y := fun h => ne (by rw [h])
    obtain ⟨v,hv⟩ := Function.ne_iff.mp diff
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v) (hs.diag v _ _ hv))
  · intro x y hpos
    refine sum_nonneg fun b _ => mul_nonneg (hp.sign b _ _ hpos) ?_
    exact prod_nonneg fun v _ => hs.sign v _ _ _ hpos

theorem labelled_iff (hF : ∀ i j, Increases (F i j)) (h0 : ∀ i, ¬F i i (fun _ => false))
    (hs : Supply positive t E w P)
    {z : (∀ v, X v) → (∀ v, X v) → V → ℝ}
    (hz : Test positive t (marks E) z) (a : ℝ) :
    (∃ W, Feasible positive (labelled F (marks E)) W ∧ (∑ x, ∑ y, W x y) = a) ↔
    (∃ q, Grid positive t F q ∧ value q = a) := by
  constructor
  · rintro ⟨W,hw,rfl⟩
    exact ⟨_, down_grid hF h0 hz hw, reduce_sum t z W hz.lt⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_, up_grid hF hs hq, grow_sum hs q⟩

end

noncomputable section

variable {K V : Type} [Fintype K] [Fintype V] [DecidableEq V]
variable {X : V → Type} [∀ v, Fintype (X v)]
variable {positive : Bool} {t : V → ℝ} {F : K → K → (V → Bool) → Prop}
variable {E : ∀ v, X v → X v → Bool} {w P : ∀ v, Bool → X v → X v → ℝ}

theorem profile_iff (hF : ∀ i j, Increases (F i j)) (h0 : ∀ i, ¬F i i (fun _ => false))
    (hs : Supply positive t E w P)
    {z : (∀ v, X v) → (∀ v, X v) → V → ℝ}
    (hz : Test positive t (marks E) z) (A : K → K → ℝ) :
    (∃ W, Feasible positive (labelled F (marks E)) W ∧
        ∀ i j, (∑ x, ∑ y, W (i,x) (j,y)) = A i j) ↔
    (∃ p, Grid positive t F p ∧ ∀ i j, (∑ b, p b i j) = A i j) := by
  constructor
  · rintro ⟨W,hw,total⟩
    refine ⟨_, down_grid hF h0 hz hw, ?_⟩
    intro i j
    exact (compress_sum t z (fun x y => W (i,x) (j,y)) hz.lt).trans (total i j)
  · rintro ⟨p,hp,total⟩
    refine ⟨_, up_grid hF hs hp, ?_⟩
    intro i j
    exact (inflate_sum hs (fun b => p b i j)).trans (total i j)

end

end PartitionCuts.Rule
end

section
namespace PartitionCuts.Orthogonal

open Finset

noncomputable section

variable {V I J : Type}

def ball (p : ℝ) (m r : ℕ) : ℝ :=
  ∑ a ∈ range (m+1), if a ≤ r then
    (m.choose a : ℝ) * ((1-p)^a * p^(m-a)) else 0

section

variable [Fintype V] [DecidableEq V]

lemma restricted_mass (U E : Finset V) (p : ℝ) (f : V → ℝ) (he : E ⊆ U)
    (hf : ∀ v, f v = if v ∈ U then p else 1) :
    mass f E = (1-p)^E.card * p^(U.card-E.card) := by
  let g := fun v => if v ∈ E then 1 - f v else f v
  have htr : (∏ v ∈ U, g v) = mass f E := by
    refine prod_subset (subset_univ U) ?_
    intro v _ hv
    have hn : v ∉ E := fun h => hv (he h)
    simp [g, hn, hf, hv]
  have h1 : (∏ v ∈ E, g v) = (1-p)^E.card := by
    rw [← prod_const]
    exact prod_congr rfl fun v hv => by simp [g, hf, hv, he hv]
  have h2 : (∏ v ∈ U \ E, g v) = p^(U.card-E.card) := by
    rw [← card_sdiff_of_subset he, ← prod_const]
    apply prod_congr rfl
    intro v hv
    obtain ⟨vu,ve⟩ := mem_sdiff.mp hv
    simp [g, hf, vu, ve]
  rw [← htr, ← prod_sdiff he, h2, h1, mul_comm]

lemma restricted_ball (U : Finset V) (p : ℝ) (f : V → ℝ) (r : ℕ)
    (hf : ∀ v, f v = if v ∈ U then p else 1) :
    (∑ E ∈ U.powerset with E.card ≤ r, mass f E) = ball p U.card r := by
  calc
    _ = ∑ E ∈ U.powerset with E.card ≤ r, (1-p)^E.card * p^(U.card-E.card) := by
      exact sum_congr rfl fun E hE =>
        restricted_mass U E p f (mem_powerset.mp (mem_filter.mp hE).1) hf
    _ = _ := by
      rw [sum_filter, sum_powerset_apply_card
        (fun a => if a ≤ r then (1-p)^a * p^(U.card-a) else 0)]
      unfold ball
      apply sum_congr rfl
      intro a _
      by_cases h : a ≤ r <;> simp [h, nsmul_eq_mul]

end

section

variable [LinearOrder V]

theorem leftover {S T P R D E F : Finset V}
    (hp : Initial P S) (hr : Initial R T) (sub : D ⊆ S ∩ T)
    (size : max P.card R.card + E.card + F.card < D.card) :
    ∃ v ∈ D, v ∈ S \ P ∧ v ∈ T \ R ∧ v ∉ E ∧ v ∉ F := by
  let K := (S ∩ T) ∩ (P ∪ R)
  have cost : K.card ≤ max P.card R.card := by
    rcases initial_nested hp hr with h|h
    · refine (card_le_card (s := K) (t := P) ?_).trans (le_max_left _ _)
      intro v hv
      obtain ⟨st,pr⟩ := mem_inter.mp hv
      exact (mem_union.mp pr).elim id (fun k => h (mem_inter.mpr ⟨(mem_inter.mp st).1,k⟩))
    · refine (card_le_card (s := K) (t := R) ?_).trans (le_max_right _ _)
      intro v hv
      obtain ⟨st,pr⟩ := mem_inter.mp hv
      exact (mem_union.mp pr).elim (fun k => h (mem_inter.mpr ⟨(mem_inter.mp st).2,k⟩)) id
  have miss : ¬D ⊆ K ∪ E ∪ F := by
    intro h
    exact (not_le.mpr size) ((card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cost le_rfl)) le_rfl)))
  obtain ⟨v,vd,vn⟩ := not_subset.mp miss
  have vk : v ∉ K := fun h => vn (mem_union_left _ (mem_union_left _ h))
  have vpr : v ∉ P ∪ R := fun h => vk (mem_inter.mpr ⟨sub vd,h⟩)
  obtain ⟨vs,vt⟩ := mem_inter.mp (sub vd)
  exact ⟨v, vd, mem_sdiff.mpr ⟨vs, fun h => vpr (mem_union_left _ h)⟩,
    mem_sdiff.mpr ⟨vt, fun h => vpr (mem_union_right _ h)⟩,
    fun h => vn (mem_union_left _ (mem_union_right _ h)), fun h => vn (mem_union_right _ h)⟩

variable [Fintype V] [Fintype J]

theorem flexible_graph (T : Finset I) (S : I → Finset V) (t r : I → ℕ)
    (D : I → I → Finset V) (h : V → J → ℝ) (u : I → V → J → ℝ) (p : I → ℝ)
    (ht : ∀ i, t i ≤ (S i).card)
    (hh : ∀ v, dot (h v) (h v) = 1)
    (hu : ∀ i ∈ T, ∀ v ∈ S i,
      dot (u i v) (u i v) = p i ∧ dot (u i v) (h v) = p i)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      D i j ⊆ S i ∩ S j ∧ (∀ v ∈ D i j, dot (u i v) (u j v) = 0) ∧
      max (t i) (t j) + r i + r j < (D i j).card) :
    (∑ i ∈ T, ball (p i) ((S i).card - t i) (r i)) ≤ 1 := by
  classical
  choose P low size using fun i => initial_exists (S i) (t i) (ht i)
  let U := fun i => S i \ P i
  let A := fun i => (U i).powerset.filter fun E => E.card ≤ r i
  let w := fun i v => if v ∈ U i then u i v else h v
  have hw (i) (hi : i ∈ T) (v) : dot (w i v) (w i v) = dot (w i v) (h v) := by
    by_cases hv : v ∈ U i
    · obtain ⟨a,b⟩ := hu i hi v (mem_sdiff.mp hv).1
      simp [w, hv, a, b]
    simp [w, hv]
  have hc (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j)
      (E) (he : E ∈ A i) (F) (hf : F ∈ A j) :
      ∃ v, v ∉ E ∧ v ∉ F ∧ dot (w i v) (w j v) = 0 := by
    obtain ⟨sub, perp, far⟩ := sep i hi j hj hne
    have small : max (P i).card (P j).card + E.card + F.card < (D i j).card := by
      rw [size, size]
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add le_rfl
        (mem_filter.mp he).2) (mem_filter.mp hf).2) far
    obtain ⟨v,vd,vi,vj,ve,vf⟩ := leftover (low i) (low j) sub small
    exact ⟨v,ve,vf, by simpa only [w, U, ite_eq_left vi, ite_eq_left vj] using perp v vd⟩
  have hz := error_families T h w A hh hw hc
  refine le_of_eq_of_le (sum_congr rfl ?_) hz
  intro i hi
  have len : (U i).card = (S i).card - t i := by
    rw [show U i = S i \ P i by rfl, card_sdiff_of_subset (low i).1, size]
  rw [← len]
  symm
  apply restricted_ball
  intro v
  by_cases hv : v ∈ U i
  · simp [w,hv,(hu i hi v (mem_sdiff.mp hv).1).2]
  simp [w,hv,hh]

end
end
end PartitionCuts.Orthogonal
end

section
namespace PartitionCuts.Pentagon

open Finset Orthogonal

noncomputable section

def apart (a b : Fin 5) : Prop := (a.val+2) % 5 = b.val ∨ (b.val+2) % 5 = a.val

instance (a b : Fin 5) : Decidable (apart a b) := by unfold apart; infer_instance

def q : ℝ := Real.sqrt 5

def t : ℝ := Real.sqrt ((q - 1) / 10)

def cost : ℝ := q / 5

def shape (x v : Fin 5) : ℝ :=
  if v = x then 4*q else if apart x v then -5-q else 5-q

def letter (x v : Fin 5) : ℝ := (2 + t * shape x v) / 10

def handle (_ : Fin 5) : ℝ := cost

lemma sq_q : q^2 = 5 := Real.sq_sqrt (by norm_num)

lemma q_pos : 0 ≤ q := Real.sqrt_nonneg _

lemma sq_t : t^2 = (q-1)/10 := Real.sq_sqrt (by nlinarith [sq_q, q_pos])

lemma center (x : Fin 5) : ∑ v, shape x v = 0 := by
  fin_cases x <;> norm_num [Fin.sum_univ_five, shape, apart] <;> ring

lemma diag (x : Fin 5) : ∑ v, shape x v * shape x v = 200 := by
  fin_cases x <;> norm_num [Fin.sum_univ_five, shape, apart] <;> nlinarith [sq_q]

lemma off (x y : Fin 5) (h : apart x y) :
    ∑ v, shape x v * shape y v = -50*(1+q) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [apart] at h <;> norm_num [Fin.sum_univ_five, shape, apart] <;>
    nlinarith [sq_q]

lemma pairing (x y : Fin 5) :
    dot (letter x) (letter y) = (20 + t^2 * ∑ v, shape x v * shape y v)/100 := by
  have expand (v : Fin 5) :
      letter x v * letter y v =
        (4 + 2*t*shape x v + 2*t*shape y v + t^2*(shape x v * shape y v))/100 := by
    unfold letter
    ring
  unfold dot
  simp_rw [expand]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, center, center]
  norm_num

theorem reference : dot handle handle = 1 := by
  simp [dot, handle, cost]
  nlinarith [sq_q]

theorem self (x : Fin 5) : dot (letter x) (letter x) = cost := by
  rw [pairing, diag, sq_t]
  unfold cost
  ring

theorem project (x : Fin 5) : dot (letter x) handle = cost := by
  unfold dot handle letter
  rw [← sum_mul, ← sum_div, sum_add_distrib, ← mul_sum, center]
  norm_num

theorem distinguish (x y : Fin 5) (h : apart x y) :
    dot (letter x) (letter y) = 0 := by
  rw [pairing, off x y h, sq_t]
  nlinarith [sq_q]

variable {V I : Type} [LinearOrder V] [Fintype V]

def strong (S T : Finset V) (a b : V → Fin 5) : Finset V :=
  (S ∩ T).filter fun v => apart (a v) (b v)

theorem heterogeneous (T : Finset I) (S : I → Finset V) (a : I → V → Fin 5)
    (t r : I → ℕ) (ht : ∀ i, t i ≤ (S i).card)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      max (t i) (t j) + r i + r j < (strong (S i) (S j) (a i) (a j)).card) :
    (∑ i ∈ T, ball cost ((S i).card - t i) (r i)) ≤ 1 := by
  refine flexible_graph T S t r (fun i j => strong (S i) (S j) (a i) (a j))
    (fun _ => handle) (fun i v => letter (a i v)) (fun _ => cost) ht
    (fun _ => reference) (fun _ _ _ _ => ⟨self _, project _⟩) ?_
  intro i hi j hj hne
  exact ⟨filter_subset _ _, fun _ hv => distinguish _ _ (mem_filter.mp hv).2,
    sep i hi j hj hne⟩

theorem full (T : Finset I) (a : I → V → Fin 5) (k r : ℕ) (hk : k ≤ Fintype.card V)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      k + r + r < #{v | apart (a i v) (a j v)}) :
    (T.card : ℝ) * ball cost (Fintype.card V - k) r ≤ 1 := by
  have h := heterogeneous T (fun _ => univ) a (fun _ => k) (fun _ => r)
    (fun _ => by simpa using hk)
    (fun i hi j hj hne => by simpa [strong] using sep i hi j hj hne)
  simpa using h

lemma ball_six : ball cost 6 1 = (6*q - 5) / 125 := by
  norm_num [ball, cost, sum_range_succ, Nat.choose]
  linear_combination (6*q^3 + 30*q - 5*q^4 / 5 - 5*q^2 - 25) / 3125 * sq_q

theorem six_three (T : Finset I) (a : I → Fin 6 → Fin 5)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      3 ≤ #{v | apart (a i v) (a j v)}) : T.card ≤ 14 := by
  have h := full T a 0 1 (by simp) (fun i hi j hj hij => sep i hi j hj hij)
  rw [Fintype.card_fin, Nat.sub_zero, ball_six] at h
  have lo : (20 : ℝ)/9 < q := by nlinarith [sq_q, q_pos]
  by_contra! hn
  have he : (15 : ℝ) ≤ T.card := by exact_mod_cast (show 15 ≤ T.card by omega)
  nlinarith

end
end PartitionCuts.Pentagon
end

section
namespace PartitionCuts.Pentagon

open Finset Rule Orthogonal
noncomputable section

def low : ℝ := -(1+q)/4

def high : ℝ := (q-1)/4

def z (x y : Fin 5) : ℝ := if x = y then 1 else if apart x y then low else high

def spin (x : Fin 5) : Fin 5 := 2*x

lemma spin_same (x y : Fin 5) : spin x = spin y ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

lemma spin_apart (x y : Fin 5) : apart (spin x) (spin y) ↔ x ≠ y ∧ ¬apart x y := by
  fin_cases x <;> fin_cases y <;> decide

lemma no_loop (x : Fin 5) : ¬apart x x := by fin_cases x <;> decide

lemma adjacent (x y : Fin 5) (ne : x ≠ y) (h : ¬apart x y) :
    ∑ v, shape x v * shape y v = 50*(q-1) := by
  fin_cases x <;> fin_cases y <;>
    norm_num at ne <;> norm_num [apart] at h <;>
    norm_num [Fin.sum_univ_five, shape, apart] <;> nlinarith [sq_q]

theorem z_gram : Gram z := by
  have hz : z = fun x y => (1/200 : ℝ) * dot (shape x) (shape y) := by
    funext x y
    unfold z dot
    by_cases he : x = y
    · subst y
      rw [diag]
      norm_num
    by_cases h : apart x y
    · rw [off x y h, ite_eq_right he, ite_eq_left h]
      unfold low
      ring
    rw [adjacent x y he h, ite_eq_right he, ite_eq_right h]
    unfold high
    ring
  rw [hz]
  exact (gram_vectors shape).scale (by norm_num)

def weights (b : Bool) (x y : Fin 5) : ℝ :=
  if b then (if apart x y then 1/10 else 0) else if x = y then 1/5 else 0

def edgeVec (x v : Fin 5) : ℝ :=
  (if v = x then 1 else 0) - (if v = x+2 then 1 else 0)

lemma edge_pair (x y : Fin 5) :
    dot (edgeVec x) (edgeVec y) = if x = y then 2 else if apart x y then -1 else 0 := by
  fin_cases x <;> fin_cases y <;> norm_num [dot, Fin.sum_univ_five, edgeVec, apart, Fin.add_def]

def parts (a : Bool) (x y : Fin 5) : ℝ :=
  if a then (1-cost)/10 * dot (edgeVec x) (edgeVec y)
  else (cost/5)*(cost + (1-cost)*z (spin x) (spin y))

theorem parts_gram (a : Bool) : Gram (parts a) := by
  have hp : 0 ≤ cost := by unfold cost; linarith [q_pos]
  have hq : 0 ≤ 1-cost := by unfold cost; nlinarith [sq_q]
  cases a
  · exact ((gram_const _ hp).plus ((z_gram.pull spin).scale hq)).scale (div_nonneg hp (by norm_num))
  · exact (gram_vectors edgeVec).scale (div_nonneg hq (by norm_num))

lemma parts_equal (b : Bool) (x y : Fin 5) :
    weights b x y = ∑ a, parts a x y * coord low a b := by
  rw [Fintype.sum_bool]
  by_cases he : x = y
  · subst y
    cases b <;> simp [weights, parts, edge_pair, no_loop, z, cost, coord, low] <;>
      nlinarith [sq_q, congrArg (fun r => q*r) sq_q]
  by_cases ha : apart x y
  · cases b <;> simp [weights, parts, edge_pair, z, spin_same, spin_apart, he, ha,
      cost, coord, low, high] <;>
      nlinarith [sq_q, congrArg (fun r => q*r) sq_q]
  have zero : cost + (1-cost)*low = 0 := by
    unfold cost low
    nlinarith [sq_q]
  cases b <;> simp [weights, parts, edge_pair, z, spin_same, spin_apart, he, ha, coord, zero]

lemma weights_sum (b : Bool) : ∑ x, ∑ y, weights b x y = 1 := by
  cases b <;> norm_num [weights, apart, Fin.sum_univ_five]

variable {V : Type}

def evidence (x y : V → Fin 5) (v : V) : Bool := decide (apart (x v) (y v))

theorem supply (positive : Bool) :
    Supply (V := V) (X := fun _ => Fin 5) positive (fun _ => low)
    (fun _ x y => decide (apart x y)) (fun _ => weights) (fun _ => parts) := by
  constructor
  · exact fun _ a => parts_gram a
  · exact fun _ b x y => parts_equal b x y
  · exact fun _ b => weights_sum b
  · intro v
    norm_num [weights]
  · intro v x y ne
    simp [weights, ne]
  · intro v x
    simp [weights, no_loop]
  · intro v x y he
    have h : ¬apart x y := by simpa using he
    simp [weights, h]
  · intro v b x y _
    unfold weights
    split_ifs <;> norm_num

theorem test (positive : Bool) :
    Test (V := V) positive (fun _ => low) evidence (fun x y v => z (x v) (y v)) := by
  constructor
  · intro _
    unfold low
    linarith [q_pos]
  · intro x v
    simp [z]
  · intro x y v hv
    have h : apart (x v) (y v) := of_decide_eq_true hv
    have ne : x v ≠ y v := fun e => no_loop _ (e ▸ h)
    simp [z,ne,h]
  · intro _ x y v
    simp only [z, low, high]
    split_ifs <;> constructor <;> nlinarith [q_pos, sq_q]
  · intro v
    exact z_gram.pull (fun x : V → Fin 5 => x v)

variable [Fintype V] [DecidableEq V]

theorem all_rules (F : (V → Bool) → Prop) (hF : Increases F)
    (h0 : ¬F (fun _ => false)) (positive : Bool) (u : ℝ) :
    (∃ W, Feasible positive (fun x y => F (evidence x y)) W ∧ (∑ x, ∑ y, W x y) = u) ↔
    (∃ p, Table positive (fun _ => low) F p ∧ (∑ b, p b) = u) :=
  attainable_iff hF h0 (supply positive) (test positive) u

theorem profile_rules {K : Type} [Fintype K] (F : K → K → (V → Bool) → Prop)
    (hF : ∀ i j, Increases (F i j)) (h0 : ∀ i, ¬F i i (fun _ => false))
    (positive : Bool) (A : K → K → ℝ) :
    (∃ W, Feasible positive (labelled F evidence) W ∧
        ∀ i j, (∑ x, ∑ y, W (i,x) (j,y)) = A i j) ↔
    (∃ p, Grid positive (fun _ => low) F p ∧ ∀ i j, (∑ b, p b i j) = A i j) :=
  profile_iff hF h0 (supply positive) (test positive) A

end
end PartitionCuts.Pentagon
end

theorem Conjectures.ZeroErrorCodes.PentagonClassProfile :
  (by
  classical
  exact ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K]
    (F : K → K → (V → Bool) → Prop) (p : Bool) (A : K → K → ℝ),
    (∀ i j a b, (∀ v, a v = true → b v = true) → F i j a → F i j b) →
    (∀ i, ¬F i i (fun _ => false)) →
    let X := K × (V → Fin 5)
    let G := fun (Y : Type) (M : Y → Y → ℝ) =>
      ∃ (J : Type) (_ : Fintype J) (u : Y → J → ℝ), ∀ x y, M x y = ∑ j, u x j * u y j
    let E := fun (x y : V → Fin 5) v => decide
      (((x v).val+2) % 5 = (y v).val ∨ ((y v).val+2) % 5 = (x v).val)
    let D := fun (a b : V → Bool) => ∏ v, if a v && b v then -(1+Real.sqrt 5)/4 else (1:ℝ)
    (∃ W : X → X → ℝ, G X W ∧ (∑ x, W x x) = 1 ∧
      (∀ x y : X, x ≠ y → ¬F x.1 y.1 (E x.2 y.2) → W x y = 0) ∧
      (∀ x y, p = true → 0 ≤ W x y) ∧
      ∀ i j, (∑ x, ∑ y, W (i,x) (j,y)) = A i j) ↔
    (∃ w : (V → Bool) → K → K → ℝ, (∑ i, w (fun _ => false) i i) = 1 ∧
      (∀ b i j, (i ≠ j ∨ b ≠ (fun _ => false)) → ¬F i j b → w b i j = 0) ∧
      (∀ b i j, p = true → 0 ≤ w b i j) ∧
      (∀ a, G K (fun i j => ∑ b, w b i j * D a b)) ∧
      ∀ i j, (∑ b, w b i j) = A i j)) := by
  classical
  intro V K _ _ _ F p A hF h0 X G E D
  have h := PartitionCuts.Pentagon.profile_rules F hF h0 p A
  constructor
  · rintro ⟨W, hg, ht, hz, hs, ha⟩
    obtain ⟨w, hw, eq⟩ := h.mp ⟨W, ⟨hg, ht, hz, hs⟩, ha⟩
    exact ⟨w, hw.unit, hw.zero, hw.sign, hw.moments, eq⟩
  · rintro ⟨w, hu, hz, hs, hm, eq⟩
    obtain ⟨W, hw, he⟩ := h.mpr ⟨w, ⟨hu,hz,hs,hm⟩, eq⟩
    exact ⟨W, hw.gram, hw.trace, hw.zero, hw.sign, he⟩
