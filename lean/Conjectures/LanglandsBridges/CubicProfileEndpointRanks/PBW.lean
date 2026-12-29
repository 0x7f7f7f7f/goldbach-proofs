import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Words

section
/- The signed bracket makes the spans of right-nested commutators a
   positively graded Lie superalgebra inside the associative algebra. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}

def bracket (m n : ℕ) (x y : D) := x*y - (-1:D)^(m*n) * (y*x)

theorem signed_mem (S : Submodule K D) (m : ℕ) {x : D} (hx : x ∈ S) :
    (-1:D)^m * x ∈ S := by
  simpa only [Algebra.smul_def, map_pow, map_neg, map_one] using S.smul_mem ((-1:K)^m) hx

theorem bracket_add_left (m n : ℕ) (x y z : D) :
    bracket m n (x+y) z = bracket m n x z + bracket m n y z := by
  unfold bracket
  noncomm_ring

theorem bracket_add_right (m n : ℕ) (x y z : D) :
    bracket m n x (y+z) = bracket m n x y + bracket m n x z := by
  unfold bracket
  noncomm_ring

theorem bracket_smul_left (m n : ℕ) (c : K) (x y : D) :
    bracket m n (c • x) y = c • bracket m n x y := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem bracket_smul_right (m n : ℕ) (c : K) (x y : D) :
    bracket m n x (c • y) = c • bracket m n x y := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

set_option maxHeartbeats 1500000 in
theorem jacobi (m n : ℕ) (x y z : D) :
    bracket (m+1) n (bracket 1 m x y) z =
      bracket 1 (m+n) x (bracket m n y z) -
        (-1:D)^m * bracket m (n+1) y (bracket 1 n x z) := by
  simp only [bracket, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, pow_add]
  rcases neg_one_pow_eq_or (R := D) m with hm | hm <;>
    rcases neg_one_pow_eq_or (R := D) n with hn | hn <;>
    rcases neg_one_pow_eq_or (R := D) (m*n) with hmn | hmn <;>
    rw [hm,hn,hmn] <;> noncomm_ring

theorem letter_bracket (i : U) {n : ℕ} (hn : 0 < n) {y : D} (hy : y ∈ lies K X n) :
    bracket 1 n (X i) y ∈ lies K X (n+1) := by
  unfold lies at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,rfl,rfl⟩ := h
    cases l with
    | nil => contradiction
    | cons j l =>
      exact Submodule.subset_span ⟨i::j::l,rfl, by simp only [comb,bracket,Nat.one_mul]⟩
  | zero => simp [bracket]
  | add _ _ _ _ ha hb => rw [bracket_add_right]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [bracket_smul_right]; exact Submodule.smul_mem _ _ ha

theorem comb_bracket (l : List U) {n : ℕ} (hn : 0 < n) {y : D} (hy : y ∈ lies K X n) :
    bracket l.length n (comb X l) y ∈ lies K X (l.length+n) := by
  induction l generalizing n y with
  | nil => simp [bracket,comb]
  | cons i l ih =>
    cases l with
    | nil =>
      rw [List.length_singleton, comb,Nat.add_comm]
      exact letter_bracket i hn hy
    | cons j l =>
      let m := (j::l).length
      have he : comb X (i::j::l) = bracket 1 m (X i) (comb X (j::l)) := by
        rw [comb,bracket,Nat.one_mul]
      rw [he,List.length_cons,jacobi]
      apply Submodule.sub_mem
      · rw [Nat.add_right_comm]
        exact letter_bracket i (by omega) (ih hn hy)
      · apply signed_mem
        rw [Nat.add_assoc, Nat.add_comm 1 n]
        exact ih (Nat.succ_pos _) (letter_bracket i hn hy)

theorem bracket_mem {m n : ℕ} {x y : D} (hx : x ∈ lies K X m) (hn : 0 < n)
    (hy : y ∈ lies K X n) : bracket m n x y ∈ lies K X (m+n) := by
  unfold lies at hx
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨l,rfl,rfl⟩ := h; exact comb_bracket l hn hy
  | zero => simp [bracket]
  | add _ _ _ _ ha hb => rw [bracket_add_left]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [bracket_smul_left]; exact Submodule.smul_mem _ _ ha

end EPR.PBW
end
end

section
/- Isolate one nonempty block of a linear relation by a linear test. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D]

theorem isolate {ι κ : Type} (v : ι → D) (w : κ → D)
    (hw : LinearIndependent K w) (T : Module.End K D)
    {s t : Finset ι} (ht : t ⊆ s) (f : ι → K) (he : ∑ i ∈ s, f i • v i = 0)
    (hz : ∀ i ∈ s, i ∉ t → T (v i) = 0) (k : ↥t → κ) (hk : Function.Injective k)
    (hc : ∀ i : ↥t, ∃ c : K, c ≠ 0 ∧ T (v i.val) = c • w (k i)) :
    ∀ i ∈ t, f i = 0 := by
  classical
  choose c hne heq using hc
  have hu : ∑ i ∈ t, f i • T (v i) = 0 := by
    rw [Finset.sum_subset ht (fun i hi h => by rw [hz i hi h, smul_zero])]
    simpa only [map_sum,map_smul,map_zero] using congrArg T he
  have hv : ∑ i : ↥t, (f i.val * c i) • (w ∘ k) i = 0 := by
    rw [← Finset.sum_attach] at hu
    simpa only [heq,smul_smul,Function.comp_apply,Finset.attach_eq_univ] using hu
  intro i hi
  have ha := linearIndependent_iff'.mp (hw.comp k hk) Finset.univ
    (fun j => f j.val * c j) hv ⟨i,hi⟩ (Finset.mem_univ _)
  exact (mul_eq_zero.mp ha).resolve_right (hne _)

theorem first_zero {ι : Type} (v : ι → D) (h : ∀ i, v i = 1) (h₁ : (1:D) ≠ 0)
    (hs : ∀ i j : ι, i = j) : LinearIndependent K v := by
  apply linearIndependent_iff'.mpr
  intro s f he i hi
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => (hji (hs _ _)).elim), h] at he
  exact (smul_eq_zero.mp he).resolve_right h₁

end EPR.PBW
end
end

section
noncomputable section
namespace EPR.PBW
variable {l : ℕ → ℕ}

theorem wf_index : WellFounded (fun x y : Letter l => x < y) := by
  let key : Letter l → ℕ ×ₗ ℕ := fun x => toLex (x.fst,x.snd.val)
  refine (InvImage.wf key wellFounded_lt).mono ?_
  intro a b h
  apply Prod.Lex.lt_iff.mpr
  rcases Sigma.Lex.lt_def.mp h with h | ⟨e,h⟩
  · exact Or.inl h
  · obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    change i = j at e
    subst j
    exact Or.inr ⟨rfl, Fin.lt_def.mp h⟩

theorem wf_lists : WellFounded (List.Shortlex (fun x y : Letter l => x < y)) :=
  List.Shortlex.wf wf_index

theorem fault {s : List (Letter l)} (h : ¬ Ordered s) :
    ∃ (p t : List (Letter l)) (a b : Letter l), s = p ++ a::b::t ∧ ¬ before a b := by
  induction s with
  | nil => exact False.elim (h List.Pairwise.nil)
  | cons a s ih =>
    by_cases hs : Ordered s
    · cases s with
      | nil => exact False.elim (h (by simp [Ordered]))
      | cons b s =>
        refine ⟨[],s,a,b,rfl, fun hab => h (ordered_cons.mpr ⟨?_,hs⟩)⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact before_trans hab ((ordered_cons.mp hs).1 c hc)
    · obtain ⟨p,t,x,y,rfl,hxy⟩ := ih hs
      exact ⟨a::p,t,x,y,rfl,hxy⟩

theorem swap_lt (p t : List (Letter l)) {a b : Letter l} (h : b < a) :
    List.Shortlex (· < ·) (p ++ b::a::t) (p ++ a::b::t) :=
  by
    apply List.Shortlex.append_left
    exact List.Shortlex.of_lex (by simp) (List.Lex.rel h)

end EPR.PBW
end
end

section
noncomputable section
namespace EPR.PBW
namespace Sorted
variable {l : ℕ → ℕ} {n : ℕ}

theorem empty (s : Sorted l 0) : s.val = [] := by
  have he := s.property.2
  cases e : s.val with
  | nil => rfl
  | cons a t =>
    rw [e,weight_cons] at he
    have hp := degree_pos a
    omega

theorem ne_nil (hn : 0 < n) (s : Sorted l n) : s.val ≠ [] := by
  intro he
  have h := s.property.2
  rw [he,weight_nil] at h
  omega

def lead (hn : 0 < n) (s : Sorted l n) := s.val.head (ne_nil hn s)

theorem split (hn : 0 < n) (s : Sorted l n) : lead hn s :: s.val.tail = s.val :=
  List.cons_head_tail (ne_nil hn s)

theorem ordered (hn : 0 < n) (s : Sorted l n) : Ordered (lead hn s :: s.val.tail) := by
  rw [split]
  exact s.property.1

theorem remains (hn : 0 < n) (s : Sorted l n) :
    weight s.val.tail = n - degree (lead hn s) := by
  have he : weight (lead hn s :: s.val.tail) = n := (congrArg weight (split hn s)).trans s.property.2
  rw [weight_cons] at he
  omega

def rest (hn : 0 < n) (s : Sorted l n) (a : Letter l) (h : lead hn s = a) :
    Sorted l (n-degree a) :=
  ⟨s.val.tail,(ordered_cons.mp (ordered hn s)).2, by rw [remains hn, h]⟩

theorem extend (hn : 0 < n) (s : Sorted l n) (a : Letter l) (h : lead hn s = a) :
    a :: (rest hn s a h).val = s.val := by
  subst a
  exact split hn s

theorem later (hn : 0 < n) {s : Sorted l n} {a : Letter l} (h : a < lead hn s) :
    ∀ b ∈ s.val, a < b := by
  intro b hb
  rw [← split hn s] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact h.trans_le (before_le ((ordered_cons.mp (ordered hn s)).1 b hb))

end Sorted
end EPR.PBW
end
end

section
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}

theorem word_mem (K : Type) [Field K] [Algebra K D] (X : U → D) (s : List U) :
    word X s ∈ words K X s.length := Submodule.subset_span ⟨s,rfl,rfl⟩

theorem words_mul {m n : ℕ} {x y : D} (hx : x ∈ words K X m) (hy : y ∈ words K X n) :
    x*y ∈ words K X (m+n) := by
  unfold words at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem _ _ h g =>
    obtain ⟨s,rfl,rfl⟩ := h
    obtain ⟨t,rfl,rfl⟩ := g
    exact Submodule.subset_span ⟨s++t, List.length_append, (word_append X s t).symm⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left _ _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | smul_right _ _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

theorem base_word (K : Type) [Field K] [Algebra K D] (X : U → D) (i : U) :
    X i ∈ words K X 1 := Submodule.subset_span ⟨[i],rfl, by simp [word]⟩

theorem lies_le (K : Type) [Field K] [Algebra K D] (X : U → D) (n : ℕ) :
    lies K X n ≤ words K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl,rfl⟩
  induction s with
  | nil => simp [comb]
  | cons i s ih =>
    cases s with
    | nil => exact base_word K X i
    | cons j s =>
      rw [comb, List.length_cons]
      apply Submodule.sub_mem
      · rw [Nat.add_comm]; exact words_mul (base_word K X i) ih
      · exact signed_mem _ _ (words_mul ih (base_word K X i))

variable (K) (X)
def sizes (n : ℕ) := Module.finrank K ↥(lies K X n)

theorem sizes_bound (n : ℕ) : sizes K X n ≤ 27^n := by
  let f := fun c : Fin n → U => word X (List.ofFn c)
  have le : words K X n ≤ Submodule.span K (Set.range f) := by
    apply Submodule.span_mono
    rintro _ ⟨s,rfl,rfl⟩
    exact ⟨s.get, by simp [f]⟩
  let := Module.Finite.span_of_finite K (Set.finite_range f)
  refine (Submodule.finrank_mono ((lies_le K X n).trans le)).trans ?_
  exact (finrank_range_le_card (R := K) f).trans_eq (by simp [U])

def basis (n : ℕ) : Module.Basis (Fin (sizes K X n)) K ↥(lies K X n) := by
  let := lies_module_finite K X n
  exact Module.finBasis K _

abbrev Index := Letter (sizes K X)

def value (a : Index K X) : D := (basis K X (degree a) a.snd).val

def product (s : List (Index K X)) : D := (s.map (value K X)).prod

theorem value_lie (a : Index K X) : value K X a ∈ lies K X (degree a) :=
  (basis K X _ a.snd).property

theorem value_word (a : Index K X) : value K X a ∈ words K X (degree a) :=
  lies_le K X _ (value_lie K X a)

@[simp] theorem product_nil : product K X [] = 1 := rfl
theorem product_cons (a : Index K X) (s : List (Index K X)) :
    product K X (a::s) = value K X a * product K X s := by simp [product]

theorem product_append (s t : List (Index K X)) :
    product K X (s++t) = product K X s * product K X t := by simp [product]

theorem product_mem (s : List (Index K X)) : product K X s ∈ words K X (weight s) := by
  induction s with
  | nil => exact word_mem K X []
  | cons a s ih => rw [weight_cons, product_cons]; exact words_mul (value_word K X a) ih

theorem by_values {S : Submodule K D} {n : ℕ} (hn : 0 < n)
    (f : D →ₗ[K] D) (h : ∀ a : Index K X, degree a = n → f (value K X a) ∈ S)
    {x : D} (hx : x ∈ lies K X n) : f x ∈ S := by
  cases n with
  | zero => contradiction
  | succ n =>
    let b := basis K X (n+1)
    have he := congrArg (lies K X (n+1)).subtype (b.sum_repr ⟨x,hx⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at he
    rw [← he,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact S.smul_mem _ (h (toLex ⟨n,i⟩) rfl)

end EPR.PBW
end
end

section
/- A parity map and a representation on the space of linear endomorphisms.
   The parity map need only act with the right signs on homogeneous words.
   No spanning or direct sum hypothesis on the ambient algebra is used. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}

theorem parity_words {σ : D →ₐ[K] D} (hs : ∀ i, σ (X i) = -X i)
    {n : ℕ} {z : D} (hz : z ∈ words K X n) : σ z = (-1:D)^n * z := by
  unfold words at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s,rfl,rfl⟩ := h
    induction s with
    | nil => simp [word]
    | cons i s ih =>
      rw [word_cons, map_mul, hs, ih, List.length_cons, pow_succ]
      rcases neg_one_pow_eq_or (R := D) s.length with he | he <;> simp [he]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, mul_add]
  | smul _ _ _ ha => rw [map_smul, ha, mul_smul_comm]

theorem parity_exists (hX : Universal K X) : ∃ σ : D →ₐ[K] D, ∀ i, σ (X i) = -X i := by
  apply hX.2 D (fun i => -X i)
  obtain ⟨p,hp⟩ := hX.1
  exact ⟨p, fun i j => by simpa only [neg_mul_neg] using hp i j⟩

abbrev Op (K D : Type) [Field K] [Ring D] [Algebra K D] :=
  Module.End K (Module.End K D)

def twisted (σ : D →ₐ[K] D) : D →ₗ[K] Op K D where
  toFun x := {
    toFun F := {
      toFun z := F (z*x) + x*F (σ z)
      map_add' := by
        intro z w
        simp only [add_mul, map_add, mul_add]
        abel
      map_smul' := by
        intro c z
        simp only [smul_mul_assoc, map_smul, mul_smul_comm, RingHom.id_apply, smul_add]
    }
    map_add' := by
      intro F G
      ext z
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add]
      abel
    map_smul' := by
      intro c F
      ext z
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply, mul_smul_comm, smul_add]
  }
  map_add' := by
    intro x y
    ext F z
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add, map_add]
    abel
  map_smul' := by
    intro c x
    ext F z
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      mul_smul_comm, smul_mul_assoc, map_smul, smul_add]

theorem twisted_apply (σ : D →ₐ[K] D) (x : D) (F : Module.End K D) (z : D) :
    twisted σ x F z = F (z*x) + x*F (σ z) := rfl

theorem twisted_pair (σ : D →ₐ[K] D) {x y : D} (hx : σ x = -x) (hy : σ y = -y) :
    twisted σ x * twisted σ y + twisted σ y * twisted σ x =
      twisted (σ.comp σ) (x*y+y*x) := by
  ext F z
  simp only [LinearMap.add_apply, mul_apply_eq_comp, twisted_apply, AlgHom.comp_apply,
    map_mul, hx, hy, mul_add, mul_neg, map_add, map_neg, mul_assoc]
  abel

theorem twisted_letters {σ : D →ₐ[K] D} (hs : ∀ i, σ (X i) = -X i)
    (hx : Letters K X) : Letters K (fun i => twisted σ (X i)) := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨fun t => twisted (σ.comp σ) (p t), fun i j => ?_⟩
  rw [twisted_pair σ (hs i) (hs j), hp, map_sum]
  simp only [map_smul]

end EPR.PBW
end
end

section
/- The universal property evaluates each generator as a monomial of
   degree one. Extracting a coefficient then projects onto one word
   length, even before independence of the ordered products is known. -/

noncomputable section
namespace EPR.PBW

variable {K D : Type} [Field K] [Ring D] [Algebra K D]

def markDegree (K : Type) [Field K] [Algebra K D] (n : ℕ) : D →ₗ[K] Polynomial D :=
  (Polynomial.monomial n).restrictScalars K

theorem mark_mul (K : Type) [Field K] [Algebra K D] (n m : ℕ) (x y : D) :
    markDegree K n x * markDegree K m y = markDegree K (n+m) (x*y) :=
  Polynomial.monomial_mul_monomial n m x y

theorem mark_letters {X : U → D} (hX : Letters K X) :
    Letters K (fun i => markDegree K 1 (X i)) := by
  obtain ⟨p,hp⟩ := hX
  refine ⟨fun t => markDegree K 2 (p t), ?_⟩
  intro i j
  rw [mark_mul, mark_mul, ← map_add, hp, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact map_smul (markDegree K 2) _ _

theorem mark_image {X : U → D} {F : D →ₐ[K] Polynomial D}
    (hF : ∀ i, F (X i) = markDegree K 1 (X i)) (w : List U) :
    F (word X w) = markDegree K w.length (word X w) := by
  induction w with
  | nil =>
    rw [show word X [] = 1 from rfl, map_one]
    exact Polynomial.monomial_zero_one.symm
  | cons i w ih =>
    rw [word_cons, map_mul, hF, ih, mark_mul, List.length_cons, Nat.add_comm 1]

theorem mark_words {X : U → D} {F : D →ₐ[K] Polynomial D}
    (hF : ∀ i, F (X i) = markDegree K 1 (X i)) (n : ℕ)
    {x : D} (hx : x ∈ words K X n) : F x = markDegree K n x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl,rfl⟩ := hy
    exact mark_image hF w
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

theorem selector_same {X : U → D} {a b : Index K X} {L : D →ₗ[K] K}
    (hL : L.comp (lies K X (degree a)).subtype = (basis K X (degree a)).coord a.snd)
    (h : degree a = degree b) :
    L (value K X b) = if a = b then 1 else 0 := by
  obtain ⟨⟨n,i⟩,rfl⟩ := toLex.surjective a
  obtain ⟨⟨m,j⟩,rfl⟩ := toLex.surjective b
  have hnm : n = m := Nat.succ.inj h
  subst m
  have he := DFunLike.congr_fun hL (basis K X (n+1) j)
  change L (basis K X (n+1) j).val =
    (basis K X (n+1)).coord i (basis K X (n+1) j) at he
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at he
  refine he.trans ?_
  change (if j = i then (1 : K) else 0) =
    if (toLex ⟨n,i⟩ : Index K X) = toLex ⟨n,j⟩ then 1 else 0
  by_cases hij : i = j
  · subst j; simp
  · have hn : (toLex ⟨n,i⟩ : Index K X) ≠ toLex ⟨n,j⟩ := by
      intro heq
      exact hij (eq_of_heq (Sigma.mk.inj (toLex.injective heq)).2)
    simp [hn, Ne.symm hij]

theorem selector (X : U → D) (hX : Universal K X) (a : Index K X) :
    ∃ π : D →ₗ[K] K,
      (∀ b : Index K X, π (value K X b) = if a = b then 1 else 0) ∧
      ∀ n : ℕ, degree a ≠ n → ∀ x ∈ words K X n, π x = 0 := by
  obtain ⟨F,hF⟩ := hX.2 (Polynomial D) _ (mark_letters hX.1)
  obtain ⟨L,hL⟩ := ((basis K X (degree a)).coord a.snd).exists_extend
  let c : Polynomial D →ₗ[K] D := (Polynomial.lcoeff D (degree a)).restrictScalars K
  let π := L.comp (c.comp F.toLinearMap)
  have hp : ∀ n, ∀ x ∈ words K X n, π x = if degree a = n then L x else 0 := by
    intro n x hx
    change L ((F x).coeff (degree a)) = _
    rw [mark_words hF n hx]
    change L ((Polynomial.monomial n x).coeff (degree a)) = _
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : degree a = n
    · subst n; simp
    · simp [h, Ne.symm h]
  refine ⟨π, ?_, fun n hn x hx => (hp n x hx).trans (ite_eq_right hn)⟩
  intro b
  rw [hp _ _ (value_word K X b)]
  by_cases h : degree a = degree b
  · rw [ite_eq_left h]
    exact selector_same hL h
  · rw [ite_eq_right h, ite_eq_right (show a ≠ b from fun e => h (congrArg degree e))]

end EPR.PBW
end
end

section
/- A triangular straightening argument. The commutator costs one fewer
   factor; at the same length, every exchange decreases shortlex. -/
noncomputable section
namespace EPR.PBW
variable (K : Type) [Field K] {D : Type} [Ring D] [Algebra K D] (X : U → D)

def orderedWord (n : ℕ) (s : Sorted (sizes K X) n) := product K X s.val

def sortedSpan (n : ℕ) := Submodule.span K (Set.range (orderedWord K X n))

theorem span_le (n : ℕ) : sortedSpan K X n ≤ words K X n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  have he := product_mem K X s.val
  rw [s.property.2] at he
  exact he

def surround (u v : D) : D →ₗ[K] D :=
  (LinearMap.mulLeft K u).comp (LinearMap.mulRight K v)

theorem bracket_step (p t : List (Index K X)) (a b : Index K X)
    (ih : ∀ s, List.Shortlex (· < ·) s (p ++ a::b::t) →
      product K X s ∈ sortedSpan K X (weight s)) :
    (product K X (p ++ a::b::t)) - (-1:D)^(degree a * degree b) *
      product K X (p ++ b::a::t) ∈ sortedSpan K X (weight (p ++ a::b::t)) := by
  let f := surround K (product K X p) (product K X t)
  have eq : product K X (p ++ a::b::t) - (-1:D)^(degree a * degree b) *
      product K X (p ++ b::a::t) = f (bracket (degree a) (degree b) (value K X a) (value K X b)) := by
    simp only [f,surround, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, product_append, product_cons, bracket]
    rcases neg_one_pow_eq_or (R := D) (degree a * degree b) with h | h <;> rw [h] <;> noncomm_ring
  rw [eq]
  apply by_values K X (Nat.add_pos_left (degree_pos a) _) f _
    (bracket_mem (value_lie K X a) (degree_pos b) (value_lie K X b))
  intro c hc
  have he : weight (p ++ a::b::t) = weight (p ++ c::t) := by
    simp only [weight_append, weight_cons, hc, Nat.add_assoc]
  rw [he]
  simpa only [f, surround, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, product_append,product_cons] using
    ih (p ++ c::t) (List.Shortlex.of_length_lt (by simp))

theorem straight [CharZero K] (s : List (Index K X)) :
    product K X s ∈ sortedSpan K X (weight s) := by
  induction s using wf_lists.induction with
  | h s ih =>
    by_cases hs : Ordered s
    · exact Submodule.subset_span ⟨⟨s,hs,rfl⟩,rfl⟩
    obtain ⟨p,t,a,b,rfl,hab⟩ := fault hs
    have hm := bracket_step K X p t a b ih
    rcases lt_trichotomy a b with h | rfl | h
    · exact (hab (.inl h)).elim
    · have ho : Odd (degree a) := Nat.not_even_iff_odd.mp (fun h => hab (.inr ⟨rfl,h⟩))
      rw [(ho.mul ho).neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_smul K] at hm
      exact (Submodule.smul_mem_iff _ (two_ne_zero : (2:K) ≠ 0)).mp hm
    · have he : weight (p ++ b::a::t) = weight (p ++ a::b::t) := by
        simp only [weight_append,weight_cons]; omega
      have h' := ih _ (swap_lt p t h)
      rw [he] at h'
      simpa only [sub_add_cancel] using
        Submodule.add_mem _ hm (signed_mem _ (degree a * degree b) h')

theorem expand_word {S : Submodule K D} (l : List U)
    (h : ∀ t : List (Index K X), weight t = l.length → product K X t ∈ S) :
    word X l ∈ S := by
  suffices he : ∀ p : List (Index K X),
      (∀ t : List (Index K X), weight t = l.length → product K X (p++t) ∈ S) →
      product K X p * word X l ∈ S by
    simpa only [product_nil,one_mul] using he [] (by simpa using h)
  clear h
  induction l with
  | nil =>
    intro p hp
    simpa [word] using hp [] rfl
  | cons i l ih =>
    intro p hp
    rw [word_cons]
    let f := surround K (product K X p) (word X l)
    have hmem : X i ∈ lies K X 1 := Submodule.subset_span ⟨[i],rfl,rfl⟩
    refine by_values K X (Nat.succ_pos 0) f ?_ hmem
    intro a ha
    have hm := ih (p++[a]) (by
      intro t ht
      rw [List.append_assoc, List.singleton_append]
      exact hp _ (by rw [weight_cons,ha,ht,List.length_cons,Nat.add_comm]))
    simpa only [f,surround,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply,product_append,product_cons,product_nil,mul_one,mul_assoc] using hm

theorem sorted_eq [CharZero K] (n : ℕ) : sortedSpan K X n = words K X n := by
  refine le_antisymm (span_le K X n) (Submodule.span_le.mpr ?_)
  rintro _ ⟨l,rfl,rfl⟩
  exact expand_word K X l fun t ht => ht ▸ straight K X t

end EPR.PBW
end
end

section
/- A homogeneous coordinate in minimum degree acts on products via the
   primitive action. After the first nonempty input, all further products
   on that input have too high a degree to be detected by the coordinate. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}

structure Detector (a : Index K X) where
  coord : D →ₗ[K] K
  selected : ∀ b : Index K X, coord (value K X b) = if a = b then 1 else 0
  other : ∀ n : ℕ, degree a ≠ n → ∀ x ∈ words K X n, coord x = 0
  action : D →ₐ[K] Module.End K (Module.End K D)
  act : ∀ {m n : ℕ} {x z : D}, 0 < m → x ∈ lies K X m → z ∈ words K X n →
    ∀ F : Module.End K D, action x F z = F (z*x) + (-1:D) ^ (m*n) * (x*F z)

namespace Detector
variable {a : Index K X} (p : Detector a)

def sample : Module.End K D where
  toFun z := p.coord z • (1:D)
  map_add' _ _ := by rw [map_add,add_smul]
  map_smul' _ _ := by rw [map_smul,smul_assoc]; rfl

def test : Module.End K D where
  toFun x := p.action x p.sample 1
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

theorem test_nil : p.test (product K X []) = 0 := by
  have he := p.other 0 (degree_pos a).ne' 1 (word_mem K X [])
  change p.action (product K X []) p.sample 1 = 0
  rw [product_nil,map_one p.action]
  change p.coord 1 • (1:D) = 0
  rw [he,zero_smul]

theorem shifted (s : List (Index K X)) (hs : ∀ b ∈ s, a ≤ b)
    {n : ℕ} {z : D} (hz : z ∈ words K X n) (hn : degree a ≤ n) :
    p.action (product K X s) p.sample z =
      (-1:D)^(weight s * n) * (product K X s * p.sample z) := by
  induction s generalizing n z with
  | nil => simp
  | cons b s ih =>
    have ht : ∀ c ∈ s, a ≤ c := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    have hpos := degree_pos b
    have hword := words_mul hz (value_word K X b)
    have he : p.sample (z * value K X b) = 0 := by
      change p.coord _ • (1:D) = 0
      rw [p.other _ (by omega) _ hword,zero_smul]
    rw [product_cons, map_mul, mul_apply_eq_comp, p.act hpos (value_lie K X b) hz,
      ih ht hword (by omega), he, mul_zero,mul_zero,zero_add, ih ht hz hn,
      weight_cons,Nat.add_mul,pow_add]
    have hc : Commute (value K X b) ((-1:D)^(weight s*n)) := (Commute.neg_one_right _).pow_right _
    simp only [mul_assoc]
    rw [← mul_assoc (value K X b) ((-1:D)^(weight s*n)),hc.eq,mul_assoc]

theorem step (b : Index K X) (s : List (Index K X)) (hab : a ≤ b)
    (hs : ∀ c ∈ s, a ≤ c) :
    p.test (product K X (b::s)) =
      (-1:D)^(weight s * degree b) * (product K X s * (if a=b then 1 else 0)) +
        value K X b * p.test (product K X s) := by
  have he : p.sample (value K X b) = if a=b then 1 else 0 := by
    change p.coord _ • (1:D) = _
    rw [p.selected]; split <;> simp
  have h₁ : (1:D) ∈ words K X 0 := word_mem K X []
  change p.action (product K X (b::s)) p.sample 1 = _
  rw [product_cons, map_mul, mul_apply_eq_comp, p.act (degree_pos b) (value_lie K X b) h₁,
    one_mul, p.shifted s hs (value_word K X b) (degree_mono hab), he, Nat.mul_zero,
    pow_zero,one_mul]
  rfl

theorem miss (s : List (Index K X)) (hs : ∀ b ∈ s, a < b) :
    p.test (product K X s) = 0 := by
  induction s with
  | nil => exact p.test_nil
  | cons b s ih =>
    have hab := hs b List.mem_cons_self
    have ht : ∀ c ∈ s, a < c := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    rw [p.step b s hab.le (fun c hc => (ht c hc).le), ite_eq_right hab.ne, ih ht]
    simp

end Detector
end EPR.PBW
end
end

section
/- Evaluation of the signed commutator. The mixed terms cancel with
   opposite signs, leaving the action of the commutator itself. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}

def ActionAt (X : U → D) (T : D →ₐ[K] Op K D) (m : ℕ) (x : D) : Prop :=
  ∀ {n : ℕ} {z : D}, z ∈ words K X n → ∀ F : Module.End K D,
    T x F z = F (z*x) + (-1:D)^(m*n) * (x*F z)

set_option maxHeartbeats 2000000 in
theorem action_signs (m n : ℕ) (x y z : D) (F : Module.End K D) :
    F (z*x*y) + (-1:D)^(m*(n+1)) * (y*F (z*x)) +
      (-1:D)^n*(x*(F (z*y) + (-1:D)^(m*n) * (y*F z))) -
    (-1:D)^m * (F (z*y*x) + (-1:D)^(n+m) * (x*F (z*y)) +
      (-1:D)^(m*n)*(y*(F (z*x) + (-1:D)^n * (x*F z)))) =
    F (z * bracket 1 m x y) + (-1:D)^((m+1)*n) * (bracket 1 m x y * F z) := by
  simp only [bracket, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, pow_add]
  rcases neg_one_pow_eq_or (R := D) m with hm | hm <;>
    rcases neg_one_pow_eq_or (R := D) n with hn | hn <;>
    rcases neg_one_pow_eq_or (R := D) (m*n) with hmn | hmn <;>
    rw [hm, hn, hmn] <;>
    simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg, mul_one, one_mul,
      map_sub, map_neg, mul_assoc] <;> abel

theorem action_bracket_eval (T : D →ₐ[K] Op K D) (m : ℕ) (x y z : D) (F : Module.End K D) :
    T (bracket 1 m x y) F z = T x (T y F) z - (-1:D)^m * T y (T x F) z := by
  have he : bracket 1 m x y = x*y - ((-1:K)^m) • (y*x) := by
    simp only [bracket, Nat.one_mul, Algebra.smul_def, map_pow, map_neg, map_one]
  rw [he, map_sub, map_smul, map_mul, map_mul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  simp only [Algebra.smul_def,
    map_pow, map_neg, map_one]

theorem ActionAt.bracket_step {T : D →ₐ[K] Op K D} {m : ℕ} {x y : D}
    (hx : ActionAt X T 1 x) (hy : ActionAt X T m y)
    (hxw : x ∈ words K X 1) (hyw : y ∈ words K X m) :
    ActionAt X T (m+1) (bracket 1 m x y) := by
  intro n z hz F
  rw [action_bracket_eval, hx hz, hy (words_mul hz hxw), hy hz, hy hz,
    hx (words_mul hz hyw), hx hz]
  simp only [Nat.one_mul]
  exact action_signs m n x y z F

end EPR.PBW
end
end

section
noncomputable section
namespace EPR.PBW.Detector
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}
variable {a : Index K X} (p : Detector a)

theorem head_rule (s : List (Index K X)) (hs : Ordered (a::s)) :
    p.test (product K X (a::s)) =
      ((-1:K)^(weight s * degree a)) • product K X s + value K X a * p.test (product K X s) := by
  rw [p.step a s le_rfl (fun b hb => before_le ((ordered_cons.mp hs).1 b hb)),
    ite_eq_left rfl, mul_one, Algebra.smul_def, map_pow,map_neg,map_one]

theorem multiplicity (s : List (Index K X)) (hs : Ordered (a::s)) :
    ∃ m : ℕ, p.test (product K X (a::s)) =
      (((m:K)+1) * (-1:K)^(weight s * degree a)) • product K X s := by
  induction s with
  | nil =>
    refine ⟨0, ?_⟩
    rw [p.head_rule [] hs, p.test_nil, mul_zero, add_zero, Nat.cast_zero,zero_add,one_mul]
  | cons b s ih =>
    have hp := ordered_cons.mp hs
    have hab := hp.1 b List.mem_cons_self
    rw [p.head_rule _ hs]
    rcases hab with hab | ⟨rfl,ha⟩
    · have ht : ∀ c ∈ b::s, a < c := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact hab.trans_le (before_le ((ordered_cons.mp hp.2).1 c hc))
      exact ⟨0, by rw [p.miss _ ht, mul_zero, add_zero, Nat.cast_zero,zero_add,one_mul]⟩
    · obtain ⟨m,hm⟩ := ih hp.2
      refine ⟨m+1, ?_⟩
      rw [hm, weight_cons, (ha.mul_left _).neg_one_pow, (ha.mul_left _).neg_one_pow,
        mul_one, mul_one, one_smul, product_cons, mul_smul_comm, Nat.cast_add,Nat.cast_one]
      rw [add_smul ((m:K)+1) 1, one_smul, add_comm]

theorem hit [CharZero K] (s : List (Index K X)) (hs : Ordered (a::s)) :
    ∃ c : K, c ≠ 0 ∧ p.test (product K X (a::s)) = c • product K X s := by
  obtain ⟨m,hm⟩ := p.multiplicity s hs
  have hn : (m:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact ⟨_, mul_ne_zero hn (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),hm⟩

end EPR.PBW.Detector
end
end

section
/- Extend the generator formula first to right-nested brackets and then
   by linearity to each Lie component. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {X : U → D}

theorem action_comb {T : D →ₐ[K] Op K D} (ht : ∀ i, ActionAt X T 1 (X i)) (s : List U) :
    ActionAt X T s.length (comb X s) := by
  induction s with
  | nil =>
    intro n z _ F
    simp [comb]
  | cons i s ih =>
    cases s with
    | nil => exact ht i
    | cons j s =>
      have hw : comb X (j::s) ∈ words K X (j::s).length :=
        lies_le K X _ (Submodule.subset_span ⟨j::s, rfl, rfl⟩)
      have he : comb X (i::j::s) = bracket 1 (j::s).length (X i) (comb X (j::s)) := by
        rw [comb, bracket, Nat.one_mul]
      rw [he]
      intro n z hz F
      exact ActionAt.bracket_step (ht i) ih (base_word K X i) hw hz F

theorem action_lies {T : D →ₐ[K] Op K D} (ht : ∀ i, ActionAt X T 1 (X i))
    {m : ℕ} {x : D} (hx : x ∈ lies K X m) : ActionAt X T m x := by
  unfold lies at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, rfl, rfl⟩ := h
    exact action_comb ht s
  | zero =>
    intro n z _ F
    simp
  | add _ _ _ _ ha hb =>
    intro n z hz F
    simp only [map_add, LinearMap.add_apply, ha hz, hb hz, mul_add, add_mul]
    abel
  | smul _ _ _ ha =>
    intro n z hz F
    simp only [map_smul, LinearMap.smul_apply, ha hz, smul_mul_assoc, mul_smul_comm, smul_add]

theorem exists_action (X : U → D) (hX : Universal K X) :
    ∃ T : D →ₐ[K] Module.End K (Module.End K D),
      ∀ {m n : ℕ} {x z : D}, 0 < m → x ∈ lies K X m → z ∈ words K X n →
        ∀ F : Module.End K D, T x F z = F (z*x) + (-1:D)^(m*n) * (x*F z) := by
  obtain ⟨σ, hs⟩ := parity_exists hX
  obtain ⟨T, ht⟩ := hX.2 (Op K D) (fun i => twisted σ (X i)) (twisted_letters hs hX.1)
  have hg : ∀ i, ActionAt X T 1 (X i) := by
    intro i n z hz F
    rw [ht, twisted_apply, parity_words hs hz, Nat.one_mul]
    rcases neg_one_pow_eq_or (R := D) n with h | h <;> simp [h]
  exact ⟨T, fun _ hx hz => action_lies hg hx hz⟩

end EPR.PBW
end
end

section
/- A nonzero relation has a least initial letter among its supported words.
   Testing at this letter annihilates every other block. Deleting the first
   letter in the surviving block reduces the weight and is injective. -/
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]
variable (X : U → D)

theorem nonzero (hX : Universal K X) : (1:D) ≠ 0 := by
  have hz : Letters K (fun _ => (0:K)) := ⟨fun _ => 0, by intro i j; simp⟩
  obtain ⟨f,_⟩ := hX.2 K _ hz
  intro h
  exact one_ne_zero (α := K) (by simpa only [map_one,map_zero] using congrArg f h)

theorem independent (hX : Universal K X)
    (hdet : ∀ a : Index K X, Nonempty (Detector a)) (n : ℕ) :
    LinearIndependent K (orderedWord K X n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact first_zero _ (fun i => by rw [orderedWord, Sorted.empty, product_nil]) (nonzero X hX)
        (fun i j => Subtype.ext ((Sorted.empty i).trans (Sorted.empty j).symm))
    have hn' := Nat.pos_of_ne_zero hn
    apply linearIndependent_iff'.mpr
    intro s f he i hi
    by_contra hf
    let support := s.filter (fun x => f x ≠ 0)
    have hsub : support ⊆ s := Finset.filter_subset _ _
    have hu : ∑ x ∈ support, f x • orderedWord K X n x = 0 := by
      refine (Finset.sum_subset hsub ?_).trans he
      intro x hx h
      have hzero : f x = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨hx,h'⟩)
      rw [hzero,zero_smul]
    obtain ⟨j,hj,hmin⟩ := support.exists_min_image (Sorted.lead hn')
      ⟨i,Finset.mem_filter.mpr ⟨hi,hf⟩⟩
    let a := Sorted.lead hn' j
    let t := support.filter (fun x => Sorted.lead hn' x = a)
    have ht : t ⊆ support := Finset.filter_subset _ _
    have hlead : ∀ x : ↥t, Sorted.lead hn' x.val = a :=
      fun x => (Finset.mem_filter.mp x.property).2
    let k := fun x : ↥t => Sorted.rest hn' x.val a (hlead x)
    have hex : ∀ x : ↥t, a :: (k x).val = x.val.val :=
      fun x => Sorted.extend hn' x.val a (hlead x)
    have hki : Function.Injective k := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      rw [← hex x,← hex y,h]
    obtain ⟨p⟩ := hdet a
    have hv := ih (n - degree a) (Nat.sub_lt hn' (degree_pos a))
    have hzero : ∀ x ∈ t, f x = 0 := by
      refine isolate (orderedWord K X n) (orderedWord K X _) hv p.test ht f hu ?_ k hki ?_
      · intro x hx h
        have hlt : a < Sorted.lead hn' x :=
          lt_of_le_of_ne (hmin x hx) (fun e => h (Finset.mem_filter.mpr ⟨hx,e.symm⟩))
        exact p.miss x.val (Sorted.later hn' hlt)
      · intro x
        have hm : Ordered (a :: (k x).val) := by rw [hex x]; exact x.val.property.1
        change ∃ c : K, c ≠ 0 ∧ p.test (product K X x.val.val) = c • product K X (k x).val
        rw [← hex x]
        exact p.hit _ hm
    exact (Finset.mem_filter.mp hj).2 (hzero j (Finset.mem_filter.mpr ⟨hj,rfl⟩))

theorem counted (hX : Universal K X) (hdet : ∀ a : Index K X, Nonempty (Detector a))
    (n : ℕ) :
    Finite (Sorted (sizes K X) n) ∧
      Module.finrank K ↥(words K X n) = Nat.card (Sorted (sizes K X) n) := by
  have hi := independent X hX hdet n
  let v : Sorted (sizes K X) n → ↥(words K X n) := fun i =>
    ⟨orderedWord K X n i, span_le K X n (Submodule.subset_span ⟨i,rfl⟩)⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp (words K X n).subtype hi
  let := words_module_finite K X n
  let := hv.finite
  let := Fintype.ofFinite (Sorted (sizes K X) n)
  refine ⟨hv.finite, ?_⟩
  rw [← sorted_eq K X n, sortedSpan, finrank_span_eq_card hi, Nat.card_eq_fintype_card]

end EPR.PBW
end
end

section
noncomputable section
namespace EPR.PBW
variable {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]

theorem basis_count (X : U → D) (hX : Universal K X) (n : ℕ) :
    Finite (Sorted (sizes K X) n) ∧
      Module.finrank K ↥(words K X n) = Nat.card (Sorted (sizes K X) n) := by
  obtain ⟨T,act⟩ := exists_action X hX
  apply counted X hX _ n
  intro a
  obtain ⟨π,hπ,ho⟩ := selector X hX a
  exact ⟨⟨π,hπ,ho,T,act⟩⟩

end EPR.PBW
end
end
