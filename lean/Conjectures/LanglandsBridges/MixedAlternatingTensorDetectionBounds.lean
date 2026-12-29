import Mathlib

noncomputable section
open Classical Finset
namespace AltDetection

section
variable {j n m : ℕ}

abbrev Word (j : ℕ) := Fin j → Fin 27
abbrev Increasing (j : ℕ) := {y : Word j // Monotone y}

def embed (x : Increasing j) : Fin j ↪o Fin (j+26) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val + (x.val i).val, by omega⟩) (by
    intro i l hi
    have := x.property hi.le
    simp only [Fin.mk_lt_mk]
    omega)

theorem mono_card : Fintype.card (Increasing j) ≤ Nat.choose (j+26) 26 := by
  let enc : Increasing j → {s : Finset (Fin (j+26)) // s.card = j} :=
    fun x => ⟨univ.image (embed x),by rw [card_image_of_injective _ (embed x).injective]; simp⟩
  have inj : Function.Injective enc := by
    intro x y e
    have ej : univ.image (embed x) = univ.image (embed y) := congrArg Subtype.val e
    have eq : embed x = embed y := by
      apply OrderEmbedding.range_eq_iff.mp
      simpa only [coe_image,coe_univ,Set.image_univ] using
        congrArg (fun s : Finset _ => (s : Set (Fin (j+26)))) ej
    apply Subtype.ext
    funext i
    have : (embed x i).val = (embed y i).val := by rw [eq]
    exact Fin.ext (Nat.add_left_cancel this)
  have h := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_finset_len,Fintype.card_fin,← Nat.choose_symm (show j ≤ j+26 by omega),
    Nat.add_sub_cancel_left] at h
  exact h

def hits (x y : Word j) := (univ.filter (fun i => x i = y i)).card

def Good (m : ℕ) (x : Word j) := ∀ y : Increasing j, hits x y.val ≤ m

def Falling (p : Fin j → Fin m) (x : Word j) :=
  ∀ i l : Fin j, i < l → p i = p l → x l < x i
end

section
variable {j n m : ℕ}

/-- Rank earlier matches that can be continued by the letter at position i. -/
theorem layers {x : Word j} (hx : Good m x) : ∃ p : Fin j → Fin m, Falling p x := by
  classical
  let S (i : Fin j) := univ.filter (fun y : Increasing j => ∀ k, y.val k ≤ x i)
  let B (i : Fin j) (y : Increasing j) := univ.filter fun k => k < i ∧ x k = y.val k
  have ne (i) : (S i).Nonempty := by
    refine ⟨⟨fun _ => 0, monotone_const⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun _ => Fin.zero_le _
  choose y hy best using fun i => exists_max_image (S i) (fun z => (B i z).card) (ne i)
  have enlarge (i : Fin j) : ∃ z : Increasing j, (∀ k, z.val k ≤ x i) ∧ z.val i = x i ∧
      B i (y i) ⊆ univ.filter (fun k => x k = z.val k) := by
    have bd := (mem_filter.mp (hy i)).2
    let z : Word j := fun k => if k < i then (y i).val k else x i
    have hz : Monotone z := by
      intro k l h
      unfold z
      split
      next hk => split
                 · exact (y i).property h
                 · exact bd k
      next hk => rw [ite_eq_right (by omega : ¬l < i)]
    refine ⟨⟨z,hz⟩,fun k => ?_,by simp [z],?_⟩
    · dsimp only [z]; split
      · exact bd k
      · exact le_rfl
    · intro k hk
      obtain ⟨hu,hki,he⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hu, by simp [z,hki,he]⟩
  let rank (i) := (B i (y i)).card
  have lt (i) : rank i < m := by
    obtain ⟨z,_,hz,h⟩ := enlarge i
    apply lt_of_lt_of_le _ (hx z)
    exact card_lt_card ((ssubset_iff_of_subset h).mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _,hz.symm⟩,by simp [B]⟩)
  refine ⟨fun i => ⟨rank i,lt i⟩,?_⟩
  intro i l hil he
  by_contra! hlt
  obtain ⟨z,bd,hz,h⟩ := enlarge i
  have mem : z ∈ S l := mem_filter.mpr ⟨mem_univ _,fun k => (bd k).trans hlt⟩
  have sub : B i (y i) ⊆ B l z := fun k hk => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hk).2.1.trans hil,(mem_filter.mp (h hk)).2⟩
  have ss := (ssubset_iff_of_subset sub).mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hil,hz.symm⟩,by simp [B]⟩
  exact ne_of_lt ((card_lt_card ss).trans_le (best l z mem)) (congrArg Fin.val he)
end

section
variable {j n m : ℕ}

abbrev Perm (j : ℕ) := Equiv.Perm (Fin j)
def Preserves (p : Fin j → Fin m) (σ : Perm j) := ∀ i, p (σ i) = p i

theorem below {x : Word j} {p : Fin j → Fin m} (h : Falling p x)
    {σ : Perm j} (hs : Preserves p σ) (ne : σ ≠ 1) :
    toLex (x ∘ σ) < toLex x := by
  let S := univ.filter fun i => σ i ≠ i
  have n : S.Nonempty := by
    by_contra hne
    exact ne (Equiv.ext fun i => by
      by_contra h'
      exact hne ⟨i,mem_filter.mpr ⟨mem_univ _, h'⟩⟩)
  let i := S.min' n
  have same (k) (hk : k < i) : σ k = k := by
    by_contra hn
    exact not_le_of_gt hk (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hn⟩ : k ∈ S))
  have hi : i < σ i := by
    have hne := (mem_filter.mp (S.min'_mem n)).2
    rcases lt_or_gt_of_ne hne with h'|h'
    · exact (hne (σ.injective (same _ h'))).elim
    · exact h'
  exact ⟨i, fun k hk => congrArg x (same _ hk), h _ _ hi (hs i).symm⟩

theorem pres_iff {p : Fin j → Fin m} {σ : Perm j} (hs : Preserves p σ) (τ : Perm j) :
    Preserves p (τ * σ) ↔ Preserves p τ := by
  refine ⟨?_,fun h i => (h _).trans (hs i)⟩
  intro h i
  obtain ⟨k,rfl⟩ := σ.surjective i
  exact (h k).trans (hs k).symm
end

section
variable {j n m : ℕ}

variable (E : Type) [Field E]

def sign (σ : Perm j) : E := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E)

def alt (p : Fin j → Fin m) (x y : Word j) : E :=
  ∑ σ : Perm j, if Preserves p σ ∧ y = x ∘ σ then sign E σ else 0

lemma alt_perm {p : Fin j → Fin m} (x y : Word j)
    {σ : Perm j} (hs : Preserves p σ) :
    alt E p x (y ∘ σ) = sign E σ * alt E p x y := by
  unfold alt
  rw [← Equiv.sum_comp (Equiv.mulRight σ), mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  have eq : y ∘ σ = x ∘ (τ * σ) ↔ y = x ∘ τ := by
    refine ⟨?_,by rintro rfl; rfl⟩
    intro h
    funext i
    obtain ⟨k,rfl⟩ := σ.surjective i
    exact congrFun h k
  change (if Preserves p (τ * σ) ∧ y ∘ σ = x ∘ (τ * σ) then sign E (τ * σ) else 0) = _
  simp only [pres_iff hs,eq]
  split
  · simp [sign, mul_comm]
  · simp

lemma alt_diag {p : Fin j → Fin m} {x : Word j} (h : Falling p x) :
    alt E p x x = 1 := by
  unfold alt
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [Preserves,sign]
  intro σ _ hn
  apply ite_eq_right
  rintro ⟨hs,eq⟩
  exact (ne_of_lt (below h hs hn)) (congrArg toLex eq.symm)

lemma alt_le {p : Fin j → Fin m} {x y : Word j} (h : Falling p x)
    (hn : alt E p x y ≠ 0) : toLex y ≤ toLex x := by
  by_contra! ht
  apply hn
  apply sum_eq_zero
  intro σ _
  apply ite_eq_right
  rintro ⟨hs,rfl⟩
  by_cases e : σ = 1
  · subst σ
    exact lt_irrefl _ ht
  exact not_lt_of_ge ht.le (below h hs e)
end

section
theorem triangular {E A I J : Type} [Field E] [Fintype I]
    [LinearOrder J] {V : Submodule E (A → E)} (u : I → V)
    (f : I → A) (k : I → J) (diag : ∀ i, (u i).val (f i) = 1)
    (above : ∀ i l, (u i).val (f l) ≠ 0 → i ≠ l → k l < k i) :
    LinearIndependent E u := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c e i
  by_contra hi
  let S := univ.filter (fun l => c l ≠ 0)
  obtain ⟨l,hl,hm⟩ := exists_max_image S k ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have he := congrArg (fun v : V => v.val (f l)) e
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] at he
  rw [sum_eq_single_of_mem l (mem_univ _),diag,mul_one] at he
  · exact (mem_filter.mp hl).2 he
  intro j hj hne
  by_cases hc : c j = 0
  · rw [hc,zero_mul]
  have hz : (u j).val (f l) = 0 := by
    by_contra hn
    exact not_lt_of_ge (hm j (mem_filter.mpr ⟨hj,hc⟩)) (above j l hn hne)
  rw [hz,mul_zero]

abbrev Pick (j m : ℕ) := {x : Word j // Good m x}
def color {j m : ℕ} (x : Pick j m) := (layers x.property).choose
theorem fall {j m : ℕ} (x : Pick j m) : Falling (color x) x.val :=
  (layers x.property).choose_spec

def block {j m : ℕ} (E : Type) [Field E] (x : Pick j m) : Word j → E :=
  alt E (color x) x.val

lemma strip {j m : ℕ} (E : Type) [Field E] {x y : Pick j m} (h : block E x y.val ≠ 0)
    (ne : x ≠ y) : toLex y.val < toLex x.val :=
  lt_of_le_of_ne (alt_le E (fall x) h) fun e => ne (Subtype.ext (toLex.injective e.symm))
end

section
variable {t a b r s : ℕ} {E : Type} [Field E]

abbrev Label (t a b : ℕ) := Fin t × Word a × Word b
abbrev Row (t a b r s : ℕ) := Fin t × Pick a r × Pick b s

def tensor (E : Type) [Field E] (i : Row t a b r s) (z : Label t a b) : E :=
  if z.1 = i.1 then block E i.2.1 z.2.1 * block E i.2.2 z.2.2 else 0

lemma tensor_perm (i : Row t a b r s) (σ : Perm a) (τ : Perm b)
    (h : Preserves (color i.2.1) σ) (h' : Preserves (color i.2.2) τ)
    (v : Fin t) (x : Word a) (y : Word b) :
    tensor E i (v,x ∘ σ,y ∘ τ) =
      sign E σ * sign E τ * tensor E i (v,x,y) := by
  simp only [tensor,block,alt_perm E _ _ h,alt_perm E _ _ h']
  split
  · ac_rfl
  · rw [mul_zero]

theorem lower (V : Submodule E (Label t a b → E))
    (mem : ∀ i : Row t a b r s, tensor E i ∈ V) :
    t * (Fintype.card (Pick a r) * Fintype.card (Pick b s)) ≤ Module.finrank E V := by
  let k (i : Row t a b r s) := toLex (toLex i.2.1.val,toLex i.2.2.val)
  let z (i : Row t a b r s) : Label t a b := (i.1,i.2.1.val,i.2.2.val)
  let u : Row t a b r s → V := fun i => ⟨tensor E i,mem i⟩
  have hi : LinearIndependent E u := by
    apply triangular u z k
    · intro i
      simp [u,tensor,z,block,alt_diag E (fall _)]
    · rintro ⟨v,x,y⟩ ⟨w,x',y'⟩ hn he
      dsimp only [u,tensor,z] at hn
      split at hn
      next hv =>
        subst w
        by_cases ha : x = x'
        · subst x'
          exact Prod.Lex.right _ (strip E (right_ne_zero_of_mul hn)
            (by intro e; change y = y' at e; subst y'; exact he rfl))
        · exact Prod.Lex.left _ _ (strip E (left_ne_zero_of_mul hn) ha)
      next => contradiction
  simpa only [Row,Fintype.card_prod,Fintype.card_fin] using hi.fintype_card_le_finrank
end

section
variable {j n m : ℕ}

/-- Sum over the entire space of words, for one fixed pattern of cuts. -/
theorem mgf (y : Word j) (u : ℝ) :
    ∑ x : Word j, Real.exp (u * hits x y) = (26 + Real.exp u)^j := by
  let f := fun (i : Fin j) (a : Fin 27) => if a = y i then u else 0
  have hs (i) : ∑ a, Real.exp (f i a) = 26 + Real.exp u := by
    have e (a) : Real.exp (f i a) = 1 + (if a = y i then Real.exp u - 1 else 0) := by
      unfold f
      split <;> simp
    simp_rw [e]
    rw [sum_add_distrib]
    simp
    ring
  have e (x : Word j) : u * hits x y = ∑ i, f i (x i) := by
    unfold hits f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [e,Real.exp_sum]
  rw [← Fintype.prod_sum (fun i a => Real.exp (f i a))]
  simp_rw [hs]
  simp

lemma mgf_bound {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1) :
    26 + Real.exp (ε/2) ≤ 27 * Real.exp (ε/54 + ε^2/4) := by
  have e := Real.exp_bound_div_one_sub_of_interval
    (by linarith : 0 ≤ ε/2) (by linarith : ε/2 < 1)
  have a : 1 / (1 - ε/2) ≤ 1 + ε/2 + ε^2/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - ε/2)]
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hle)]
  nlinarith [Real.add_one_le_exp (ε/54 + ε^2/4)]
end

section
variable {j n m : ℕ}

def budget (ε : ℝ) (n j : ℕ) := min j ⌈(j : ℝ)/27 + ε*n⌉₊
def big (y : Word j) (m : ℕ) := univ.filter (fun x => m < hits x y)

lemma tail {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1) (hj : j ≤ n) (y : Word j) :
    ((big y (budget ε n j)).card : ℝ) ≤
      Real.exp (-(ε^2) * n / 4) * Fintype.card (Word j) := by
  let T := big y (budget ε n j)
  let v := ε/2 * ((j:ℝ)/27 + ε*n)
  have low (x) (hx : x ∈ T) : v ≤ (ε/2) * hits x y := by
    have h := (mem_filter.mp hx).2
    have hj' : hits x y ≤ j := by
      simpa [hits] using card_filter_le univ (fun i => x i = y i)
    unfold budget at h
    have e : ⌈(j : ℝ)/27 + ε*n⌉₊ ≤ hits x y := by omega
    exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr e)) (by positivity)
  apply le_of_mul_le_mul_right _ (Real.exp_pos v)
  calc
    _ = ∑ _x ∈ T, Real.exp v := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ T, Real.exp (ε/2 * hits x y) :=
      sum_le_sum (fun i hi => Real.exp_le_exp.mpr (low i hi))
    _ ≤ ∑ x : Word j, Real.exp (ε/2 * hits x y) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ = _ := mgf y _
    _ ≤ (27 * Real.exp (ε/54 + ε^2/4))^j :=
      pow_le_pow_left₀ (by positivity) (mgf_bound he hle) _
    _ ≤ _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      unfold v
      have : (j:ℝ) ≤ n := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ε)]
end

section
variable {j n m : ℕ}

def oneLoss (ε : ℝ) (n : ℕ) := (Nat.choose (n+26) 26 : ℝ) * Real.exp (-(ε^2) * n / 4)

theorem one_label {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1) (hj : j ≤ n) :
    (Fintype.card (Word j) : ℝ) - Fintype.card (Pick j (budget ε n j)) ≤
      oneLoss ε n * Fintype.card (Word j) := by
  classical
  let m := budget ε n j
  let A := univ.filter (fun x : Word j => ¬ Good m x)
  have e : (Fintype.card (Word j) : ℝ) - Fintype.card (Pick j m) = A.card := by
    have h : Fintype.card (Pick j m) + A.card = Fintype.card (Word j) := by
      unfold Pick
      rw [Fintype.card_subtype]
      exact (card_filter_add_card_filter_not (Good m)).trans card_univ
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast h.symm)
  let T := fun y : Increasing j => big y.val m
  have sub : A ⊆ univ.biUnion T := by
    intro x hx
    have h := (mem_filter.mp hx).2
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem_univ _,not_le.mp hy⟩⟩
  rw [e]
  have ck : Fintype.card (Increasing j) ≤ Nat.choose (n+26) 26 :=
    mono_card.trans (Nat.choose_le_choose _ (by omega))
  calc
    _ ≤ ∑ y, ((T y).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _y : Increasing j, Real.exp (-(ε^2) * n / 4) * Fintype.card (Word j) :=
      sum_le_sum (fun y _ => tail he hle hj y.val)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,oneLoss,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ck) (by positivity)

theorem two_loss {A B X Y L : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (x : X ≤ A) (y : Y ≤ B) (da : A-X ≤ L*A) (db : B-Y ≤ L*B) :
    A*B-X*Y ≤ 2*L*(A*B) := by
  nlinarith [mul_le_mul_of_nonneg_right da hb,mul_le_mul_of_nonneg_left db ha,
    mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
end

section
theorem bound {E : Type} [Field E] {a b t n : ℕ} {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1)
    (ha : a ≤ n) (hb : b ≤ n) (V : Submodule E (Label t a b → E))
    (mem : ∀ i : Row t a b (budget ε n a) (budget ε n b), tensor E i ∈ V) :
    (Module.finrank E ((Label t a b → E) ⧸ V) : ℝ) ≤
      2 * (Nat.choose (n+26) 26 : ℝ) * Real.exp (-(ε^2) * n / 4) *
        Module.finrank E (Label t a b → E) := by
  have L := lower V mem
  have Q := V.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at Q ⊢
  simp only [Label,Fintype.card_prod,Fintype.card_fin] at Q ⊢
  have byLabel (j : ℕ) : (Fintype.card (Pick j (budget ε n j)) : ℝ) ≤
      Fintype.card (Word j) := Nat.cast_le.mpr (Fintype.card_subtype_le _)
  have estimate := two_loss (by positivity) (by positivity) (byLabel a)
    (byLabel b) (one_label he hle ha) (one_label he hle hb)
  let x := Module.finrank E ((Label t a b → E) ⧸ V)
  have h : x + t * (Fintype.card (Pick a (budget ε n a)) *
      Fintype.card (Pick b (budget ε n b))) ≤ t * (Fintype.card (Word a) * Fintype.card (Word b)) :=
    (Nat.add_le_add_left L _).trans_eq Q
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul] at h' ⊢
  unfold oneLoss at estimate
  change (x:ℝ) ≤ _
  linarith only [h',mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg t)]
end

section
theorem slope {a b : ℕ} {ε : ℝ} (he : 0 < ε) (M : ℕ → ℕ → ℕ)
    (hs : ∀ j k, M j k ≤ j)
    (hu : ∀ j k, M j k ≤ max (budget ε (a+b) j) 4)
    (z : ℝ) (hz : z ≤ 42 + min
      (2*(a : ℝ)/3 + 5*(b : ℝ)/6 + M a b + (M b a : ℝ)/2)
      (5*(a : ℝ)/6 + 2*(b : ℝ)/3 + (M a b : ℝ)/2 + M b a)) :
    z ≤ 48 + (7/9 + 3*ε/2) * ((a+b : ℕ) : ℝ) ∧
      ((a = 0 ∨ b = 0) → z ≤ 46 + (19/27 + ε) * ((a+b : ℕ) : ℝ)) := by
  have cost (j k : ℕ) : (M j k : ℝ) ≤ (j:ℝ)/27 + ε*((a+b : ℕ) : ℝ) + 4 := by
    apply le_trans (Nat.cast_le.mpr (hu j k))
    rw [Nat.cast_max,budget,Nat.cast_min]
    refine max_le ((min_le_right _ _).trans ?_) ?_
    · exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    · norm_num
      positivity
  have hzero (k : ℕ) : M 0 k = 0 := Nat.eq_zero_of_le_zero (hs _ _)
  have h1 := hz.trans (add_le_add_right (min_le_left _ _) _)
  have h2 := hz.trans (add_le_add_right (min_le_right _ _) _)
  have ca := cost a b
  have cb := cost b a
  simp only [Nat.cast_add] at ca cb ⊢
  constructor
  · linarith only [h1,h2,ca,cb]
  · rintro (rfl|rfl)
    · simp only [hzero,Nat.cast_zero] at h2 cb ⊢
      linarith only [h2,cb]
    · simp only [hzero,Nat.cast_zero] at h1 ca ⊢
      linarith only [h1,ca]
end

end AltDetection
end

open AltDetection

theorem Conjectures.LanglandsBridges.MixedAlternatingTensorDetectionBounds : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (a b t : ℕ) (ε : ℝ),
      let n := a+b
      0 < n → 0 < ε → ε ≤ 1 →
      let m := fun j : ℕ => min j ⌈(j : ℝ)/27 + ε * n⌉₊
      let M := fun j k : ℕ =>
        min j (max (m j) (if 7 ≤ j + 2*k then 3 else 4))
      let H := Fin t × (Fin a → Fin 27) × (Fin b → Fin 27)
      let D := Submodule.span E {f : H → E |
        ∃ (p : Fin a → Fin (m a)) (q : Fin b → Fin (m b)),
          ∀ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)),
            (∀ i, p (σ i) = p i) → (∀ i, q (τ i) = q i) →
            ∀ (v : Fin t) (x : Fin a → Fin 27) (y : Fin b → Fin 27),
              f (v,x ∘ σ,y ∘ τ) =
                (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) *
                (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : E) * f (v,x,y)}
      let total := (Module.finrank E (H → E) : ℝ)
      let loss := 2 * (Nat.choose (n+26) 26 : ℝ) * Real.exp (-(ε^2) * n / 4)
      (Module.finrank E ((H → E) ⧸ D) : ℝ) ≤ loss * total ∧
      ∀ z : ℝ,
        z ≤ 42 + min
          (2*(a : ℝ)/3 + 5*(b : ℝ)/6 + M a b + (M b a : ℝ)/2)
          (5*(a : ℝ)/6 + 2*(b : ℝ)/3 + (M a b : ℝ)/2 + M b a) →
        z ≤ 48 + (7/9 + 3*ε/2) * n ∧
        ((a = 0 ∨ b = 0) → z ≤ 46 + (19/27 + ε) * n)) := by
  classical
  intro E _ _ a b t ε n _ he hle m M H D total loss
  constructor
  · apply bound (n := n) he hle (Nat.le_add_right a b) (Nat.le_add_left b a) D
    intro i
    apply Submodule.subset_span
    exact ⟨color i.2.1,color i.2.2,fun σ τ h h' v x y => tensor_perm i σ τ h h' v x y⟩
  · apply slope he M (fun _ _ => min_le_left _ _)
    intro j k
    exact (min_le_right _ _).trans (max_le_max le_rfl (by split <;> decide))