import Conjectures.LanglandsBridges.ExceptionalOpenCoadjointOrbit.SourceOne

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/GTable.lean
SHA256 85407f858364462fac13d38e36401cdb290d2d30c5716925a9e37b2c26f138ba
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

def gList : Fin 6 → Vec 2 := ![![1,0],![0,1],![1,1],![2,1],![3,1],![3,2]]

def gRoot (v : Vec 2) : Bool :=
  let x := v 0
  let y := v 1
  let q := x * x - 3 * x * y + 3 * y * y
  decide (q = 1 ∨ q = 3)

theorem g_B (x y : Vec 2) :
    B 2 x y = x 0 * y 0 + 3 * x 1 * y 1 - 3 * x 0 * y 1 := by
  norm_num [B, Fin.sum_univ_two, len, edge]

private theorem g_norm (v : Vec 2) :
    B 2 v v = v 0 * v 0 - 3 * v 0 * v 1 + 3 * v 1 * v 1 := by
  rw [g_B]
  ring

private theorem g_bounds (v : Vec 2) (hb : B 2 v v ≤ 3) :
    v 0 < 4 ∧ v 1 < 3 := by
  rw [g_norm] at hb
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (v 0 - 2 * v 1)]
  · by_contra! h
    nlinarith [sq_nonneg (2 * v 0 - 3 * v 1)]

private theorem g_box :
    ∀ i : Fin 4, ∀ j : Fin 3,
      let v : Vec 2 := ![(i.val : ℤ), (j.val : ℤ)]
      B 2 v v = 1 ∨ B 2 v v = 3 → ∃ k, gList k = v := by
  simp only [g_norm]
  decide +kernel

theorem g_good : Good 2 gList := by
  constructor
  · unfold Function.Injective
    decide +kernel
  intro v
  constructor
  · rintro ⟨i, rfl⟩
    rw [g_norm]
    revert i
    decide +kernel
  · rintro ⟨hv, hb⟩
    obtain ⟨hx, hy⟩ := g_bounds v (by omega)
    have h₀ := hv 0
    have h₁ := hv 1
    let i : Fin 4 := ⟨(v 0).toNat, by omega⟩
    let j : Fin 3 := ⟨(v 1).toNat, by omega⟩
    have he : v = ![(i.val : ℤ), (j.val : ℤ)] := by
      funext l
      fin_cases l
      · exact (Int.toNat_of_nonneg h₀).symm
      · exact (Int.toNat_of_nonneg h₁).symm
    rw [he] at hb ⊢
    exact g_box i j (hb.imp_right And.right)

variable {a : Fin 6 → Vec 2}

private theorem g_preimage (ha : Good 2 a) (i : Fin 6) : ∃ j, a j = gList i :=
  (ha.2 _).mpr ((g_good.2 _).mp ⟨i, rfl⟩)

def gEquiv (ha : Good 2 a) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (fun i => (g_preimage ha i).choose) (by
    apply Finite.injective_iff_bijective.mp
    intro i j hij
    apply g_good.1
    exact (g_preimage ha i).choose_spec.symm.trans
      ((congrArg a hij).trans (g_preimage ha j).choose_spec))

theorem gEquiv_eq (ha : Good 2 a) (i : Fin 6) : a (gEquiv ha i) = gList i :=
  (g_preimage ha i).choose_spec

def gSlot (ha : Good 2 a) : Slot 2 6 ≃ Slot 2 6 :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (gEquiv ha))

private theorem g_nonneg_or_nonpos (v : Vec 2) (hb : B 2 v v ≤ 3) :
    (∀ i, 0 ≤ v i) ∨ (∀ i, 0 ≤ (-v) i) := by
  rw [g_norm] at hb
  have hd : (0 ≤ v 0 ∧ 0 ≤ v 1) ∨ (v 0 ≤ 0 ∧ v 1 ≤ 0) := by
    by_contra! hn
    have hcases : (1 ≤ v 0 ∧ v 1 ≤ -1) ∨ (v 0 ≤ -1 ∧ 1 ≤ v 1) := by omega
    rcases hcases with ⟨h, k⟩ | ⟨h, k⟩ <;> nlinarith
  rcases hd with ⟨h, k⟩ | ⟨h, k⟩
  · left
    intro i
    fin_cases i
    · exact h
    · exact k
  · right
    intro i
    rw [Pi.neg_apply, neg_nonneg]
    fin_cases i
    · exact h
    · exact k

theorem g_root_iff (ha : Good 2 a) (v : Vec 2) : isRoot a v ↔ gRoot v = true := by
  have hnorm : B 2 (-v) (-v) = B 2 v v := by
    rw [g_norm, g_norm, Pi.neg_apply, Pi.neg_apply]
    ring
  have htest : gRoot v = true ↔ B 2 v v = 1 ∨ B 2 v v = 3 := by
    rw [g_norm]
    exact decide_eq_true_iff
  rw [htest, isRoot, ha.2, ha.2, hnorm]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h.imp_right And.right
  · intro h
    have he : B 2 v v = 1 ∨ 2 = 2 ∧ B 2 v v = 3 := h.imp_right (fun t => ⟨rfl, t⟩)
    exact (g_nonneg_or_nonpos v (by omega)).imp (fun hn => ⟨hn, he⟩) (fun hn => ⟨hn, he⟩)

theorem g_wt (ha : Good 2 a) (i : Fin 6) : wt a (gEquiv ha i) = wt gList i := by
  rw [wt, gEquiv_eq ha, wt]

theorem g_wt_lt (ha : Good 2 a) (i : Fin 6) : wt a i < 6 := by
  obtain ⟨j, rfl⟩ := (gEquiv ha).surjective i
  rw [g_wt]
  revert j
  decide +kernel

theorem g_root (ha : Good 2 a) (j : Slot 2 6) : root a (gSlot ha j) = root gList j := by
  rcases j with q | ⟨s, i⟩
  · rfl
  · change (if s then a (gEquiv ha i) else -a (gEquiv ha i)) =
      (if s then gList i else -gList i)
    rw [gEquiv_eq ha]

theorem g_ow (ha : Good 2 a) (j : Slot 2 6) : ow a (gSlot ha j) = ow gList j := by
  rw [ow, g_root, ow]

theorem g_xi (ha : Good 2 a) (S : Type) [CommRing S] (j : Slot 2 6) :
    xi a S (gSlot ha j) = xi gList S j := by
  rw [xi, g_root, xi]

private theorem g_isRoot (ha : Good 2 a) : isRoot a = isRoot gList := by
  funext v
  exact propext ((g_root_iff ha v).trans (g_root_iff g_good v).symm)

theorem g_gen (ha : Good 2 a) (S : Type) [CommRing S] (i : Fin 6) (l j : Slot 2 6) :
    gen a S 2 (gEquiv ha i) (gSlot ha l) (gSlot ha j) = gen gList S 2 i l j := by
  simp only [gen, Matrix.of_apply, g_root ha, gEquiv_eq ha, g_isRoot ha]
  cases j <;> cases l <;> rfl

theorem g_step (ha : Good 2 a) {S : Type} [CommRing S] (i : Fin 6) (t : S) (l j : Slot 2 6) :
    step a 2 (gEquiv ha i) t (gSlot ha l) (gSlot ha j) = step gList 2 i t l j := by
  simp only [step, Matrix.of_apply, g_root ha, gEquiv_eq ha, g_isRoot ha, Equiv.apply_eq_iff_eq]
  cases j <;> cases l <;> rfl

theorem g_br (ha : Good 2 a) (i j l : Fin 6) :
    br a 2 (gEquiv ha i) (gEquiv ha j) (gEquiv ha l) = br gList 2 i j l := by
  simp only [br, gEquiv_eq ha, g_isRoot ha]

theorem g_tangent (ha : Good 2 a) (S : Type) [CommRing S] (i : Fin 6) (j : Slot 2 6) :
    tangent a S 2 (gEquiv ha i) (gSlot ha j) = tangent gList S 2 i j := by
  rw [tangent, tangent, ← Equiv.sum_comp (gSlot ha)]
  simp only [g_xi, g_gen]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/GRank.lean
SHA256 38064f9d39fdaf8f99c454ca2b6e9c67b6572b3fecd5883fcd951a416ec05eb8
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

-- Only two root rows have height one. In these rows the integer entries can
-- be evaluated before casting into a field of characteristic two.
private def form (u v : Vec 2) := u 0 * v 0 + 3 * u 1 * v 1 - 3 * u 0 * v 1

private theorem form_eq (u v : Vec 2) : B 2 u v = form u v := g_B u v

private def col : Fin 6 → Slot 2 6 :=
  ![Sum.inl 1, Sum.inl 0, Sum.inr (false, 1), Sum.inr (false, 2), Sum.inr (false, 3),
    Sum.inr (false, 4)]

private def entry (i t : Fin 6) (j : Slot 2 6) : ℤ :=
  let u := gList i
  let v := root gList j
  match j with
  | Sum.inl q =>
    if gList t = u then -((form u (e q) + form (e q) u) / len 2 q) else 0
  | Sum.inr _ =>
    if v = -u then 0 else
      let b := ((Finset.range 3).filter (fun m => gRoot (v - (m + 1) • u) = true)).card
      let sign : ℤ := if form u v % 2 = 0 then 1 else -1
      if gList t = v + (1 : ℕ) • u then sign * (Nat.choose (b+1) 1 : ℤ) else 0

private theorem chosen_rows :
    Finset.univ.filter (fun j : Slot 2 6 => ht (root gList j) = 1) =
      {Sum.inr (true, 0), Sum.inr (true, 1)} := by
  decide +kernel

private theorem entry_table : ∀ q : Fin 6, q ≠ 3 → ∀ i : Fin 6,
    (entry i 0 (col q) + entry i 1 (col q)) % 2 = if i = q then 1 else 0 := by
  decide +kernel

private theorem entry_cast (k : Type) [Field k] (i t : Fin 6) (j : Slot 2 6) :
    gen gList k 2 i (Sum.inr (true, t)) j = (entry i t j : k) := by
  cases j with
  | inl q => simp [gen, root, entry, form_eq]
  | inr r =>
    have hf (v : Vec 2) :
        ((Finset.range 3).filter (fun m => isRoot gList (v - (m + 1) • gList i))) =
        ((Finset.range 3).filter (fun m => gRoot (v - (m + 1) • gList i) = true)) :=
      Finset.filter_congr fun m _ => g_root_iff g_good _
    simp only [gen, Matrix.of_apply, entry, hf]
    simp [root, form_eq]

private theorem tangent_col (k : Type) [Field k] [CharP k 2] (q : Fin 6) (hq : q ≠ 3) (i : Fin 6) :
    tangent gList k 2 i (col q) = if i = q then 1 else 0 := by
  simp only [tangent, xi, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, chosen_rows]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, entry_cast,
    entry_cast]
  rw [← Int.cast_add, CharP.intCast_eq_intCast_mod k 2]
  norm_num [entry_table q hq]

-- The five selected columns extract the five coefficients other than index 3.
theorem rankG {a : Fin 6 → Vec 2} (ha : Good 2 a) (k : Type) [Field k] [CharP k 2] :
    RankOK a 2 k (gEquiv ha 3) := by
  intro x hx h
  funext j
  obtain ⟨q, rfl⟩ := (gEquiv ha).surjective j
  by_cases hq : q = 3
  · subst q
    exact hx
  have hc := h (gSlot ha (col q))
  rw [← Equiv.sum_comp (gEquiv ha)] at hc
  simpa only [g_tangent ha, tangent_col k q hq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using hc

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Natural.lean
SHA256 128b0a6c420437e25bebf69da262ed05e4ba9a8373d0d988c1aa641edef93cfc
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)
  {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)

theorem step_map (i : Fin n) (t : S) :
    (step a p i t).map f = step a p i (f t) := by
  ext l j
  cases j <;> cases l <;>
    simp only [step, Matrix.map_apply, Matrix.of_apply, map_add, apply_ite f,
      map_one, map_zero, map_mul, map_neg, map_intCast, map_natCast, map_pow, map_sum]

theorem gen_map (i : Fin n) :
    (gen a S p i).map f = gen a T p i := by
  ext l j
  cases j <;> cases l <;>
    simp only [gen, Matrix.map_apply, Matrix.of_apply, apply_ite f,
      map_one, map_zero, map_mul, map_neg, map_intCast, map_natCast]

theorem word_map (x : Fin n → S) :
    (word a p x).map f = word a p (fun i => f (x i)) := by
  rw [← RingHom.mapMatrix_apply, word, word, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, RingHom.mapMatrix_apply, step_map]

theorem phi_map (x : Fin n → S) (j : Slot r n) :
    f (phi a p x j) = phi a p (fun i => f (x i)) j := by
  rw [phi, phi, ← word_map a p f x]
  simp only [map_sum, apply_ite f, map_sub, map_one, map_zero, Matrix.map_apply]

theorem xi_map (j : Slot r n) : f (xi a S j) = xi a T j := by
  simp only [xi, apply_ite f, map_one, map_zero]

theorem tangent_map (i : Fin n) (j : Slot r n) :
    f (tangent a S p i j) = tangent a T p i j := by
  rw [tangent, tangent, ← gen_map a p f i]
  simp only [map_sum, map_mul, xi_map, Matrix.map_apply]

theorem step_zero (i : Fin n) : step a p i (0 : S) = 1 := by
  ext l j
  simp only [step, Matrix.of_apply, Matrix.one_apply, add_eq_left]
  cases j with
  | inl q => simp
  | inr z =>
    simp only
    split
    · cases l <;> simp
    · apply Finset.sum_eq_zero
      intro d hd
      have hpos : 0 < d := (Finset.mem_Icc.mp hd).1
      simp [zero_pow hpos.ne']

theorem word_zero : word a p (0 : Fin n → S) = 1 := by
  simp only [word, Pi.zero_apply, step_zero, List.ofFn_const, List.prod_replicate, one_pow]

theorem phi_eq (x : Fin n → S) :
    phi a p x = xi a S ᵥ* (word a p x - 1) := by
  funext j
  rw [phi, Matrix.vecMul_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ht (root a l) = 1 <;> simp [xi, h, Matrix.one_apply]

theorem phi_zero : phi a p (0 : Fin n → S) = 0 := by
  rw [phi_eq, word_zero, sub_self, Matrix.vecMul_zero]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/GTop.lean
SHA256 40b4f70fe7d981746665400c39961a8f2c837abd47b070be8d0d28761c420c27
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
namespace ECO

private theorem single_prod {M : Type} [Monoid M] {n : ℕ} (f : Fin n → M) (i : Fin n)
    (hf : ∀ j, j ≠ i → f j = 1) : (List.ofFn f).prod = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => f j.succ) = (fun _ => 1) :=
        funext fun j => hf _ (Fin.succ_ne_zero j)
      rw [h, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
    | succ i =>
      rw [hf 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact ih (fun j => f j.succ) i fun j hj => hf _ (mt Fin.succ_inj.mp hj)

variable {a : Fin 6 → Vec 2}

private theorem word_single (a : Fin 6 → Vec 2) (k : Type) [Field k] (i : Fin 6) :
    word a 2 (fun j => if j = i then (1 : k) else 0) = step a 2 i (1 : k) := by
  unfold word
  rw [single_prod _ i]
  · simp
  · intro j hj
    simp [hj, step_zero]

private theorem height_three : ht (gList 3) = 3 := by decide +kernel

private theorem back_count (ha : Good 2 a) (v : Vec 2) :
    ((Finset.range 3).filter (fun j => isRoot a (v - (j + 1) • gList 3))).card =
      ((Finset.range 3).filter (fun j => gRoot (v - (j + 1) • gList 3) = true)).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, g_root_iff ha]

private theorem linear_zero (ha : Good 2 a) (k : Type) [Field k] [CharP k 2]
    {l j : Slot 2 6} (hl : ht (root a l) = 1)
    (he : root a l = root a j + (1 : ℕ) • gList 3) :
    (Nat.choose
      (((Finset.range 3).filter (fun d => isRoot a (root a j - (d + 1) • gList 3))).card + 1)
      1 : k) = 0 := by
  have hh := congrArg ht he
  rw [hl, ht_add, ht_nsmul, height_three] at hh
  have hj : ht (root a j) = -2 := by omega
  have hu : root a j = -gList 2 := by
    obtain ⟨i, rfl⟩ := (gSlot ha).surjective j
    rw [g_root ha] at hj ⊢
    exact (show ∀ i : Slot 2 6, ht (root gList i) = -2 → root gList i = -gList 2 by
      decide +kernel) i hj
  have hc : ((Finset.range 3).filter
      (fun d => gRoot (-gList 2 - (d + 1) • gList 3) = true)).card = 1 := by decide +kernel
  rw [back_count ha, hu, hc, Nat.choose_one_right]
  exact CharP.cast_eq_zero k 2

theorem kernelG (ha : Good 2 a) (k : Type) [Field k] [CharP k 2] :
    xi a k ᵥ* gen a k 2 (gEquiv ha 3) = 0 := by
  funext j
  change tangent a k 2 (gEquiv ha 3) j = 0
  unfold tangent
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : ht (root a l) = 1
  · rw [xi, ite_eq_left hl, one_mul]
    have hn : root a l ≠ gList 3 := by
      intro he
      rw [he, height_three] at hl
      omega
    rcases j with q | t
    · simp [gen, gEquiv_eq, hn]
    simp only [gen, Matrix.of_apply, gEquiv_eq]
    split
    · rcases l with q | u
      · rw [root_cart, ht_zero] at hl
        omega
      · rfl
    · split
      · next he => rw [linear_zero ha k hl he, mul_zero]
      · rfl
  · rw [xi, ite_eq_right hl, zero_mul]

private theorem step_low (ha : Good 2 a) (k : Type) [Field k] [CharP k 2]
    {l j : Slot 2 6} (hl : ht (root a l) = 1) (hj : ow a j < 6) :
    step a 2 (gEquiv ha 3) (1 : k) l j = if l = j then 1 else 0 := by
  have hn : root a l ≠ gList 3 := by
    intro he
    rw [he, height_three] at hl
    omega
  rcases j with q | t
  · simp [step, gEquiv_eq, hn]
  simp only [step, Matrix.of_apply, gEquiv_eq, add_eq_left]
  split
  · rcases l with q | u
    · rw [root_cart, ht_zero] at hl
      omega
    · rfl
  · refine Finset.sum_eq_zero fun d hd => ?_
    split
    · next he =>
        have hh := congrArg ht he
        rw [hl, ht_add, ht_nsmul, height_three] at hh
        have hd' := (Finset.mem_Icc.mp hd).1
        unfold ow at hj
        have hd1 : d = 1 := by omega
        subst d
        rw [linear_zero ha k hl he, mul_zero, zero_mul]
    · rfl

private theorem step_high (ha : Good 2 a) (k : Type) [Field k]
    {l : Slot 2 6} (hl : ht (root a l) = 1) :
    step a 2 (gEquiv ha 3) (1 : k) l (.inr (false, gEquiv ha 5)) -
      (if l = .inr (false, gEquiv ha 5) then 1 else 0) =
        if l = .inr (true, gEquiv ha 0) then 1 else 0 := by
  have hn : -gList 5 ≠ -gList 3 := by decide +kernel
  simp only [step, Matrix.of_apply, gEquiv_eq, root_neg, ite_eq_right hn, add_sub_cancel_left]
  rw [Finset.sum_eq_single_of_mem 2 (by decide)]
  · have hc : ((Finset.range 3).filter
        (fun d => gRoot (-gList 5 - (d + 1) • gList 3) = true)).card = 0 := by decide +kernel
    have he : root a l = gList 0 ↔ l = .inr (true, gEquiv ha 0) := by
      rw [← gEquiv_eq ha 0]
      exact ⟨fun h => root_unique ha h (pos_ne ha _), fun h => by rw [h, root_pos]⟩
    rw [back_count ha, hc,
      show -gList 5 + (2 : ℕ) • gList 3 = gList 0 by decide +kernel,
      show B 2 (gList 3) (-gList 5) % 2 = 0 by rw [g_B]; decide +kernel]
    simp [he]
  · intro d _ hd
    apply ite_eq_right
    intro he
    have hh := congrArg ht he
    rw [hl, ht_add, ht_nsmul, height_three, show ht (-gList 5) = -5 by decide +kernel] at hh
    omega

theorem topG (ha : Good 2 a) (k : Type) [Field k] [CharP k 2] : TopOK a 2 k := by
  refine ⟨fun i => if i = gEquiv ha 3 then 1 else 0, ?_, .inr (false, gEquiv ha 5), ?_⟩
  · intro j hj
    unfold phi
    refine Finset.sum_eq_zero fun l _ => ?_
    split
    · next hl => rw [word_single, step_low ha k hl hj, sub_self]
    · rfl
  · unfold phi
    rw [Finset.sum_eq_single_of_mem (.inr (true, gEquiv ha 0)) (Finset.mem_univ _)]
    · have hl : ht (root a (.inr (true, gEquiv ha 0))) = 1 := by
        rw [root_pos, gEquiv_eq ha]
        decide +kernel
      rw [ite_eq_left hl, word_single, step_high ha k hl, ite_eq_left rfl]
      exact one_ne_zero
    · intro l _ hne
      split
      · next hl => rw [word_single, step_high ha k hl, ite_eq_right hne]
      · rfl

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/GMask.lean
SHA256 782a75302ad0af9216d63e9a0d8b1bfed4c48a0b678923354622ea5d16fbe2ff
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

abbrev GIdx := Slot 2 6
abbrev GMask := Fin 14 → ℕ

def gIndex : GIdx → Fin 14
  | .inl q => ⟨q.val, by omega⟩
  | .inr (false, i) => ⟨i.val + 2, by omega⟩
  | .inr (true, i) => ⟨i.val + 8, by omega⟩

-- For each root and power, a column is encoded by the bits of one natural number.
def gMasks : Fin 6 → Fin 4 → GMask :=
  ![![![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192],
      ![0,256,1,0,8,0,32,0,0,1024,0,4096,0,0],
      ![0,0,256,0,0,8,16,0,0,2048,4096,0,0,0],
      ![0,0,0,0,0,0,8,0,0,4096,0,0,0,0]],
    ![![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192],
      ![512,0,0,2,4,0,0,64,1024,0,0,0,8192,0],
      ![0,0,0,512,0,0,0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    ![![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192],
      ![1024,1024,512,256,3,0,0,32,0,0,0,8192,0,0],
      ![0,0,0,2048,1024,512,0,4,8192,0,0,0,0,0],
      ![0,0,0,8192,0,0,0,512,0,0,0,0,0,0]],
    ![![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192],
      ![2048,0,0,0,0,2,4,16,4096,0,8192,0,0,0],
      ![0,0,8192,0,4096,2048,1024,256,0,0,0,0,0,0],
      ![0,0,0,0,0,0,8192,4096,0,0,0,0,0,0]],
    ![![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192],
      ![4096,4096,2048,0,0,256,3,8,0,8192,0,0,0,0],
      ![0,0,0,0,0,0,4096,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    ![![1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192],
      ![0,8192,0,4096,2048,1024,512,1,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,8192,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]

def gMaskMat (S : Type) [CommRing S] (m : GMask) : Matrix GIdx GIdx S :=
  Matrix.of fun l j => if (m (gIndex j)).testBit (gIndex l).val then 1 else 0

def gCoeff (S : Type) [CommRing S] (i : Fin 6) (d : Fin 4) :=
  gMaskMat S (gMasks i d)

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/GMatrix.lean
SHA256 3b21dd15b033e993d751d87edb8e4a3227e8b7107546f21f9d8eed3e441a5b0b
Apache-2.0. See LICENSE in the target repository root.
Modifications: renamed private entry to matrixEntryG, grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Matrix
namespace ECO


private def gb (x y : Vec 2) : ℤ :=
  x 0 * y 0 + 3 * x 1 * y 1 - 3 * x 0 * y 1

private theorem eq_gb (x y : Vec 2) : B 2 x y = gb x y := g_B x y

private def gCount (u v : Vec 2) : ℕ :=
  ((Finset.range 3).filter (fun m => gRoot (v - (m+1) • u) = true)).card

private def matrixEntryG (i : Fin 6) (d : ℕ) (l j : GIdx) : ℤ :=
  let u := gList i
  let v := root gList j
  match j with
  | .inl q =>
    if d = 1 then
      if root gList l = u then (gb u (e q) + gb (e q) u) / len 2 q else 0
    else 0
  | .inr _ =>
    if v = -u then
      match l with
      | .inl q => if d = 1 then u q * len 2 q / gb u u else 0
      | .inr _ => if d = 2 then (if root gList l = u then 1 else 0) else 0
    else
      if root gList l = v + d • u then ↑(Nat.choose (gCount u v + d) d) else 0

private def maskEntry (i : Fin 6) (d : Fin 4) (l j : GIdx) : ℤ :=
  if (gMasks i d (gIndex j)).testBit (gIndex l).val then 1 else 0

set_option maxHeartbeats 30000000 in
private theorem entry_check :
    ∀ (i : Fin 6) (l j : GIdx),
      matrixEntryG i 1 l j % 2 = maskEntry i 1 l j ∧
      matrixEntryG i 2 l j % 2 = maskEntry i 2 l j ∧
      matrixEntryG i 3 l j % 2 = maskEntry i 3 l j := by
  decide +kernel

private theorem gCount_eq (u v : Vec 2) :
    ((Finset.range 3).filter (fun m => isRoot gList (v - (m+1) • u))).card = gCount u v :=
  congrArg Finset.card (Finset.filter_congr (fun _ _ => g_root_iff g_good _))

private theorem cast_mask (S : Type) [CommRing S] [CharP S 2]
    (i : Fin 6) (d : Fin 4) (l j : GIdx)
    (h : matrixEntryG i d.val l j % 2 = maskEntry i d l j) :
    (matrixEntryG i d.val l j : S) = gCoeff S i d l j := by
  have hc : (matrixEntryG i d.val l j : S) = (maskEntry i d l j : S) := by
    rw [CharP.intCast_eq_intCast S 2]
    change matrixEntryG i d.val l j % 2 = maskEntry i d l j % 2
    rw [← h, Int.emod_emod]
  simpa only [maskEntry, Int.cast_ite, Int.cast_one, Int.cast_zero, gCoeff, gMaskMat,
    of_apply] using hc

private theorem sum_three {S : Type} [CommRing S] (f : ℕ → S) :
    ∑ d ∈ Finset.Icc 1 3, f d = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (show 1 ≤ 2+1 by decide),
    Finset.sum_Icc_succ_top (show 1 ≤ 1+1 by decide)]
  simp

theorem g_gen_mask (S : Type) [CommRing S] [CharP S 2] (i : Fin 6) :
    gen gList S 2 i = gCoeff S i 1 := by
  ext l j
  rw [← cast_mask S i 1 l j (entry_check i l j).1]
  cases j with
  | inl q =>
    simp [gen, matrixEntryG, eq_gb, CharTwo.neg_eq]
  | inr j =>
    by_cases h : root gList (.inr j) = -gList i
    · cases l <;> simp [gen, matrixEntryG, h, eq_gb, CharTwo.neg_eq]
    · simp [gen, matrixEntryG, h, ← gCount_eq, CharTwo.neg_eq]

theorem g_step_mask {S : Type} [CommRing S] [CharP S 2] (i : Fin 6) (t : S) :
    step gList 2 i t = (1 : Matrix GIdx GIdx S) + t • gCoeff S i 1 +
      t^2 • gCoeff S i 2 + t^3 • gCoeff S i 3 := by
  ext l j
  obtain ⟨h₁, h₂, h₃⟩ := entry_check i l j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    ← cast_mask S i 1 l j h₁, ← cast_mask S i 2 l j h₂, ← cast_mask S i 3 l j h₃]
  cases j with
  | inl q =>
    simp [step, matrixEntryG, eq_gb, CharTwo.neg_eq, mul_ite, mul_comm]
  | inr j =>
    by_cases h : root gList (.inr j) = -gList i
    · cases l <;> simp [step, matrixEntryG, h, eq_gb, CharTwo.neg_eq, mul_ite, mul_comm]
    · simp [step, matrixEntryG, h, ← gCount_eq, CharTwo.neg_eq, sum_three, mul_ite, mul_comm, add_assoc]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/GLaws.lean
SHA256 0bb5d27700d7c366fa036ede1fd661405dd866dc51c0eba9df5bfb1f1997720a
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial Matrix
namespace ECO

namespace GCheck

private def slots : List GIdx :=
  [.inl 0, .inl 1,
   .inr (false, 0), .inr (false, 1), .inr (false, 2),
   .inr (false, 3), .inr (false, 4), .inr (false, 5),
   .inr (true, 0), .inr (true, 1), .inr (true, 2),
   .inr (true, 3), .inr (true, 4), .inr (true, 5)]

private theorem slots_nodup : slots.Nodup := by decide +kernel
private theorem slots_all : slots.toFinset = Finset.univ := by decide +kernel

-- A bit of the right column selects the corresponding column of the left matrix.
private def productCol (m : GMask) (b : ℕ) : List GIdx → ℕ
  | [] => 0
  | x :: xs =>
    (if b.testBit (gIndex x).val then m (gIndex x) else 0) ^^^ productCol m b xs

private def prodMask (m n : GMask) : GMask := fun j => productCol m (n j) slots
private def sumMask (m n : GMask) : GMask := fun j => m j ^^^ n j

variable (S : Type) [CommRing S] [CharP S 2]

private theorem xor_bit (b c n : ℕ) :
    (if (b ^^^ c).testBit n then (1 : S) else 0) =
      (if b.testBit n then (1 : S) else 0) + (if c.testBit n then (1 : S) else 0) := by
  rw [Nat.testBit_xor]
  cases b.testBit n <;> cases c.testBit n <;> simp [CharTwo.add_self_eq_zero]

private theorem productCol_bit (m : GMask) (b n : ℕ) (xs : List GIdx) (h : xs.Nodup) :
    (if (productCol m b xs).testBit n then (1 : S) else 0) =
      ∑ x ∈ xs.toFinset, (if (m (gIndex x)).testBit n then (1 : S) else 0) *
        (if b.testBit (gIndex x).val then (1 : S) else 0) := by
  induction xs with
  | nil => simp [productCol]
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [productCol, xor_bit, ih h.2, List.toFinset_cons, Finset.sum_insert (by simpa using h.1)]
    cases b.testBit (gIndex x).val <;> simp

private theorem mat_prod (m n : GMask) :
    gMaskMat S (prodMask m n) = gMaskMat S m * gMaskMat S n := by
  ext l j
  rw [Matrix.mul_apply, ← slots_all]
  exact productCol_bit S m (n (gIndex j)) (gIndex l).val slots slots_nodup

private theorem mat_sum (m n : GMask) :
    gMaskMat S (sumMask m n) = gMaskMat S m + gMaskMat S n := by
  ext l j
  exact xor_bit S (m (gIndex j)) (n (gIndex j)) (gIndex l).val

omit [CharP S 2] in
private theorem mat_zero : gMaskMat S (fun _ => 0) = 0 := by
  ext l j
  simp [gMaskMat]

private def bracketMask (i j : Fin 6) : GMask :=
  if i = 0 ∧ j = 3 then gMasks 4 1
  else if (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) then gMasks 5 1
  else fun _ => 0

private theorem regular_test :
    ∀ (i : Fin 6) (j : Fin 14),
      prodMask (gMasks i 1) (gMasks i 1) j = 0 ∧
      prodMask (gMasks i 1) (gMasks i 2) j = gMasks i 3 j ∧
      prodMask (gMasks i 1) (gMasks i 3) j = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem raise_test :
    ∀ (i j : Fin 6), 3 ≤ j.val → ∀ c : Fin 14,
      prodMask (gMasks i 1) (gMasks j 1) c =
        sumMask (prodMask (gMasks j 1) (gMasks i 1)) (bracketMask i j) c ∧
      prodMask (gMasks i 2) (gMasks j 1) c =
        sumMask (prodMask (gMasks j 1) (gMasks i 2)) (prodMask (bracketMask i j) (gMasks i 1)) c ∧
      prodMask (gMasks i 3) (gMasks j 1) c =
        sumMask (prodMask (gMasks j 1) (gMasks i 3)) (prodMask (bracketMask i j) (gMasks i 2)) c ∧
      prodMask (bracketMask i j) (gMasks i 3) c = 0 := by
  decide +kernel

private theorem regular_coeff (i : Fin 6) :
    gCoeff S i 1 * gCoeff S i 1 = 0 ∧
    gCoeff S i 1 * gCoeff S i 2 = gCoeff S i 3 ∧
    gCoeff S i 1 * gCoeff S i 3 = 0 := by
  have h₁ := congrArg (gMaskMat S) (funext fun j => (regular_test i j).1)
  have h₂ := congrArg (gMaskMat S) (funext fun j => (regular_test i j).2.1)
  have h₃ := congrArg (gMaskMat S) (funext fun j => (regular_test i j).2.2)
  simp only [mat_prod, mat_zero] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

private theorem raise_coeff (i j : Fin 6) (hj : 3 ≤ j.val) :
    let H := gMaskMat S (bracketMask i j)
    gCoeff S i 1 * gCoeff S j 1 = gCoeff S j 1 * gCoeff S i 1 + H ∧
    gCoeff S i 2 * gCoeff S j 1 = gCoeff S j 1 * gCoeff S i 2 + H * gCoeff S i 1 ∧
    gCoeff S i 3 * gCoeff S j 1 = gCoeff S j 1 * gCoeff S i 3 + H * gCoeff S i 2 ∧
    H * gCoeff S i 3 = 0 := by
  have h₁ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).1)
  have h₂ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).2.1)
  have h₃ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).2.2.1)
  have h₄ := congrArg (gMaskMat S) (funext fun c => (raise_test i j hj c).2.2.2)
  simp only [mat_prod, mat_sum, mat_zero] at h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

private theorem three_eq_one : (3 : S) = 1 := by
  rw [show (3 : S) = 2 + 1 by norm_num, CharTwo.two_eq_zero, zero_add]

omit [CharP S 2] in
private theorem coeff_C (i : Fin 6) (d : Fin 4) :
    (gCoeff S i d).map C = gCoeff (Polynomial S) i d := by
  ext l j
  simp only [Matrix.map_apply, gCoeff, gMaskMat, Matrix.of_apply]
  split <;> simp

omit [CharP S 2] in
private theorem coeff_derivative (t : Polynomial S) (i : Fin 6) (d : Fin 4) :
    (t • gCoeff (Polynomial S) i d).map derivative =
      derivative t • gCoeff (Polynomial S) i d := by
  ext l j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, gCoeff, gMaskMat, Matrix.of_apply]
  split <;> simp

private theorem regular_poly (i : Fin 6) :
    let M := fun d => gCoeff (Polynomial S) i d
    let t := (X : Polynomial S)
    let P := 1 + t • M 1 + t ^ 2 • M 2 + t ^ 3 • M 3
    P.map derivative = M 1 * P := by
  have h₀ : (1 : Matrix GIdx GIdx (Polynomial S)).map derivative = 0 := by
    ext l j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split <;> simp
  have d₂ : derivative ((X : Polynomial S) ^ 2) = 0 := by
    rw [derivative_X_pow, CharP.cast_eq_zero S 2, map_zero, zero_mul]
  have d₃ : derivative ((X : Polynomial S) ^ 3) = X ^ 2 := by
    rw [derivative_X_pow, Nat.cast_ofNat, three_eq_one S, map_one, one_mul]
  obtain ⟨h₁, h₂, h₃⟩ := regular_coeff (Polynomial S) i
  dsimp only
  simp only [Matrix.map_add derivative (fun _ _ => derivative_add), h₀, coeff_derivative,
    derivative_X, d₂, d₃, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h₁, h₂, h₃,
    smul_zero, one_smul, zero_smul, zero_add, add_zero]

private theorem raise_poly (i j : Fin 6) (hj : 3 ≤ j.val) (t : S) :
    let P := 1 + t • gCoeff S i 1 + t ^ 2 • gCoeff S i 2 + t ^ 3 • gCoeff S i 3
    P * gCoeff S j 1 = (gCoeff S j 1 + t • gMaskMat S (bracketMask i j)) * P := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := raise_coeff S i j hj
  dsimp only
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, h₁, h₂, h₃, h₄, smul_add, smul_smul, smul_zero]
  rw [← sq t, ← pow_succ t 2]
  abel

private theorem high_idx : ∀ j : Fin 6, 3 ≤ wt gList j → 3 ≤ j.val := by decide +kernel

private theorem bracket_values :
    ∀ (i j l : Fin 6), 3 ≤ j.val → br gList 2 i j l =
      if i = 0 ∧ j = 3 then (if l = 4 then -3 else 0)
      else if i = 1 ∧ j = 4 then (if l = 5 then -1 else 0)
      else if i = 2 ∧ j = 3 then (if l = 5 then 3 else 0)
      else 0 := by
  simp only [br, g_root_iff g_good, g_B]
  decide +kernel

private theorem combo_mask (i j : Fin 6) (hj : 3 ≤ j.val) :
    combo gList 2 (fun l => (br gList 2 i j l : S)) = gMaskMat S (bracketMask i j) := by
  rw [combo, bracketMask]
  simp_rw [fun l => bracket_values i j l hj]
  by_cases h₁ : i = 0 ∧ j = 3
  · simp [h₁, CharTwo.neg_eq, three_eq_one, ite_smul, g_gen_mask, gCoeff]
  by_cases h₂ : i = 1 ∧ j = 4
  · simp [h₂, CharTwo.neg_eq, ite_smul, g_gen_mask, gCoeff]
  by_cases h₃ : i = 2 ∧ j = 3
  · simp [h₃, three_eq_one, ite_smul, g_gen_mask, gCoeff]
  · simp [h₁, h₂, h₃, mat_zero]

private theorem regular_list : Regular gList 2 S := by
  intro i _
  rw [g_step_mask, g_gen_mask, coeff_C]
  exact regular_poly S i

private theorem raise_list : Raise gList 2 S := by
  intro i j hj t
  have h := high_idx j hj
  rw [g_step_mask, g_gen_mask, combo_mask S i j h]
  exact raise_poly S i j h t

end GCheck

variable {a : Fin 6 → Vec 2}

private theorem combo_slot (ha : Good 2 a) (S : Type) [CommRing S]
    (i j : Fin 6) (l m : GIdx) :
    combo a 2 (fun k => (br a 2 (gEquiv ha i) (gEquiv ha j) k : S)) (gSlot ha l) (gSlot ha m) =
      combo gList 2 (fun k => (br gList 2 i j k : S)) l m := by
  rw [combo, combo, Matrix.sum_apply, Matrix.sum_apply, ← Equiv.sum_comp (gEquiv ha)]
  simp only [Matrix.smul_apply, g_br ha, g_gen ha]

theorem regularG (ha : Good 2 a) (S : Type) [CommRing S] [CharP S 2] : Regular a 2 S := by
  intro i hi
  obtain ⟨i, rfl⟩ := (gEquiv ha).surjective i
  rw [g_wt ha] at hi
  apply Matrix.ext
  intro l m
  obtain ⟨l, rfl⟩ := (gSlot ha).surjective l
  obtain ⟨m, rfl⟩ := (gSlot ha).surjective m
  have he := congrFun (congrFun (GCheck.regular_list S i hi) l) m
  rw [Matrix.mul_apply, ← Equiv.sum_comp (gSlot ha)]
  rw [Matrix.mul_apply] at he
  simpa only [Matrix.map_apply, g_gen ha, g_step ha] using he

theorem raiseG (ha : Good 2 a) (S : Type) [CommRing S] [CharP S 2] : Raise a 2 S := by
  intro i j hj t
  obtain ⟨i, rfl⟩ := (gEquiv ha).surjective i
  obtain ⟨j, rfl⟩ := (gEquiv ha).surjective j
  rw [g_wt ha] at hj
  ext l m
  obtain ⟨l, rfl⟩ := (gSlot ha).surjective l
  obtain ⟨m, rfl⟩ := (gSlot ha).surjective m
  have he := congrFun (congrFun (GCheck.raise_list S i j hj t) l) m
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [← Equiv.sum_comp (gSlot ha)]
  conv_rhs => rw [← Equiv.sum_comp (gSlot ha)]
  rw [Matrix.mul_apply, Matrix.mul_apply] at he
  simpa only [Matrix.add_apply, Matrix.smul_apply, g_gen ha, g_step ha, combo_slot ha] using he

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ERank.lean
SHA256 b879779d1e6677369c208772c68c02aea4d24457aa6d395fc6112e7ac957314b
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {a : Fin 120 → Vec 8}

namespace Rank8

variable {k : Type} [Field k] {d : ℕ} {x : Fin 120 → k}

private theorem restrict_tangent (ha : Good 5 a)
    (hx : ∀ j, ∑ i, tangent a k 5 i j * x i = 0) {r : Row} (j : Slot 8 120)
    (hj : ∀ i, tangent a k 5 i j = if wt a i = d then (entry r (a i) : k) else 0) :
    ∑ u ∈ (eBlock d).toFinset, (entry r u : k) * x (idx a u) = 0 := by
  calc
    _ = ∑ u ∈ (eBlock d).toFinset, (entry r (a (idx a u)) : k) * x (idx a u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [eBlock_idx ha (List.mem_toFinset.mp hu)]
    _ = ∑ i with wt a i = d, (entry r (a i) : k) * x i :=
      (eBlock_sum_finset ha d (fun i => (entry r (a i) : k) * x i)).symm
    _ = ∑ i, tangent a k 5 i j * x i := by
      rw [Finset.sum_filter]
      simp only [hj, ite_mul, zero_mul]
    _ = 0 := hx j

private theorem neg_tangent (ha : Good 5 a) (hd : 0 < d) {v : Vec 8}
    (hv : v ∈ eBlock (d - 1)) (i : Fin 120) :
    tangent a k 5 i (.inr (false, idx a v)) =
      if wt a i = d then (entry (.neg v) (a i) : k) else 0 := by
  rw [e8_tangent_neg k ha, eBlock_idx ha hv, entry]
  by_cases h : ∃ q : Fin 8, a i - v = e q
  · have he : wt a i = d := by
      obtain ⟨q, hq⟩ := h
      have hi := congrArg ht (sub_eq_iff_eq_add.mp hq)
      rw [ht_add, ht_e, ht_wt ha, eBlock_ht hv] at hi
      omega
    rw [ite_eq_left he, ite_eq_left h, ite_eq_left h, EIC.sign, EIC.sign]
    split <;> simp
  · simp [h]

theorem rows_zero (ha : Good 5 a) (hd : 0 < d) (hq : x (idx a special) = 0)
    (hx : ∀ j, ∑ i, tangent a k 5 i j * x i = 0) (r : Row) (hr : r ∈ rows d) :
    ∑ u ∈ (eBlock d).toFinset, (entry r u : k) * x (idx a u) = 0 := by
  rw [rows] at hr
  split at hr
  · rename_i hd₁
    subst d
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    apply restrict_tangent ha hx (.inl q)
    intro i
    rw [e8_tangent_cart k ha, ht_wt ha, entry, Int.cast_neg]
    simp
  · rcases List.mem_append.mp hr with hm | he
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      exact restrict_tangent ha hx (.inr (false, idx a v)) (neg_tangent ha hd hv)
    · have : r = Row.extra := by
        split at he
        · exact List.mem_singleton.mp he
        · exact (List.not_mem_nil he).elim
      subst r
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = special
      · rw [hu, hq, mul_zero]
      · rw [entry, ite_eq_right hu, Int.cast_zero, zero_mul]

end Rank8

theorem rank8 (ha : Good 5 a) (k : Type) [Field k] [CharP k 5] :
    RankOK a 5 k (idx a ![1,0,1,0,1,1,1,1]) := by
  intro x hq hx
  funext i
  have hi := Rank8.block_zero (d := wt a i)
    (Rank8.leftInverse_checked ⟨wt a i, e_wt_lt ha i⟩) (fun u => x (idx a u))
    (Rank8.rows_zero ha (wt_pos ha i) hq hx) (mem_eBlock_wt ha i)
  rw [idx_a ha] at hi
  exact hi

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EightLaws.lean
SHA256 b0c8b42ee2c563fae87bdeadd30cc8d5b9d4cdb437903ad6563da518bdacd23c
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
open Polynomial
namespace ECO

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

private theorem deriv_matrix_quad {J : Type} [DecidableEq J] (G Q : Matrix J J S) :
    (1 + (X : S[X]) • G.map C + (X : S[X]) ^ 2 • Q.map C).map derivative =
      G.map C + (X : S[X]) • ((2 : S[X]) • Q.map C) := by
  apply Matrix.ext
  intro i j
  simp [Matrix.one_apply, Matrix.smul_apply, apply_ite derivative, derivative_mul]
  ring

private theorem eight_not_opp (ha : Good 5 a) (i j : Fin 120) : a j ≠ -(a i) := by
  intro he
  have hh := ht_pos ha j
  have hi := ht_pos ha i
  rw [he, ht_neg] at hh
  omega

private theorem eight_ad_raise {u v : EIC.L} (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u)
    (h2 : IsUnit (2 : S)) (t : S) :
    EIC.x u t * EIC.rootOp S v =
      (EIC.rootOp S v + t • EIC.ad (EIC.rootOp S u (EIC.rv S v))) * EIC.x u t := by
  have h := EIC.x_ad_of_unit h2 hu t (EIC.rv S v)
  rw [EIC.x_apply, EIC.coord_rv S v (EIC.rt_neg hu), ite_eq_right hne.symm, zero_smul,
    smul_zero, add_zero, EIC.ad_add, EIC.ad_smul, EIC.ad_rv S hv] at h
  exact h

private theorem eight_deriv (ha : Good 5 a) (i : Fin 120) :
    (step a 5 i (X : S[X])).map derivative =
      gen a S[X] 5 i + (X : S[X]) • ((2 : S[X]) • quad_eight S[X] i) := by
  have h := deriv_matrix_quad (gen a S 5 i) (quad_eight S i)
  rw [gen_map, quad_eight_map] at h
  rw [step_eq_eight ha]
  exact h

private theorem eight_gen_sq (ha : Good 5 a) (i : Fin 120) :
    gen a S 5 i * gen a S 5 i = (2 : S) • quad_eight S i := by
  apply Matrix.mulVec_injective
  funext v
  apply eightBridge_injective ha S
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, map_smul, eightBridge_gen,
    eightBridge_gen, eightBridge_quad]
  exact congrArg (fun f : EIC.Op S => f (eightBridge ha S v)) (EIC.rootOp_sq S (rt_eight ha i))

private theorem eight_gen_quad (ha : Good 5 a) (i : Fin 120) :
    gen a S 5 i * quad_eight S i = 0 := by
  apply Matrix.mulVec_injective
  funext v
  apply eightBridge_injective ha S
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, map_zero, eightBridge_gen, eightBridge_quad]
  exact congrArg (fun f : EIC.Op S => f (eightBridge ha S v)) (EIC.rootOp_quad S (rt_eight ha i))

/-- Differentiating the quadratic step gives the same two terms as multiplication
by its generator, since the generator squares to twice the quadratic coefficient
and annihilates that coefficient. -/
theorem regular8 (ha : Good 5 a) (S : Type) [CommRing S] : Regular a 5 S := by
  intro i _
  rw [eight_deriv ha, gen_map, step_eq_eight ha, mul_add, mul_add, mul_one,
    mul_smul_comm, mul_smul_comm, eight_gen_sq ha, eight_gen_quad ha, smul_zero, add_zero]

private theorem eight_combo_root (ha : Good 5 a) (i j l : Fin 120) (hl : a l = a i + a j) :
    combo a 5 (fun m => (br a 5 i j m : S)) = EIC.sign S (a i) (a j) • gen a S 5 l := by
  rw [combo, Finset.sum_eq_single l]
  · have hstr := string_eight ha (rt_eight ha i) (rt_eight ha j)
      (by rw [add_comm, ← hl]; exact rt_eight ha l)
    have hb : (br a 5 i j l : S) = EIC.sign S (a i) (a j) := by
      simp only [br, ite_eq_left hl, hstr, B_eight, EIC.sign]
      split <;> simp
    rw [hb]
  · intro m _ hm
    have hn : a m ≠ a i + a j := fun h => hm (ha.1 (h.trans hl.symm))
    simp [br, hn]
  · simp

private theorem eight_combo_none (ha : Good 5 a) (i j : Fin 120) (hn : ¬ EIC.Rt (a i + a j)) :
    combo a 5 (fun m => (br a 5 i j m : S)) = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  have hne : a m ≠ a i + a j := fun h => hn (h ▸ rt_eight ha m)
  simp [br, hne]

/-- The bracket sum represents the adjoint action of the bracket of two root vectors.
Only the slot for the sum of the roots can contribute. -/
private theorem eight_combo_bridge (ha : Good 5 a) (i j : Fin 120) (v : Slot 8 120 → S) :
    eightBridge ha S ((combo a 5 (fun m => (br a 5 i j m : S))) *ᵥ v) =
      EIC.ad (EIC.rootOp S (a i) (EIC.rv S (a j))) (eightBridge ha S v) := by
  rw [EIC.rootOp_rv S (rt_eight ha i) (rt_eight ha j), ite_eq_right (eight_not_opp ha i j)]
  by_cases hr : EIC.Rt (a i + a j)
  · have hmem : a i + a j ∈ Set.range a :=
      (mem_eight ha _).mpr ⟨fun b => add_nonneg (pos_nonneg ha i b) (pos_nonneg ha j b), hr⟩
    obtain ⟨l, hl⟩ := hmem
    rw [eight_combo_root ha i j l hl, Matrix.smul_mulVec, map_smul, eightBridge_gen,
      ite_eq_left hr, EIC.ad_smul, EIC.ad_rv S hr, LinearMap.smul_apply, hl]
  · rw [eight_combo_none ha i j hr, Matrix.zero_mulVec, map_zero, ite_eq_right hr,
      EIC.ad_zero, LinearMap.zero_apply]

/-- Both roots are positive, so the quadratic term in the action on the second
root vector vanishes. The resulting adjoint identity transfers to the matrices. -/
theorem raise8 (ha : Good 5 a) {S : Type} [CommRing S] (h2 : IsUnit (2 : S)) :
    Raise a 5 S := by
  intro i j _ t
  apply Matrix.mulVec_injective
  funext v
  apply eightBridge_injective ha S
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    map_add, map_smul, eightBridge_step, eightBridge_gen, eightBridge_gen, eight_combo_bridge,
    eightBridge_step]
  exact congrArg (fun f : EIC.Op S => f (eightBridge ha S v))
    (eight_ad_raise (rt_eight ha i) (rt_eight ha j) (eight_not_opp ha i j) h2 t)

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EKernel.lean
SHA256 36750fe2ffa917113d7b80426ae1530b4a0f0df9a8a80bdbbc9080ef2efa2941
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Matrix
namespace ECO

def ekRoots : Fin 7 → Vec 8 :=
  ![![1,0,1,0,1,1,1,1], ![1,0,1,1,1,1,1,0], ![1,1,0,0,1,1,1,1],
    ![1,1,1,0,1,1,1,0], ![1,1,1,1,1,1,0,0], ![2,1,1,0,1,1,0,0],
    ![2,1,1,1,1,0,0,0]]

def ekVals : Fin 7 → ℤ := ![1,-2,-1,1,2,2,-2]

def ek (a : Fin 120 → Vec 8) (S : Type) [CommRing S] (i : Fin 120) : S :=
  ∑ t : Fin 7, if i = idx a (ekRoots t) then (ekVals t : S) else 0

def eq8 (a : Fin 120 → Vec 8) : Fin 120 := idx a ![1,0,1,0,1,1,1,1]

def ej8 (a : Fin 120 → Vec 8) : Slot 8 120 :=
  .inr (false, idx a ![6,3,4,2,5,4,3,2])

def ew8 (a : Fin 120 → Vec 8) (S : Type) [CommRing S] (j : Slot 8 120) : S :=
  if j = .inr (false, idx a ![1,1,1,0,1,1,0,0]) then -1 else 0

theorem combo_ek (a : Fin 120 → Vec 8) (S : Type) [CommRing S] :
    combo a 5 (ek a S) = ∑ t : Fin 7, (ekVals t : S) • gen a S 5 (idx a (ekRoots t)) := by
  unfold combo ek
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {a : Fin 120 → Vec 8}

theorem ekRoots_idx (ha : Good 5 a) (t : Fin 7) : a (idx a (ekRoots t)) = ekRoots t := by
  apply idx_eq ha
  rw [B_eight]
  have h : ∀ i, (∀ j, 0 ≤ ekRoots i j) ∧ EIC.D (ekRoots i) (ekRoots i) = 1 := by
    decide +kernel
  exact h t

theorem ekRoots_height (t : Fin 7) : ht (ekRoots t) = 6 := by
  have h : ∀ i, ht (ekRoots i) = 6 := by decide +kernel
  exact h t

theorem ekRoots_wt (ha : Good 5 a) (t : Fin 7) : wt a (idx a (ekRoots t)) = 6 := by
  rw [wt, ekRoots_idx ha, ekRoots_height]
  rfl

theorem eq8_wt (ha : Good 5 a) : wt a (eq8 a) = 6 :=
  ekRoots_wt ha 0

theorem ek_supp (ha : Good 5 a) (S : Type) [CommRing S] :
    Supported a 6 (ek a S) := by
  intro i hi
  unfold ek
  refine Finset.sum_eq_zero fun t _ => ?_
  exact ite_eq_right (fun h : i = idx a (ekRoots t) => hi (h.symm ▸ ekRoots_wt ha t))

theorem ek_q (ha : Good 5 a) (S : Type) [CommRing S] : ek a S (eq8 a) = 1 := by
  have hinj : ∀ t : Fin 7, ekRoots 0 = ekRoots t → 0 = t := by decide +kernel
  have he (t : Fin 7) : eq8 a = idx a (ekRoots t) ↔ 0 = t := by
    constructor
    · intro h
      apply hinj
      rw [← ekRoots_idx ha 0, ← ekRoots_idx ha t]
      exact congrArg a h
    · rintro rfl
      rfl
  simp only [ek, he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change ((1 : ℤ) : S) = 1
  exact Int.cast_one

private def ekEntry (v : Vec 8) : ℤ :=
  ∑ t : Fin 7, ekVals t *
    (if ∃ q : Fin 8, ekRoots t - v = e q then EIC.sign ℤ (ekRoots t) v else 0)

private def ekOut : Vec 8 := ![1,1,1,0,1,1,0,0]

set_option maxHeartbeats 3000000 in
private theorem ekEntry_table :
    ∀ v ∈ eBlock 5, ekEntry v = if v = ekOut then -5 else 0 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem ekEntry_possible :
    ∀ (t : Fin 7) (j : Fin 8), EIC.Rt (ekRoots t - e j) → ekRoots t - e j ∈ eBlock 5 := by
  decide +kernel

private theorem ekEntry_value (ha : Good 5 a) (i : Fin 120) :
    ekEntry (a i) = if a i = ekOut then -5 else 0 := by
  by_cases hi : a i ∈ eBlock 5
  · exact ekEntry_table _ hi
  have hn : a i ≠ ekOut := fun h => hi (h.symm ▸ (show ekOut ∈ eBlock 5 by decide +kernel))
  rw [ite_eq_right hn, ekEntry]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hne : ¬ ∃ q : Fin 8, ekRoots t - a i = e q := by
    rintro ⟨q, hq⟩
    have he : ekRoots t - e q = a i := by rw [← hq]; abel
    have hu := rt_eight ha i
    rw [← he] at hu hi
    exact hi (ekEntry_possible t q hu)
  rw [ite_eq_right hne, mul_zero]

private theorem ek_negative (ha : Good 5 a) (S : Type) [CommRing S] (i : Fin 120) :
    (∑ t : Fin 7, (ekVals t : S) * tangent a S 5 (idx a (ekRoots t)) (.inr (false, i))) =
      (5 : S) * ew8 a S (.inr (false, i)) := by
  have hidx : a (idx a ekOut) = ekOut := by
    apply idx_eq ha
    rw [B_eight]
    decide +kernel
  have he : a i = ekOut ↔ i = idx a ekOut := by
    rw [← ha.1.eq_iff, hidx]
  calc
    _ = (ekEntry (a i) : S) := by
      simp only [ekEntry, Int.cast_sum, Int.cast_mul, Int.cast_ite, e8_tangent_neg S ha,
        ekRoots_idx ha, EIC.sign, Int.cast_neg, Int.cast_one, Int.cast_zero]
    _ = _ := by
      simp only [ekEntry_value ha, he]
      by_cases h : i = idx a ekOut
      · rw [ite_eq_left h]
        simp [ew8, h, ekOut]
      · rw [ite_eq_right h]
        unfold ekOut at h
        simp [ew8, h]

theorem ek_xi (ha : Good 5 a) (S : Type) [CommRing S] :
    xi a S ᵥ* combo a 5 (ek a S) = (5 : S) • ew8 a S := by
  rw [combo_ek, Matrix.vecMul_sum]
  funext j
  simp only [Matrix.vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ t : Fin 7, (ekVals t : S) * tangent a S 5 (idx a (ekRoots t)) j) = _
  rcases j with q | ⟨b, i⟩
  · simp [e8_tangent_cart S ha, ekRoots_idx ha, ekRoots_height, ew8]
  · cases b
    · exact ek_negative ha S i
    · simp [e8_tangent_pos S ha, ew8]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/TopPaths.lean
SHA256 88bcbecd985b77f8104dbbec25ddffe8884401c90e87d9715036ea36c5d09a82
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
namespace ECO

namespace TopPaths

private def startVec : Vec 8 := ![6,3,4,2,5,4,3,2]
private def endVec : Vec 8 := ![1,1,1,0,1,1,0,0]

-- Only the seven height-six generators occur. A path from a negative root stays
-- negative as long as the remaining total shift is smaller than its absolute height.
private def paths : ℕ → Vec 8 → ℤ
  | 0, x => if x = endVec then -1 else 0
  | d + 1, x => ∑ t : Fin 7, ekVals t *
      (if EIC.Rt (-x + ekRoots t) then EIC.sign ℤ (ekRoots t) (-x) * paths d (x - ekRoots t)
        else 0)

private theorem at_start : paths 4 startVec = 24 := by decide +kernel

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

private theorem descend (ha : Good 5 a) {x y : Vec 8}
    (hd : ht y < ht x) (he : EIC.Rt (-x + y)) : a (idx a (x - y)) = x - y := by
  have hx : x - y ∈ Set.range a := by
    rcases (isRoot_eight ha _).mpr he with ⟨i, hi⟩ | h
    · have hg := ht_pos ha i
      rw [hi, ht_add, ht_neg] at hg
      omega
    · rw [neg_add, neg_neg, ← sub_eq_add_neg] at h
      exact h
  obtain ⟨i, hi⟩ := hx
  rw [← hi, idx_a ha]

private theorem column (ha : Good 5 a) (w : Slot 8 120 → S) (i j : Fin 120)
    (hd : ht (a i) < ht (a j)) :
    (w ᵥ* gen a S 5 i) (.inr (false, j)) =
      if EIC.Rt (-a j + a i) then
        EIC.sign S (a i) (-a j) * w (.inr (false, idx a (a j - a i))) else 0 := by
  have hn : root a (.inr (false, j)) ≠ -a i :=
    neg_injective.ne (fun he => hd.ne (congrArg ht he.symm))
  have hneg : ht (-a j + a i) < 0 := by rw [ht_add, ht_neg]; omega
  have nz : -a j + a i ≠ 0 := by
    intro he
    rw [he, ht_zero] at hneg
    omega
  have hgen (k : Slot 8 120) :
      gen a S 5 i k (.inr (false, j)) =
        if root a k = -a j + a i then EIC.sign S (a i) (-a j) else 0 :=
    gen_inr_eight S ha i k (false, j) hn
  simp only [Matrix.vecMul, dotProduct, hgen]
  by_cases he : EIC.Rt (-a j + a i)
  · let l : Slot 8 120 := .inr (false, idx a (a j - a i))
    have hl : root a l = -a j + a i := by
      rw [show root a l = -a (idx a (a j - a i)) by rfl,
        descend ha hd he, sub_eq_add_neg, neg_add, neg_neg]
    rw [ite_eq_left he, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · rw [ite_eq_left hl, mul_comm]
    · intro k _ hk
      have hne : root a k ≠ -a j + a i := by
        intro h
        exact hk (root_unique ha (h.trans hl.symm) (hl ▸ nz))
      rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro k _
    have hne : root a k ≠ -a j + a i := by
      intro h
      cases k with
      | inl q => exact nz h.symm
      | inr t => exact he (h ▸ root_eight ha t)
    rw [ite_eq_right hne, mul_zero]

private theorem paths_eq (ha : Good 5 a) (S : Type) [CommRing S] (d : ℕ) (j : Fin 120)
    (hd : 6 * (d : ℤ) < ht (a j)) :
    (ew8 a S ᵥ* combo a 5 (ek a S) ^ d) (.inr (false, j)) = (paths d (a j) : S) := by
  induction d generalizing j with
  | zero =>
    have hend : a (idx a endVec) = endVec := by
      apply idx_eq ha
      rw [B_eight]
      decide +kernel
    have he : j = idx a endVec ↔ a j = endVec := by
      constructor
      · rintro rfl
        exact hend
      · intro hj
        exact ha.1 (hj.trans hend.symm)
    rw [pow_zero, Matrix.vecMul_one, paths]
    change (if (.inr (false, j) : Slot 8 120) = .inr (false, idx a endVec)
      then (-1 : S) else 0) = _
    simp [he]
  | succ d ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, paths, Int.cast_sum]
    nth_rw 2 [combo_ek a S]
    rw [Matrix.vecMul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro t _
    have hht := ekRoots_height t
    have hlt : ht (a (idx a (ekRoots t))) < ht (a j) := by rw [ekRoots_idx ha]; omega
    rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, column ha _ _ _ hlt,
      ekRoots_idx ha, Int.cast_mul]
    by_cases h : EIC.Rt (-a j + ekRoots t)
    · have hs := descend ha (show ht (ekRoots t) < ht (a j) by omega) h
      have hl : 6 * (d : ℤ) < ht (a (idx a (a j - ekRoots t))) := by
        rw [hs, sub_eq_add_neg, ht_add, ht_neg]
        omega
      rw [ite_eq_left h, ite_eq_left h, ih _ hl, hs, Int.cast_mul]
      simp [EIC.sign]
    · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

end TopPaths

open TopPaths in
theorem ew8_pow {a : Fin 120 → Vec 8} (ha : Good 5 a) (S : Type) [CommRing S] :
    (ew8 a S ᵥ* combo a 5 (ek a S) ^ 4) (ej8 a) = 24 := by
  have hs : a (idx a startVec) = startVec := by
    apply idx_eq ha
    rw [B_eight]
    decide +kernel
  have hh : 6 * ((4 : ℕ) : ℤ) < ht (a (idx a startVec)) := by rw [hs]; decide +kernel
  change (ew8 a S ᵥ* combo a 5 (ek a S) ^ 4) (.inr (false, idx a startVec)) = 24
  rw [paths_eq ha S 4 _ hh, hs, at_start]
  norm_num

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/TopReduce.lean
SHA256 4e7a9f46eb60e8e25841b7a6698aaa5eeb54f9a7d473132932dcefc9e6ebd124
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r}

private theorem expand_arc_coeffs {R : Type} [CommRing R] (a : Fin n → Vec r) (p : ℕ)
    (c : Fin n → R) :
    (fun i => expand R (p + 1) (arc a p c i)) =
      (fun i => X ^ wt a i * C (cvs a p c i)) := by
  funext i
  simp only [arc, cvs]
  split_ifs with hi
  · rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, Nat.mul_div_cancel' hi, mul_comm]
  · simp

private theorem coeff_arc_weight {R : Type} [CommRing R] (ha : Good p a)
    (c : Fin n → R) (j : Slot r n) (d : ℕ) :
    (if p + 1 ∣ d then (phi a p (arc a p c) j).coeff (d / (p + 1)) else 0) =
      if d = ow a j then phi a p (cvs a p c) j else 0 := by
  have hs : expand R (p + 1) (phi a p (arc a p c) j) =
      phi a p (fun i => expand R (p + 1) (arc a p c i)) j :=
    phi_map a p (expand R (p + 1)).toRingHom (arc a p c) j
  have hC := phi_map a p C (cvs a p c) j
  rw [← coeff_expand (Nat.succ_pos p), hs, expand_arc_coeffs,
    phi_scale ha (fun i => C (cvs a p c i)) X j, ← hC, mul_comm, coeff_C_mul_X_pow]

theorem top_of_arc [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {j : Slot r n} (ha : Good p a)
    (h : ∃ c : Fin n → ZMod (p * p),
      (∀ j' d, d < p → ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j').coeff d) = 0) ∧
      ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j).coeff p) ≠ 0) :
    TopOK a p k := by
  obtain ⟨c, hlo, hne⟩ := h
  let g := ZMod.castHom (dvd_refl p) k
  let f := g.comp (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p))
  have hf (z : ZMod (p * p)) : f z = 0 ↔ ZMod.cast (R := ZMod p) z = 0 := by
    change g (ZMod.cast (R := ZMod p) z) = 0 ↔ _
    exact map_eq_zero_iff g g.injective
  refine ⟨fun i => f (cvs a p c i), ?_, j, ?_⟩
  · intro j' hj
    have he := coeff_arc_weight ha c j' (ow a j')
    rw [ite_eq_left rfl] at he
    rw [← phi_map a p f (cvs a p c) j', ← he]
    split_ifs
    · exact (hf _).mpr (hlo j' _ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos p)).mpr hj))
    · exact map_zero f
  · have he := coeff_arc_weight ha c j (p * (p + 1))
    rw [ite_eq_left (Nat.dvd_mul_left _ _), Nat.mul_div_cancel _ (Nat.succ_pos p)] at he
    rw [← phi_map a p f (cvs a p c) j]
    intro hz
    apply hne
    rw [he]
    split_ifs
    · exact (hf _).mp hz
    · exact ZMod.cast_zero

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ArcSolve.lean
SHA256 7d4a5b15184786ddd398b294544acc346b9d8daed6a70742b5246c4f391416c7
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {r n p : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

private theorem arc_speed_zero (ha : Good p a) (c : Fin n → S)
    (L : List (Fin n)) (l : Fin n) (hl : ¬ p + 1 ∣ wt a l) :
    speed a p (cvs a p c) (dvs a p c) L l = 0 := by
  induction L generalizing l with
  | nil => rfl
  | cons i L ih =>
    have hi : (if l = i then dvs a p c i else 0) = 0 := by
      split
      · subst i
        simp [dvs, cvs, hl]
      · rfl
    rw [speed, Pi.add_apply, Pi.single_apply, hi, move, ih l hl, zero_add, zero_add]
    by_cases hd : p+1 ∣ wt a i
    · apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hb : br a p i j l = 0
      · simp [hb]
      · have hj : ¬ p+1 ∣ wt a j := by
          intro hj
          apply hl
          rw [br_wt ha hb]
          exact Nat.dvd_add hd hj
        rw [ih j hj, zero_mul]
    · rw [cvs, ite_eq_right hd, zero_mul]

private theorem arc_fill (ha : Good p a) (u : Fin n → S) :
    Fill (wt a) (fun c : Fin n → S => fun i =>
      c i + u i * (speed a p (cvs a p c) (dvs a p c) (order n) i - dvs a p c i)) := by
  intro c d i h
  rw [add_sub_cancel_left, add_sub_cancel_left]
  apply congrArg (fun t => u i * t)
  apply speed_diff ha
  · intro j hj
    rw [cvs, cvs, h j hj]
  · intro j hj
    rw [dvs, dvs, cvs, cvs, h j hj]

theorem arc_solve (ha : Good p a) (hh : ∀ i, wt a i < p*(p+1))
    (hu : ∀ d : ℕ, 0 < d → d < p → IsUnit (d : S))
    {b : Fin n → S} (hb : Supported a (p+1) b) :
    ∃ c : Fin n → S, speed a p (cvs a p c) (dvs a p c) (order n) = b := by
  let m (i : Fin n) : S := ((wt a i / (p+1) : ℕ) : S)
  let u (i : Fin n) := Ring.inverse (m i)
  obtain ⟨c, hc⟩ := (fill_bijective (arc_fill ha u)).2 (fun i => u i * b i)
  refine ⟨c, ?_⟩
  funext i
  by_cases hd : p+1 ∣ wt a i
  · have hm : IsUnit (m i) :=
      hu _ (Nat.div_pos (Nat.le_of_dvd (wt_pos ha i) hd) (Nat.succ_pos _))
        ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hh i))
    have hmu : m i * u i = 1 := Ring.mul_inverse_cancel _ hm
    have hdv : dvs a p c i = m i * c i := by rw [dvs, cvs, ite_eq_left hd]
    have he := congrArg (fun t => m i * t) (congrFun hc i)
    simp only [mul_add, ← mul_assoc, hmu, one_mul, hdv, add_sub_cancel] at he
    exact he
  · rw [arc_speed_zero ha _ _ _ hd, hb i (fun h => hd (h ▸ dvd_refl _))]

theorem speed_solve (ha : Good p a) {b : Fin n → S} (hb : Supported a (p+1) b)
    (x : Fin n → S) :
    ∃ v : Fin n → S, Tall a p v ∧ (∀ i, wt a i = p+1 → v i = b i) ∧
      speed a p x v (order n) = b := by
  let f (v : Fin n → S) (i : Fin n) :=
    if wt a i ≤ p+1 then v i else speed a p x v (order n) i
  have hf : Fill (wt a) f := by
    intro v u i h
    unfold f
    split
    · rw [sub_self, sub_self]
    · exact speed_diff ha x v x u i (fun _ _ => rfl) h
  obtain ⟨v, hv⟩ := (fill_bijective hf).2 b
  have hlow (i : Fin n) (hi : wt a i ≤ p+1) : v i = b i := by
    simpa only [f, ite_eq_left hi] using congrFun hv i
  have ht : Tall a p v := fun i hi => (hlow i hi.le).trans (hb i hi.ne)
  refine ⟨v, ht, fun i hi => hlow i hi.le, ?_⟩
  funext i
  by_cases hi : wt a i ≤ p+1
  · have h := speed_diff ha x v x 0 i (fun _ _ => rfl) (fun j hj => ht j (hj.trans_le hi))
    rw [speed_zero, Pi.zero_apply, sub_zero, sub_eq_zero] at h
    exact h.trans (hlow i hi)
  · simpa only [f, ite_eq_right hi] using congrFun hv i

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ArcDegree.lean
SHA256 b68681b10f422fe48a124d7ca1f1cd5ad014fecc9be64b1be6258b52e9ec97a0
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial

namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

theorem arc_zero (ha : Good p a) (c : Fin n → S) (i : Fin n) :
    eval 0 (arc a p c i) = 0 := by
  by_cases hi : p + 1 ∣ wt a i
  · have hp := Nat.div_pos (Nat.le_of_dvd (wt_pos ha i) hi) (Nat.succ_pos p)
    simp [arc, hi, zero_pow hp.ne']
  · simp [arc, hi]

theorem vel_tall (ha : Good p a) (c : Fin n → S) :
    Tall a p (vel a p c) := by
  intro i hi
  have hn : ¬p + 1 ∣ wt a i := fun hd => hi.not_ge (Nat.le_of_dvd (wt_pos ha i) hd)
  simp [vel, arc, hn]

private def GradedSpeed (p d : ℕ) (u : S) (v : Polynomial S) : Prop :=
  (¬p + 1 ∣ d → u = 0) ∧ v = C u * X ^ (d / (p + 1) - 1)

private theorem GradedSpeed.zero (p d : ℕ) :
    GradedSpeed p d (0 : S) 0 := by
  simp [GradedSpeed]

private theorem GradedSpeed.add {d : ℕ} {u u' : S} {v v' : Polynomial S}
    (h : GradedSpeed p d u v) (h' : GradedSpeed p d u' v') :
    GradedSpeed p d (u + u') (v + v') := by
  refine ⟨fun hn => ?_, ?_⟩
  · rw [h.1 hn, h'.1 hn, add_zero]
  · rw [h.2, h'.2, map_add, add_mul]

private theorem GradedSpeed.sum {d : ℕ} (u : Fin n → S) (v : Fin n → Polynomial S)
    (h : ∀ j, GradedSpeed p d (u j) (v j)) :
    GradedSpeed p d (∑ j, u j) (∑ j, v j) := by
  refine ⟨fun hn => Finset.sum_eq_zero fun j _ => (h j).1 hn, ?_⟩
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (h j).2

private theorem arc_cvs (a : Fin n → Vec r) (p : ℕ) (c : Fin n → S) (i : Fin n) :
    arc a p c i = C (cvs a p c i) * X ^ (wt a i / (p + 1)) := by
  by_cases hi : p + 1 ∣ wt a i <;> simp [arc, cvs, hi]

private theorem vel_graded (a : Fin n → Vec r) (p : ℕ) (c : Fin n → S) (i : Fin n) :
    GradedSpeed p (wt a i) (dvs a p c i) (vel a p c i) := by
  refine ⟨fun hn => ?_, ?_⟩
  · simp [dvs, cvs, hn]
  · rw [vel, arc_cvs, derivative_C_mul, derivative_X_pow, dvs, map_mul]
    ring

private theorem GradedSpeed.term (ha : Good p a) (c : Fin n → S)
    (i j l : Fin n) {u : S} {v : Polynomial S} (h : GradedSpeed p (wt a j) u v) :
    GradedSpeed p (wt a l)
      (cvs a p c i * (u * (br a p i j l : S)))
      (arc a p c i * (v * (br a p i j l : Polynomial S))) := by
  by_cases hb : br a p i j l = 0
  · simpa [hb] using (GradedSpeed.zero (S := S) p (wt a l))
  by_cases hi : p + 1 ∣ wt a i
  swap
  · simpa [arc, cvs, hi] using (GradedSpeed.zero (S := S) p (wt a l))
  by_cases hj : p + 1 ∣ wt a j
  swap
  · simpa [h.2, h.1 hj] using (GradedSpeed.zero (S := S) p (wt a l))
  have he := br_wt ha hb
  have hl : p + 1 ∣ wt a l := he.symm ▸ dvd_add hi hj
  have hp := Nat.div_pos (Nat.le_of_dvd (wt_pos ha j) hj) (Nat.succ_pos p)
  have hd : wt a l / (p + 1) - 1 = wt a i / (p + 1) + (wt a j / (p + 1) - 1) := by
    rw [he, Nat.add_div_of_dvd_left hj, Nat.add_sub_assoc hp]
  refine ⟨fun hn => (hn hl).elim, ?_⟩
  rw [hd, pow_add, h.2, arc_cvs, map_mul, map_mul, map_intCast]
  ring

private theorem speed_graded (ha : Good p a) (c : Fin n → S) (L : List (Fin n))
    (l : Fin n) :
    GradedSpeed p (wt a l) (speed a p (cvs a p c) (dvs a p c) L l)
      (speed a p (arc a p c) (vel a p c) L l) := by
  induction L generalizing l with
  | nil => exact GradedSpeed.zero _ _
  | cons i L ih =>
      rw [speed, speed, Pi.add_apply, Pi.add_apply]
      apply GradedSpeed.add
      · rw [Pi.single_apply, Pi.single_apply]
        by_cases he : l = i
        · subst l
          simpa using vel_graded a p c i
        · simpa [he] using (GradedSpeed.zero (S := S) p (wt a l))
      · unfold move
        refine (ih l).add ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact GradedSpeed.sum _ _ fun j => (ih j).term ha c i j l

theorem speed_arc (ha : Good p a) (c : Fin n → S) {b : Fin n → S}
    (hb : Supported a (p + 1) b)
    (he : speed a p (cvs a p c) (dvs a p c) (order n) = b) :
    speed a p (arc a p c) (vel a p c) (order n) = fun i => C (b i) := by
  funext i
  rw [(speed_graded ha c (order n) i).2, he]
  by_cases hi : wt a i = p + 1
  · simp [hi, Nat.div_self (Nat.succ_pos p)]
  · simp [hb i hi]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/WordODE.lean
SHA256 8f5e0eeadb5abd3ab479bfe4ad4315c2c3c31dcfe1ebc47c4b520f19a55f9d30
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

theorem combo_map (a : Fin n → Vec r) (p : ℕ) {S T : Type} [CommRing S] [CommRing T]
    (f : S →+* T) (x : Fin n → S) :
    (combo a p x).map f = combo a p (fun i => f (x i)) := by
  apply Matrix.ext
  intro l j
  simp only [combo, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← gen_map a p f i, Matrix.map_apply]

private theorem deriv_mul {J : Type} [Fintype J] (A B : Matrix J J (Polynomial S)) :
    (A * B).map derivative = A.map derivative * B + A * B.map derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, derivative_sum,
    derivative_mul, Finset.sum_add_distrib]

-- For a root of lower weight the scalar derivative vanishes before Regular is needed.
private theorem step_deriv (hr : Regular a p S) (i : Fin n) (t : Polynomial S)
    (ht : wt a i < p + 1 → derivative t = 0) :
    (step a p i t).map derivative = (derivative t • gen a (Polynomial S) p i) * step a p i t := by
  have hs : (step a p i X).map (compRingHom t) = step a p i t := by
    rw [step_map]
    change step a p i (X.comp t) = _
    rw [X_comp]
  have hchain : (step a p i t).map derivative =
      derivative t • ((step a p i X).map derivative).map (compRingHom t) := by
    rw [← hs]
    apply Matrix.ext
    intro j l
    exact derivative_comp (step a p i X j l) t
  rw [hchain]
  rcases lt_or_ge (wt a i) (p + 1) with hi | hi
  · rw [ht hi, zero_smul, zero_smul, zero_mul]
  · rw [hr i hi, Matrix.map_mul, gen_map, gen_map, hs, Matrix.smul_mul]

private theorem combo_single_add (a : Fin n → Vec r) (p : ℕ) (i : Fin n) (t : S)
    (v : Fin n → S) :
    combo a p (Pi.single i t + v) = t • gen a S p i + combo a p v := by
  simp [combo, Pi.single_apply, add_smul, ite_smul, Finset.sum_add_distrib]

-- Interchange the two root sums to express the change of coefficients in move.
private theorem combo_move (a : Fin n → Vec r) (p : ℕ) (i : Fin n) (t : S) (v : Fin n → S) :
    combo a p (move a p i t v) =
      ∑ j, v j • (gen a S p j + t • combo a p (fun l => (br a p i j l : S))) := by
  simp only [combo, move, add_smul, smul_add, Finset.sum_add_distrib, mul_smul,
    Finset.sum_smul, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact smul_comm _ _ _

private theorem step_combo (hc : Raise a p S) (i : Fin n) (t : S) {v : Fin n → S}
    (hv : Tall a p v) :
    step a p i t * combo a p v = combo a p (move a p i t v) * step a p i t := by
  rw [combo_move, combo, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rcases lt_or_ge (wt a j) (p + 1) with hj | hj
  · rw [hv j hj, zero_smul, zero_smul]
  · rw [hc i j hj t]

theorem word_deriv (ha : Good p a) (hr : Regular a p S) (hc : Raise a p (Polynomial S))
    (x : Fin n → Polynomial S) (hv : Tall a p (fun i => derivative (x i))) :
    (word a p x).map derivative =
      combo a p (speed a p x (fun i => derivative (x i)) (order n)) * word a p x := by
  let f (i : Fin n) := step a p i (x i)
  let v (i : Fin n) := derivative (x i)
  suffices h : ∀ L : List (Fin n), (L.map f).prod.map derivative =
      combo a p (speed a p x v L) * (L.map f).prod by
    have he : ((order n).map f).prod = word a p x := by
      rw [order, List.map_ofFn]
      rfl
    rw [← he]
    exact h (order n)
  intro L
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, speed]
    have hzero : combo a p (0 : Fin n → Polynomial S) = 0 := by simp [combo]
    rw [hzero, zero_mul]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split <;> simp
  | cons i L ih =>
    have hm := step_combo hc i (x i) (speed_tall ha x hv L)
    rw [List.map_cons, List.prod_cons, deriv_mul, ih, speed, combo_single_add]
    dsimp only [f, v]
    rw [step_deriv hr i _ (hv i), Matrix.add_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (step a p i (x i)), hm, Matrix.mul_assoc]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/CoeffLift.lean
SHA256 0e3e9895121986ac0e264b203d9a62175c2c9ed7b3a9efeffed956d04d23e064
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
namespace ECO

variable {J : Type} [Fintype J] [DecidableEq J]

theorem coeffLift_eq_pow {R : Type} [CommRing R]
    (M : Matrix J J (Polynomial R)) (N : Matrix J J R)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : M.map Polynomial.derivative = N.map Polynomial.C * M) (r : ℕ) :
    (r.factorial : R) • M.map (fun f => f.coeff r) = N ^ r := by
  have hstep (s : ℕ) :
      ((s + 1 : ℕ) : R) • M.map (fun f => f.coeff (s + 1)) =
        N * M.map (fun f => f.coeff s) := by
    ext i j
    have h := congrArg (fun A => Polynomial.lcoeff R s (A i j)) hd
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Polynomial.lcoeff_apply,
      Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at h
    rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    exact h
  induction r with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul, pow_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  | succ r ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul, hstep,
      ← Matrix.mul_smul, ih, pow_succ']

private theorem coeffLift_cast_zero {p : ℕ} [Fact p.Prime] (z : ZMod (p * p)) :
    ZMod.cast (R := ZMod p) z = 0 ↔ (p : ZMod (p * p)) * z = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, ← Nat.mul_dvd_mul_iff_left hp,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem coeffLift {p : ℕ} [Fact p.Prime]
    (M : Matrix J J (Polynomial (ZMod (p * p)))) (N : Matrix J J (ZMod (p * p)))
    (ξ W : J → ZMod (p * p)) (j : J)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : M.map Polynomial.derivative = N.map Polynomial.C * M)
    (hξ : ξ ᵥ* N = (p : ZMod (p * p)) • W)
    (hw : ZMod.cast (R := ZMod p) ((W ᵥ* N ^ (p - 1)) j) ≠ 0) :
    ZMod.cast (R := ZMod p) ((ξ ᵥ* M.map (fun f => f.coeff p)) j) ≠ 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpow : N ^ p = N * N ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have he := congrArg (fun A => (ξ ᵥ* A) j) (coeffLift_eq_pow M N h0 hd p)
  simp only [Matrix.vecMul_smul, hpow, ← Matrix.vecMul_vecMul, hξ, Matrix.smul_vecMul,
    Pi.smul_apply, smul_eq_mul] at he
  intro h
  apply hw
  apply (coeffLift_cast_zero _).mpr
  rw [← he, ← Nat.mul_factorial_pred hp.ne', Nat.cast_mul, mul_comm (p : ZMod (p * p)),
    mul_assoc, (coeffLift_cast_zero _).mp h, mul_zero]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ArcLift.lean
SHA256 878c1fc27ae8b4a9504082c6cc9078fbbe665c3533d47692b8acc99bb0266928
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical Matrix
open Polynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

theorem arc_lift (ha : Good p a) (hh : ∀ i, wt a i < p * (p + 1))
    (hu : ∀ d : ℕ, 0 < d → d < p → IsUnit (d : S))
    (hr : Regular a p S) (hc : Raise a p (Polynomial S))
    {b : Fin n → S} (hb : Supported a (p + 1) b) :
    ∃ c : Fin n → S, (word a p (arc a p c)).map (Polynomial.eval 0) = 1 ∧
      (word a p (arc a p c)).map derivative = (combo a p b).map C * word a p (arc a p c) := by
  obtain ⟨c, he⟩ := arc_solve ha hh hu hb
  refine ⟨c, ?_, ?_⟩
  · change (word a p (arc a p c)).map (evalRingHom 0) = 1
    rw [word_map, show (fun i => evalRingHom 0 (arc a p c i)) = 0 from
      funext (arc_zero ha c), word_zero]
  · rw [word_deriv ha hr hc _ (vel_tall ha c)]
    change combo a p (speed a p (arc a p c) (vel a p c) (order n)) * _ = _
    rw [speed_arc ha c hb he, combo_map]

private theorem phi_coeff_pos (a : Fin n → Vec r) (p : ℕ) (x : Fin n → Polynomial S)
    (j : Slot r n) {d : ℕ} (hd : 0 < d) :
    (phi a p x j).coeff d = (xi a S ᵥ* (word a p x).map (fun f => f.coeff d)) j := by
  rw [phi, finsetSum_coeff, Matrix.vecMul_apply, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ht (root a l) = 1
  · simp only [hl, xi, ↓reduceIte, one_mul]
    split <;> simp [Polynomial.coeff_one, hd.ne']
  · simp [hl, xi]

variable [Fact p.Prime]

private theorem lift_unit (d : ℕ) (hd : 0 < d) (hlt : d < p) :
    IsUnit (d : ZMod (p * p)) := by
  have h : Nat.Coprime p d :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)
  exact (ZMod.isUnit_iff_coprime _ _).mpr (h.symm.mul_right h.symm)

private theorem coeff_lift_low {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J (Polynomial (ZMod (p * p)))) (N : Matrix J J (ZMod (p * p)))
    (ξ W : J → ZMod (p * p)) (j : J)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : M.map derivative = N.map C * M)
    (hξ : ξ ᵥ* N = (p : ZMod (p * p)) • W)
    (d : ℕ) (hlt : d + 1 < p) :
    ZMod.cast (R := ZMod p) ((ξ ᵥ* M.map (fun f => f.coeff (d + 1))) j) = 0 := by
  have hp : p.Prime := Fact.out
  have hunit : IsUnit (((d + 1).factorial : ℕ) : ZMod p) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    exact not_le.mpr hlt
  have he := congrArg (fun A => (ξ ᵥ* A) j) (coeffLift_eq_pow M N h0 hd (d + 1))
  simp only [Matrix.vecMul_smul, pow_succ', ← Matrix.vecMul_vecMul, hξ, Matrix.smul_vecMul,
    Pi.smul_apply, smul_eq_mul] at he
  apply hunit.mul_left_cancel
  have hdiv : p ∣ p * p := dvd_mul_right p p
  simpa only [ZMod.cast_mul hdiv, ZMod.cast_natCast hdiv, ZMod.natCast_self, zero_mul,
    mul_zero] using congrArg (ZMod.cast (R := ZMod p)) he

variable (ha : Good p a) (hh : ∀ i, wt a i < p * (p + 1))
    (hr : Regular a p (ZMod (p * p))) (hc : Raise a p (Polynomial (ZMod (p * p))))
    {b : Fin n → ZMod (p * p)} (hb : Supported a (p + 1) b)
    {W : Slot r n → ZMod (p * p)} {j : Slot r n}
    (hξ : xi a (ZMod (p * p)) ᵥ* combo a p b = (p : ZMod (p * p)) • W)
    (hw : ZMod.cast (R := ZMod p) ((W ᵥ* (combo a p b) ^ (p - 1)) j) ≠ 0)

include ha hh hr hc hb hξ hw

theorem arc_lift_mod_ode :
    ∃ c : Fin n → ZMod (p * p),
      (word a p (arc a p c)).map (Polynomial.eval 0) = 1 ∧
      (word a p (arc a p c)).map derivative = (combo a p b).map C * word a p (arc a p c) ∧
      (∀ j' d, d < p → ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j').coeff d) = 0) ∧
      ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j).coeff p) ≠ 0 := by
  obtain ⟨c, h0, hd⟩ := arc_lift ha hh lift_unit hr hc hb
  refine ⟨c, h0, hd, ?_, ?_⟩
  · intro j' d hlt
    cases d with
    | zero =>
      rw [coeff_zero_eq_eval_zero]
      change ZMod.cast (R := ZMod p) (evalRingHom 0 (phi a p (arc a p c) j')) = 0
      rw [phi_map, show (fun i => evalRingHom 0 (arc a p c i)) = 0 from
        funext (arc_zero ha c), phi_zero, Pi.zero_apply, ZMod.cast_zero]
    | succ d =>
      rw [phi_coeff_pos a p _ _ (Nat.succ_pos d)]
      exact coeff_lift_low _ _ _ _ j' h0 hd hξ d hlt
  · rw [phi_coeff_pos a p _ _ (Fact.out : p.Prime).pos]
    exact coeffLift _ _ _ _ j h0 hd hξ hw

theorem arc_lift_mod :
    ∃ c : Fin n → ZMod (p * p),
      (∀ j' d, d < p → ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j').coeff d) = 0) ∧
      ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j).coeff p) ≠ 0 := by
  obtain ⟨c, _, _, h⟩ := arc_lift_mod_ode ha hh hr hc hb hξ hw
  exact ⟨c, h⟩

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/RootCases.lean
SHA256 affda78a686788c36ede1b1724c49bf349f9ab0a8b4fc666686f2a7a42d1d1dd
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

theorem criterionG {a : Fin 6 → Vec 2} (ha : Good 2 a)
    (k : Type) [Field k] [CharP k 2] : Criterion a 2 k := by
  let q := gEquiv ha 3
  have hq : wt a q = 2+1 := by rw [show q = gEquiv ha 3 from rfl, g_wt ha]; decide +kernel
  refine ⟨g_wt_lt ha, regularG ha k, raiseG ha (Polynomial k), topG ha k, q,
    (fun i => if i = q then (1 : k) else 0), rankG ha k, hq, ?_, by simp, ?_⟩
  · intro i hi
    exact ite_eq_right (by rintro rfl; exact hi hq)
  · have M : combo a 2 (fun i => if i = q then (1 : k) else 0) = gen a k 2 q := by
      simp [combo, ite_smul]
    rw [M]
    exact kernelG ha k

theorem criterion8 {a : Fin 120 → Vec 8} (ha : Good 5 a)
    (k : Type) [Field k] [CharP k 5] : Criterion a 5 k := by
  have h2 : IsUnit (2 : k) := by
    rw [isUnit_iff_ne_zero, Ne, ← Nat.cast_ofNat, CharP.cast_eq_zero_iff k 5]
    decide
  have hu : IsUnit (2 : Polynomial k) := by
    simpa only [map_ofNat] using h2.map (algebraMap k (Polynomial k))
  refine ⟨e_wt_lt ha, regular8 ha k, raise8 ha hu, ?_, eq8 a, ek a k, rank8 ha k,
    eq8_wt ha, ek_supp ha k, ek_q ha k, ?_⟩
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hz : IsUnit (2 : ZMod (5 * 5)) :=
      ⟨⟨2,13,by decide +kernel,by decide +kernel⟩,rfl⟩
    have ht : IsUnit (2 : Polynomial (ZMod (5 * 5))) := by
      simpa only [map_ofNat] using hz.map (algebraMap _ (Polynomial (ZMod (5 * 5))))
    refine top_of_arc (j := ej8 a) ha (arc_lift_mod ha (e_wt_lt ha) (regular8 ha _)
      (raise8 ha ht) (ek_supp ha _) (ek_xi ha _) ?_)
    rw [show (5:ℕ) - 1 = 4 by decide, ew8_pow ha]
    decide +kernel
  · rw [ek_xi ha]
    have hz : (5 : k) = 0 := by simpa using CharP.cast_eq_zero k 5
    rw [hz, zero_smul]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Calculus.lean
SHA256 7e3d57408ec44d6003a483c1242438e56fd9ac2a02b6ae67f5f5305c0e093f20
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I k : Type}

namespace Calculus

variable [Field k]

theorem eval_subst (x : I → k) (F : I → MvPolynomial I k) (f : MvPolynomial I k) :
    eval x (aeval F f) = eval (ev F x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
    rfl

theorem eval_line (x v : I → k) (f : MvPolynomial I k) :
    Polynomial.eval 0 (aeval (fun i => Polynomial.C (x i) +
      Polynomial.X * Polynomial.C (v i)) f) = eval x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf => simp only [map_mul, Polynomial.eval_mul, hf, aeval_X, eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero]

theorem dif_const (x v : I → k) (c : k) : dif x v (C c) = 0 := by
  simp [dif, Polynomial.algebraMap_eq]

theorem dif_var (x v : I → k) (i : I) : dif x v (X i) = v i := by
  simp [dif, Polynomial.derivative_mul]

theorem dif_add (x v : I → k) (f g : MvPolynomial I k) :
    dif x v (f + g) = dif x v f + dif x v g := by
  simp only [dif, map_add, Polynomial.eval_add]

theorem dif_mul (x v : I → k) (f g : MvPolynomial I k) :
    dif x v (f * g) = dif x v f * eval x g + eval x f * dif x v g := by
  simp only [dif, map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, eval_line]

theorem dif_sum {J : Type} (x v : I → k) (s : Finset J) (f : J → MvPolynomial I k) :
    dif x v (∑ i ∈ s, f i) = ∑ i ∈ s, dif x v (f i) := by
  simp only [dif, map_sum, Polynomial.eval_finsetSum]

theorem dif_subst [DecidableEq I] (F : I → MvPolynomial I k) (x v : I → k) (q : I)
    (hv : ∀ i, dif x v (F i) = if i = q then 1 else 0) (f : MvPolynomial I k) :
    eval (ev F x) (pderiv q f) = dif x v (aeval F f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [pderiv_C, map_zero, aeval_C, MvPolynomial.algebraMap_eq, dif_const]
  | add f g hf hg => rw [map_add, map_add, map_add, dif_add, hf, hg]
  | mul_X f i hf =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, dif_mul,
      aeval_X, eval_X, hv, eval_subst x F f]
    by_cases hi : i = q
    · subst i
      simp [ev]
    · simp [ev, hi, pderiv_X_of_ne hi]

end Calculus

theorem dif_inverse [DecidableEq I] [Field k] [Infinite k] {C D : I → MvPolynomial I k}
    (h : Inv C D) (x v : I → k) (q : I)
    (hv : ∀ i, dif x v (C i) = if i = q then 1 else 0) (f : MvPolynomial I k) :
    eval (ev C x) (pderiv q (aeval D f)) = dif x v f := by
  have hi : aeval C (aeval D f) = f := by
    apply MvPolynomial.funext
    intro y
    rw [Calculus.eval_subst, Calculus.eval_subst, (h y).2]
  rw [Calculus.dif_subst C x v q hv, hi]

theorem chart_dif [Field k] {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (q : Fin n)
    (P : Fin n → Slot r n → k) (x v : Fin n → k) (hq : v q = 1)
    (hp : ∀ j, dif x v (pol a p k j) = 0) (i : Fin n) :
    dif x v (chart a p q P i) = if i = q then 1 else 0 := by
  by_cases hi : i = q
  · simp [chart, hi, Calculus.dif_var, hq]
  · simp only [chart, hi, ↓reduceIte, Calculus.dif_sum, Calculus.dif_mul,
      Calculus.dif_const, hp, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Direction.lean
SHA256 57220ee0767ae6335c6aae321b2fc2c4c625556b8b6b6fd22e3a12f69813db98
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]

private theorem direction_mat (ha : Good p a) (hr : Regular a p k)
    (hc : Raise a p (Polynomial k)) (x : Fin n → k) {v : Fin n → k} (hv : Tall a p v) :
    (mat a p k).map (dif x v) = combo a p (speed a p x v (order n)) * word a p x := by
  let z (i : Fin n) : Polynomial k := C (x i) + X * C (v i)
  let f : MvPolynomial (Fin n) k →+* Polynomial k := (MvPolynomial.aeval z).toRingHom
  let g : Polynomial k →+* k := evalRingHom 0
  have hf : (mat a p k).map f = word a p z := by
    rw [mat, word_map]
    congr 1
    funext i
    exact MvPolynomial.aeval_X z i
  have hz (i : Fin n) : derivative (z i) = C (v i) := by simp [z, derivative_mul]
  have ht : Tall a p (fun i => derivative (z i)) := by
    intro i hi
    simp only [hz, hv i hi, map_zero]
  have hx : (fun i => g (z i)) = x := by
    funext i
    change eval 0 (z i) = x i
    simp [z]
  have hd : (fun i => g (derivative (z i))) = v := by
    funext i
    rw [hz]
    exact eval_C
  have hs : (fun i => g (speed a p z (fun l => derivative (z l)) (order n) i)) =
      speed a p x v (order n) := by
    funext i
    rw [speed_map, hx, hd]
  change (((mat a p k).map f).map derivative).map g = _
  rw [hf, word_deriv ha hr hc z ht, Matrix.map_mul, combo_map, word_map, hs, hx]

private theorem direction_pol (a : Fin n → Vec r) (p : ℕ) (x v : Fin n → k) :
    (fun j => dif x v (pol a p k j)) =
      Matrix.vecMul (xi a k) ((mat a p k).map (dif x v)) := by
  funext j
  rw [Matrix.vecMul_apply, dotProduct]
  simp only [pol, phi, dif, map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ht (root a l) = 1
  · simp only [xi, h, ite_true, one_mul, mat]
    split <;> simp [dif]
  · simp [xi, h]

theorem get_direction {q : Fin n} {b : Fin n → k} (ha : Good p a) (hr : Regular a p k)
    (hc : Raise a p (Polynomial k)) (hb : Joint a p q b) (x : Fin n → k) :
    ∃ v : Fin n → k, v q = 1 ∧ (mat a p k).map (dif x v) = combo a p b * word a p x ∧
      ∀ j, dif x v (pol a p k j) = 0 := by
  obtain ⟨hq, hs, hbq, hξ⟩ := hb
  obtain ⟨v, hv, he, hspeed⟩ := speed_solve ha hs x
  have hm := direction_mat ha hr hc x hv
  rw [hspeed] at hm
  refine ⟨v, (he q hq).trans hbq, hm, ?_⟩
  have hd := direction_pol a p x v
  rw [hm, ← Matrix.vecMul_vecMul, hξ, Matrix.zero_vecMul] at hd
  exact fun j => congrFun hd j

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/EV.lean
SHA256 89e49ae66b4d49aa9801d3c931fd28a433503b30a2bd8d69090025e8f168f8d5
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J k S : Type} [Field k] [CommRing S] [Algebra k S]
  (f : J → MvPolynomial I k) (D : I → MvPolynomial I k)

theorem evA_self (x : I → k) : evA f x = ev f x := by
  funext j
  exact congrFun (aeval_eq_eval x) (f j)

theorem evA_compP (x : I → S) : evA (compP f D) x = evA f (evA D x) := by
  have h : (aeval x).comp (aeval D) = aeval (evA D x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  funext j
  exact AlgHom.congr_fun h (f j)

theorem ev_compP (x : I → k) : ev (compP f D) x = ev f (ev D x) := by
  simpa only [evA_self] using evA_compP f D x

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)

theorem evA_pol (x : Fin n → S) : evA (pol a p k) x = phi a p x := by
  funext j
  rw [evA, pol, phi_map]
  simp only [← aeval_eq_eval₂Hom, aeval_X]

theorem ev_pol (x : Fin n → k) : ev (pol a p k) x = phi a p x := by
  rw [← evA_self, evA_pol]

theorem ev_chart (q : Fin n) (P : Fin n → Slot r n → k) (x : Fin n → k) (i : Fin n) :
    ev (chart a p q P) x i = if i = q then x q else ∑ j, P i j * phi a p x j := by
  rw [ev, chart, apply_ite (eval x), eval_X, map_sum]
  simp only [map_mul, eval_C, ← ev_pol a p x, ev]

theorem evA_mat (x : Fin n → S) :
    (mat a p k).map (eval₂Hom (algebraMap k S) x) = word a p x := by
  rw [mat, word_map]
  simp only [← aeval_eq_eval₂Hom, aeval_X]

theorem ev_mat (x : Fin n → k) : (mat a p k).map (eval x) = word a p x := by
  rw [mat, word_map]
  simp only [eval_X]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/ChartInv.lean
SHA256 7a1be01b7257a7e854aa1ad342574a45d8d32c88c7f913f9d3cf0cc1b27a0dde
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]
  {q : Fin n} {P : Fin n → Slot r n → k}

theorem chart_fill (ha : Good p a) (hP : Project a p q P) :
    Fill (rwgt a q) (ev (chart a p q P)) := by
  intro x y i he
  by_cases hi : i = q
  · subst i
    simp only [ev_chart, ite_true, sub_self]
  rw [ev_chart, ev_chart, ite_eq_right hi, ite_eq_right hi, ← sub_eq_zero,
    sub_sub_sub_comm, sub_eq_zero, ← Finset.sum_sub_distrib]
  let d := fun l => if l = q then (0 : k) else x l - y l
  have hd := hP.2 d (by simp [d]) i hi
  rw [show x i - y i = d i by simp [d, hi], ← hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  by_cases hj : wt a i = ow a j
  · have he' (l : Fin n) (hl : wt a l < ow a j) : x l = y l := by
      apply he
      simp only [rwgt, ite_eq_right hi]
      split <;> omega
    rw [phi_diff ha x y j he']
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = q
    · subst l
      by_cases hq : wt a q = ow a j
      · have hxy : x q = y q := he q (by simp [rwgt, hi, hj, hq])
        simp [d, hxy]
      · rw [tangent_support ha k q j hq, zero_mul, zero_mul]
    · simp only [d, ite_eq_right hl]
  · rw [hP.1 i j hj, zero_mul, zero_mul]

theorem chart_inverse (ha : Good p a) (hP : Project a p q P) :
    ∃ D, Inv (chart a p q P) D :=
  fill_inverse (chart a p q P) (chart_fill ha hP)

theorem chart_scale (ha : Good p a) (hP : Project a p q P) (s : k) (x : Fin n → k) :
    ev (chart a p q P) (sc (wt a) s x) = sc (wt a) s (ev (chart a p q P) x) := by
  funext i
  change _ = s ^ wt a i * ev (chart a p q P) x i
  rw [ev_chart, ev_chart]
  by_cases hi : i = q
  · subst i
    simp only [ite_true, sc]
  rw [ite_eq_right hi, ite_eq_right hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : wt a i = ow a j
  · unfold sc
    rw [phi_scale ha x s j, hj, mul_left_comm]
  · rw [hP.1 i j hj, zero_mul, zero_mul, mul_zero]

theorem chart_inv_scale {D : Fin n → MvPolynomial (Fin n) k}
    (ha : Good p a) (hP : Project a p q P) (hD : Inv (chart a p q P) D)
    (s : k) (x : Fin n → k) :
    ev D (sc (wt a) s x) = sc (wt a) s (ev D x) := by
  have h := chart_scale ha hP s (ev D x)
  rw [(hD x).1] at h
  rw [← h, (hD _).2]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Frob.lean
SHA256 1fad3ddb08fff58e9b1547bb2e91286fd2bda554b2bad2bb4d2f8828d324e96d
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I k : Type} [Field k] {p h d : ℕ} {w : I → ℕ} {q : I}
  {F : MvPolynomial I k} {m : I →₀ ℕ}

private theorem frob_scale_term (w : I → ℕ) (s : k) (x : I → k) (m : I →₀ ℕ) (c : k) :
    eval x (monomial m (s ^ (Finsupp.weight w m) * c)) =
      eval (fun i => s ^ w i * x i) (monomial m c) := by
  rw [eval_monomial, eval_monomial, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, smul_eq_mul, mul_pow, ← pow_mul, Nat.mul_comm (w _),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

variable [Infinite k]

-- Scaling each variable multiplies a monomial by a single power of the scalar.
-- Polynomial extensionality in the variables and then the scalar recovers its weight.
theorem weighted_of_scaling
    (hscale : ∀ (s : k) (x : I → k), eval (fun i => s ^ w i * x i) F = s ^ d * eval x F) :
    F.IsWeightedHomogeneous w d := by
  classical
  intro m hm
  have hs (s : k) : s ^ (Finsupp.weight w m) = s ^ d := by
    have he : (∑ n ∈ F.support, monomial n (s ^ (Finsupp.weight w n) * F.coeff n)) =
        C (s ^ d) * F := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_C, ← hscale, map_sum]
      simp_rw [frob_scale_term]
      rw [← map_sum, ← F.as_sum]
    have hm' : m ∈ F.support := mem_support_iff.mpr hm
    apply mul_right_cancel₀ hm
    have hcoeff := congrArg (fun G : MvPolynomial I k => G.coeff m) he
    simpa only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', ite_eq_left hm', coeff_C_mul]
      using hcoeff
  have hexp : (Polynomial.X : Polynomial k) ^ (Finsupp.weight w m) = Polynomial.X ^ d := by
    apply Polynomial.funext
    intro s
    simp only [Polynomial.eval_pow, Polynomial.eval_X, hs]
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hexp

theorem dvd_exp_of_pderiv [CharP k p]
    (hder : ∀ x : I → k, eval x (pderiv q F) = 0) (hm : F.coeff m ≠ 0) :
    p ∣ m q := by
  by_cases hz : m q = 0
  · rw [hz]
    exact dvd_zero _
  have he : pderiv q F = 0 := MvPolynomial.funext (fun x => by rw [hder, map_zero])
  have hc := coeff_pderiv (i := q) F (m - Finsupp.single q 1)
  have hq := congrArg (fun n : I →₀ ℕ => n q) (Finsupp.sub_add_single_one_cancel hz)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hq
  rw [he, AddMonoidAlgebra.coeff_zero, Finsupp.sub_add_single_one_cancel hz,
    ← Nat.cast_add_one, hq] at hc
  exact (CharP.cast_eq_zero_iff k p _).mp ((mul_eq_zero.mp hc.symm).resolve_left hm)

-- A monomial involving q already uses the full weight budget in its q factor.
private theorem frob_only_single (hw : ∀ i, 0 < w i) (hq : w q = h)
    (hd : d ≤ p*h) (hm : Finsupp.weight w m = d) (hp : p ∣ m q) (hmq : m q ≠ 0) :
    d = p*h ∧ m = Finsupp.single q p := by
  let : Finsupp.NonTorsionWeight ℕ w := Finsupp.nonTorsionWeight_of ℕ w (fun i => (hw i).ne')
  have hle : Finsupp.single q p ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hmq) hp)
  have hsum := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.weight_single, smul_eq_mul, hq, hm] at hsum
  have hz : Finsupp.weight w (m - Finsupp.single q p) = 0 := by omega
  have he := (Finsupp.weight_eq_zero_iff_eq_zero w).mp hz
  exact ⟨by omega, le_antisymm (tsub_eq_zero_iff_le.mp he) hle⟩

variable [DecidableEq I]

omit [Infinite k] in
private theorem frob_monomial_eval (hp : 0 < p) (hw : ∀ i, 0 < w i) (hq : w q = h)
    (hd : d ≤ p*h) (hm : Finsupp.weight w m = d) (hmq : p ∣ m q)
    (c : k) (x : I → k) :
    eval x (monomial m c) = eval (fun i => if i = q then 0 else x i) (monomial m c) +
      (if d = p*h then eval (fun i => if i = q then 1 else 0) (monomial m c) * x q ^ p
        else 0) := by
  by_cases hz : m q = 0
  · have he : eval x (monomial m c) =
        eval (fun i => if i = q then 0 else x i) (monomial m c) := by
      rw [eval_monomial, eval_monomial]
      congr 1
      apply Finsupp.prod_congr
      intro i hi
      have hne : i ≠ q := by
        rintro rfl
        exact Finsupp.mem_support_iff.mp hi hz
      rw [ite_eq_right hne]
    rw [he]
    split
    · rename_i hdeg
      have hn : m ≠ 0 := by
        intro h0
        rw [h0, map_zero, hdeg] at hm
        exact (Nat.mul_pos hp (hq ▸ hw q)).ne hm
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
      have hne : i ≠ q := by
        rintro rfl
        exact Finsupp.mem_support_iff.mp hi hz
      have ht : eval (fun j => if j = q then 1 else 0) (monomial m c) = 0 := by
        rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero hi, mul_zero]
        rw [ite_eq_right hne, zero_pow (Finsupp.mem_support_iff.mp hi)]
      rw [ht, zero_mul, add_zero]
    · rw [add_zero]
  · obtain ⟨hdeg, he⟩ := frob_only_single hw hq hd hm hmq hz
    rw [he, ite_eq_left hdeg, eval_monomial, eval_monomial, eval_monomial,
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_single_index (by simp)]
    simp [zero_pow hp.ne']

theorem frob_eval [CharP k p] (hp : 0 < p) (hw : ∀ i, 0 < w i) (hq : w q = h)
    (hd : d ≤ p*h) (hder : ∀ x : I → k, eval x (pderiv q F) = 0)
    (hscale : ∀ (s : k) (x : I → k), eval (fun i => s ^ w i * x i) F = s ^ d * eval x F)
    (x : I → k) :
    eval x F = eval (fun i => if i = q then 0 else x i) F +
      (if d = p*h then eval (fun i => if i = q then 1 else 0) F * x q ^ p else 0) := by
  have hterm (n : I →₀ ℕ) (hn : n ∈ F.support) :=
    frob_monomial_eval hp hw hq hd (weighted_of_scaling hscale (mem_support_iff.mp hn))
      (dvd_exp_of_pderiv hder (mem_support_iff.mp hn)) (F.coeff n) x
  rw [F.as_sum]
  simp only [map_sum]
  by_cases he : d = p*h
  · rw [ite_eq_left he, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [ite_eq_left he] using hterm n hn
  · rw [ite_eq_right he, add_zero]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [ite_eq_right he, add_zero] using hterm n hn

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Factor.lean
SHA256 5417faf898bfca78daa075f4ccec1ff9663f5a6caf407220b8f6865fe742f60a
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {r n p : ℕ} {k : Type} [Field k] {a : Fin n → Vec r} {q : Fin n}
  {F : Slot r n → MvPolynomial (Fin n) k}

private theorem factor_bound (hp : 0 < p) (ha : Good p a)
    (hw : ∀ i, wt a i < p*(p+1)) (j : Slot r n) : ow a j ≤ p*(p+1) := by
  have hpos : 1 ≤ p*(p+1) := Nat.mul_pos hp (Nat.succ_pos p)
  rcases j with b | ⟨s, i⟩
  · rw [ow, root_cart, ht_zero]
    omega
  have hi := hw i
  cases s
  · rw [ow, root_neg, ht_neg, ht_wt ha]
    omega
  · rw [ow, root_pos, ht_wt ha]
    omega

theorem get_descent [Infinite k] [CharP k p] (hp : 0 < p) (ha : Good p a)
    (hq : wt a q = p+1) (hw : ∀ i, wt a i < p*(p+1))
    (hd : ∀ (x : Fin n → k) j, eval x (pderiv q (F j)) = 0)
    (hs : ∀ (s : k) (x : Fin n → k), ev F (sc (wt a) s x) = sc (ow a) s (ev F x)) :
    Descent a p q F := by
  intro x j
  have hscale (s : k) (y : Fin n → k) :
      eval (fun i => s ^ wt a i * y i) (F j) = s ^ ow a j * eval y (F j) :=
    congrFun (hs s y) j
  rw [ev, frob_eval hp (wt_pos ha) hq (factor_bound hp ha hw j) (fun y => hd y j) hscale,
    Exc, ite_mul, zero_mul]
  rfl

theorem ev_emb (a : Fin n → Vec r) (p : ℕ) (q : Fin n)
    (F : Slot r n → MvPolynomial (Fin n) k) (x : Fin n → k) (j : Slot r n) :
    ev (emb a p q F) x j = ev F (zap q x) j + Exc a p q F j * x q := by
  let z := zap q (fun i => (X i : MvPolynomial (Fin n) k))
  have hz : ev z x = zap q x := by
    funext i
    rw [ev]
    unfold z
    rw [zap, zap, apply_ite (eval x), map_zero, eval_X]
  rw [ev, emb, map_add, map_mul, eval_C, eval_X]
  change ev (compP F z) x j + _ = _
  rw [ev_compP, hz]

theorem emb_power (h : Descent a p q F) (x : Fin n → k) :
    ev (emb a p q F) (power p q x) = ev F x := by
  have hz : zap q (power p q x) = zap q x := by
    funext i
    by_cases hi : i = q <;> simp [zap, power, hi]
  funext j
  rw [ev_emb, hz, power, ite_eq_left rfl, h x j]

theorem emb_scale (_hq : wt a q = p+1)
    (hs : ∀ (s : k) (x : Fin n → k), ev F (sc (wt a) s x) = sc (ow a) s (ev F x))
    (s : k) (x : Fin n → k) :
    ev (emb a p q F) (sc (newwt a p q) s x) = sc (ow a) s (ev (emb a p q F) x) := by
  have hz : zap q (sc (newwt a p q) s x) = sc (wt a) s (zap q x) := by
    funext i
    by_cases hi : i = q <;> simp [zap, sc, newwt, hi]
  funext j
  rw [ev_emb, hz, hs, sc, sc, sc, newwt, ite_eq_left rfl, ev_emb, mul_add (s ^ ow a j)]
  unfold Exc
  split
  · rename_i he
    rw [he, mul_left_comm (ev F (line q 1) j)]
  · rw [zero_mul, zero_mul, mul_zero]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Project.lean
SHA256 dd75e236273862e8df879ea637a7488c741cebc3c1fdb2047c6788c79ebb9712
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

-- Restrict the linear map to the coordinate hyperplane before taking a left inverse.
private theorem inverse_on_slice {I J k : Type} [Fintype I] [Fintype J] [Field k]
    (A : Matrix J I k) (q : I)
    (h : ∀ x : I → k, x q = 0 → (∀ j, ∑ i, A j i * x i = 0) → x = 0) :
    ∃ P : I → J → k, ∀ x : I → k, x q = 0 →
      ∀ i, ∑ j, P i j * (∑ l, A j l * x l) = x i := by
  let V := LinearMap.ker (LinearMap.proj q : (I → k) →ₗ[k] k)
  let T := A.mulVecLin.domRestrict V
  have hT : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply Subtype.ext
    exact h v.val v.property (congrFun (LinearMap.mem_ker.mp hv))
  obtain ⟨U, hU⟩ := T.exists_leftInverse_of_injective hT
  let L := V.subtype.comp U
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  intro x hx i
  change (LinearMap.toMatrix' L).mulVec (A.mulVec x) i = x i
  rw [LinearMap.toMatrix'_mulVec]
  have hi : U (T ⟨x, hx⟩) = ⟨x, hx⟩ := DFunLike.congr_fun hU _
  exact congrArg (fun v : V => v.val i) hi

variable {p r n : ℕ}

theorem get_project {a : Fin n → Vec r} {k : Type} [Field k] {q : Fin n}
    (ha : Good p a) (hr : RankOK a p k q) : ∃ P : Fin n → Slot r n → k, Project a p q P := by
  obtain ⟨P, hP⟩ := inverse_on_slice (Matrix.of fun j i => tangent a k p i j) q hr
  refine ⟨fun i j => if wt a i = ow a j then P i j else 0,
    fun _ _ h => ite_eq_right h, ?_⟩
  intro x hx i _
  let y : Fin n → k := fun l => if wt a i = wt a l then x l else 0
  have hy : y q = 0 := by simp [y, hx]
  have hyi : y i = x i := by simp [y]
  refine Eq.trans ?_ ((hP y hy i).trans hyi)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.of_apply]
  by_cases hl : wt a l = ow a j
  · by_cases hj : wt a i = ow a j <;> simp [y, hl, hj]
  · rw [tangent_support ha k l j hl, zero_mul, zero_mul, mul_zero, mul_zero]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Straighten.lean
SHA256 5da5c29df85e4e8870efd1663bb70f2d383750d3aa9ce3cb1c7fc9a249bf7e15
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {q : Fin n}
  {k : Type} [Field k] {P : Fin n → Slot r n → k}
  {D : Fin n → MvPolynomial (Fin n) k} {b : Fin n → k}

theorem straight_deriv [Infinite k] (ha : Good p a) (hr : Regular a p k)
    (hc : Raise a p (Polynomial k)) (hb : Joint a p q b)
    (hD : Inv (chart a p q P) D) :
    ODE a p q k D (combo a p b) ∧
    ∀ (x : Fin n → k) j, eval x (pderiv q (compP (pol a p k) D j)) = 0 := by
  have deriv (x : Fin n → k) :
      ∃ v, (mat a p k).map (dif (ev D x) v) = combo a p b * word a p (ev D x) ∧
      (∀ j, dif (ev D x) v (pol a p k j) = 0) ∧
      (∀ f, eval x (pderiv q (aeval D f)) = dif (ev D x) v f) := by
    obtain ⟨v, hv, hM, hf⟩ := get_direction ha hr hc hb (ev D x)
    refine ⟨v,hM,hf,?_⟩
    intro f
    have he := dif_inverse hD (ev D x) v q (chart_dif a p q P _ _ hv hf) f
    rwa [(hD x).1] at he
  constructor
  · intro x l j
    obtain ⟨v,hM,_,he⟩ := deriv x
    rw [he, ← hM]
    rfl
  · intro x j
    obtain ⟨v,_,hf,he⟩ := deriv x
    rw [compP, he, hf]

theorem straight_zero (hD : Inv (chart a p q P) D) : ev D 0 = 0 := by
  have h : ev (chart a p q P) 0 = 0 := by
    funext i
    simp [ev_chart, phi_zero]
  simpa only [h] using (hD 0).2

theorem straight_scale (ha : Good p a) (hP : Project a p q P)
    (hD : Inv (chart a p q P) D) (s : k) (x : Fin n → k) :
    ev (compP (pol a p k) D) (sc (wt a) s x) =
      sc (ow a) s (ev (compP (pol a p k) D) x) := by
  rw [ev_compP, ev_compP, ev_pol, ev_pol, chart_inv_scale ha hP hD]
  exact funext (phi_scale ha _ s)

theorem straight_rec (hD : Inv (chart a p q P) D) (x : Fin n → k)
    (i : Fin n) (hi : i ≠ q) :
    ∑ j, P i j * ev (compP (pol a p k) D) x j = x i := by
  have h := congrFun (hD x).1 i
  rw [ev_chart, ite_eq_right hi] at h
  simpa only [ev_compP, ev_pol] using h

theorem straight_top (hw : ∀ i, wt a i < p * (p+1)) (htop : TopOK a p k)
    (hP : Project a p q P) (hD : Inv (chart a p q P) D)
    (hd : Descent a p q (compP (pol a p k) D)) :
    ∃ j, Exc a p q (compP (pol a p k) D) j ≠ 0 := by
  obtain ⟨x,hl,j,hne⟩ := htop
  let y := ev (chart a p q P) x
  have hz : zap q y = 0 := by
    funext i
    by_cases he : i = q
    · simp [zap,he]
    rw [zap, ite_eq_right he]
    change ev (chart a p q P) x i = 0
    rw [ev_chart, ite_eq_right he]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hw' : wt a i = ow a l
    · rw [hl l (hw' ▸ hw i),mul_zero]
    · rw [hP.1 i l hw',zero_mul]
  refine ⟨j, ?_⟩
  intro hj
  have hy : ev D y = x := (hD x).2
  have h := hd y j
  rw [hj,hz,zero_mul,add_zero,ev_compP,ev_compP,hy,straight_zero hD,ev_pol,
    ev_pol,phi_zero] at h
  exact hne h

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Retract.lean
SHA256 1e3bd772d09ccb65947b1d3802e3e8a8c398127c03b045de1b739f81a27ab70c
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {r n p : ℕ} {k : Type} [Field k]

private theorem retract_subst {I J : Type} (Z : I → MvPolynomial J k)
    (y : J → k) (f : MvPolynomial I k) :
    eval y (aeval Z f) = eval (ev Z y) f := by
  have h : (aeval y).comp (aeval Z) = aeval (ev Z y) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact congrFun (aeval_eq_eval y) (Z i)
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun h f

theorem retract_emb {a : Fin n → Vec r} {P : Fin n → Slot r n → k} {q : Fin n}
    {F : Slot r n → MvPolynomial (Fin n) k}
    (hw : ∀ i, wt a i < p * (p+1)) (hP : Project a p q P)
    (hf : ∀ (x : Fin n → k) i, i ≠ q → ∑ j, P i j * ev F x j = x i)
    (hn : ∃ j, Exc a p q F j ≠ 0) :
    ∃ R : Fin n → MvPolynomial (Slot r n) k, ∀ x : Fin n → k, ev R (ev (emb a p q F) x) = x := by
  let Z : Fin n → MvPolynomial (Slot r n) k := fun i =>
    if i = q then 0 else ∑ j, C (P i j) * X j
  have hZ (x : Fin n → k) : ev Z (ev (emb a p q F) x) = zap q x := by
    funext i
    by_cases hi : i = q
    · simp only [ev, Z, zap, ite_eq_left hi, map_zero]
    · change eval _ (Z i) = zap q x i
      simp only [Z, ite_eq_right hi, map_sum, map_mul, eval_C, eval_X]
      refine Eq.trans ?_ (hf (zap q x) i hi)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ev_emb]
      by_cases h : ow a j = p * (p+1)
      · have hp : P i j = 0 := hP.1 i j (fun he => (hw i).ne (he.trans h))
        rw [hp, zero_mul, zero_mul]
      · rw [Exc, ite_eq_right h, zero_mul, add_zero]
  obtain ⟨j, hj⟩ := hn
  refine ⟨fun i => if i = q then C ((Exc a p q F j)⁻¹) * (X j - aeval Z (F j)) else Z i, ?_⟩
  intro x
  funext i
  by_cases hi : i = q
  · subst i
    rw [ev, ite_eq_left rfl, map_mul, eval_C, map_sub, eval_X, retract_subst, hZ, ev_emb]
    change (Exc a p q F j)⁻¹ * (ev F (zap q x) j + Exc a p q F j * x q - ev F (zap q x) j) = _
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hj]
  · rw [ev, ite_eq_right hi]
    simpa only [ev, zap, ite_eq_right hi] using congrFun (hZ x) i

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Kernel.lean
SHA256 04b69a61a408963b98c4df48be81f3d6e8ad4018f77f7646007c12b2b53b52ec
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I J L k T : Type} [Field k] [CommRing T] [Algebra k T]

private theorem kernel_subst (F : J → MvPolynomial I k) (G : L → MvPolynomial J k)
    (x : I → T) : evA (fun l => aeval F (G l)) x = evA G (evA F x) := by
  have h : (aeval x).comp (aeval F) = aeval (evA F x) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  funext l
  exact AlgHom.congr_fun h (G l)

private theorem kernel_power [DecidableEq I] (p : ℕ) (q : I) (F : I → MvPolynomial I k)
    (x : I → T) : evA (power p q F) x = power p q (evA F x) := by
  funext i
  by_cases hi : i = q <;> simp [evA, power, hi]

variable [Infinite k]

private theorem kernel_transfer {F : J → MvPolynomial I k} {G : L → MvPolynomial J k}
    {H : L → MvPolynomial I k} (h : ∀ x, ev G (ev F x) = ev H x) (x : I → T) :
    evA G (evA F x) = evA H x := by
  have hpol : (fun l => aeval F (G l)) = H := by
    funext l
    apply MvPolynomial.funext
    intro y
    have he := kernel_subst F G y
    simp only [evA_self, h] at he
    exact congrFun he l
  rw [← kernel_subst, hpol]

private theorem kernel_left_inv {F : J → MvPolynomial I k} {G : I → MvPolynomial J k}
    (h : ∀ x, ev G (ev F x) = x) (x : I → T) : evA G (evA F x) = x := by
  have he (y : I → k) : ev G (ev F y) = ev (fun i => (X i : MvPolynomial I k)) y := by
    rw [h]
    funext i
    exact (eval_X i).symm
  rw [kernel_transfer he]
  funext i
  exact eval₂Hom_X' _ _ i

theorem kernel_of_factor {r n p : ℕ} {a : Fin n → Vec r}
    {C D : Fin n → MvPolynomial (Fin n) k} {E : Slot r n → MvPolynomial (Fin n) k}
    {R : Fin n → MvPolynomial (Slot r n) k} {q : Fin n}
    (hD : Inv C D) (hR : ∀ x, ev R (ev E x) = x) (h0 : ev E 0 = 0)
    (hf : ∀ x, ev (pol a p k) x = ev E (power p q (ev C x))) :
    Kernel a p q k D := by
  intro T _ _ x
  have hCD (y : Fin n → T) : evA C (evA D y) = y :=
    kernel_left_inv (fun z => (hD z).1) y
  have hDC (y : Fin n → T) : evA D (evA C y) = y :=
    kernel_left_inv (fun z => (hD z).2) y
  have hRE : Function.LeftInverse (evA (S := T) R) (evA E) := kernel_left_inv hR
  have hzero : evA E (0 : Fin n → T) = 0 := by
    funext j
    have hj := congrFun h0 j
    rw [ev, eval_zero, Pi.zero_apply] at hj
    rw [evA, eval₂Hom_zero_apply, hj, map_zero, Pi.zero_apply]
  have hfac (y : Fin n → k) : ev E (ev (power p q C) y) = ev (pol a p k) y := by
    rw [← evA_self (power p q C), kernel_power, evA_self, hf]
  have hfacT : evA (pol a p k) x = evA E (power p q (evA C x)) := by
    rw [← kernel_transfer hfac, kernel_power]
  have hker : (∀ j, evA (pol a p k) x j = 0) ↔ power p q (evA C x) = 0 := by
    constructor
    · intro hz
      apply hRE.injective
      rw [← hfacT, hzero]
      exact funext hz
    · intro hz
      rw [hfacT, hz, hzero]
      exact fun _ => rfl
  rw [hker]
  constructor
  · intro hz
    have hnil : (evA C x q) ^ p = 0 := by
      simpa only [power, ite_true, Pi.zero_apply] using congrFun hz q
    have hline : line q (evA C x q) = evA C x := by
      funext i
      by_cases hi : i = q
      · subst i
        simp [line]
      · have hi0 : evA C x i = 0 := by
          simpa only [power, ite_eq_right hi, Pi.zero_apply] using congrFun hz i
        rw [line, ite_eq_right hi, hi0]
    refine ⟨evA C x q, ⟨hnil, by rw [hline, hDC]⟩, ?_⟩
    rintro z ⟨_, hx⟩
    rw [← hx, hCD]
    simp [line]
  · rintro ⟨z, ⟨hz, hx⟩, _⟩
    rw [← hx, hCD]
    funext i
    by_cases hi : i = q <;> simp [power, line, hi, hz]

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/MatrixODE.lean
SHA256 47d5dab23c330b7b53007dcf18c3767f9c9689b9c12b4861656ea940ee4f276b
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace ECO

private theorem ode_unique_eval {J S : Type} [Fintype J] [CommRing S] {d : ℕ}
    (A : Matrix J J S) (f g : J → Polynomial S)
    (h0 : ∀ i, (f i).coeff 0 = (g i).coeff 0)
    (hf : ∀ i, derivative (f i) = ∑ l, C (A i l) * f l)
    (hg : ∀ i, derivative (g i) = ∑ l, C (A i l) * g l)
    (hu : ∀ n : ℕ, n < d → IsUnit ((n : S) + 1)) (z : S) (hz : z ^ (d + 1) = 0) (i : J) :
    eval z (f i) = eval z (g i) := by
  -- The differential equation determines coefficients only up to the last invertible index.
  have hc (n : ℕ) (hn : n ≤ d) : ∀ j, (f j).coeff n = (g j).coeff n := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro j
      apply (hu n hn).mul_right_cancel
      rw [← coeff_derivative, ← coeff_derivative, hf, hg, finsetSum_coeff, finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro l _
      rw [coeff_C_mul, coeff_C_mul, ih (by omega)]
  have hd : X ^ (d + 1) ∣ f i - g i := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub, hc n (Nat.le_of_lt_succ hn), sub_self]
  obtain ⟨q, hq⟩ := hd
  rw [← sub_eq_zero, ← eval_sub, hq, eval_mul, eval_pow, eval_X, hz, zero_mul]

theorem matrix_ode_add {k J S : Type} [Field k] {p : ℕ} [CharP k p]
    [Fintype J] [DecidableEq J] [CommRing S] [Algebra k S]
    (hp : 0 < p) (M : Matrix J J (Polynomial k)) (N : Matrix J J k)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : ∀ i j, derivative (M i j) = ∑ l, C (N i l) * M l j)
    (z t : S) (hz : z ^ p = 0) :
    M.map (Polynomial.aeval (z + t)) = M.map (Polynomial.aeval z) * M.map (Polynomial.aeval t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let A := N.map (algebraMap k S)
  let P (i j : J) := (M i j).map (algebraMap k S)
  have hP (i j : J) : derivative (P i j) = ∑ l, C (A i l) * P l j := by
    simp only [P, A, derivative_map, hd, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Matrix.map_apply]
  have hP0 (i j : J) : (P i j).coeff 0 = if i = j then 1 else 0 := by
    have he : eval 0 (M i j) = if i = j then 1 else 0 := by
      simpa only [Matrix.map_apply, Matrix.one_apply] using
        congrArg (fun B : Matrix J J k => B i j) h0
    unfold P
    rw [coeff_map, coeff_zero_eq_eval_zero, he]
    split <;> simp
  have hu (n : ℕ) (hn : n < d) : IsUnit ((n : S) + 1) := by
    have hnz : ((n + 1 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k (d + 1)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (Nat.succ_lt_succ hn)
    simpa using (isUnit_iff_ne_zero.mpr hnz).map (algebraMap k S)
  ext i j
  -- The translated column and the product column have the same initial value at zero.
  let f (m : J) := taylor t (P m j)
  let g (m : J) := ∑ l, P m l * C (aeval t (M l j))
  have hfg (m : J) : (f m).coeff 0 = (g m).coeff 0 := by
    simp only [f, g, taylor_coeff_zero, finsetSum_coeff, coeff_mul_C, hP0]
    simp [P, eval_map_algebraMap, ite_mul]
  have hf (m : J) : derivative (f m) = ∑ l, C (A m l) * f l := by
    simp only [f, ← taylor_derivative, hP, map_sum, taylor_mul, taylor_C]
  have hg (m : J) : derivative (g m) = ∑ l, C (A m l) * g l := by
    simp only [g, derivative_sum, derivative_mul, derivative_C, mul_zero, add_zero,
      hP, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simpa only [f, g, taylor_eval, P, eval_map_algebraMap, eval_finsetSum, eval_mul,
    eval_C, Matrix.map_apply, Matrix.mul_apply] using ode_unique_eval A f g hfg hf hg hu z hz i

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/AddLaw.lean
SHA256 59440bd97a938562d6c32ebae0fe189421a307ea5d65a698d867869e78859a03
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {k S I : Type} [Field k] [CommRing S] [Algebra k S] [DecidableEq I]

private theorem restrict_deriv (q : I) (f : MvPolynomial I k) :
    derivative (MvPolynomial.aeval (line q (X : Polynomial k)) f) =
      MvPolynomial.aeval (line q (X : Polynomial k)) (MvPolynomial.pderiv q f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply, derivative_C,
      MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg =>
    rw [map_add, derivative_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, derivative_mul, hf, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : i = q <;> simp [line, h]

private theorem restrict_eval (q : I) (f : MvPolynomial I k) (s : S) :
    aeval s (MvPolynomial.aeval (line q (X : Polynomial k)) f) =
      MvPolynomial.aeval (line q s) f := by
  have h : (aeval s).comp (MvPolynomial.aeval (line q (X : Polynomial k))) =
      MvPolynomial.aeval (line q s) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    by_cases hi : i = q <;> simp [line, hi]
  exact AlgHom.congr_fun h f

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ) (q : Fin n)
    (D : Fin n → MvPolynomial (Fin n) k)

-- Restrict the composed matrix to the coordinate line over the polynomial ring.
private def axisMat : Matrix (Slot r n) (Slot r n) (Polynomial k) :=
  Matrix.of fun i j => MvPolynomial.aeval (line q (X : Polynomial k))
    (MvPolynomial.aeval D (mat a p k i j))

private theorem axis_aeval (s : S) :
    (axisMat a p q D).map (aeval s) = word a p (evA D (line q s)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, axisMat, Matrix.of_apply, restrict_eval, MvPolynomial.aeval_eq_eval₂Hom]
  change evA (compP (fun l => mat a p k i l) D) (line q s) j = _
  rw [evA_compP, ← evA_mat (k := k)]
  rfl

private theorem axis_eval (s : k) :
    (axisMat a p q D).map (eval s) = word a p (ev D (line q s)) := by
  rw [← coe_aeval_eq_eval, axis_aeval, evA_self]

theorem add_of_ode {p : ℕ} [Infinite k] [CharP k p] {a : Fin n → Vec r} {q : Fin n}
    {D : Fin n → MvPolynomial (Fin n) k} {N : Matrix (Slot r n) (Slot r n) k}
    (hp : 0 < p) (hz : ev D 0 = 0) (ho : ODE a p q k D N) :
    ECO.Additive a p q k D := by
  have h0 : (axisMat a p q D).map (eval 0) = 1 := by
    have hline : line q (0 : k) = 0 := by
      funext i
      simp [line]
    rw [axis_eval, hline, hz, word_zero]
  have hd (i j : Slot r n) : derivative (axisMat a p q D i j) =
      ∑ l, C (N i l) * axisMat a p q D l j := by
    apply Polynomial.funext
    intro t
    change eval t (derivative (MvPolynomial.aeval (line q (X : Polynomial k))
      (MvPolynomial.aeval D (mat a p k i j)))) = _
    rw [restrict_deriv, ← coe_aeval_eq_eval, restrict_eval, MvPolynomial.aeval_eq_eval, ho,
      ← axis_eval a p q D t]
    simp only [Matrix.mul_apply, Matrix.map_apply, coe_aeval_eq_eval, eval_finsetSum,
      eval_mul, eval_C]
  intro T _ _ z t hzpow _
  rw [← axis_aeval, ← axis_aeval, ← axis_aeval]
  exact matrix_ode_add hp _ N h0 hd z t hzpow

end ECO
end

/- Adapted from CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit/Orbit.lean
SHA256 442294e9c3c4ce2e1c0165b3bc85e38e0fdbf3be0fe5c91f0bc8fd9a8e2f59cc
Apache-2.0. See LICENSE in the target repository root.
Modifications: grouped imports and closed local sections for the present package.
-/
noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]

theorem criterion_result [Infinite k] [CharP k p] (hp : 0 < p) (ha : Good p a)
    (h : Criterion a p k) : Result a p k := by
  obtain ⟨hw,hr,hc,htop,q,b,hRank,hb⟩ := h
  obtain ⟨P,hP⟩ := get_project ha hRank
  obtain ⟨D,hD⟩ := chart_inverse ha hP
  let F := compP (pol a p k) D
  obtain ⟨ho,hd⟩ := straight_deriv ha hr hc hb hD
  have hs := straight_scale ha hP hD
  have he : Descent a p q F := get_descent hp ha hb.1 hw hd hs
  obtain ⟨R,hR⟩ := retract_emb hw hP (straight_rec hD) (straight_top hw htop hP hD he)
  have hf (x : Fin n → k) :
      ev (pol a p k) x = ev (emb a p q F) (power p q (ev (chart a p q P) x)) := by
    rw [emb_power he, show F = compP (pol a p k) D from rfl, ev_compP, (hD x).2]
  have hz : ev (emb a p q F) 0 = 0 := by
    funext j
    have h0 : zap q (0 : Fin n → k) = 0 := by funext i; simp [zap]
    rw [ev_emb, h0, Pi.zero_apply, mul_zero, add_zero]
    rw [show F = compP (pol a p k) D from rfl, ev_compP, straight_zero hD, ev_pol, phi_zero]
  exact ⟨q, chart a p q P, D, emb a p q F, R, hb.1,
    fun x => ⟨(hD x).1, (hD x).2, hR x, hf x⟩,
    fun s x => ⟨chart_scale ha hP s x, emb_scale hb.1 hs s x⟩,
    kernel_of_factor hD hR hz hf, add_of_ode hp (straight_zero hD) ho⟩

theorem orbit [Infinite k] [CharP k p] (hp : p = 2 ∨ p = 5)
    {a : Fin (if p = 2 then 6 else 120) → Vec (if p = 2 then 2 else 8)}
    (ha : Good p a) : Result a p k := by
  rcases hp with rfl | rfl
  · exact criterion_result (by decide) ha (criterionG ha k)
  · exact criterion_result (by decide) ha (criterion8 ha k)

end ECO
end
