import Mathlib

namespace U05Whittaker

open Matrix

abbrev J (n : ℕ) := Fin (n+1)
abbrev D (k : Type) (r : ℕ) := J r → k
abbrev Mat (k : Type) (n : ℕ) := Matrix (J n) (J n) k
abbrev G (k : Type) [Field k] (n : ℕ) := Matrix.GeneralLinearGroup (J n) k
abbrev NZ (k : Type) [Field k] (r : ℕ) := {a : D k r // a ≠ 0}

section Basic
variable {k : Type} [Field k] {n : ℕ}

def atJ (j : Fin n) (a : J j.val) : J n := ⟨a.val,by omega⟩

def pad (j : Fin n) (v : D k j.val) : D k n :=
  fun i => if h : i.val ≤ j.val then v ⟨i.val,by omega⟩ else 0

lemma at_last (j : Fin n) : atJ j (Fin.last j.val) = j.castSucc := rfl

lemma pad_at (j : Fin n) (v : D k j.val) (a : J j.val) : pad j v (atJ j a) = v a := by
  simp [pad, atJ, show a.val ≤ j.val by omega]

lemma pad_eq (j : Fin n) (v : D k j.val) {i : J n} (hi : j.val < i.val) :
    pad j v i = 0 := by simp [pad,not_le.mpr hi]

lemma pad_zero (j : Fin n) : pad j (0 : D k j.val) = 0 := by
  funext i
  unfold pad
  split <;> rfl

lemma pad_add (j : Fin n) (u v : D k j.val) : pad j (u+v) = pad j u + pad j v := by
  funext i
  simp only [pad, Pi.add_apply]
  split <;> simp

lemma pad_sum (j : Fin n) (a : D k n) (v : D k j.val) :
    a ⬝ᵥ pad j v = (fun t => a (atJ j t)) ⬝ᵥ v := by
  symm
  unfold dotProduct
  refine Finset.sum_of_injOn (atJ j) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
  · exact fun _ _ _ _ e => Fin.ext (congrArg (fun i : J n => i.val) e)
  · intro i _ he
    have hi : j.val < i.val := by
      by_contra! h
      exact he ⟨⟨i.val,by omega⟩,Finset.mem_univ _,rfl⟩
    rw [pad_eq _ _ hi, mul_zero]
  · intro t _
    rw [pad_at]

def Rows (r : ℕ) (g : G k n) :=
  ∀ i l : J n, r ≤ i.val → g.val i l = (1 : Mat k n) i l

def Par (r : ℕ) (g : G k n) :=
  ∀ i l : J n, r ≤ i.val → l ≤ i → g.val i l = (1 : Mat k n) i l

lemma row_prod (g : Mat k n) (i : J n) (e : ∀ a, g i a = (1 : Mat k n) i a)
    (h : Mat k n) (l : J n) : (g*h) i l = h i l := by
  simp [Matrix.mul_apply,e, Matrix.one_apply]

lemma Rows.inv {r : ℕ} {g : G k n} (h : Rows r g) : Rows r g⁻¹ := by
  intro i l hi
  rw [← row_prod g.val i (fun a => h i a hi) (g⁻¹).val l, Units.mul_inv]

lemma Rows.par {r : ℕ} {g : G k n} (h : Rows r g) : Par r g :=
  fun i l hi _ => h i l hi

lemma Par.up {r t : ℕ} {g : G k n} (h : Par r g) (e : r ≤ t) : Par t g :=
  fun i l hi => h i l (e.trans hi)

lemma par_one (r : ℕ) : Par r (1 : G k n) := fun _ _ _ _ => rfl

lemma Par.mul {r : ℕ} {g h : G k n} (a : Par r g) (b : Par r h) : Par r (g*h) := by
  intro i l hi hl
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [a i i hi le_rfl, Matrix.one_apply_eq, one_mul, b i l hi hl]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with ht|ht
    · rw [a i j hi ht.le, Matrix.one_apply_ne hj.symm, zero_mul]
    · rw [b j l (hi.trans (Fin.le_def.mp ht.le)) (hl.trans ht.le),
        Matrix.one_apply_ne (hl.trans_lt ht).ne', mul_zero]
  · simp

lemma Par.inv [Fintype k] {r : ℕ} {g : G k n} (h : Par r g) : Par r g⁻¹ := by
  have aux (a : ℕ) : Par r (g ^ a) := by
    induction a with
    | zero => rw [pow_zero]; exact par_one _
    | succ a ih => rw [pow_succ]; exact ih.mul h
  have e : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_right_cancel (b := g)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  exact e.symm ▸ aux _

noncomputable def trun (j : Fin n) (g : G k n) (v : D k j.val) : D k j.val :=
  fun a => (g.val *ᵥ pad j v) (atJ j a)

def tag (j : Fin n) (g : G k n) : D k j.val := fun a => g.val j.castSucc (atJ j a)

lemma tag_apply (j : Fin n) (g : G k n) (v : D k j.val) :
    trun j g v (Fin.last _) = tag j g ⬝ᵥ v :=
  pad_sum j (g.val j.castSucc) v

lemma pad_trun (j : Fin n) {g : G k n} (h : Par (j.val+1) g) (v : D k j.val) :
    pad j (trun j g v) = g.val *ᵥ pad j v := by
  funext i
  by_cases hi : i.val ≤ j.val
  · exact pad_at j (trun j g v) ⟨i.val,by omega⟩
  rw [pad_eq j _ (by omega), Matrix.mulVec, dotProduct]
  symm
  apply Finset.sum_eq_zero
  intro l _
  by_cases e : l.val ≤ j.val
  · have d : l < i := Fin.lt_def.mpr (by omega)
    rw [h i l (by omega) d.le, Matrix.one_apply_ne d.ne', zero_mul]
  · rw [pad_eq _ _ (by omega), mul_zero]

lemma trun_mul (j : Fin n) (g : G k n) {p : G k n} (hp : Par (j.val+1) p)
    (v : D k j.val) : trun j g (trun j p v) = trun j (g*p) v := by
  funext a
  rw [trun, pad_trun j hp, Matrix.mulVec_mulVec, trun, Units.val_mul]

lemma trun_one (j : Fin n) (v : D k j.val) : trun j (1 : G k n) v = v := by
  funext a
  rw [trun, Units.val_one, Matrix.one_mulVec, pad_at]

lemma nonzero_tag [Fintype k] (j : Fin n) {g : G k n} (h : Par (j.val+1) g) :
    tag j g ≠ 0 := by
  intro t
  have e := tag_apply j g (trun j g⁻¹ (fun _ => 1))
  rw [trun_mul j g h.inv, mul_inv_cancel, trun_one, t, zero_dotProduct] at e
  exact one_ne_zero e

lemma next_iff [Fintype k] (j : Fin n) {g p : G k n} (a : Par (j.val+1) g) (b : Par (j.val+1) p) :
    Par j.val (p*g) ↔ tag j p = tag j g⁻¹ := by
  constructor
  · intro hp
    have e (v : D k j.val) : trun j (p*g) v (Fin.last _) = v (Fin.last _) := by
      rw [tag_apply]
      have he : tag j (p*g) = Pi.single (Fin.last j.val) 1 := by
        funext i
        rw [tag, hp _ _ le_rfl (Fin.le_def.mpr (by simp [atJ]; omega))]
        by_cases d : i = Fin.last j.val
        · rw [d,at_last,Matrix.one_apply_eq,Pi.single_eq_same]
        · have ne : j.castSucc ≠ atJ j i := fun r => d (Fin.ext
            (congrArg (fun l : J n => l.val) r.symm))
          rw [Matrix.one_apply_ne ne, Pi.single_eq_of_ne d]
      rw [he, single_dotProduct, one_mul]
    funext i
    have f := e (trun j g⁻¹ (Pi.single i 1))
    rw [trun_mul j (p*g) a.inv, mul_inv_cancel_right, tag_apply, tag_apply,
      dotProduct_single_one,dotProduct_single_one] at f
    exact f
  · intro he i l hi hl
    by_cases u : j.val+1 ≤ i.val
    · exact (b.mul a) i l u hl
    have ei : i = j.castSucc := Fin.ext (by simp; omega)
    subst i
    suffices h : (p.val * g.val) j.castSucc l = ((g⁻¹).val * g.val) j.castSucc l by
      rw [Units.inv_mul] at h
      exact h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases d : x.val ≤ j.val
    · have te : p.val j.castSucc x = (g⁻¹).val j.castSucc x :=
        congrFun he ⟨x.val,by omega⟩
      rw [te]
    · have l_le : l.val ≤ j.val := Fin.le_def.mp hl
      have el : l < x := Fin.lt_def.mpr (lt_of_le_of_lt l_le (not_le.mp d))
      rw [a _ _ (by omega) el.le,Matrix.one_apply_ne el.ne',mul_zero,mul_zero]

lemma det_update (x y : D k n) : (1 + vecMulVec x y).det = 1 + y ⬝ᵥ x := by
  have e : vecMulVec x y = replicateCol Unit x * replicateRow Unit y := by
    ext a b
    rw [Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.sum_unique]
    rfl
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow]

lemma pivot {r : ℕ} (a : NZ k r) :
    ∃ v : D k r, v (Fin.last _) = 1 ∧ a.val ⬝ᵥ v ≠ 0 := by
  let z := Fin.last r
  by_cases h : a.val z = 0
  · obtain ⟨i,hi⟩ : ∃ i, a.val i ≠ 0 := by
      by_contra! e
      exact a.property (funext e)
    have ne : z ≠ i := by rintro rfl; contradiction
    refine ⟨Pi.single z 1 + Pi.single i 1,?_,?_⟩
    · rw [Pi.add_apply,Pi.single_eq_of_ne ne,Pi.single_eq_same,add_zero]
    · rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one, h, zero_add]
      exact hi
  exact ⟨Pi.single z 1, Pi.single_eq_same _ _,by rw [dotProduct_single_one]; exact h⟩

lemma tag_rep (j : Fin n) (a : NZ k j.val) :
    ∃ g : G k n, Rows (j.val+1) g ∧ tag j g⁻¹ = a.val := by
  obtain ⟨v,hv,d⟩ := pivot a
  let u := pad j v
  let b := pad j a.val - Pi.single j.castSucc 1
  let M : Mat k n := 1 + vecMulVec u b
  have hu : u j.castSucc = 1 := (pad_at j v (Fin.last _)).trans hv
  have hb : pad j a.val ⬝ᵥ u = a.val ⬝ᵥ v := by
    rw [pad_sum j]
    simp only [pad_at]
  have hd : M.det ≠ 0 := by
    rw [det_update]
    unfold b
    rw [sub_dotProduct, single_dotProduct, hu, one_mul, hb, add_sub_cancel]
    exact d
  let p := Matrix.GeneralLinearGroup.mkOfDetNeZero M hd
  have h : Rows (j.val+1) p := by
    intro i l hi
    change (1 + vecMulVec u b) i l = _
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, show u i = 0 from pad_eq j v hi,
      zero_mul, add_zero]
  refine ⟨p⁻¹,h.inv,?_⟩
  rw [inv_inv]
  funext i
  change (1 + vecMulVec u b) j.castSucc (atJ j i) = a.val i
  rw [Matrix.add_apply,Matrix.vecMulVec_apply,hu,one_mul]
  unfold b
  rw [Pi.sub_apply, pad_at]
  by_cases e : atJ j i = j.castSucc
  · rw [e, Matrix.one_apply_eq, Pi.single_eq_same]
    ring
  · rw [Matrix.one_apply_ne (Ne.symm e), Pi.single_eq_of_ne e, sub_zero, zero_add]

noncomputable def col (j : Fin n) (v : D k j.val) : G k n :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (1 + vecMulVec (pad j v) (Pi.single j.succ 1)) (by
      rw [det_update, single_dotProduct, pad_eq j v (by simp), mul_zero, add_zero]
      exact one_ne_zero)

lemma col_val (j : Fin n) (v : D k j.val) :
    (col j v).val = (1 : Mat k n) + vecMulVec (pad j v) (Pi.single j.succ 1) := rfl

lemma col_rows (j : Fin n) (v : D k j.val) : Rows (j.val+1) (col j v) := by
  intro i l hi
  rw [col_val, Matrix.add_apply, vecMulVec_apply, pad_eq j v hi, zero_mul,add_zero]

lemma col_zero (j : Fin n) : col j (0 : D k j.val) = 1 := by
  apply Units.ext
  simp [col_val,pad_zero]

lemma col_add (j : Fin n) (v u : D k j.val) : col j (v+u) = col j v * col j u := by
  apply Units.ext
  rw [Units.val_mul,col_val,col_val,col_val, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec, single_dotProduct, pad_eq j u (by simp),
    mul_zero, zero_smul, pad_add, Matrix.add_vecMulVec]
  simp only [Matrix.vecMulVec_zero]
  abel

lemma col_par (j : Fin n) (v : D k j.val) : Par 0 (col j v) := by
  intro i l _ hi
  by_cases e : l = j.succ
  · apply col_rows
    subst l
    exact hi
  rw [col_val, Matrix.add_apply, vecMulVec_apply, Pi.single_eq_of_ne e, mul_zero, add_zero]

lemma col_middle (j : Fin n) (v : D k j.val) (i : Fin n) :
    (col j v).val i.castSucc i.succ = if i = j then v (Fin.last _) else 0 := by
  rw [col_val, Matrix.add_apply, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne, vecMulVec_apply, zero_add]
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same,mul_one,ite_eq_left rfl]
    exact pad_at j v (Fin.last _)
  · rw [Pi.single_eq_of_ne (by simpa using h), mul_zero, ite_eq_right h]

lemma rows_trun (j : Fin n) {r : ℕ} {g : G k n} (h : Rows r g) (a : r ≤ j.val)
    (v : D k j.val) : trun j g v (Fin.last j.val) = v (Fin.last _) := by
  have e : g.val j.castSucc = Pi.single j.castSucc 1 := by
    funext b
    rw [h _ _ a, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  rw [trun, at_last, Matrix.mulVec, e, single_dotProduct, one_mul]
  exact pad_at j v (Fin.last _)

lemma conjugate_col (j : Fin n) {r : ℕ} {g : G k n} (h : Rows r g) (a : r ≤ j.val+1)
    (v : D k j.val) : g * col j v = col j (trun j g v) * g := by
  have e : g.val.row j.succ = Pi.single j.succ 1 := by
    funext b
    rw [Matrix.row_apply, h _ _ a, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, col_val, col_val, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, single_one_vecMul,
    e,pad_trun j (h.par.up a)]

end Basic

section Expand
variable {k : Type} [Field k] {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def grab (g : G k n) (j : Fin n) : D k j.val := fun i => g.val (atJ j i) j.succ

lemma grab_last (g : G k n) (j : Fin n) :
    grab g j (Fin.last j.val) = g.val j.castSucc j.succ := rfl

def cut (g : G k n) (r : ℕ) : Mat k n :=
  Matrix.of fun i l => if l.val ≤ r then g.val i l else (1 : Mat k n) i l

lemma cut_start {g : G k n} (h : Par 0 g) : cut g 0 = 1 := by
  ext i l
  rw [cut, Matrix.of_apply]
  split
  · exact h i l (by omega) (Fin.le_def.mpr (by omega))
  · rfl

lemma cut_end (g : G k n) : cut g n = g.val := by
  ext i l
  rw [cut, Matrix.of_apply, ite_eq_left (show l.val ≤ n by omega)]

lemma cut_step {g : G k n} (h : Par 0 g) (j : Fin n) :
    (col j (grab g j)).val * cut g j.val = cut g (j.val+1) := by
  have he : (cut g j.val).row j.succ = Pi.single j.succ 1 := by
    funext l
    rw [Matrix.row_apply,cut,Matrix.of_apply, Pi.single_apply]
    split
    · rw [h j.succ l (by omega) (Fin.le_def.mpr (by simp; omega)),Matrix.one_apply]
      simp only [eq_comm]
    · rw [Matrix.one_apply]
      simp only [eq_comm]
  rw [col_val,Matrix.add_mul,Matrix.one_mul,Matrix.vecMulVec_mul, single_one_vecMul,he]
  ext i l
  rw [Matrix.add_apply,vecMulVec_apply]
  by_cases e : l = j.succ
  · subst l
    rw [Pi.single_eq_same,mul_one,cut,cut,Matrix.of_apply,Matrix.of_apply,
      Fin.val_succ,ite_eq_right (by omega : ¬j.val+1 ≤ j.val),ite_eq_left le_rfl]
    by_cases hi : i.val ≤ j.val
    · rw [Matrix.one_apply_ne (show i ≠ j.succ by exact (Fin.lt_def.mpr (by simp; omega)).ne),zero_add]
      exact pad_at j (grab g j) ⟨i.val,by omega⟩
    · rw [pad_eq j _ (by omega),add_zero]
      exact (h i j.succ (by omega) (Fin.le_def.mpr (by simp; omega))).symm
  · rw [Pi.single_eq_of_ne e,mul_zero,add_zero,cut,cut,Matrix.of_apply,Matrix.of_apply]
    have d : l.val ≠ j.val+1 := fun z => e (Fin.ext z)
    split_ifs <;> first | rfl | omega

lemma act_prod (ρ : G k n →* (V ≃ₗ[ℂ] V)) (g h : G k n) (v : V) :
    ρ (g*h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

lemma decompose (ρ : G k n →* (V ≃ₗ[ℂ] V)) {g : G k n} (h : Par 0 g) (v : V)
    (χ : k → ℂ) (z : χ 0 = 1) (add : ∀ a b, χ (a+b) = χ a * χ b)
    (w : ∀ j : Fin n, ρ (col j (grab g j)) v = χ (g.val j.castSucc j.succ) • v) :
    ρ g v = χ (∑ i : Fin n, g.val i.castSucc i.succ) • v := by
  let t : ℕ → k := fun i => if hi : i < n then g.val (Fin.castSucc ⟨i,hi⟩) (Fin.succ ⟨i,hi⟩) else 0
  have e (r : ℕ) (u : r ≤ n) :
      ∃ p : G k n, p.val = cut g r ∧ ρ p v = χ (∑ i ∈ Finset.range r,t i) • v := by
    induction r with
    | zero => exact ⟨1,(cut_start h).symm,by simp [z]⟩
    | succ r ih =>
      obtain ⟨p,b,a⟩ := ih (by omega)
      let j : Fin n := ⟨r,u⟩
      refine ⟨col j (grab g j) * p,?_,?_⟩
      · rw [Units.val_mul,b]
        exact cut_step h j
      · have te : t r = g.val j.castSucc j.succ := dite_eq_left u
        rw [act_prod, a, map_smul, w, smul_smul, Finset.sum_range_succ, add, te]
  obtain ⟨p,b,a⟩ := e n le_rfl
  have ep : p = g := Units.ext (b.trans (cut_end g))
  subst p
  rw [Finset.sum_fin_eq_sum_range]
  exact a

def Radical (r : ℕ) (g : G k n) :=
  ∀ i l : J n, (r ≤ i.val ∨ l.val < r) → g.val i l = (1 : Mat k n) i l

lemma Radical.par {r : ℕ} {g : G k n} (h : Radical r g) : Par 0 g := by
  intro i l _ hi
  exact h i l (by have := Fin.le_def.mp hi; omega)

def Cusp (ρ : G k n →* (V ≃ₗ[ℂ] V)) :=
  ∀ r, 0 < r → r ≤ n → ∀ v, (∀ g, Radical r g → ρ g v = v) → v = 0

def Layer (ψ : k → ℂ) (ρ : G k n →* (V ≃ₗ[ℂ] V)) (r : ℕ) (v : V) :=
  ∀ j : Fin n, r ≤ j.val → ∀ u : D k j.val,
    ρ (col j u) v = ψ (u (Fin.last _)) • v

def Space (ψ : k → ℂ) (ρ : G k n →* (V ≃ₗ[ℂ] V)) (v : V) :=
  ∀ g, Par 0 g → ρ g v = ψ (∑ i : Fin n, g.val i.castSucc i.succ) • v

lemma layer_zero {ρ : G k n →* (V ≃ₗ[ℂ] V)} {ψ : k → ℂ} (z : ψ 0 = 1)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) {v : V} :
    Layer ψ ρ 0 v ↔ Space ψ ρ v := by
  constructor
  · intro h g hg
    exact decompose ρ hg v ψ z add (fun j => h j (Nat.zero_le _) _)
  · intro h j _ u
    have e := h _ (col_par j u)
    simpa [col_middle] using e

lemma kill_zero {ρ : G k n →* (V ≃ₗ[ℂ] V)} {ψ : k → ℂ} (z : ψ 0 = 1) (cu : Cusp ρ)
    (j : Fin n) {v : V} (l : Layer ψ ρ (j.val+1) v) (fix : ∀ u, ρ (col j u) v = v) : v = 0 := by
  apply cu (j.val+1) (Nat.succ_pos _) j.isLt v
  intro g hg
  have e := decompose ρ hg.par v (fun _ => 1) rfl (by simp)
  rw [← one_smul ℂ v] at e
  suffices a : ∀ i : Fin n, ρ (col i (grab g i)) v = v by
    simpa using e (by simpa using a)
  intro i
  rcases lt_trichotomy i j with h|rfl|h
  · have he : grab g i = 0 := by
      funext b
      have hi : (atJ i b).val ≤ i.val := by simp [atJ]; omega
      have uu : atJ i b < i.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le hi)
      rw [grab, hg _ _ (Or.inr (show i.val+1 < j.val+1 by omega)), Matrix.one_apply_ne uu.ne]
      rfl
    rw [he, col_zero, map_one]
    rfl
  · exact fix _
  · rw [l i h, grab_last, hg _ _ (Or.inl (show j.val+1 ≤ i.val from h)),
      Matrix.one_apply_ne Fin.castSucc_lt_succ.ne,z,one_smul]

lemma Layer.move {ρ : G k n →* (V ≃ₗ[ℂ] V)} {ψ : k → ℂ}
    {r : ℕ} {v : V} (b : Layer ψ ρ r v) {g : G k n} (hg : Rows r g) :
    Layer ψ ρ r (ρ g v) := by
  intro j hj u
  have e : col j u * g = g * col j (trun j g⁻¹ u) := by
    rw [conjugate_col j hg (by omega), trun_mul j _ (hg.inv.par.up (by omega)),
      mul_inv_cancel, trun_one]
  rw [← act_prod, e, act_prod, b j hj, rows_trun j hg.inv hj, map_smul]

end Expand

section Fourier
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

lemma Layer.sum {ρ : G k n →* (V ≃ₗ[ℂ] V)} {ψ : k → ℂ} {r : ℕ}
    {ι : Type} [Fintype ι] {f : ι → V} (h : ∀ a, Layer ψ ρ r (f a)) :
    Layer ψ ρ r (∑ a, f a) := by
  intro j hj u
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => h i j hj u

lemma Layer.scale {ρ : G k n →* (V ≃ₗ[ℂ] V)} {ψ : k → ℂ} {r : ℕ} {v : V}
    (h : Layer ψ ρ r v) (z : ℂ) : Layer ψ ρ r (z • v) := by
  intro j hj u
  rw [map_smul, h j hj, smul_comm]

variable (ψ : k → ℂ) (ρ : G k n →* (V ≃ₗ[ℂ] V))

noncomputable def project [Fintype k] (j : Fin n) (a : D k j.val) (v : V) :=
  (Fintype.card (D k j.val) : ℂ)⁻¹ •
    ∑ x : D k j.val, ψ (-(a ⬝ᵥ x)) • ρ (col j x) v

def Eigen (j : Fin n) (a : D k j.val) (v : V) :=
  ∀ u, ρ (col j u) v = ψ (a ⬝ᵥ u) • v

lemma orth [Fintype k] (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (nt : ∃ x, ψ x ≠ 1)
    {r : ℕ} (a : D k r) [Decidable (a = 0)] :
    (∑ x : D k r, ψ (a ⬝ᵥ x)) = if a = 0 then (Fintype.card (D k r) : ℂ) else 0 := by
  classical
  split
  · next e => subst a; simp [z]
  next e =>
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! h; exact e (funext h)
    obtain ⟨c,hc⟩ := nt
    let b := (Pi.single i (c / a i) : D k r)
    have hb : a ⬝ᵥ b = c := by rw [dotProduct_single,mul_div_cancel₀ _ hi]
    have he : ψ c * (∑ x : D k r, ψ (a ⬝ᵥ x)) = ∑ x : D k r, ψ (a ⬝ᵥ x) := by
      rw [Finset.mul_sum]
      simpa only [Equiv.coe_addLeft,dotProduct_add,hb,add] using
        Equiv.sum_comp (Equiv.addLeft b) (fun x => ψ (a ⬝ᵥ x))
    exact (mul_eq_zero.mp (show (ψ c - 1) * (∑ x : D k r, ψ (a ⬝ᵥ x)) = 0 by
      rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hc)

lemma projection_eigen [Fintype k] (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (j : Fin n)
    (a : D k j.val) (v : V) : Eigen ψ ρ j a (project ψ ρ j a v) := by
  intro u
  rw [project,map_smul,smul_comm (ψ _)]
  congr 1
  rw [map_sum, Finset.smul_sum]
  let f := fun x : D k j.val => ψ (a ⬝ᵥ u) • (ψ (-(a ⬝ᵥ x)) • ρ (col j x) v)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft u) f)
  apply Finset.sum_congr rfl
  intro x _
  change _ = ψ (a ⬝ᵥ u) • (ψ (-(a ⬝ᵥ (u + x))) • ρ (col j (u+x)) v)
  rw [map_smul, ← act_prod, ← col_add, smul_smul, ← add,dotProduct_add,
    show a ⬝ᵥ u + -(a ⬝ᵥ u + a ⬝ᵥ x) = -(a ⬝ᵥ x) by abel]

lemma projection_keep [Fintype k] (j : Fin n) (a : D k j.val) {v : V} (l : Layer ψ ρ (j.val+1) v) :
    Layer ψ ρ (j.val+1) (project ψ ρ j a v) :=
  Layer.scale (Layer.sum fun x => (l.move (col_rows j x)).scale _) _

lemma project_sum [Fintype k] {ι : Type} [Fintype ι] (j : Fin n) (a : D k j.val) (f : ι → V) :
    project ψ ρ j a (∑ i, f i) = ∑ i, project ψ ρ j a (f i) := by
  unfold project
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma project_single [Fintype k] (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (nt : ∃ x, ψ x ≠ 1)
    (j : Fin n) (a b : D k j.val) [Decidable (a=b)]
    {v : V} (h : Eigen ψ ρ j b v) :
    project ψ ρ j a v = if a = b then v else 0 := by
  classical
  have e (x : D k j.val) :
      ψ (-(a ⬝ᵥ x)) • ρ (col j x) v = ψ ((b-a) ⬝ᵥ x) • v := by
    rw [h,smul_smul,← add,sub_dotProduct,sub_eq_add_neg,add_comm]
  rw [project]
  simp_rw [e]
  rw [← Finset.sum_smul,orth ψ z add nt]
  by_cases d : a = b
  · rw [ite_eq_left d, ite_eq_left (sub_eq_zero.mpr d.symm), inv_smul_smul₀]
    exact_mod_cast Fintype.card_ne_zero
  rw [ite_eq_right d, ite_eq_right (sub_ne_zero.mpr (Ne.symm d)),zero_smul,smul_zero]

lemma all_project [Fintype k] (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (nt : ∃ x, ψ x ≠ 1)
    (j : Fin n) (v : V) : (∑ a, project ψ ρ j a v) = v := by
  classical
  unfold project
  rw [← Finset.smul_sum,Finset.sum_comm]
  have e (x : D k j.val) :
      (∑ a : D k j.val, ψ (-(a ⬝ᵥ x)) • ρ (col j x) v) =
      if x = 0 then (Fintype.card (D k j.val) : ℂ) • v else 0 := by
    rw [← Finset.sum_smul]
    have d (a : D k j.val) : -(a ⬝ᵥ x) = (-x) ⬝ᵥ a := by rw [neg_dotProduct,dotProduct_comm]
    simp_rw [d]
    rw [orth ψ z add nt]
    by_cases h : x = 0
    · simp [h,col_zero]
    · simp [h]
  simp_rw [e]
  rw [Finset.sum_ite_eq' _ _ (fun _ => (Fintype.card (D k j.val) : ℂ) • v),
    ite_eq_left (Finset.mem_univ _),inv_smul_smul₀]
  exact_mod_cast Fintype.card_ne_zero

lemma nz_project [Fintype k] (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (nt : ∃ x, ψ x ≠ 1) (cu : Cusp ρ) (j : Fin n)
    {v : V} (h : Layer ψ ρ (j.val+1) v) [Fintype (NZ k j.val)] :
    (∑ a : NZ k j.val, project ψ ρ j a.val v) = v := by
  have e : project ψ ρ j 0 v = 0 := by
    apply kill_zero z cu j (projection_keep _ _ _ 0 h)
    intro u
    rw [projection_eigen ψ ρ add j 0 v u,zero_dotProduct,z,one_smul]
  refine Eq.trans ?_ (all_project ψ ρ z add nt j v)
  apply Finset.sum_of_injOn (fun a : NZ k j.val => a.val) Subtype.val_injective.injOn
    (fun _ _ => Finset.mem_univ _)
  · intro x _ hx
    have z' : x = 0 := by
      by_contra he
      exact hx ⟨⟨x,he⟩,Finset.mem_univ _,rfl⟩
    rwa [z']
  · exact fun _ _ => rfl

lemma pull (j : Fin n) {a : D k j.val} {g : G k n} (hg : Rows (j.val+1) g)
    (t : tag j g⁻¹ = a) {v : V} (h : Layer ψ ρ j.val v) :
    Layer ψ ρ (j.val+1) (ρ g v) ∧ Eigen ψ ρ j a (ρ g v) := by
  constructor
  · exact Layer.move (fun i e => h i (by omega)) hg
  intro u
  have e : col j u * g = g * col j (trun j g⁻¹ u) := by
    rw [conjugate_col j hg le_rfl, trun_mul j _ hg.inv.par, mul_inv_cancel, trun_one]
  rw [← act_prod, e, act_prod, h j le_rfl, tag_apply, t, map_smul]

lemma push_back (j : Fin n) {a : D k j.val} {g : G k n} (hg : Rows (j.val+1) g)
    (t : tag j g⁻¹ = a) {v : V} (h : Layer ψ ρ (j.val+1) v) (he : Eigen ψ ρ j a v) :
    Layer ψ ρ j.val (ρ g⁻¹ v) := by
  intro i hi u
  by_cases eq : j = i
  · subst i
    have e : col j u * g⁻¹ = g⁻¹ * col j (trun j g u) := by
      rw [conjugate_col j hg.inv le_rfl, trun_mul j _ hg.par, inv_mul_cancel, trun_one]
    rw [← act_prod, e, act_prod, he, ← t, ← tag_apply,
      trun_mul j _ hg.par, inv_mul_cancel, trun_one, map_smul]
  exact h.move hg.inv i (by omega) u

end Fourier

section Direct
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

noncomputable def expansion {ι : Type} [Fintype ι] (ρ : G k n →* (V ≃ₗ[ℂ] V))
    (f : ι → G k n) (w : ι → V) := ∑ a, ρ (f a) (w a)

def Direct {ι : Type} [Fintype ι] (ρ : G k n →* (V ≃ₗ[ℂ] V))
    (f : ι → G k n) (S T : V → Prop) :=
  (∀ w : ι → V, (∀ a, T (w a)) → S (expansion ρ f w)) ∧
    ∀ v, S v → ∃! w : ι → V, (∀ a, T (w a)) ∧ expansion ρ f w = v

def Cosets {ι : Type} (f : ι → G k n) (r : ℕ) :=
  (∀ a, Par r (f a)) ∧ ∀ g, Par r g → ∃! i, Par 0 ((f i)⁻¹ * g)

lemma undo (ρ : G k n →* (V ≃ₗ[ℂ] V)) (g : G k n) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← act_prod, mul_inv_cancel,map_one]
  rfl

lemma layer_direct [Fintype k] {ψ : k → ℂ} {ρ : G k n →* (V ≃ₗ[ℂ] V)}
    (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (nt : ∃ x, ψ x ≠ 1) (cu : Cusp ρ) (j : Fin n) [Fintype (NZ k j.val)]
    (g : NZ k j.val → G k n) (hg : ∀ a, Rows (j.val+1) (g a))
    (t : ∀ a, tag j (g a)⁻¹ = a.val) :
    Direct ρ g (Layer ψ ρ (j.val+1)) (Layer ψ ρ j.val) := by
  classical
  constructor
  · intro w hw
    exact Layer.sum fun a => (pull ψ ρ j (hg a) (t a) (hw a)).1
  intro v hv
  let u := fun a : NZ k j.val => ρ (g a)⁻¹ (project ψ ρ j a.val v)
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro a
    exact push_back ψ ρ j (hg a) (t a) (projection_keep ψ ρ j a.val hv)
      (projection_eigen ψ ρ add j a.val v)
  · unfold expansion u
    simp only [undo]
    exact nz_project ψ ρ z add nt cu j hv
  · rintro w ⟨hw,rfl⟩
    funext a
    have e : project ψ ρ j a.val (expansion ρ g w) = ρ (g a) (w a) := by
      rw [expansion,project_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · rw [project_single ψ ρ z add nt j _ a.val (pull ψ ρ j (hg a) (t a) (hw a)).2,
          ite_eq_left rfl]
      · intro b _ ne
        rw [project_single ψ ρ z add nt j _ b.val (pull ψ ρ j (hg b) (t b) (hw b)).2,
          ite_eq_right (fun h => ne (Subtype.ext h.symm))]
    unfold u
    rw [e,← act_prod,inv_mul_cancel,map_one]
    rfl

variable {ι κ : Type}
variable {ρ : G k n →* (V ≃ₗ[ℂ] V)} {f : ι → G k n} {g : κ → G k n}

lemma expand_prod [Fintype ι] [Fintype κ] (w : ι × κ → V) :
    expansion ρ (fun a : ι × κ => f a.1 * g a.2) w =
      expansion ρ f (fun i => expansion ρ g (fun j => w (i,j))) := by
  unfold expansion
  rw [Fintype.sum_prod_type]
  simp only [act_prod,map_sum]

lemma Direct.compose [Fintype ι] [Fintype κ] {R S T : V → Prop} (a : Direct ρ f R S) (b : Direct ρ g S T) :
    Direct ρ (fun p : ι × κ => f p.1 * g p.2) R T := by
  constructor
  · intro w hw
    rw [expand_prod]
    exact a.1 _ fun i => b.1 _ fun j => hw (i,j)
  intro v hv
  obtain ⟨u,⟨hu,eu⟩,uniq⟩ := a.2 v hv
  have e (i : ι) := b.2 (u i) (hu i)
  choose w hw using fun i => (e i).exists
  refine ⟨fun p => w p.1 p.2,⟨fun p => (hw p.1).1 p.2, ?_⟩,?_⟩
  · rw [expand_prod]
    have h : (fun i => expansion ρ g (fun j => w i j)) = u := funext fun i => (hw i).2
    rw [h,eu]
  · rintro y ⟨hy,ey⟩
    rw [expand_prod] at ey
    have eq := uniq _ ⟨fun i => b.1 _ (fun j => hy (i,j)),ey⟩
    funext p
    rcases p with ⟨i,j⟩
    exact congrFun ((e i).unique ⟨fun t => hy (i,t),congrFun eq i⟩ (hw i)) j

lemma extend_cosets [Fintype k] (j : Fin n)
    (s : NZ k j.val → G k n) (r : ∀ a, Rows (j.val+1) (s a))
    (t : ∀ a, tag j (s a)⁻¹ = a.val)
    (c : Cosets f j.val) : Cosets (fun p : NZ k j.val × ι => s p.1 * f p.2) (j.val+1) := by
  constructor
  · exact fun p => (r p.1).par.mul ((c.1 p.2).up (Nat.le_succ _))
  intro u hu
  let a : NZ k j.val := ⟨tag j u⁻¹,nonzero_tag j hu.inv⟩
  have hp := (next_iff j hu (r a).inv.par).mpr (t a)
  obtain ⟨i,h,hi⟩ := c.2 _ hp
  have e (b : NZ k j.val) (l : ι) :
      (s b * f l)⁻¹ * u = (f l)⁻¹ * ((s b)⁻¹ * u) := by group
  refine ⟨(a,i),?_,?_⟩
  · change Par 0 ((s a * f i)⁻¹ * u)
    rwa [e]
  · rintro ⟨b,l⟩ hl
    change Par 0 ((s b * f l)⁻¹ * u) at hl
    rw [e] at hl
    have hb := (c.1 l).mul (hl.up (Nat.zero_le _))
    rw [mul_inv_cancel_left] at hb
    have eq : b = a := Subtype.ext ((t b).symm.trans ((next_iff j hu (r b).inv.par).mp hb))
    subst b
    exact Prod.ext rfl (hi _ hl)

lemma cosets_injective {r : ℕ} (c : Cosets f r) : Function.Injective f := by
  intro i j h
  have b := c.2 (f j) (c.1 j)
  exact b.unique (by rw [h,inv_mul_cancel]; exact par_one _) (by rw [inv_mul_cancel]; exact par_one _)

lemma Direct.reindex [Fintype ι] [Fintype κ] {S T : V → Prop}
    (d : Direct ρ f S T) (e : ι ≃ κ) (h : ∀ i, g (e i) = f i)
    (v : V) (hv : S v) :
    ∃! w : κ → V, (∀ a, T (w a)) ∧ expansion ρ g w = v := by
  obtain ⟨u,⟨hu,eu⟩,he⟩ := d.2 v hv
  have eq (w : κ → V) : expansion ρ f (w ∘ e) = expansion ρ g w := by
    simpa only [expansion,Function.comp_apply,h] using
      e.sum_comp (fun i => ρ (g i) (w i))
  refine ⟨u ∘ e.symm,⟨fun i => hu _,?_⟩,?_⟩
  · rw [← eq]
    simpa [Function.comp_def] using eu
  · rintro w ⟨hw,ew⟩
    have b := he (w ∘ e) ⟨fun i => hw _,(eq _).trans ew⟩
    funext i
    simpa using congrFun b (e.symm i)

lemma tower [Fintype k] {ψ : k → ℂ}
    (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (nt : ∃ x, ψ x ≠ 1) (cu : Cusp ρ) (r : ℕ) (le : r ≤ n) :
    ∃ (β : Type) (_inst : Fintype β) (u : β → G k n),
      Cosets u r ∧ Fintype.card β = ∏ i : Fin r, (Fintype.card k ^ (i.val+1) - 1) ∧
      Direct ρ u (Layer ψ ρ r) (Space ψ ρ) := by
  classical
  induction r with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,⟨fun _ => par_one _,?_⟩,by simp,?_,?_⟩
    · intro g hg
      exact ⟨(),by simpa,fun i _ => Subsingleton.elim _ _⟩
    · intro w hw
      simpa [expansion] using (layer_zero z add).mpr (hw ())
    · intro v hv
      refine ⟨fun _ => v,⟨fun _ => (layer_zero z add).mp hv, by simp [expansion]⟩,?_⟩
      rintro w ⟨_,e⟩
      funext a
      cases a
      simpa [expansion] using e
  | succ r ih =>
    obtain ⟨β,inst,f,c,b,d⟩ := ih (by omega)
    let j : Fin n := ⟨r,le⟩
    choose g hg ht using tag_rep (k := k) j
    have count : Fintype.card (NZ k j.val) = Fintype.card k ^ (j.val+1) - 1 := by
      unfold NZ
      rw [Fintype.card_subtype_compl (fun x : D k j.val => x = 0)]
      simp [D,J]
    refine ⟨NZ k j.val × β,inferInstance,_,extend_cosets j g hg ht c,?_,
      (layer_direct z add nt cu j g hg ht).compose d⟩
    rw [Fintype.card_prod, count, b, Fin.prod_univ_castSucc, mul_comm]
    rfl

lemma final_data [Fintype k] [Nontrivial V] {ψ : k → ℂ}
    (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (nt : ∃ x, ψ x ≠ 1) (cu : Cusp ρ) :
    (∃ v, Space ψ ρ v ∧ v ≠ 0) ∧
      ∃ S : Finset (G k n), (∀ g ∈ S, Par n g) ∧
        (∀ g, Par n g → ∃! s : G k n, s ∈ S ∧ Par 0 (s⁻¹*g)) ∧
        S.card = ∏ i : Fin n, (Fintype.card k ^ (i.val+1) - 1) ∧
        ∀ v : V, ∃! w : S → V, (∀ s, Space ψ ρ (w s)) ∧
          (∑ s : S, ρ s.val (w s)) = v := by
  classical
  obtain ⟨β,inst,f,c,b,d⟩ := tower z add nt cu n le_rfl
  have tr (v : V) : Layer ψ ρ n v := fun i h => (not_le.mpr i.isLt h).elim
  have inj := cosets_injective c
  let S := Finset.univ.image f
  have eq (x : G k n) : x ∈ S ↔ ∃ a, f a = x := by simp [S]
  constructor
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨w,⟨hw,e⟩,_⟩ := d.2 v (tr v)
    by_contra! h
    have u (i : β) := h _ (hw i)
    exact hv (by rw [← e]; simp [expansion,u])
  refine ⟨S,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := (eq _).mp hx
    exact c.1 a
  · intro x hx
    obtain ⟨i,hi,ui⟩ := c.2 x hx
    refine ⟨f i,⟨(eq _).mpr ⟨i,rfl⟩,hi⟩,?_⟩
    rintro y ⟨hy,ey⟩
    obtain ⟨l,rfl⟩ := (eq _).mp hy
    exact congrArg f (ui _ ey)
  · exact (Finset.card_image_of_injective _ inj).trans (Finset.card_univ.trans b)
  · intro v
    let F : β → ↥S := fun i => ⟨f i,(eq _).mpr ⟨i,rfl⟩⟩
    have bij : Function.Bijective F := by
      refine ⟨fun _ _ e => inj (congrArg Subtype.val e),?_⟩
      intro y
      obtain ⟨i,hi⟩ := (eq y).mp y.property
      exact ⟨i,Subtype.ext hi⟩
    exact d.reindex (g := fun a : ↥S => a.val) (Equiv.ofBijective F bij) (fun _ => rfl) v (tr v)

end Direct

end U05Whittaker

open U05Whittaker

theorem Conjectures.Liuxiv.MirabolicWhittakerDecomposition : (∀ (k : Type) [Field k] [Fintype k] (n : ℕ)
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V],
    let I := Fin (n+1)
    let G := Matrix.GeneralLinearGroup I k
    let U := fun g : G => ∀ i j, j ≤ i → g.val i j = if i = j then 1 else 0
    let P := fun g : G => ∀ j, g.val (Fin.last n) j = if j = Fin.last n then 1 else 0
    let rad := fun (r : ℕ) (g : G) => ∀ i j : I,
      (r ≤ i.val ∨ j.val < r) → g.val i j = if i = j then 1 else 0
    ∀ (ψ : k → ℂ) (ρ : G →* (V ≃ₗ[ℂ] V)), ψ 0 = 1 →
      (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
      (∀ r : ℕ, 0 < r → r ≤ n → ∀ v : V, (∀ g, rad r g → ρ g v = v) → v = 0) →
      let W := fun v : V => ∀ g, U g →
        ρ g v = ψ (∑ i : Fin n, g.val i.castSucc i.succ) • v
      (∃ v, W v ∧ v ≠ 0) ∧
      ∃ S : Finset G, (∀ g ∈ S, P g) ∧
        (∀ g, P g → ∃! s : G, s ∈ S ∧ U (s⁻¹ * g)) ∧
        S.card = ∏ i : Fin n, (Fintype.card k ^ (i.val+1) - 1) ∧
        ∀ v : V, ∃! w : S → V, (∀ s, W (w s)) ∧
          (∑ s : S, ρ s.val (w s)) = v) := by
  intro k _ _ n V _ _ _ _ I G U P rad ψ ρ z add nt h W
  have cu : Cusp ρ := by
    intro r hr le v hv
    apply h r hr le v
    intro g hg
    apply hv g
    intro i j e
    rw [Matrix.one_apply]
    exact hg i j e
  have eu : U = Par (k := k) (n := n) 0 := by
    funext g
    apply propext
    constructor
    · intro a i j _ hj
      rw [Matrix.one_apply]
      exact a i j hj
    · intro a i j hj
      rw [← Matrix.one_apply]
      exact a i j (Nat.zero_le _) hj
  have ep : P = Par (k := k) (n := n) n := by
    funext g
    apply propext
    constructor
    · intro a i j hi _
      have e : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      rw [a,Matrix.one_apply]
      simp only [eq_comm]
    · intro a j
      rw [a (Fin.last n) j le_rfl (Fin.le_last j),Matrix.one_apply]
      simp only [eq_comm]
  have ew : W = Space ψ ρ := by
    unfold W
    rw [eu]
    rfl
  rw [ew,ep,eu]
  exact final_data z add nt cu
