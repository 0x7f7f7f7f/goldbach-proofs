import Mathlib

namespace U05Mirror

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
    ∃ g : G k n, Rows (j.val+1) g ∧
      (∀ i l : J n, j.val+1 ≤ l.val → g.val i l = (1 : Mat k n) i l) ∧ tag j g⁻¹ = a.val := by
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
  have hh (i l : J n) (hl : j.val+1 ≤ l.val) : (p⁻¹).val i l = (1 : Mat k n) i l := by
    have hp (x : J n) : p.val x l = (1 : Mat k n) x l := by
      change (1 + vecMulVec u b) x l = _
      have ne : l ≠ j.castSucc := by intro e; rw [e] at hl; simp at hl
      rw [Matrix.add_apply, Matrix.vecMulVec_apply, show b l = 0 by
        rw [show b = pad j a.val - Pi.single j.castSucc 1 from rfl, Pi.sub_apply, pad_eq _ _ hl,
          Pi.single_eq_of_ne ne, sub_zero], mul_zero, add_zero]
    have he := congrArg (fun z : Mat k n => z i l) (Units.inv_mul p)
    simpa [Matrix.mul_apply,hp,Matrix.one_apply] using he
  refine ⟨p⁻¹,h.inv,hh,?_⟩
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

lemma undo (ρ : G k n →* (V ≃ₗ[ℂ] V)) (g : G k n) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← act_prod, mul_inv_cancel,map_one]
  rfl


end Direct

section Reduction
variable {k : Type} [Field k] {n : ℕ}

def elementary {i j : J n} (h : i < j) (c : k) : G k n :=
  Matrix.GeneralLinearGroup.transvection i j h.ne c

lemma elemPar {i j : J n} (h : i < j) (c : k) : Par 0 (elementary h c) := by
  intro a b _ e
  have ha : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl,rfl⟩
    exact h.not_ge e
  simp [elementary, Matrix.transvection, ha]

def Mon (g : G k n) (p : Equiv.Perm (J n)) :=
  ∀ i j, g.val i j ≠ 0 ↔ j = p i

noncomputable def suppKey [DecidableEq k] (g : G k n) : Lex (J n → Lex (J n → ℕ)) :=
  toLex fun j => toLex fun i => if g.val i j = 0 then 0 else 1

lemma keyLt [DecidableEq k] {g h : G k n} {i j : J n}
    (a : ∀ l, l < j → ∀ t, h.val t l = g.val t l)
    (b : ∀ t, t < i → h.val t j = g.val t j)
    (c : h.val i j = 0) (d : g.val i j ≠ 0) : suppKey h < suppKey g := by
  refine ⟨j, ?_, i, ?_, ?_⟩
  · intro l hl
    change toLex (fun t => if h.val t l = 0 then (0:ℕ) else 1) =
      toLex (fun t => if g.val t l = 0 then (0:ℕ) else 1)
    simp only [a l hl]
  · intro t ht
    change (if h.val t j = 0 then (0:ℕ) else 1) = (if g.val t j = 0 then (0:ℕ) else 1)
    rw [b t ht]
  · change (if h.val i j = 0 then (0:ℕ) else 1) < (if g.val i j = 0 then (0:ℕ) else 1)
    simp [c,d]

lemma firstPivot [DecidableEq k] (g : G k n) (i : J n) :
    ∃ j, g.val i j ≠ 0 ∧ ∀ l, l < j → g.val i l = 0 := by
  have hex : ∃ j, g.val i j ≠ 0 := by
    by_contra! h
    have he := congrArg (fun M : Mat k n => M i i) (Units.mul_inv g)
    simp [Matrix.mul_apply,h] at he
  let s := Finset.univ.filter (fun j => g.val i j ≠ 0)
  have hn : s.Nonempty := by simpa [s,Finset.Nonempty] using hex
  refine ⟨s.min' hn,(Finset.mem_filter.mp (s.min'_mem hn)).2,?_⟩
  intro l hl
  by_contra e
  exact hl.not_ge (s.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

lemma minimalMon [DecidableEq k] (g : G k n)
    (left : ∀ u, Par 0 u → suppKey g ≤ suppKey (u * g))
    (right : ∀ u, Par 0 u → suppKey g ≤ suppKey (g * u)) :
    ∃ p, Mon g p := by
  choose p hp hzero using firstPivot g
  have above (i a : J n) (h : a < i) : g.val a (p i) = 0 := by
    by_contra e
    let c := -g.val a (p i) / g.val i (p i)
    refine (left _ (elemPar h c)).not_gt (keyLt ?_ ?_ ?_ e)
    · intro l hl t
      rcases eq_or_ne t a with rfl|ne
      · simp [elementary,hzero i l hl]
      · simp [elementary,ne]
    · intro t ht
      simp [elementary,ht.ne]
    · simp [elementary,c,div_mul_cancel₀ _ (hp i)]
  have inj : Function.Injective p := by
    intro i j h
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (hp i (h.symm ▸ above j i hij))
    · exact hij
    · exact False.elim (hp j (h ▸ above i j hij))
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j
  change g.val i j ≠ 0 ↔ j = p i
  refine ⟨fun e => ?_,by rintro rfl; exact hp i⟩
  rcases lt_trichotomy j (p i) with hj|hj|hj
  · exact False.elim (e (hzero i j hj))
  · exact hj
  let c := -g.val i j / g.val i (p i)
  exfalso
  refine (right _ (elemPar hj c)).not_gt (keyLt ?_ ?_ ?_ e)
  · intro l hl t
    simp [elementary,hl.ne]
  · intro t ht
    simp [elementary,above i t ht]
  · simp [elementary,c,div_mul_cancel₀ _ (hp i)]

lemma reduceMon [DecidableEq k] [Fintype k] (g : G k n) :
    ∃ a b : G k n, Par 0 a ∧ Par 0 b ∧ ∃ p, Mon (a*g*b) p := by
  classical
  let s := Finset.univ.filter (fun z : G k n × G k n => Par 0 z.1 ∧ Par 0 z.2)
  have hn : s.Nonempty :=
    ⟨(1,1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,par_one _,par_one _⟩⟩
  obtain ⟨⟨a,b⟩,hab,e⟩ := s.exists_min_image (fun z => suppKey (z.1*g*z.2)) hn
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hab).2
  refine ⟨a,b,ha,hb,minimalMon _ ?_ ?_⟩
  · intro u hu
    simpa only [mul_assoc] using e (u*a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.mul ha,hb⟩)
  · intro u hu
    simpa only [mul_assoc] using e (a,b*u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb.mul hu⟩)

omit [Field k] in
lemma descend (f : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → k)
    (step : ∀ i j : Fin (n+1), i.val+1 = j.val → f j < f i →
      (f j).val+1 = (f i).val ∧ w i = w j) (d : ℕ)
    (i j : Fin (n+1)) (dist : j.val ≤ i.val + d) (lt : i < j) (down : f j < f i) :
    ∀ t, i ≤ t → t ≤ j → (f t).val + t.val = (f i).val + i.val ∧ w i = w t := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    let a : Fin (n+1) := ⟨i.val+1, by omega⟩
    have va : a.val = i.val+1 := rfl
    have ha : f a < f i := by
      by_contra! h
      have hne : f a ≠ f i := f.injective.ne (by omega)
      have hj : a < j := by
        have : a ≠ j := by intro eq; rw [eq] at h; omega
        omega
      have e := ih a (by omega) hj (by omega)
      have eb := (e j hj.le le_rfl).1
      let t : Fin (n+1) := ⟨(f a).val + a.val - (f i).val, by omega⟩
      have vt : t.val = (f a).val + a.val - (f i).val := rfl
      have et := (e t (by omega) (by omega)).1
      have ht := f.injective (show f t = f i from Fin.ext (by omega))
      omega
    obtain ⟨eq,eqw⟩ := step i a rfl ha
    intro t hit htj
    rcases eq_or_ne i t with rfl|ne
    · exact ⟨rfl,rfl⟩
    rcases eq_or_ne a j with adj|ne'
    · have et : t = a := by omega
      subst t
      exact ⟨by omega,eqw⟩
    have nd : f a ≠ f j := f.injective.ne ne'
    obtain ⟨e,v⟩ := ih a (by omega) (by omega) (by omega) t (by omega) htj
    exact ⟨by omega,eqw.trans v⟩

omit [Field k] in
lemma band (f : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → k)
    (step : ∀ i j : Fin (n+1), i.val+1 = j.val → f j < f i →
      (f j).val+1 = (f i).val ∧ w i = w j) (i : Fin (n+1)) :
    f (f i) = i ∧ w i = w (f i) := by
  rcases lt_trichotomy i (f i) with h|h|h
  · obtain ⟨j,hj,hv⟩ : ∃ j, i ≤ j ∧ f j ≤ i := by
      by_contra! he
      let g : {j // i ≤ j} → {j // i ≤ j} := fun j => ⟨f j.val,(he j.val j.property).le⟩
      have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))
      obtain ⟨j,ej⟩ := (Finite.injective_iff_surjective.mp inj) ⟨i,le_rfl⟩
      exact (he j.val j.property).ne (congrArg Subtype.val ej).symm
    have hij : i < j := lt_of_le_of_ne hj (by intro e; subst j; omega)
    have e := descend f w step (n+1) i j (by omega) hij (by omega)
    have eb := (e j hj le_rfl).1
    obtain ⟨a,b⟩ := e (f i) h.le (by omega)
    exact ⟨Fin.ext (by omega),b⟩
  · rw [← h]
    exact ⟨h.symm,rfl⟩
  · obtain ⟨j,hj,hv⟩ : ∃ j, j ≤ i ∧ i ≤ f j := by
      by_contra! he
      let g : {j // j ≤ i} → {j // j ≤ i} := fun j => ⟨f j.val,(he j.val j.property).le⟩
      have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))
      obtain ⟨j,ej⟩ := (Finite.injective_iff_surjective.mp inj) ⟨i,le_rfl⟩
      exact (he j.val j.property).ne (congrArg Subtype.val ej)
    have hji : j < i := lt_of_le_of_ne hj (by intro e; subst j; omega)
    have e := descend f w step (n+1) j i (by omega) hji (by omega)
    obtain ⟨eb,wb⟩ := e i hj le_rfl
    obtain ⟨a,b⟩ := e (f i) (by omega) h.le
    exact ⟨Fin.ext (by omega),wb.symm.trans b⟩

def back (g : Mat k n) : Mat k n :=
  Matrix.of fun i j => g j.rev i.rev

lemma back_prod (g h : Mat k n) : back (g*h) = back h * back g := by
  ext i j
  simp only [back, Matrix.of_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro x
  change _ = h x.rev.rev i.rev * g j.rev x.rev.rev
  rw [Fin.rev_rev,mul_comm]

lemma back_one : back (1 : Mat k n) = 1 := by
  ext i j
  simp [back,Matrix.one_apply,Fin.rev_injective.eq_iff,eq_comm]

def mirror (g : G k n) : G k n where
  val := back g.val
  inv := back (g⁻¹).val
  val_inv := by rw [← back_prod, Units.inv_mul,back_one]
  inv_val := by rw [← back_prod, Units.mul_inv,back_one]

lemma mirror_entry (g : G k n) (i j : J n) :
    (mirror g).val i j = g.val j.rev i.rev := rfl

lemma mirror_mul (g h : G k n) : mirror (g*h) = mirror h * mirror g :=
  Units.ext (back_prod _ _)

lemma twice (g : G k n) : mirror (mirror g) = g := by
  apply Units.ext
  ext i j
  rw [mirror_entry,mirror_entry,Fin.rev_rev,Fin.rev_rev]

lemma mirror_par {g : G k n} (h : Par 0 g) : Par 0 (mirror g) := by
  intro i j _ e
  rw [mirror_entry,h _ _ (Nat.zero_le _) (Fin.rev_le_rev.mpr e)]
  exact congrArg (fun M : Mat k n => M i j) back_one

def chi (ψ : k → ℂ) (g : G k n) : ℂ := ψ (∑ i : Fin n, g.val i.castSucc i.succ)

lemma chiBack (ψ : k → ℂ) (g : G k n) : chi ψ (mirror g) = chi ψ g := by
  unfold chi
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  rw [mirror_entry,Fin.rev_succ,Fin.rev_castSucc]
  rfl

lemma chiElem (ψ : k → ℂ) {i j : J n} (h : i < j) (a : k) :
    chi ψ (elementary h a) = ψ (if i.val + 1 = j.val then a else 0) := by
  unfold chi
  congr 1
  have hh : i.val < j.val := h
  let u : Fin n := ⟨i.val,by omega⟩
  rw [Finset.sum_eq_single u]
  · change Matrix.transvection i j a u.castSucc u.succ = _
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne,
      zero_add,Matrix.single_apply]
    have hu : u.castSucc = i := rfl
    have e : j = u.succ ↔ i.val+1 = j.val := ⟨fun e => (congrArg Fin.val e).symm,
      fun e => Fin.ext e.symm⟩
    simp only [e,hu,true_and]
  · intro x _ hx
    have he : i ≠ x.castSucc := fun e => hx (Fin.ext (congrArg (fun i : J n => i.val) e.symm))
    change Matrix.transvection i j a x.castSucc x.succ = _
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne]
    simp [he]
  · simp

lemma slide {g : G k n} {p : Equiv.Perm (J n)} (hm : Mon g p)
    {i j : J n} (h : i < j) (l : p i < p j) (a : k) :
    elementary h (a * g.val i (p i)) * g = g * elementary l (a * g.val j (p j)) := by
  apply Units.ext
  ext x y
  change (Matrix.transvection i j (a * g.val i (p i)) * g.val) x y =
    (g.val * Matrix.transvection (p i) (p j) (a * g.val j (p j))) x y
  rcases eq_or_ne x i with rfl|e
  · rw [Matrix.transvection_mul_apply_same]
    rcases eq_or_ne y (p j) with rfl|d
    · rw [Matrix.mul_transvection_apply_same]
      ring
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ d,not_ne_iff.mp (mt (hm j y).mp d),mul_zero,add_zero]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ e]
    rcases eq_or_ne y (p j) with rfl|d
    · rw [Matrix.mul_transvection_apply_same,not_ne_iff.mp (mt (hm x (p i)).mp (p.injective.ne e.symm)),
        mul_zero,add_zero]
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ d]

lemma separate (ψ : k → ℂ) (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ x, ψ x ≠ 1) {a b : k} (he : ∀ t, ψ (t*a) = ψ (t*b)) : a = b := by
  by_contra ne
  obtain ⟨x,hx⟩ := nt
  let t := x / (a - b)
  have e : t*a = x+t*b := by
    rw [← sub_eq_iff_eq_add, ← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have h : ψ (t*b) ≠ 0 := by
    intro h
    have u := add (t*b) (-(t*b))
    simp [z,h] at u
  have v := he t
  rw [e,add] at v
  exact hx ((mul_eq_right₀ h).mp v)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ψ : k → ℂ} {F : G k n → V}

def Bi (ψ : k → ℂ) (F : G k n → V) :=
  ∀ u, Par 0 u → ∀ g, F (u*g) = chi ψ u • F g ∧ F (g*u) = chi ψ u • F g

lemma active (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)
    (bi : Bi ψ F) {g : G k n} {p : Equiv.Perm (J n)} (hm : Mon g p)
    (nz : F g ≠ 0) : mirror g = g := by
  let f := p.trans Fin.revPerm
  let w := fun i => g.val i (p i)
  have hf (i : J n) : f i = (p i).rev := rfl
  have st (i j : J n) (ij : i.val + 1 = j.val) (h : f j < f i) :
      (f j).val + 1 = (f i).val ∧ w i = w j := by
    have h1 : i < j := Fin.lt_def.mpr (by omega)
    have h2 : p i < p j := Fin.rev_lt_rev.mp h
    have e (a : k) : ψ (a * w i) = ψ (a * (if (p i).val+1 = (p j).val then w j else 0)) := by
      have e1 := (bi _ (elemPar h1 (a * w i)) g).1
      have e2 := (bi _ (elemPar h2 (a * w j)) g).2
      have he : elementary h1 (a*w i) * g = g * elementary h2 (a*w j) := slide hm h1 h2 a
      rw [he,e2,chiElem,chiElem,ite_eq_left ij] at e1
      apply smul_left_injective ℂ nz
      rw [mul_ite,mul_zero]
      exact e1.symm
    have eq := separate ψ z add nt e
    split at eq
    · next q =>
      refine ⟨?_,eq⟩
      simp only [hf,Fin.val_rev]
      omega
    · exact False.elim (((hm i _).mpr rfl) eq)
  have b := band f w st
  apply Units.ext
  ext i j
  rw [mirror_entry]
  rcases eq_or_ne j (p i) with rfl|ne
  · have a := (b i).2.symm
    have d : p (f i) = i.rev :=
      Fin.rev_injective ((b i).1.trans (Fin.rev_rev i).symm)
    unfold w at a
    rw [d,hf] at a
    exact a
  · have bad : i.rev ≠ p j.rev := by
      intro he
      have h : f j.rev = i := by rw [hf, ← he,Fin.rev_rev]
      have hj := (b j.rev).1
      rw [h,hf] at hj
      exact ne (Fin.rev_injective hj.symm)
    rw [not_ne_iff.mp (mt (hm j.rev i.rev).mp bad),not_ne_iff.mp (mt (hm i j).mp ne)]

lemma biMirror [Fintype k] [DecidableEq k] (z : ψ 0 = 1)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)
    (bi : Bi ψ F) (g : G k n) : F (mirror g) = F g := by
  have rev : Bi ψ (fun x => F (mirror x)) := by
    intro u hu x
    simp only [mirror_mul]
    rw [(bi _ (mirror_par hu) _).2,(bi _ (mirror_par hu) _).1,chiBack]
    exact ⟨rfl,rfl⟩
  obtain ⟨a,b,ha,hb,p,hm⟩ := reduceMon g
  let m := a*g*b
  have eq : F (mirror m) = F m := by
    by_cases he : F m = 0
    · by_cases h : F (mirror m) = 0
      · exact h.trans he.symm
      rw [active z add nt rev hm h]
    rw [active z add nt bi hm he]
  have em : g = a⁻¹*m*b⁻¹ := by simp [m,mul_assoc]
  rw [em]
  have er := (rev _ hb.inv (a⁻¹*m)).2
  have el := (rev _ ha.inv m).1
  exact er.trans ((congrArg (fun x => chi ψ b⁻¹ • x)
    (el.trans ((congrArg (fun x => chi ψ a⁻¹ • x) eq).trans (bi _ ha.inv m).1.symm))).trans
      (bi _ hb.inv _).2.symm)

end Reduction

section Averages
variable {k : Type} [Field k] {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Tail (r : ℕ) (g : G k n) :=
  ∀ i j : J n, j.val < r+1 ∨ j ≤ i → g.val i j = (1 : Mat k n) i j

lemma Tail.par {g : G k n} {r : ℕ} (h : Tail r g) : Par 0 g :=
  fun i j _ hj => h i j (.inr hj)

lemma tail_zero {g : G k n} : Tail 0 g ↔ Par 0 g := by
  refine ⟨fun a => a.par,fun h i j e => h i j (Nat.zero_le _) ?_⟩
  rcases e with e|e
  · exact Fin.le_def.mpr (by omega)
  exact e

lemma tailOne (r : ℕ) : Tail r (1 : G k n) := fun _ _ _ => rfl

lemma Tail.low {g : G k n} {r t : ℕ} (h : Tail r g) (e : t ≤ r) : Tail t g :=
  fun i j a => h i j (a.imp_left (fun x => by omega))

lemma Tail.mul {g h : G k n} {r : ℕ} (a : Tail r g) (b : Tail r h) : Tail r (g*h) := by
  rintro i j (e|e)
  · have v (x : J n) : h.val x j = (1 : Mat k n) x j := b _ _ (.inl e)
    rw [Units.val_mul,Matrix.mul_apply]
    simp only [v, ← Matrix.mul_apply, Matrix.mul_one]
    exact a _ _ (.inl e)
  exact (a.par.mul b.par) _ _ (Nat.zero_le _) e

lemma chiProd {ψ : k → ℂ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {g h : G k n} (a : Par 0 g) (b : Par 0 h) : chi ψ (g*h) = chi ψ g * chi ψ h := by
  unfold chi
  rw [← add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul,Matrix.mul_apply, ← Finset.sum_subset
    (Finset.subset_univ ({i.castSucc,i.succ} : Finset (J n))) ?_]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne, a _ _ (Nat.zero_le _) le_rfl,
      b _ _ (Nat.zero_le _) le_rfl,Matrix.one_apply_eq,Matrix.one_apply_eq,one_mul,mul_one,add_comm]
  · intro t _ nt
    simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at nt
    rcases lt_or_gt_of_ne nt.1 with h1|h1
    · rw [a _ _ (Nat.zero_le _) h1.le, Matrix.one_apply_ne h1.ne',zero_mul]
    · have le : i.succ ≤ t := h1
      rw [b _ _ (Nat.zero_le _) le, Matrix.one_apply_ne nt.2,mul_zero]

lemma chiNZ {ψ : k → ℂ} (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (g : G k n) : chi ψ g ≠ 0 := by
  have ne (x : k) : ψ x ≠ 0 := by
    intro h
    have e := add x (-x)
    simp [h,z] at e
  exact ne _

variable [Fintype k]

lemma Tail.inv {g : G k n} {r : ℕ} (h : Tail r g) : Tail r g⁻¹ := by
  have aux (a : ℕ) : Tail r (g ^ a) := by
    induction a with
    | zero => rw [pow_zero]; exact tailOne _
    | succ a ih => rw [pow_succ]; exact ih.mul h
  have e : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_right_cancel (b := g)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  exact e.symm ▸ aux _

variable [DecidableEq k]

noncomputable def pool (k : Type) [Field k] [Fintype k] [DecidableEq k] (n r : ℕ) :=
  @Finset.filter (G k n) (Tail r) (fun _ => Classical.propDecidable _) Finset.univ

lemma memPool {r : ℕ} {g : G k n} : g ∈ pool k n r ↔ Tail r g := by simp [pool]

noncomputable def q (ψ : k → ℂ) (ρ : G k n →* (V ≃ₗ[ℂ] V)) (r : ℕ) :
    V →ₗ[ℂ] V where
  toFun v := ((pool k n r).card : ℂ)⁻¹ • ∑ g ∈ pool k n r, (chi ψ g)⁻¹ • ρ g v
  map_add' v w := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    rw [smul_comm c, Finset.smul_sum (r := c)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm (chi ψ i)⁻¹ c (ρ i v)

variable {ψ : k → ℂ} (ρ : G k n →* (V ≃ₗ[ℂ] V))

lemma qLeft (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {r : ℕ} {g : G k n} (h : Tail r g) (v : V) :
    ρ g (q ψ ρ r v) = chi ψ g • q ψ ρ r v := by
  simp only [q, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  rw [smul_comm (chi ψ g),Finset.smul_sum (r := chi ψ g)]
  congr 1
  refine Finset.sum_equiv (Equiv.mulLeft g) ?_ ?_
  · intro u
    simp only [memPool, Equiv.coe_mulLeft]
    exact ⟨h.mul,fun e => by simpa using h.inv.mul e⟩
  intro u hu
  change _ = chi ψ g • ((chi ψ (g*u))⁻¹ • ρ (g*u) v)
  rw [chiProd add h.par (memPool.mp hu).par, act_prod, smul_smul,
    mul_inv,← mul_assoc,mul_inv_cancel₀ (chiNZ z add _),one_mul]

lemma qRight (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {r : ℕ} {g : G k n} (h : Tail r g) (v : V) :
    q ψ ρ r (ρ g v) = chi ψ g • q ψ ρ r v := by
  simp only [q, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_comm (chi ψ g),Finset.smul_sum (r := chi ψ g)]
  congr 1
  refine Finset.sum_equiv (Equiv.mulRight g) ?_ ?_
  · intro u
    simp only [memPool, Equiv.coe_mulRight]
    exact ⟨fun e => e.mul h,fun e => by simpa using e.mul h.inv⟩
  intro u hu
  change _ = chi ψ g • ((chi ψ (u*g))⁻¹ • ρ (u*g) v)
  rw [chiProd add (memPool.mp hu).par h.par, act_prod, smul_smul,
    mul_comm (chi ψ u), mul_inv,← mul_assoc,mul_inv_cancel₀ (chiNZ z add _),one_mul]

lemma qKeep (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {r : ℕ} (v : V) (h : ∀ g, Tail r g → ρ g v = chi ψ g • v) :
    q ψ ρ r v = v := by
  have hn : (pool k n r).Nonempty := ⟨1,memPool.mpr (tailOne _)⟩
  simp only [q,LinearMap.coe_mk,AddHom.coe_mk]
  have e : (∑ g ∈ pool k n r, (chi ψ g)⁻¹ • ρ g v) = ∑ _g ∈ pool k n r, v := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [h _ (memPool.mp hg),inv_smul_smul₀ (chiNZ z add _)]
  rw [e, Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact_mod_cast hn.card_pos.ne'

lemma qBi (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    {v : V} (hv : q ψ ρ 0 v = v) :
    Bi ψ (fun g => q ψ ρ 0 (ρ g v)) := by
  intro u hu g
  have e : ρ u v = chi ψ u • v := by
    simpa only [hv] using qLeft ρ z add (tail_zero.mpr hu) v
  simp only [act_prod, e, map_smul, qRight ρ z add (tail_zero.mpr hu)]
  trivial

lemma qComm (z : ψ 0 = 1) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ x, ψ x ≠ 1)
    {v : V} (hv : q ψ ρ 0 v = v) (g h : G k n) :
    q ψ ρ 0 (ρ g (q ψ ρ 0 (ρ h v))) = q ψ ρ 0 (ρ h (q ψ ρ 0 (ρ g v))) := by
  have s : ∀ {v : V}, q ψ ρ 0 v = v → ∀ a, q ψ ρ 0 (ρ (mirror a) v) = q ψ ρ 0 (ρ a v) :=
    fun h => biMirror z add nt (qBi ρ z add h)
  have t (u : V) : q ψ ρ 0 (q ψ ρ 0 u) = q ψ ρ 0 u :=
    qKeep ρ z add _ (fun _ a => qLeft ρ z add a _)
  have step (a b : G k n) :
      q ψ ρ 0 (ρ a (q ψ ρ 0 (ρ b v))) =
        ((pool k n 0).card : ℂ)⁻¹ • ∑ u ∈ pool k n 0,
          (chi ψ u)⁻¹ • q ψ ρ 0 (ρ (a*u*b) v) := by
    rw [show q ψ ρ 0 (ρ b v) =
      ((pool k n 0).card : ℂ)⁻¹ • ∑ u ∈ pool k n 0, (chi ψ u)⁻¹ • ρ u (ρ b v) from rfl]
    simp only [map_smul, map_sum, act_prod]
  rw [← s (t (ρ g v)) h, ← s hv g,step,step]
  congr 1
  let e : Equiv.Perm (G k n) := ⟨mirror,mirror,twice,twice⟩
  refine Finset.sum_equiv e ?_ ?_
  · intro u
    rw [memPool,memPool,tail_zero,tail_zero]
    exact ⟨fun a => mirror_par a,fun a => by simpa only [e,Equiv.coe_fn_mk,twice] using mirror_par a⟩
  intro u _
  change _ = (chi ψ (mirror u))⁻¹ • q ψ ρ 0 (ρ (mirror h * mirror u * mirror g) v)
  rw [chiBack,← mirror_mul, ← mirror_mul, s hv,mul_assoc]

end Averages

section Irreducible
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ρ : G k n →* (V ≃ₗ[ℂ] V))

def Irr := ∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

lemma orbit (hi : Irr ρ) {v : V} (hv : v ≠ 0) (W : Submodule ℂ V)
    (hw : ∀ g, ρ g v ∈ W) (x : V) : x ∈ W := by
  let T := ⨅ g, W.comap (ρ g).toLinearMap
  have mem (y : V) : y ∈ T ↔ ∀ g, ρ g y ∈ W := by
    simp [T, Submodule.mem_iInf]
  have inv : ∀ g y, y ∈ T → ρ g y ∈ T := by
    intro g y hy
    rw [mem] at hy ⊢
    intro h
    rw [← act_prod]
    exact hy _
  rcases hi T inv with e|e
  · have h : v ∈ T := (mem _).mpr hw
    rw [e, Submodule.mem_bot] at h
    exact (hv h).elim
  · have a : x ∈ T := by rw [e]; trivial
    simpa using (mem _).mp a 1

lemma scalarComp [FiniteDimensional ℂ V] (hi : Irr ρ) (P : Module.End ℂ V)
    (idp : ∀ x, P (P x) = P x)
    (comm : ∀ v, P v = v → ∀ g h, P (ρ g (P (ρ h v))) = P (ρ h (P (ρ g v))))
    {x : V} (hx : P x ≠ 0) (g : G k n) :
    ∃ c : ℂ, ∀ v, P (ρ g (P v)) = c • P v := by
  let T := LinearMap.range P
  let _ : Nontrivial T :=
    ⟨⟨⟨P x,x,rfl⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩
  let f : Module.End ℂ T := P.rangeRestrict.comp ((ρ g).toLinearMap.comp T.subtype)
  obtain ⟨c,e⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v,hv⟩ := e.exists_hasEigenvector
  have hne : v.val ≠ 0 := fun he => hv.2 (Subtype.ext he)
  have fix : P v.val = v.val := by
    obtain ⟨y,hy⟩ := v.property
    rw [← hy,idp]
  have eig : P (ρ g v.val) = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  let W := LinearMap.ker ((P.comp ((ρ g).toLinearMap.comp P)) - c • P)
  have mem (w : V) : w ∈ W ↔ P (ρ g (P w)) = c • P w := by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  refine ⟨c,fun w => (mem w).mp (orbit ρ hi hne W ?_ w)⟩
  intro h
  rw [mem,comm _ fix,eig,map_smul,map_smul]

lemma rankAtMost [FiniteDimensional ℂ V] (hi : Irr ρ) (P : Module.End ℂ V)
    (idp : ∀ x, P (P x) = P x)
    (comm : ∀ v, P v = v → ∀ g h, P (ρ g (P (ρ h v))) = P (ρ h (P (ρ g v))))
    (v w : V) (hv : P v ≠ 0) : ∃ z : ℂ, P w = z • P v := by
  let U := Submodule.span ℂ ({P v} : Set V)
  have h : ∀ g, ρ g (P v) ∈ U.comap P := by
    intro g
    obtain ⟨c,e⟩ := scalarComp ρ hi P idp comm hv g
    exact Submodule.mem_span_singleton.mpr ⟨c,(e v).symm⟩
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp
    (show P w ∈ U from orbit ρ hi hv (U.comap P) h w)
  exact ⟨c,e.symm⟩

end Irreducible

section Layers
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

lemma colTail (j : Fin n) (u : D k j.val) : Tail j.val (col j u) := by
  rintro i l (h|h)
  · have e : l ≠ j.succ := by intro e; subst l; simp at h
    rw [col_val,Matrix.add_apply,vecMulVec_apply,Pi.single_eq_of_ne e,mul_zero,add_zero]
  exact col_par j u i l (Nat.zero_le _) h

lemma tailConj {r : ℕ} {g u : G k n} (hg : Rows r g) (hu : Tail r u) (ψ : k → ℂ) :
    Tail r (g⁻¹*u*g) ∧ chi ψ (g⁻¹*u*g) = chi ψ u := by
  have eq (i j : J n) : (u*g).val i j = g.val i j + (u.val i j - (1 : Mat k n) i j) := by
    have e : (u.val - 1) * g.val = u.val - 1 := by
      ext a b
      conv_rhs => rw [← Matrix.mul_one (u.val - 1)]
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : r ≤ t.val
      · rw [hg _ _ h]
      rw [Matrix.sub_apply, hu _ _ (.inl (by omega)),sub_self,zero_mul,zero_mul]
    rw [Matrix.sub_mul, Matrix.one_mul] at e
    rw [Units.val_mul,sub_eq_iff_eq_add.mp e, Matrix.add_apply, Matrix.sub_apply, add_comm]
  have low (i j : J n) (h : j.val < r+1) :
      (g⁻¹*u*g).val i j = (1 : Mat k n) i j := by
    have e (a : J n) : (u*g).val a j = g.val a j := by
      rw [eq,hu _ _ (.inl h),sub_self,add_zero]
    rw [mul_assoc,Units.val_mul, Matrix.mul_apply]
    simp only [e,← Matrix.mul_apply, Units.inv_mul]
  have high (i j : J n) (h : r ≤ i.val) :
      (g⁻¹*u*g).val i j = u.val i j := by
    rw [mul_assoc,Units.val_mul,row_prod _ _ (fun a => hg.inv _ a h),eq,hg _ _ h]
    abel
  constructor
  · intro i j a
    by_cases b : j.val < r+1
    · exact low i j b
    have l := a.resolve_left b
    rw [high _ _ (by have := Fin.le_def.mp l; omega),hu i j a]
  · unfold chi
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : r ≤ i.val
    · exact high _ _ h
    have e : i.succ.val < r + 1 := by simp; omega
    rw [low _ _ e, hu _ _ (.inl e)]

variable [Fintype k] [DecidableEq k]
variable {ψ : k → ℂ} (ρ : G k n →* (V ≃ₗ[ℂ] V))
variable (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
include z add

lemma qLayer (r : ℕ) (v : V) : Layer ψ ρ r (q ψ ρ r v) := by
  intro j hj u
  rw [qLeft ρ z add ((colTail j u).low hj)]
  simp [chi,col_middle]

lemma layerKeep {r : ℕ} {v : V} (hv : Layer ψ ρ r v) : q ψ ρ r v = v := by
  apply qKeep ρ z add
  intro g hg
  apply decompose ρ hg.par v ψ z add
  intro j
  by_cases h : r ≤ j.val
  · exact hv j h (grab g j)
  have e : j.succ.val < r+1 := by simp; omega
  have he : grab g j = 0 := by
    funext a
    have ne : atJ j a ≠ j.succ := by
      intro he
      have eq := congrArg (fun t : J n => t.val) he
      simp [atJ] at eq
      omega
    rw [grab,hg _ _ (.inl e),Matrix.one_apply_ne ne]
    rfl
  rw [he,col_zero,map_one,hg _ _ (.inl e),Matrix.one_apply_ne Fin.castSucc_lt_succ.ne,z,one_smul]
  rfl

lemma absorb {r : ℕ} {g : G k n} (hg : Rows (r+1) g) (v : V) :
    q ψ ρ r (ρ g⁻¹ (q ψ ρ (r+1) v)) = q ψ ρ r (ρ g⁻¹ v) := by
  have step (u : G k n) (hu : Tail (r+1) u) :
      (chi ψ u)⁻¹ • q ψ ρ r (ρ g⁻¹ (ρ u v)) = q ψ ρ r (ρ g⁻¹ v) := by
    obtain ⟨a,b⟩ := tailConj hg hu ψ
    have h : ρ g⁻¹ (ρ u v) = ρ (g⁻¹*u*g) (ρ g⁻¹ v) := by rw [act_prod,undo,act_prod]
    rw [h,qRight ρ z add (a.low (by omega : r ≤ r+1)),b,inv_smul_smul₀ (chiNZ z add _)]
  rw [show q ψ ρ (r+1) v = ((pool k n (r+1)).card : ℂ)⁻¹ •
    ∑ u ∈ pool k n (r+1), (chi ψ u)⁻¹ • ρ u v from rfl]
  simp only [map_smul,map_sum]
  rw [Finset.sum_congr rfl (fun u hu => step u (memPool.mp hu)),Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
  have hn : (pool k n (r+1)).Nonempty := ⟨1,memPool.mpr (tailOne _)⟩
  exact_mod_cast hn.card_pos.ne'

lemma sample (j : Fin n) {g : G k n} (hg : Rows (j.val+1) g) {a : D k j.val}
    (e : tag j g⁻¹ = a) (v : V) :
    ρ g (q ψ ρ j.val (ρ g⁻¹ v)) = project ψ ρ j a (q ψ ρ (j.val+1) v) := by
  let w := q ψ ρ (j.val+1) v
  have h (x : D k j.val) :
      ψ (-(a ⬝ᵥ x)) • q ψ ρ j.val (ρ g⁻¹ (ρ (col j x) w)) = q ψ ρ j.val (ρ g⁻¹ w) := by
    rw [← act_prod,conjugate_col j hg.inv le_rfl,act_prod,qRight ρ z add (colTail j _)]
    have hc : chi ψ (col j (trun j g⁻¹ x)) = ψ (a ⬝ᵥ x) := by
      simp [chi,col_middle,tag_apply,e]
    rw [hc,smul_smul,← add,neg_add_cancel,z,one_smul]
  have e' : q ψ ρ j.val (ρ g⁻¹ (project ψ ρ j a w)) = q ψ ρ j.val (ρ g⁻¹ w) := by
    unfold project
    simp only [map_smul,map_sum,h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
    rw [inv_smul_smul₀]
    exact_mod_cast Fintype.card_ne_zero
  have hy := qLayer ρ z add (j.val+1) v
  have p := push_back ψ ρ j hg e (projection_keep _ _ _ a hy)
    (projection_eigen _ _ add _ _ w)
  rw [← absorb ρ z add hg v, ← e', layerKeep ρ z add p, undo]

lemma nonvanish [Nontrivial V] (nt : ∃ x, ψ x ≠ 1) (cu : Cusp ρ) :
    ∃ v : V, q ψ ρ 0 v ≠ 0 := by
  classical
  suffices h : ∀ r, r ≤ n → (∀ v, q ψ ρ 0 v = 0) → ∀ v, Layer ψ ρ r v → v = 0 by
    by_contra! e
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv (h n le_rfl e v (fun i hi => (not_le.mpr i.isLt hi).elim))
  intro r hr e
  induction r with
  | zero =>
    intro v h
    exact (layerKeep ρ z add h).symm.trans (e _)
  | succ r ih =>
    intro v h
    let j : Fin n := ⟨r,hr⟩
    rw [← nz_project ψ ρ z add nt cu j h]
    apply Finset.sum_eq_zero
    intro a _
    obtain ⟨g,hg,_,eq⟩ := tag_rep j a
    have he := push_back ψ ρ j hg eq (projection_keep _ _ _ _ h)
      (projection_eigen _ _ add _ _ v)
    have hv := ih (by omega) _ he
    exact (ρ g⁻¹).injective (hv.trans (map_zero _).symm)

end Layers

section Reps
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def Only (j : Fin n) (g : G k n) :=
  ∀ i l : J n, l.val ≠ j.val+1 ∨ j.val+1 ≤ i.val → g.val i l = (1 : Mat k n) i l

lemma only_iff (j : Fin n) (g : G k n) : Only j g ↔ ∃ v, col j v = g := by
  constructor
  · intro h
    refine ⟨grab g j,?_⟩
    apply Units.ext
    ext i l
    rw [col_val, Matrix.add_apply,vecMulVec_apply]
    by_cases hl : l = j.succ
    · subst l
      rw [Pi.single_eq_same,mul_one]
      by_cases hi : i.val ≤ j.val
      · have ne : i ≠ j.succ := fun e => by rw [e] at hi; simp at hi
        rw [Matrix.one_apply_ne ne,zero_add]
        exact pad_at j (grab g j) ⟨i.val,by omega⟩
      rw [pad_eq _ _ (not_le.mp hi),add_zero,h _ _ (.inr (by omega))]
    rw [Pi.single_eq_of_ne hl,mul_zero,add_zero,h _ _ (.inl (fun e => hl (Fin.ext e)))]
  · rintro ⟨v,rfl⟩ i l (hl|hi)
    · have ne : l ≠ j.succ := fun e => hl (congrArg (fun a : J n => a.val) e)
      rw [col_val,Matrix.add_apply,vecMulVec_apply,Pi.single_eq_of_ne ne,mul_zero,add_zero]
    exact col_rows j v i l hi

lemma grabCol (j : Fin n) (x : D k j.val) : grab (col j x) j = x := by
  funext i
  have ne : atJ j i ≠ j.succ := by
    intro e
    have he := congrArg (fun t : J n => t.val) e
    simp [atJ] at he
    omega
  rw [grab,col_val, Matrix.add_apply,vecMulVec_apply,Pi.single_eq_same,
    mul_one,Matrix.one_apply_ne ne,zero_add,pad_at]

variable [Fintype k] [DecidableEq k]

noncomputable def columns (k : Type) [Field k] [Fintype k] [DecidableEq k] (j : Fin n) :=
  @Finset.filter (G k n) (Only j) (fun _ => Classical.propDecidable _) Finset.univ

lemma zeroFreq {ψ : k → ℂ} (z : ψ 0 = 1) (ρ : G k n →* (V ≃ₗ[ℂ] V)) (j : Fin n) (v : V) :
    project ψ ρ j 0 v = ((columns k j).card : ℂ)⁻¹ • ∑ g ∈ columns k j, ρ g v := by
  have inj : Function.Injective (col j (k:=k)) := by
    intro x y h
    simpa only [grabCol] using congrArg (fun g => grab g j) h
  have e : columns k j = Finset.univ.image (col j : D k j.val → G k n) := by
    ext g
    simp [columns,only_iff]
  rw [e, Finset.card_image_of_injective _ inj,Finset.card_univ,
    Finset.sum_image inj.injOn]
  simp [project,z]

lemma reps {ψ : k → ℂ} (z : ψ 0 = 1) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (nt : ∃ x, ψ x ≠ 1) (ρ : G k n →* (V ≃ₗ[ℂ] V)) (j : Fin n) :
    ∃ S : Finset (G k n),
      (∀ g ∈ S, ∀ i l : J n, j.val+1 ≤ i.val ∨ j.val+1 ≤ l.val → g.val i l = (1 : Mat k n) i l) ∧
      (∀ y : D k j.val, y ≠ 0 → ∃! g : G k n, g ∈ S ∧
        ∀ (i l : J n), i.val+1 = j.val+1 → ∀ t : J j.val, l.val = t.val → (g⁻¹).val i l = y t) ∧
      S.card = Fintype.card k ^ (j.val+1) - 1 ∧
      ∀ v : V, q ψ ρ (j.val+1) v =
        (((columns k j).card : ℂ)⁻¹ • ∑ g ∈ columns k j, ρ g (q ψ ρ (j.val+1) v)) +
        ∑ g ∈ S, ρ g (q ψ ρ j.val (ρ g⁻¹ v)) := by
  choose f hr hc ht using tag_rep (k:=k) j
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext ((ht a).symm.trans (by rw [e,ht]))
  let S := Finset.univ.image f
  have mem (g : G k n) : g ∈ S ↔ ∃ a, f a = g := by simp [S]
  refine ⟨S,?_,?_,?_,?_⟩
  · intro g hg i l h
    obtain ⟨a,rfl⟩ := (mem g).mp hg
    exact h.elim (hr a i l) (hc a i l)
  · intro y hy
    let a : NZ k j.val := ⟨y,hy⟩
    refine ⟨f a,⟨(mem _).mpr ⟨a,rfl⟩,?_⟩,?_⟩
    · intro i l hi t hl
      have ei : i = j.castSucc := Fin.ext (Nat.succ.inj hi)
      have el : l = atJ j t := Fin.ext hl
      rw [ei,el]
      exact congrFun (ht a) t
    rintro g ⟨hg,e⟩
    obtain ⟨b,rfl⟩ := (mem g).mp hg
    apply congrArg f
    apply Subtype.ext
    rw [← ht b]
    exact funext fun t => e j.castSucc (atJ j t) rfl t rfl
  · unfold S
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    unfold NZ
    rw [Fintype.card_subtype_compl (fun x : D k j.val => x = 0)]
    simp [D,J]
  intro v
  unfold S
  rw [Finset.sum_image inj.injOn, ← zeroFreq z]
  let w := q ψ ρ (j.val+1) v
  have e (a : NZ k j.val) : ρ (f a) (q ψ ρ j.val (ρ (f a)⁻¹ v)) = project ψ ρ j a.val w :=
    sample ρ z add j (hr a) (ht a) v
  simp_rw [e]
  have eq : ∑ a : NZ k j.val, project ψ ρ j a.val w =
      ∑ a ∈ Finset.univ.erase (0 : D k j.val), project ψ ρ j a w := by
    refine Finset.sum_bij (fun a _ => a.val) (fun a _ =>
      Finset.mem_erase.mpr ⟨a.property,Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro a ha
    exact ⟨⟨a,(Finset.mem_erase.mp ha).1⟩,Finset.mem_univ _,rfl⟩
  rw [eq]
  exact (all_project ψ ρ z add nt j w).symm.trans
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : D k j.val))).symm

end Reps
end U05Mirror

open U05Mirror

theorem Conjectures.Liuxiv.MirabolicFourierLayers : (∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (n : ℕ), 0 < n →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V],
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I k
    ∀ (ψ : k → ℂ) (ρ : G →* (V ≃ₗ[ℂ] V)),
    ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
    (∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
    let E := fun i j : I => if i = j then (1 : k) else 0
    let U := fun r : ℕ => @Finset.filter G (fun g : G =>
      ∀ i j : I, j.val < r ∨ j ≤ i → g.val i j = E i j) (fun _ => Classical.propDecidable _) Finset.univ
    let χ := fun g : G => ψ (∑ i : Fin (n-1),
      g.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
        ⟨i.val+1, Nat.add_lt_of_lt_sub i.isLt⟩)
    let Q := fun (r : ℕ) (v : V) =>
      ((U r).card : ℂ)⁻¹ • ∑ g ∈ U r, (χ g)⁻¹ • ρ g v
    let cusp := ∀ r : ℕ, 0 < r → r < n → ∀ v : V,
      (∀ g : G, (∀ i j : I, r ≤ i.val ∨ j.val < r → g.val i j = E i j) →
        ρ g v = v) → v = 0
    (∀ v w, Q 1 v ≠ 0 → ∃ z : ℂ, Q 1 w = z • Q 1 v) ∧
    (cusp → ∃ v, Q 1 v ≠ 0) ∧
    ∀ r : ℕ, 0 < r → r < n →
    let C := @Finset.filter G (fun g : G =>
      ∀ i j : I, j.val ≠ r ∨ r ≤ i.val → g.val i j = E i j) (fun _ => Classical.propDecidable _) Finset.univ
    ∃ S : Finset G,
      (∀ g ∈ S, ∀ i j : I, r ≤ i.val ∨ r ≤ j.val → g.val i j = E i j) ∧
      (∀ y : Fin r → k, y ≠ 0 → ∃! g : G, g ∈ S ∧
        ∀ (i j : I), i.val+1 = r → ∀ t : Fin r, j.val = t.val → (g⁻¹).val i j = y t) ∧
      S.card = Fintype.card k ^ r - 1 ∧
      ∀ v : V, Q (r+1) v =
        ((C.card : ℂ)⁻¹ • ∑ g ∈ C, ρ g (Q (r+1) v)) +
        ∑ g ∈ S, ρ g (Q r (ρ g⁻¹ v))) := by
  intro k _ _ _ m hm V _ _ _ _
  cases m with
  | zero => omega
  | succ n =>
    intro I H ψ ρ z add nt hi E U χ Q cu
    constructor
    · exact rankAtMost ρ hi (q ψ ρ 0)
        (fun x => qKeep ρ z add _ (fun _ h => qLeft ρ z add h x))
        (fun _ h => qComm ρ z add nt h)
    constructor
    · intro hc
      exact nonvanish ρ z add nt (fun r hr h => hc r hr (Nat.lt_succ_of_le h))
    intro r hr hn
    cases r with
    | zero => omega
    | succ r => exact reps z add nt ρ ⟨r,Nat.lt_of_succ_lt_succ hn⟩
