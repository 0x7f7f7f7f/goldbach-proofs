import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenDefs
noncomputable section
namespace Shift.Seven
variable {F : Type} [Field F] [CharP F 2]
theorem Q_tr (i : Fin 6) (t : F) (v : Fin 7 → F) : Q (tr i t v) = Q v := by
  fin_cases i <;> simp [Q,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 800000 in
theorem inter0 (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr 0 t (op (co 0 t y) v) = op y (tr 0 t v) := by
  funext j
  fin_cases j <;> simp [op,co,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 800000 in
theorem inter1 (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr 1 t (op (co 1 t y) v) = op y (tr 1 t v) := by
  funext j
  fin_cases j <;> simp [op,co,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 800000 in
theorem inter2 (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr 2 t (op (co 2 t y) v) = op y (tr 2 t v) := by
  funext j
  fin_cases j <;> simp [op,co,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]
  have h₃ : (3 : F) = 1 := by rw [show (3:F) = 2 + 1 by ring, CharTwo.two_eq_zero, zero_add]
  rw [h₃,mul_one]

set_option maxHeartbeats 800000 in
theorem inter3 (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr 3 t (op (co 3 t y) v) = op y (tr 3 t v) := by
  funext j
  fin_cases j <;> simp [op,co,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 800000 in
theorem inter4 (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr 4 t (op (co 4 t y) v) = op y (tr 4 t v) := by
  funext j
  fin_cases j <;> simp [op,co,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

set_option maxHeartbeats 800000 in
theorem inter5 (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr 5 t (op (co 5 t y) v) = op y (tr 5 t v) := by
  funext j
  fin_cases j <;> simp [op,co,tr] <;> ring_nf <;> simp [CharTwo.two_eq_zero]

theorem inter (i : Fin 6) (t : F) (y : Fin 14 → F) (v : Fin 7 → F) :
    tr i t (op (co i t y) v) = op y (tr i t v) := by
  fin_cases i
  · exact inter0 t y v
  · exact inter1 t y v
  · exact inter2 t y v
  · exact inter3 t y v
  · exact inter4 t y v
  · exact inter5 t y v

theorem tr_tr (i : Fin 6) (t : F) (v : Fin 7 → F) : tr i t (tr i t v) = v := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [tr,add_assoc,CharTwo.add_self_eq_zero]

omit [CharP F 2] in
theorem tr_add (i : Fin 6) (t : F) (v w : Fin 7 → F) :
    tr i t (v+w) = tr i t v + tr i t w := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [tr] <;> ring

omit [CharP F 2] in
theorem tr_smul (i : Fin 6) (t : F) (z : F) (v : Fin 7 → F) :
    tr i t (z • v) = z • tr i t v := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [tr] <;> ring

def T (i : Fin 6) (t : F) : Map7 F where
  toFun := tr i t
  map_add' := tr_add i t
  map_smul' := tr_smul i t

def R (F : Type) [Field F] : Map7 F where
  toFun := rev
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' z v := by funext i; fin_cases i <;> rfl

omit [CharP F 2] in
theorem Moves.trans {x y z : Fin 14 → F} (h : Moves x y) (g : Moves y z) :
    Moves x z := by
  obtain ⟨m,hm,hm₀,hm'⟩ := h
  obtain ⟨n,hn,hn₀,hn'⟩ := g
  exact ⟨m.comp n, fun v => (hm (n v)).trans (hn v), by simp [hn₀,hm₀],
    fun v => by simp only [LinearMap.comp_apply,hn',hm']⟩

omit [CharP F 2] in
theorem Link.trans {x y z : Fin 14 → F} (h : Link x y) (g : Link y z) :
    Link x z := ⟨h.1.trans g.1,g.2.trans h.2⟩

omit [CharP F 2] in
theorem Link.refl (y : Fin 14 → F) : Link y y := by
  have h : Moves y y := ⟨LinearMap.id, fun _ => rfl,rfl,fun _ => rfl⟩
  exact ⟨h,h⟩

omit [CharP F 2] in
theorem Link.opp (y : Fin 14 → F) : Link y (Seven.opp y) := by
  have h : rev (base 0 : Fin 7 → F) = base 0 := by funext i; fin_cases i <;> rfl
  refine ⟨⟨R F,Q_rev,h,?_⟩,⟨R F,Q_rev,h,fun v => (op_rev y v).symm⟩⟩
  intro v
  change rev (op (Seven.opp y) v) = op y (rev v)
  simpa only [rev_rev] using congrArg rev (op_rev y (rev v))

theorem Link.co (y : Fin 14 → F) (i : Fin 6) (t : F) : Link y (Seven.co i t y) := by
  have h : tr i t (base 0) = base 0 := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [tr,base]
  refine ⟨⟨T i t,Q_tr i t,h,inter i t y⟩,⟨T i t,Q_tr i t,h,?_⟩⟩
  intro v
  change tr i t (op y v) = op (Seven.co i t y) (tr i t v)
  simpa only [tr_tr] using congrArg (tr i t) (inter i t y (tr i t v)).symm

end Shift.Seven
