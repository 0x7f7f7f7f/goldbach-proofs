import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightExtreme

noncomputable section
namespace Shift.Eight
open EIC

variable {F : Type} [Field F]

structure Auto (m n : Op F) : Prop where
  inv : ∀ v, m (n v) = v
  rev : ∀ v, n (m v) = v
  br : ∀ v w, m (ad v w) = ad (m v) (m w)

variable {m n : Op F}
theorem Auto.symm (h : Auto m n) : Auto n m where
  inv := h.rev
  rev := h.inv
  br v w := by
    have h' := congrArg n (h.br (n v) (n w))
    rwa [h.rev,h.inv,h.inv,eq_comm] at h'

theorem Auto.mul {m' n' : Op F} (h : Auto m n) (h' : Auto m' n') :
    Auto (m*m') (n'*n) where
  inv v := by simp only [mul_apply_eq_comp,h'.inv,h.inv]
  rev v := by simp only [mul_apply_eq_comp,h.rev,h'.rev]
  br v w := by simp only [mul_apply_eq_comp,h'.br,h.br]

theorem Auto.extreme (h : Auto m n) (j : L) (hj : Rt j) (v : Space F) :
    ad (m (rv F j)) (ad (m (rv F j)) v) =
      ((2:F) * coord (n v) (-j)) • m (rv F j) := by
  have h' := h.br (rv F j) (ad (rv F j) (n v))
  rw [h.br (rv F j) (n v),h.inv] at h'
  rw [← h',ad_rv F hj]
  change m ((rootOp F j * rootOp F j) (n v)) = _
  rw [rootOp_sq F hj,LinearMap.smul_apply]
  change m ((2:F) • (coord (n v) (-j) • rv F j)) = _
  rw [map_smul,map_smul,smul_smul]

variable {k : Type} [Field k] {r : ℤ} {g h : Op (K k)} {A B : L → Space k}

def Cols (r : ℤ) (g : Op (K k)) (A : L → Space k) :=
  ∀ j : L, Rt j → VG (r - ht j) (g (rv (K k) j)) (A j)

theorem Cols.extreme (hg : Cols r g A) (hh : Cols r h B) (hx : Auto g h)
    (j : L) (hj : Rt j) : Extreme (A j) (fun a => coord (B (-a)) (-j)) := by
  intro a ha
  have v := hg j hj
  have t := v.bracket (v.bracket (vg_rv k (-a)))
  rw [hx.extreme j hj] at t
  have hc := (hh _ (rt_neg ha)).r _ (rt_neg hj)
  have h₂ : Gr 30 0 (2 : K k) (2:k) := by
    simpa using (Gr.cast (k:=k) (show (0:ℤ) < 30 by decide) 2)
  have t' := v.smul (h₂.mul hc (by decide))
  apply t.unique
  convert t' using 1
  rw [ht_neg,ht_neg]
  omega

abbrev Index := I ⊕ Root

def idxWt : Index → ℤ := Sum.elim (fun _ => 0) (fun a => ht a.val)
def get (v : Space F) : Index → F := Sum.elim v.1 v.2
def vec (v : Index → F) : Space F := (fun i => v (.inl i),fun a => v (.inr a))

omit [Field F] in
theorem get_vec (v : Index → F) (i : Index) : get (vec v) i = v i := by
  cases i <;> rfl

def both {X : Type} (x y : X) (b : Bool) := if b then x else y

/-- Compare the two inverse matrices on root columns only. -/
theorem columns (hx : Auto g h) :
    ∃ r A B, Cols r g A ∧ Cols r h B ∧
      (∃ j, Rt j ∧ A j ≠ 0) ∨
      Cols r g A ∧ Cols r h B ∧ (∃ j, Rt j ∧ B j ≠ 0) := by
  classical
  let f := fun p : Bool × Root × Index =>
    get (both g h p.1 (rv (K k) p.2.1.val)) p.2.2
  let w := fun p : Bool × Root × Index => idxWt p.2.2 - ht p.2.1.val
  have hn : ∃ p, f p ≠ 0 := by
    by_contra! hz
    let j : Root := ⟨theta,theta_rt⟩
    have hg : g (rv (K k) theta) = 0 :=
      Prod.ext (funext fun i => hz (true,j,.inl i)) (funext fun i => hz (true,j,.inr i))
    have hr := hx.rev (rv (K k) theta)
    rw [hg,map_zero] at hr
    have hh := congrArg (fun v => coord v theta) hr
    simp [coord_rv _ _ theta_rt] at hh
  obtain ⟨r,b,hb,⟨s,j,i⟩,hi⟩ := minimum w f (show (0:ℤ) < 30 by decide) hn
  let D := fun s a => if ha : Rt a then vec (fun i => b (s,⟨a,ha⟩,i)) else 0
  have hc (s : Bool) : Cols r (both g h s) (D s) := by
    intro a ha
    dsimp only [D]
    rw [dite_eq_left ha]
    constructor
    · intro l
      have ht₁ := hb (s,⟨a,ha⟩,.inl l)
      rw [show r + w (s,⟨a,ha⟩,.inl l) = r - ht a by
        simp [w, idxWt,sub_eq_add_neg]] at ht₁
      exact ht₁
    · intro l hl
      rw [coord_rt _ hl,coord_rt _ hl]
      have ht₁ := hb (s,⟨a,ha⟩,.inr ⟨l,hl⟩)
      rw [show r + w (s,⟨a,ha⟩,.inr ⟨l,hl⟩) = r - ht a + ht l by
        simp [w,idxWt]; omega] at ht₁
      exact ht₁
  have ht : D s j.val ≠ 0 := by
    intro he
    have hg := congrArg (fun v => get v i) he
    simp only [D,dite_eq_left j.property,get_vec] at hg
    apply hi
    exact hg.trans (by cases i <;> rfl)
  refine ⟨r,D true,D false,?_⟩
  cases s
  · exact Or.inr ⟨hc true,hc false,j.val,j.property,ht⟩
  · exact Or.inl ⟨hc true,hc false,j.val,j.property,ht⟩

theorem leading [CharP k 5] (hh : Heights) (hx : Auto g h) :
    ∃ r A B, Cols r g A ∧ Cols r h B ∧
      ∃ j, Rt j ∧ ∃ a, Rt a ∧ ∃ c : k, c ≠ 0 ∧ A j = c • rv k a := by
  obtain ⟨r,A,B,hcols⟩ := columns hx
  have hn : Cols r g A ∧ Cols r h B ∧ ∃ j, Rt j ∧ A j ≠ 0 := by
    rcases hcols with hcols | ⟨hg,hh',j,hj,hj'⟩
    · exact hcols
    obtain ⟨a,ha,hc,_⟩ := (hh' j hj).extreme hh (hh'.extreme hg hx.symm j hj) hj'
    exact ⟨hg,hh',-a,rt_neg ha,fun h => hc (by rw [h,coord_zero])⟩
  obtain ⟨hg,hh',j,hj,hj'⟩ := hn
  obtain ⟨a,ha,hc,he⟩ := (hg j hj).extreme hh (hg.extreme hh' hx j hj) hj'
  exact ⟨r,A,B,hg,hh',j,hj,a,ha,_,hc,he⟩

end Shift.Eight
