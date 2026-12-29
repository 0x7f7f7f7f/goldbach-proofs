import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenDegree

noncomputable section
namespace Shift.Seven

variable {k : Type} [Field k]

theorem map_base (m : Map7 (K k)) (v : Fin 7 → K k) (i : Fin 7) :
    m v i = ∑ j, v j * m (base j) i := by
  have h : v = ∑ j, v j • base j := by
    funext l
    simp [Finset.sum_apply,base]
  conv_lhs => rw [h, map_sum]
  simp [Finset.sum_apply]

theorem Q_base (j : Fin 7) (hj : j ≠ 0) : Q (base j : Fin 7 → K k) = 0 := by
  fin_cases j <;> first | contradiction | simp [Q,base]

variable [CharP (K k) 2]

/-- A leading column may be chosen among the six nonzero weights. -/
theorem lowest (m : Map7 (K k)) (hm : ∀ v, Q (m v) = Q v) (hm₀ : m (base 0) = base 0) :
    ∃ (r : ℤ) (B : Fin 7 → Fin 7 → k),
      (∀ j, VGr (r - wh j) (m (base j)) (B j)) ∧
      ∃ j, Q (B j) = 0 ∧ B j ≠ 0 := by
  let x := fun p : Fin 7 × Fin 7 => if p.1 = 0 then (0 : K k) else m (base p.1) p.2
  let w := fun p : Fin 7 × Fin 7 => wh p.2 - wh p.1
  have hn : ∃ p, x p ≠ 0 := by
    by_contra! h
    have hz : m (base 1) = 0 := by
      funext i
      simpa [x] using h (1,i)
    have ht := pol_map hm
    simp [hz,pol] at ht
  obtain ⟨r,A,hA,⟨j,i⟩,hn⟩ := minimum w x (show (0:ℤ) < 6 by decide) hn
  have hj : j ≠ 0 := by
    intro he
    have hz := hA (j,i)
    simp only [x,he,ite_true] at hz
    exact hn (by rw [he]; exact hz.same (.zero _ _))
  have hB (l : Fin 7) (hl : l ≠ 0) :
      VGr (r - wh l) (m (base l)) (fun i => A (l,i)) := by
    intro p
    have h := hA (l,p)
    simpa only [x,w,ite_eq_right hl,show r - wh l + wh p = r + (wh p - wh l) by omega] using h
  have hr : r ≤ 0 := by
    have h := polGr (hB 1 (by decide)) (hB 4 (by decide))
    rw [pol_map hm] at h
    have := (Gr.one (k:=k) (show (0:ℤ) < 6 by decide)).notHigher one_ne_zero h
    norm_num [wh] at this
    omega
  let B : Fin 7 → Fin 7 → k := fun l =>
    if l = 0 ∧ r = 0 then base 0 else fun p => A (l,p)
  refine ⟨r,B,?_,j,?_,?_⟩
  · intro l
    by_cases hl : l = 0
    · subst l
      rw [hm₀]
      rcases hr.eq_or_lt with hr | hr
      · subst r
        simpa [B] using (baseGr k 0)
      · intro p
        have hz := hA (0,p)
        simp only [x,ite_true] at hz
        simp only [B,hr.ne,and_false,ite_false,hz.same (.zero _ _)]
        exact (baseGr k 0 p).weaken (by omega)
    · simpa only [B,hl,false_and,ite_false] using hB l hl
  · have h := QGr (hB j hj)
    rw [hm,Q_base j hj] at h
    simpa only [B,hj,false_and,ite_false] using h.same (.zero _ _)
  · intro he
    exact hn (by simpa [B,hj] using congrFun he i)

theorem noRaise {d e : ℤ} {y z : Fin 14 → K k}
    (hd : d % 6 = 1 ∨ d % 6 = 5) (hy : Generic 6 d rh y) (hz : Generic 6 e rh z)
    (h : Moves y z) : e ≤ d := by
  by_contra! hde
  obtain ⟨a,ha,hgen⟩ := hy
  obtain ⟨b,hb,_⟩ := hz
  obtain ⟨m,hm,hm₀,hint⟩ := h
  obtain ⟨r,B,hB,j,hq,hne⟩ := lowest m hm hm₀
  apply hne
  apply kernel hd hgen (hB j) hq
  funext i
  have h₁ := opGr ha (hB j) i
  rw [← hint, map_base] at h₁
  apply h₁.same
  have h₂ := opGr hb (baseGr k j)
  have hs : Gr 6 (e + (r - wh j) + wh i)
      (∑ l, op z (base j) l * m (base l) i) (∑ l, op b (base j) l * B l i) :=
    Gr.sum _ (fun l _ => (h₂ l).mulEq (hB l i) (by decide) (by omega))
  exact hs.weaken (by omega)

theorem obstruction {d e : ℤ} {y z : Fin 14 → K k}
    (hd : d % 6 = 1) (he : e % 6 = 5) (hy : Generic 6 d rh y) (hz : Generic 6 e rh z)
    (h : Link y z) : False := by
  have h₁ := noRaise (Or.inl hd) hy hz h.1
  have h₂ := noRaise (Or.inr he) hz hy h.2
  omega

end Shift.Seven
