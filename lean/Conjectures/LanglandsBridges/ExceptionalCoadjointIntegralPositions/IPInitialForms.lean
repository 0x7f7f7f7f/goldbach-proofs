import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPOperators
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPChamber
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPExpansion

namespace IP

open PowerSeries

variable {k : Type} [Field k]

/-- The symbol at the rational cut a m / b. A nonintegral or negative cut
cannot support a nonzero symbol. -/
structure Gr (a b : ℕ) (m : ℤ) (f : R k) (x : k) : Prop where
  low : ∀ j : ℕ, (b : ℤ) * j < (a : ℤ) * m → coeff j f = 0
  lead : ∀ j : ℕ, (b : ℤ) * j = (a : ℤ) * m → coeff j f = x
  witness : x ≠ 0 → ∃ j : ℕ, (b : ℤ) * j = (a : ℤ) * m

namespace Gr

variable {a b : ℕ} {m n : ℤ} {f g : R k} {x y : k}

theorem zero (a b : ℕ) (m : ℤ) : Gr a b m (0 : R k) 0 where
  low _ _ := map_zero _
  lead _ _ := map_zero _
  witness h := (h rfl).elim

theorem add (hf : Gr a b m f x) (hg : Gr a b m g y) : Gr a b m (f + g) (x + y) where
  low j hj := by rw [map_add, hf.low j hj, hg.low j hj, add_zero]
  lead j hj := by rw [map_add, hf.lead j hj, hg.lead j hj]
  witness h := by
    by_cases hx : x = 0
    · exact hg.witness fun hy => h (by rw [hx, hy, add_zero])
    · exact hf.witness hx

theorem intCast (a : ℕ) {b : ℕ} (hb : 0 < b) (i : ℤ) :
    Gr a b 0 (i : R k) (i : k) where
  low j hj := by
    rw [mul_zero] at hj
    exact (hj.not_ge (by positivity)).elim
  lead j hj := by
    rw [mul_zero] at hj
    have hz := (mul_eq_zero.mp hj).resolve_left (by positivity)
    have he : j = 0 := by exact_mod_cast hz
    rw [he, coeff_zero_eq_constantCoeff_apply, map_intCast]
  witness _ := ⟨0, by simp⟩

private theorem lower {j : ℕ} (hf : Gr a b m f x) (h : coeff j f ≠ 0) :
    (a : ℤ) * m ≤ (b : ℤ) * j := le_of_not_gt fun h' => h (hf.low j h')

theorem mul (hf : Gr a b m f x) (hg : Gr a b n g y) (hb : 0 < b) :
    Gr a b (m+n) (f*g) (x*y) where
  low j hj := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    by_contra hn
    have h₁ := hf.lower (left_ne_zero_of_mul hn)
    have h₂ := hg.lower (right_ne_zero_of_mul hn)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Nat.cast_add, mul_add, mul_add] at hj
    exact hj.not_ge (add_le_add h₁ h₂)
  lead j hj := by
    rw [coeff_mul]
    have hcut (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal j)
        (hn : coeff p.1 f * coeff p.2 g ≠ 0) :
        (b : ℤ) * p.1 = (a : ℤ) * m ∧ (b : ℤ) * p.2 = (a : ℤ) * n := by
      have h₁ := hf.lower (left_ne_zero_of_mul hn)
      have h₂ := hg.lower (right_ne_zero_of_mul hn)
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Nat.cast_add, mul_add, mul_add] at hj
      constructor <;> linarith
    by_cases hz : x * y = 0
    · rw [hz]
      apply Finset.sum_eq_zero
      intro p hp
      by_contra hn
      obtain ⟨h₁, h₂⟩ := hcut p hp hn
      exact hn (by rw [hf.lead _ h₁, hg.lead _ h₂, hz])
    obtain ⟨i, hi⟩ := hf.witness (left_ne_zero_of_mul hz)
    obtain ⟨l, hl⟩ := hg.witness (right_ne_zero_of_mul hz)
    have hb' : (b : ℤ) ≠ 0 := by positivity
    have hij : i + l = j := by
      have he : ((i+l : ℕ) : ℤ) = j := by
        apply mul_left_cancel₀ hb'
        rw [Nat.cast_add, mul_add, hi, hl, hj, mul_add]
      exact_mod_cast he
    rw [Finset.sum_eq_single (i,l)]
    · exact congrArg₂ (· * ·) (hf.lead i hi) (hg.lead l hl)
    · intro p hp hne
      by_contra hn
      obtain ⟨h₁, h₂⟩ := hcut p hp hn
      apply hne
      apply Prod.ext
      · exact_mod_cast mul_left_cancel₀ hb' (h₁.trans hi.symm)
      · exact_mod_cast mul_left_cancel₀ hb' (h₂.trans hl.symm)
    · exact fun hn => (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr hij)).elim
  witness h := by
    obtain ⟨i, hi⟩ := hf.witness (left_ne_zero_of_mul h)
    obtain ⟨l, hl⟩ := hg.witness (right_ne_zero_of_mul h)
    exact ⟨i+l, by rw [Nat.cast_add, mul_add, hi, hl, mul_add]⟩

end Gr
end IP

noncomputable section

namespace IP

open PowerSeries
open scoped Classical

variable {k : Type} [Field k]

private def grLead (a b : ℕ) (m : ℤ) (f : R k) : k :=
  if h : ∃ j : ℕ, (b : ℤ) * j = (a : ℤ) * m then coeff h.choose f else 0

private theorem grLead_spec {a b : ℕ} (hb : 0 < b) {m : ℤ} {f : R k}
    (hlow : ∀ j : ℕ, (b : ℤ) * j < (a : ℤ) * m → coeff j f = 0) :
    Gr a b m f (grLead a b m f) where
  low := hlow
  lead j hj := by
    have he : ∃ l : ℕ, (b : ℤ) * l = (a : ℤ) * m := ⟨j, hj⟩
    have hu : he.choose = j := by
      have : (he.choose : ℤ) = j :=
        mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) (he.choose_spec.trans hj.symm)
      exact_mod_cast this
    rw [grLead, dite_eq_left he, hu]
  witness h := by
    by_contra hn
    exact h (by rw [grLead, dite_eq_right hn])

/-- It suffices to search the finite strip of coefficients of slope at most p.
Any term beyond the strip has slope larger than the selected minimum. -/
theorem min_slope {n p : ℕ} (w : Word k) (hw : good n w)
    (hbad : ∃ g ∈ w, ¬ X ^ (p+1) ∣ g.2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ p*b ∧ ∃ L : D × R k → k,
      (∀ g ∈ w, Gr a b (EIC.ht g.1) g.2 (L g)) ∧ ∃ g ∈ w, L g ≠ 0 := by
  let height (g : D × R k) := (EIC.ht g.1).toNat
  have hcast (g) (hg : g ∈ w) : (height g : ℤ) = EIC.ht g.1 :=
    Int.toNat_of_nonneg (pos_height (hw g hg).1).le
  have hpos (g) (hg : g ∈ w) : 0 < height g := by
    have h := pos_height (hw g hg).1
    rw [← hcast g hg] at h
    exact_mod_cast h
  let strip : Finset ((D × R k) × ℕ) := w.toFinset.biUnion fun g =>
    ((Finset.range (p * height g + 1)).filter fun j => coeff j g.2 ≠ 0).image fun j => (g, j)
  have hmem (g : D × R k) (j : ℕ) : (g, j) ∈ strip ↔
      g ∈ w ∧ j ≤ p * height g ∧ coeff j g.2 ≠ 0 := by
    unfold strip
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨g, hg, j, hj, rfl, rfl⟩
      exact ⟨hg, hj⟩
    · exact fun ⟨hg, hj⟩ => ⟨g, hg, j, hj, rfl, rfl⟩
  have hnon : strip.Nonempty := by
    obtain ⟨g, hg, hn⟩ := hbad
    rw [X_pow_dvd_iff] at hn
    push Not at hn
    obtain ⟨j, hj, hj'⟩ := hn
    exact ⟨(g,j), (hmem _ _).mpr ⟨hg,
      (Nat.le_of_lt_succ hj).trans (Nat.le_mul_of_pos_right _ (hpos g hg)), hj'⟩⟩
  obtain ⟨⟨r,a⟩, hr, hmin⟩ := strip.exists_min_image
    (fun u => (u.2 : ℚ) / height u.1) hnon
  obtain ⟨hrw, ha, hne⟩ := (hmem r a).mp hr
  let b := height r
  have hb : 0 < b := hpos r hrw
  have hapos : 0 < a := by
    by_contra! h
    have hz := X_dvd_iff.mp (hw r hrw).2
    exact hne (by rw [show a = 0 by omega, coeff_zero_eq_constantCoeff_apply, hz])
  have hgr (g) (hg : g ∈ w) : Gr a b (EIC.ht g.1) g.2 (grLead a b (EIC.ht g.1) g.2) := by
    apply grLead_spec hb
    intro j hj
    by_contra hn
    have hlt : b*j < a*height g := by
      rw [← hcast g hg] at hj
      exact_mod_cast hj
    have hcut : j ≤ p * height g := by
      apply le_of_mul_le_mul_left _ hb
      calc
        b * j ≤ a * height g := hlt.le
        _ ≤ p * b * height g := Nat.mul_le_mul_right _ ha
        _ = b * (p * height g) := by ring
    have hrat : (a : ℚ) / b ≤ (j : ℚ) / height g :=
      hmin _ ((hmem g j).mpr ⟨hg, hcut, hn⟩)
    have hgpos := hpos g hg
    have hcross := (div_le_div_iff₀ (by positivity) (by positivity)).mp hrat
    rw [mul_comm (j : ℚ)] at hcross
    exact hlt.not_ge (by exact_mod_cast hcross)
  refine ⟨a, b, hapos, hb, ha, fun g => grLead a b (EIC.ht g.1) g.2, hgr, r, hrw, ?_⟩
  have heq : (b : ℤ) * a = (a : ℤ) * EIC.ht r.1 := by rw [← hcast r hrw, mul_comm]
  exact fun hz => hne (((hgr r hrw).lead a heq).trans hz)

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! The slice obtained from the adapted word has principal initial form
at every strictly positive slope. -/

variable {n p a b : ℕ} {I : Finset N} {A : Rows k} {hp : p ≠ 0} {v : Word k}
open PowerSeries

theorem gr_scale (a : ℕ) (hb : 0 < b) : Scale (Gr (k := k) a b) :=
  ⟨Gr.zero _ _,Gr.intCast _ hb,Gr.add,fun hx hy => hx.mul hy hb⟩

theorem First.Initial.run (h : First.Initial n A) (hv : good n v) :
    First.Initial n (v.foldl (IP.act n) A) := by
  induction v generalizing A with
  | nil => exact h
  | cons g v ih =>
    exact ih (h.act (hv g List.mem_cons_self).2)
      (fun _ hg => hv _ (List.mem_cons_of_mem _ hg))

theorem gr_nonpos {m : ℤ} {f : R k} {x : k} (ha : 0 < a) (hb : 0 < b)
    (hm : m ≤ 0) (hneg : m < 0 → x = 0) (h0 : m = 0 → constantCoeff f = x) :
    Gr a b m f x := by
  have he : (a : ℤ)*m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm
  constructor
  · intro j hj
    exact ((hj.trans_le he).not_ge (by positivity)).elim
  · intro j hj
    have hz : (a : ℤ)*m = 0 := le_antisymm he (by rw [← hj]; positivity)
    have hm0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    rw [hz] at hj
    have hj0 := (mul_eq_zero.mp hj).resolve_left (by positivity)
    have hj' : j = 0 := by exact_mod_cast hj0
    rw [hj',coeff_zero_eq_constantCoeff_apply,h0 hm0]
  · intro hx
    have hm0 : m = 0 := le_antisymm hm (le_of_not_gt (mt hneg hx))
    exact ⟨0,by simp [hm0]⟩

theorem represents_basic (h : First.Initial n A)
    (hr : ∀ s, pos n s → A.1 s = 0) (ht : ∀ i ∈ rootsys n, A.2 i = 0)
    (ha : 0 < a) (hb : 0 < b) : Represents n (Gr a b) A (basic k) := by
  constructor
  · intro s hs
    rw [basic_E k ((IPMX8.root_neg_iff _).mpr hs.root)]
    rcases (show pos n s ∨ pos n (-s) from hs) with hpos|hneg
    · have hh := pos_height hpos
      rw [hr _ hpos,ite_eq_right (show EIC.ht (-s) ≠ 1 by rw [EIC.ht_neg]; omega)]
      exact Gr.zero _ _ _
    have hn := pos_height hneg
    rw [EIC.ht_neg] at hn
    apply gr_nonpos ha hb (by omega)
    · intro hm
      exact ite_eq_right (by rw [EIC.ht_neg]; omega)
    intro hm
    have hs1 : EIC.ht (-s) = 1 := by rw [EIC.ht_neg]; omega
    rw [h.red s hs,init,ite_eq_left ((ht_criterion hs).mpr hs1),map_one,ite_eq_left hs1]
  · intro u hu
    have hz : torval A u = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ rootsys n
      · simp [ht i hi]
      simp [hu i hi]
    rw [hz,basic_H]
    exact Gr.zero _ _ _

theorem adapted_basic (hA : Start n I A) (hv : Adapted n I A p hp v) (ha : 0<a) (hb : 0<b) :
    Represents n (Gr a b) (v.foldl (IP.act n) (spread p hp A)) (basic k) :=
  represents_basic ((spread_initial hp hA).run hv.ok) hv.pos_zero hv.tor_zero ha hb

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! If the target valuation exceeds each rational cut of interest,
the residue field word has no Cartan component on negative weights. -/

variable {n p a b : ℕ} {s : D} {f : R k} {x : k}
open PowerSeries

theorem cut_zero (h6 : 6 ≤ n) (h8 : n ≤ 8) (hp : p ≠ 0)
    (hb : 0 < b) (hab : a ≤ p*b) (hs : pos n s)
    (h : Gr a b (EIC.ht s + 1) f x) (hf : X ^ (p*(H n+1)) ∣ f) : x = 0 := by
  by_contra hn
  obtain ⟨j,hj⟩ := h.witness hn
  have hht : EIC.ht s + 1 ≤ (H n : ℤ) := (Int.add_one_le_iff.mpr (pos_ht_lt h6 h8 hs))
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  have hle : (b : ℤ)*j ≤ b*(p*(H n : ℤ)) := calc
    _ = (a : ℤ) * (EIC.ht s + 1) := hj
    _ ≤ (a : ℤ) * (H n : ℤ) := mul_le_mul_of_nonneg_left hht (by positivity)
    _ ≤ ((p : ℤ)*b) * (H n : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by positivity)
    _ = _ := by ring
  have hj' : j ≤ p*H n := by
    apply le_of_mul_le_mul_left _ hb
    exact_mod_cast hle
  have hlow : j < p*(H n + 1) := by rw [Nat.mul_succ]; omega
  exact hn ((h.lead j hj).symm.trans (X_pow_dvd_iff.mp hf j hlow))

theorem initial_vanish [CharP k 2] {A : Rows k} {S : Finset N}
    (h6 : 6 ≤ n) (h8 : n ≤ 8) (hp : p ≠ 0)
    (hb : 0 < b) (hab : a ≤ p*b)
    (w : List (D × k)) (hw : ∀ g ∈ w, pos n g.1)
    (h : Represents n (Gr a b) A ((basic k).comp (Op w)))
    (hd : ∀ s, pos n s → cross S s → X ^ (p*(H n+1)) ∣ A.1 s) :
    ∀ r, pos n r → cross S r → (Op w (IPMX8.E (-r))).1 = 0 := by
  have h0 (r) (hr : IPMX8.root r) (hn : EIC.wt (weight S) r < 0) :
      basic k (Op w (IPMX8.E r)) = 0 := by
    rcases wt_neg_cases (n := n) S r hr hn with ⟨hs,hc⟩|⟨i,hi,hneg⟩
    · have hval := h.rt _ (Or.inl hs)
      rw [LinearMap.comp_apply,neg_neg] at hval
      exact cut_zero h6 h8 hp hb hab hs hval (hd _ hs hc)
    exact basic_exterior w hw r hr hi hneg
  intro r hr hc
  apply rigid (weight S) _ (Op_word w hw) (basic k) (basic_test k) (basic_H k) h0 _
    ((IPMX8.root_neg_iff _).mpr (pos_root hr))
  rw [EIC.wt_neg]
  exact neg_lt_zero.mpr ((wt_cross S hr).mpr hc)

end IP
end
