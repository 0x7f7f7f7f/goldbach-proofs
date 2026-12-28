import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesCone

/-! Local upper bounds for cubic homogeneous cones over two-dimensional triangles.
Each vertex is stored with its nonnegative score and a common integral denominator.
The cone itself carries a quadratic majorant. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology

/-- The first three coordinates give the unnormalized shares. -/
structure Point where
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ

structure Triangle where
  den : ℕ
  p : Point
  q : Point
  r : Point

def Point.join (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y,p.z+q.z,p.a+q.a⟩

def Point.ok (d : ℕ) (p : Point) : Prop :=
  p.x + p.y + p.z = d ∧ 0 < p.x ∧ 0 < p.y ∧ 0 < p.z

instance (d : ℕ) (p : Point) : Decidable (p.ok d) := by unfold Point.ok; infer_instance

def Triangle.ok (t : Triangle) : Prop :=
  0 < t.den ∧ t.p.ok t.den ∧ t.q.ok t.den ∧ t.r.ok t.den

instance (t : Triangle) : Decidable t.ok := by unfold Triangle.ok; infer_instance

def Triangle.plusDet (t : Triangle) : ℕ :=
  t.p.x*t.q.y*t.r.z + t.p.y*t.q.z*t.r.x + t.p.z*t.q.x*t.r.y

def Triangle.minusDet (t : Triangle) : ℕ :=
  t.p.x*t.q.z*t.r.y + t.p.y*t.q.x*t.r.z + t.p.z*t.q.y*t.r.x

def Triangle.det (t : Triangle) : ℕ := Nat.dist t.plusDet t.minusDet

def Triangle.aSum (t : Triangle) := t.p.a + t.q.a + t.r.a

def precision : ℕ := 1000000000000

def Point.money (p : Point) (s d D : ℕ) :=
  (precision * D * (s+p.a)) / (d * (p.x*p.y*p.z)) + 1

def Triangle.money (t : Triangle) :=
  t.p.money t.aSum t.den t.det + t.q.money t.aSum t.den t.det + t.r.money t.aSum t.den t.det

def Triangle.child (t : Triangle) : Fin 4 → Triangle :=
  ![⟨2*t.den,t.p.join t.p,t.p.join t.q,t.p.join t.r⟩,
    ⟨2*t.den,t.q.join t.p,t.q.join t.q,t.q.join t.r⟩,
    ⟨2*t.den,t.r.join t.p,t.r.join t.q,t.r.join t.r⟩,
    ⟨2*t.den,t.q.join t.r,t.r.join t.p,t.p.join t.q⟩]

def Triangle.price : ℕ → Triangle → ℕ
  | 0, t => t.money
  | m+1, t => (t.child 0).price m + (t.child 1).price m + (t.child 2).price m + (t.child 3).price m

noncomputable section

def Triangle.mat (t : Triangle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(t.p.x : ℝ)/t.den,(t.q.x : ℝ)/t.den,(t.r.x : ℝ)/t.den;
     (t.p.y : ℝ)/t.den,(t.q.y : ℝ)/t.den,(t.r.y : ℝ)/t.den;
     (t.p.z : ℝ)/t.den,(t.q.z : ℝ)/t.den,(t.r.z : ℝ)/t.den]

def Triangle.amps (t : Triangle) : Fin 3 → ℝ :=
  ![(t.p.a : ℝ)/t.den,(t.q.a : ℝ)/t.den,(t.r.a : ℝ)/t.den]

theorem Triangle.det_eq (t : Triangle) : |t.mat.det| = (t.det : ℝ) / (t.den : ℝ)^3 := by
  have he : t.mat.det = ((t.plusDet : ℝ) - t.minusDet) / (t.den : ℝ)^3 := by
    simp [mat,Matrix.det_fin_three,plusDet,minusDet]
    ring
  rw [he,abs_div,abs_of_nonneg (by positivity : 0 ≤ (t.den : ℝ)^3)]
  congr 1
  unfold det Nat.dist
  rcases le_total t.plusDet t.minusDet with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,abs_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem Triangle.mat_ne {t : Triangle} (h : t.ok) (hdet : 0 < t.det) : t.mat.det ≠ 0 := by
  rw [← abs_pos,t.det_eq]
  have ht := h.1
  positivity

theorem Triangle.pos {t : Triangle} (h : t.ok) : ∀ j i, 0 < t.mat j i := by
  obtain ⟨hd, ⟨_,h₁,h₂,h₃⟩, ⟨_,h₄,h₅,h₆⟩, ⟨_,h₇,h₈,h₉⟩⟩ := h
  intro j i
  fin_cases i <;> fin_cases j <;> simp [mat] <;> positivity

theorem Triangle.sums {t : Triangle} (h : t.ok) : ∀ i, ∑ j, t.mat j i = 1 := by
  have hd : (t.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have he (p : Point) (hp : p.ok t.den) :
      (p.x : ℝ)/t.den+p.y/t.den+p.z/t.den = 1 := by
    rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,hp.1,div_self hd]
  intro i
  fin_cases i <;> simp [mat,Fin.sum_univ_three] <;>
    first | exact he t.p h.2.1 | exact he t.q h.2.2.1 | exact he t.r h.2.2.2

def Triangle.patch (t : Triangle) (h : t.ok) (hdet : 0 < t.det) : Patch 3 where
  shape := ⟨t.mat,t.mat⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (mat_ne h hdet)), sums h⟩
  a := t.amps
  ha := by intro i; fin_cases i <;> simp [amps] <;> positivity
  hv := pos h

theorem precision_pos : (0:ℝ) < precision := by norm_num [precision]

theorem Point.vertex_bound {p : Point} {d : ℕ} (hd : 0 < d) (hp : p.ok d) (s D : ℕ) :
    (D:ℝ)/(d:ℝ)^3 * (((s:ℝ)/d+p.a/d) *
      ((p.x:ℝ)/d*(p.y/d)*(p.z/d))⁻¹) ≤ (p.money s d D : ℝ) / precision := by
  have hh : 0 < d * (p.x*p.y*p.z) := by
    obtain ⟨_,h₁,h₂,h₃⟩ := hp
    positivity
  have he : precision * D * (s+p.a) < p.money s d D * (d * (p.x*p.y*p.z)) :=
    (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  rw [show (D:ℝ)/(d:ℝ)^3 * (((s:ℝ)/d+p.a/d) *
      ((p.x:ℝ)/d*(p.y/d)*(p.z/d))⁻¹) =
      D * ((s:ℝ)+p.a) / (d * ((p.x:ℝ)*p.y*p.z)) by
    obtain ⟨_,h₁,h₂,h₃⟩ := hp
    field_simp]
  apply (div_le_div_iff₀ (by exact_mod_cast hh) precision_pos).mpr
  rw [mul_comm _ (precision:ℝ), ← mul_assoc]
  exact_mod_cast he.le

theorem Triangle.price_bound {t : Triangle} (h : t.ok) (hd : 0 < t.det) :
    (t.patch h hd).price ≤ (t.money:ℝ) / precision := by
  have hs (a b : Fin 3 → ℝ) :
      (∑ i, a i * ((∑ j, b j) + b i)) = ∑ i, ((∑ j, a j)+a i)*b i := by
    simp only [Fin.sum_univ_three]
    ring
  have ha : (∑ i, t.amps i) = (t.aSum:ℝ)/t.den := by
    simp [amps,aSum,Fin.sum_univ_three,add_div]
  rw [Patch.price, hs]
  simp only [patch,t.det_eq,ha,Finset.mul_sum, money,Nat.cast_add,add_div]
  rw [Fin.sum_univ_three]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simpa [Simplex.vertexWeight,mat,amps,Fin.prod_univ_three] using
      Point.vertex_bound h.1 h.2.1 t.aSum t.det
  · simpa [Simplex.vertexWeight,mat,amps,Fin.prod_univ_three] using
      Point.vertex_bound h.1 h.2.2.1 t.aSum t.det
  · simpa [Simplex.vertexWeight,mat,amps,Fin.prod_univ_three] using
      Point.vertex_bound h.1 h.2.2.2 t.aSum t.det

def Triangle.mix (t : Triangle) (w : Fin 3 → ℝ) (u : Point → ℕ) :=
  (w 0 * u t.p + w 1 * u t.q + w 2 * u t.r) / t.den

def Triangle.covers (t : Triangle) (z : Fin 3 → ℝ) (F : ℝ) : Prop :=
  ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ w 0 + w 1 + w 2 = 1 ∧
    z 0 = t.mix w Point.x ∧ z 1 = t.mix w Point.y ∧ z 2 = t.mix w Point.z ∧
    |F| ≤ t.mix w Point.a

theorem Triangle.toPatch {t : Triangle} {z : Fin 3 → ℝ} {F : ℝ}
    (hc : t.covers z F) (h : t.ok) (hd : 0 < t.det) : (t.patch h hd).covers z F := by
  obtain ⟨w,hw,h1,hx,hy,hz,hF⟩ := hc
  refine ⟨w,hw, by rw [Fin.sum_univ_three]; exact h1, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [Triangle.patch,Triangle.mat,Fin.sum_univ_three]
    · rw [hx,mix]; ring
    · rw [hy,mix]; ring
    · rw [hz,mix]; ring
  · refine hF.trans (le_of_eq ?_)
    simp [patch,amps,mix,Fin.sum_univ_three]
    ring

theorem Triangle.subdivide (t : Triangle) (w : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : w 0 + w 1 + w 2 = 1) :
    ∃ i : Fin 4, ∃ v : Fin 3 → ℝ, (∀ j, 0 ≤ v j) ∧ v 0 + v 1 + v 2 = 1 ∧
      ∀ f : Point → ℕ, (∀ u u', f (u.join u') = f u + f u') →
        t.mix w f = (t.child i).mix v f := by
  have h0 := hw 0
  have h1' := hw 1
  have h2 := hw 2
  by_cases hp : 1 ≤ 2 * w 0
  · refine ⟨0,![2*w 0-1,2*w 1,2*w 2],?_,?_,?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp; linarith
    · intro f hf
      simp [mix,child,hf]
      rw [show 2*w 0-1 = w 0-w 1-w 2 by linarith]
      ring
  by_cases hq : 1 ≤ 2 * w 1
  · refine ⟨1,![2*w 0,2*w 1-1,2*w 2],?_,?_,?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp; linarith
    · intro f hf
      simp [mix,child,hf]
      rw [show 2*w 1-1 = w 1-w 0-w 2 by linarith]
      ring
  by_cases hr : 1 ≤ 2 * w 2
  · refine ⟨2,![2*w 0,2*w 1,2*w 2-1],?_,?_,?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp; linarith
    · intro f hf
      simp [mix,child,hf]
      rw [show 2*w 2-1 = w 2-w 0-w 1 by linarith]
      ring
  refine ⟨3,![1-2*w 0,1-2*w 1,1-2*w 2],?_,?_,?_⟩
  · intro j; fin_cases j <;> simp <;> linarith
  · simp; linarith
  · intro f hf
    simp [mix,child,hf]
    rw [show 1-2*w 0 = w 1+w 2-w 0 by linarith,
      show 1-2*w 1 = w 0+w 2-w 1 by linarith,
      show 1-2*w 2 = w 0+w 1-w 2 by linarith]
    ring

theorem Triangle.child_cover {t : Triangle} {z : Fin 3 → ℝ} {F : ℝ}
    (h : t.covers z F) : ∃ i, (t.child i).covers z F := by
  obtain ⟨w,hw,h1,hx,hy,hz,hF⟩ := h
  obtain ⟨i,v,hv,hv',he⟩ := t.subdivide w hw h1
  exact ⟨i,v,hv,hv',hx.trans (he _ (fun _ _ => rfl)),hy.trans (he _ (fun _ _ => rfl)),
    hz.trans (he _ (fun _ _ => rfl)),hF.trans_eq (he _ (fun _ _ => rfl))⟩

def Triangle.good : ℕ → Triangle → Bool
  | 0, t => decide (t.ok ∧ 0 < t.det)
  | m+1, t => (t.child 0).good m && (t.child 1).good m &&
      (t.child 2).good m && (t.child 3).good m

/-- A certificate of a cone majorant with integral at most `a / precision`. -/
def Triangle.Charged (t : Triangle) (a : ℕ) : Prop :=
  ∃ g : (Fin 3 → ℝ) → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
    (∫ x, g x) ≤ (a:ℝ)/precision ∧
    (∀ z F, t.covers z F → ∀ r : ℝ, 0 < r →
      kernel 2 r * (|F| / ∏ j, z j) ≤ g (r • z))

theorem Triangle.charged {m : ℕ} {t : Triangle} (h : t.good m = true) :
    t.Charged (t.price m) := by
  induction m generalizing t with
  | zero =>
    simp only [good,decide_eq_true_eq] at h
    let T := t.patch h.1 h.2
    refine ⟨T.bound,T.integrable,T.nonneg,T.integral.le.trans (t.price_bound h.1 h.2),?_⟩
    intro z F hc r hr
    obtain ⟨w,hw,hw',hwz,hwv⟩ := Triangle.toPatch hc h.1 h.2
    exact T.shape.cap_bound T.hv T.ha hw hw' hwz hwv hr
  | succ m ih =>
    simp only [good,Bool.and_eq_true] at h
    have h1 (i : Fin 4) : (t.child i).Charged ((t.child i).price m) := by
      apply ih
      fin_cases i
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    unfold Charged at h1
    choose g hg hn hp hc using h1
    refine ⟨fun x => ∑ i, g i x,integrable_finsetSum _ (fun i _ => hg i),
      fun x => sum_nonneg fun i _ => hn i x,?_,?_⟩
    · rw [integral_finsetSum _ (fun i _ => hg i)]
      refine (sum_le_sum (fun i _ => hp i)).trans_eq ?_
      simp [price,Fin.sum_univ_four,add_div]
    · intro z F hz r hr
      obtain ⟨i,hi⟩ := Triangle.child_cover hz
      exact (hc i z F hi r hr).trans (single_le_sum (f := fun j => g j (r • z))
        (fun j _ => hn j _) (mem_univ i))

theorem list_charged {m : ℕ} {s : List Triangle} (h : s.all (Triangle.good m) = true) :
    ∃ g : (Fin 3 → ℝ) → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, g x) ≤ ((s.map (Triangle.price m)).sum : ℕ)/ (precision:ℝ) ∧
      (∀ t ∈ s, ∀ z F, t.covers z F → ∀ r : ℝ, 0 < r →
        kernel 2 r * (|F| / ∏ j, z j) ≤ g (r • z)) := by
  induction s with
  | nil => exact ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,by simp,by simp⟩
  | cons t s ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨f,hf,hfn,hfp,hfc⟩ := Triangle.charged h.1
    obtain ⟨g,hg,hgn,hgp,hgc⟩ := ih h.2
    refine ⟨f+g,hf.add hg,fun x => add_nonneg (hfn x) (hgn x),?_,?_⟩
    · rw [integral_add' hf hg]
      simpa [add_div] using add_le_add hfp hgp
    · intro u hu z F hc r hr
      rcases List.mem_cons.mp hu with rfl | h'
      · exact (hfc z F hc r hr).trans (le_add_of_nonneg_right (hgn _))
      · exact (hgc u h' z F hc r hr).trans (le_add_of_nonneg_left (hfn _))

theorem triangle_bound {m : ℕ} {s : List Triangle} (h : s.all (Triangle.good m) = true)
    (hc : ∀ᵐ z, z ∈ domain (1/9) 2 → value 2 z ≠ 0 →
      ∃ t ∈ s, t.covers (complete z) (value 2 z)) :
    (24:ℝ) * part 2 ≤ ((s.map (Triangle.price m)).sum : ℕ)/ (precision:ℝ) := by
  obtain ⟨g,hg,hn,hp,hg'⟩ := list_charged h
  have he : part 2 = ∫ z, integrand 2 z :=
    (integral_indicator (measurableSet_domain _ _)).symm
  rw [he,show (24:ℝ) = ((2+2).factorial : ℝ) by norm_num [Nat.factorial]]
  refine le_trans (radial_bound 2 (measurable_integrand 2) integrand_nonneg hg ?_) hp
  filter_upwards [ae_norm hc] with x hx
  let r := (split x).2
  let z := r⁻¹ • (split x).1
  change kernel 2 r * integrand 2 z ≤ _
  by_cases hr : 0 < r
  swap
  · have hk : kernel 2 r = 0 := by
      rcases (le_of_not_gt hr).eq_or_lt with he | he
      · simp [kernel,he]
      · simp [kernel,he.not_ge]
    simpa only [hk,zero_mul] using hn x
  by_cases hz : z ∈ domain (1/9) 2
  swap
  · rw [integrand,Set.indicator_of_notMem hz,mul_zero]
    exact hn _
  rw [integrand,Set.indicator_of_mem hz]
  by_cases hv : value 2 z = 0
  · rw [hv,abs_zero,zero_div,mul_zero]
    exact hn _
  obtain ⟨t,ht,ht'⟩ := hx hr hz hv
  have hxr : x = r • complete z := unsplit hr
  rw [hxr]
  exact hg' t ht _ _ ht' r hr

end
end AdjacentPair.Shares.Cone
