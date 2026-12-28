import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Arithmetic
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Genus
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover1

-- Twists.Packet.Cover
section

/-!
Pass from Γ₀(32) to the principal subgroup in Orbit.Complete.
The deck labels are the reductions of the integral Γ₀(32) matrices
modulo the central sign. We count actual reductions, so surjectivity
of reduction on an auxiliary matrix group is unnecessary.
-/

namespace HqqPT.Packet

open HqqTwin HqqTwin.CM Matrix UpperHalfPlane Modular Modular.HqqCM Orbit Finset ModularGroup
open scoped Classical MatrixGroups
noncomputable section

variable {N s : ℕ} {g h : SL(2,ℤ)} {x y z : Node}

def At32 (g : SL(2,ℤ)) : Prop := (32 : ℤ) ∣ g 1 0

theorem At32.mul (hg : At32 g) (hh : At32 h) : At32 (g*h) := by
  change (32 : ℤ) ∣ ((g : IM) * (h : IM)) 1 0
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)

theorem At32.inv (hg : At32 g) : At32 g⁻¹ := by
  change (32 : ℤ) ∣ (g : IM).adjugate 1 0
  simpa [adjugate_fin_two] using dvd_neg.mpr (show (32 : ℤ) ∣ g 1 0 from hg)

theorem at32_of_red (hn : 32 ∣ N) (he : red N g = 1) : At32 g := by
  have hz : (g 1 0 : ZMod N) = 0 := by
    simpa using congrArg (fun M : FM N => M 1 0) he
  exact dvd_trans (show (32 : ℤ) ∣ N by exact_mod_cast hn)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

/-- A witness for transport, including its action on the matrix. -/
structure Sends (g : SL(2,ℤ)) (x y : Node) : Prop where
  point : g • x.2 = y.2
  mat : y.1 * (g : IM) = (g : IM) * x.1

private theorem inv_left (g : SL(2,ℤ)) : ((g⁻¹ : SL(2,ℤ)) : IM) * (g : IM) = 1 := by
  rw [← sl_mul,inv_mul_cancel]
  rfl

private theorem inv_right (g : SL(2,ℤ)) : (g : IM) * ((g⁻¹ : SL(2,ℤ)) : IM) = 1 := by
  rw [← sl_mul,mul_inv_cancel]
  rfl

theorem Sends.trans (h₁ : Sends g x y) (h₂ : Sends h y z) : Sends (h*g) x z := by
  constructor
  · rw [mul_smul,h₁.point,h₂.point]
  · rw [sl_mul,← Matrix.mul_assoc,h₂.mat,Matrix.mul_assoc,h₁.mat,Matrix.mul_assoc]

theorem Sends.inv (hg : Sends g x y) : Sends g⁻¹ y x := by
  constructor
  · rw [← hg.point,inv_smul_smul]
  · calc
      _ = ((g⁻¹ : SL(2,ℤ)) : IM) * ((g : IM) * x.1) * ((g⁻¹ : SL(2,ℤ)) : IM) := by
        rw [← Matrix.mul_assoc,inv_left,one_mul]
      _ = _ := by rw [← hg.mat,Matrix.mul_assoc,Matrix.mul_assoc,inv_right,mul_one]

theorem Sends.neg (hg : Sends g x y) : Sends (-g) x y := by
  constructor
  · rw [SL_neg_smul,hg.point]
  · change y.1 * -(g : IM) = -(g : IM) * x.1
    rw [mul_neg,neg_mul,hg.mat]

theorem Sends.unique (h₁ : Sends g x y) (h₂ : Sends g x z) : y = z := by
  refine Prod.ext ?_ (h₁.point.symm.trans h₂.point)
  have he := congrArg (fun M : IM => M * ((g⁻¹ : SL(2,ℤ)) : IM)) (h₁.mat.trans h₂.mat.symm)
  simpa only [Matrix.mul_assoc,inv_right,mul_one] using he

theorem send_pure (hx : Orbit.Pure s x) (g : SL(2,ℤ)) : ∃ y, Orbit.Pure s y ∧ Sends g x y := by
  let Y : IM := (g : IM) * x.1 * ((g⁻¹ : SL(2,ℤ)) : IM)
  have hi : IsIsogeny g x.2 (g • x.2) := isIsogeny_coe_iff.mpr rfl
  have hi' : IsIsogeny (g⁻¹ : SL(2,ℤ)) (g • x.2) x.2 := isIsogeny_coe_iff.mpr (inv_smul_smul _ _)
  refine ⟨(Y,g • x.2),⟨?_,(hi.mul hx.2.1).mul hi',?_⟩,rfl,?_⟩
  · change Y.det = _
    unfold Y
    rw [det_mul,det_mul,g.det_coe,(g⁻¹).det_coe,hx.1,one_mul,mul_one]
  · change Y.trace = 0
    unfold Y
    rw [trace_mul_comm,← Matrix.mul_assoc,inv_left,one_mul,hx.2.2]
  · change Y * (g : IM) = _
    unfold Y
    rw [Matrix.mul_assoc,inv_left,mul_one]

/-- An integral determinant-one matrix in Γ₀(32) has trace 2 mod 4.
The fixed-point eigenvalue is therefore real, forcing the lower left
entry to vanish. This removes the central ambiguity and no more. -/
theorem stabilizer (hg : At32 g) {w : ℍ} (hw : g • w = w) : g = 1 ∨ g = -1 := by
  have hd := g.det_coe
  rw [det_fin_two] at hd
  have ha : (g 0 0 * g 1 1) % 4 = 1 := by
    have h : (4 : ℤ) ∣ g 0 1 * g 1 0 :=
      dvd_mul_of_dvd_right (dvd_trans (by decide : (4 : ℤ) ∣ 32) hg) _
    omega
  have ht : (g : IM).trace % 4 = 2 := by
    rw [trace_fin_two]
    rw [Int.mul_emod] at ha
    rcases (show g 0 0 % 4 = 0 ∨ g 0 0 % 4 = 1 ∨ g 0 0 % 4 = 2 ∨ g 0 0 % 4 = 3 by omega)
      with h|h|h|h <;> rw [h] at ha <;> omega
  have hn : 0 ≤ ((g : IM).trace : ℝ)^2 - 4 := by
    have h : (g : IM).trace ≤ -2 ∨ 2 ≤ (g : IM).trace := by omega
    rcases h with h|h
    · have : ((g : IM).trace : ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith
    · have : (2 : ℝ) ≤ (g : IM).trace := by exact_mod_cast h
      nlinarith
  have hm := move_sl g w
  rw [hw] at hm
  have hc := hm.characteristic
  rw [g.det_coe,Int.cast_one] at hc
  have hs : (2*scale g w - ((g : IM).trace : ℂ))^2 =
      (↑(Real.sqrt (((g : IM).trace : ℝ)^2 - 4)) : ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hn]
    push_cast
    linear_combination 4*hc
  have hz : g 1 0 = 0 := by
    have hi : (2*scale g w - ((g : IM).trace : ℂ)).im = 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> simp [h]
    simp [scale,Complex.mul_im,w.im_pos.ne'] at hi
    exact hi
  rw [hz,mul_zero,sub_zero] at hd
  have hu : g 1 1 = 1 ∨ g 1 1 = -1 :=
    Int.isUnit_iff.mp ⟨⟨g 1 1,g 0 0,(mul_comm _ _).trans hd,hd⟩,rfl⟩
  rcases hu with he|he
  · left
    apply Subtype.ext
    apply hm.unique
    constructor <;> simp [scale,hz,he]
  · right
    apply Subtype.ext
    apply hm.unique
    change Move (-(1 : IM)) w w _
    constructor <;> simp [scale,hz,he]

def label (N : ℕ) (g : SL(2,ℤ)) : Finset (FM N) := {red N g, -red N g}

theorem label_eq : label N g = label N h ↔ red N g = red N h ∨ red N g = -red N h := by
  constructor
  · intro e
    have hmem : red N g ∈ label N h := by rw [← e]; exact mem_insert_self _ _
    simpa [label] using hmem
  · rintro (e|e) <;> simp [label,e,Finset.pair_comm]

theorem label_unique (hg : At32 g) (hh : At32 h) (h₁ : Sends g x y) (h₂ : Sends h x y) :
    label N g = label N h := by
  have hs := stabilizer (hh.inv.mul hg) (h₁.trans h₂.inv).point
  apply label_eq.mpr
  have he : h*(h⁻¹*g) = g := by group
  rcases hs with e|e
  · rw [e,mul_one] at he
    exact Or.inl (congrArg (fun a : SL(2,ℤ) => red N a) he.symm)
  · rw [e,mul_neg,mul_one] at he
    rw [← he]
    exact Or.inr (map_neg (red N) (h : IM))

theorem label_similar (h₁ : Sends g x y) (h₂ : Sends h x z) (he : label N h = label N g) :
    Orbit.Similar N y z := by
  have aux {a : SL(2,ℤ)} (ha : Sends a x z) (e : red N a = red N g) : Orbit.Similar N y z := by
    have h' := h₁.inv.trans ha
    refine ⟨_,?_,h'.point,h'.mat⟩
    rw [sl_mul,map_mul,e,← map_mul,inv_right,map_one]
  rcases label_eq.mp he with e|e
  · exact aux h₂ e
  · apply aux h₂.neg
    change red N (-(h : IM)) = _
    rw [map_neg,e,neg_neg]

variable [NeZero N]

def deck (N : ℕ) [NeZero N] : Finset (Finset (FM N)) :=
  univ.filter fun a => ∃ g : SL(2,ℤ), At32 g ∧ label N g = a

theorem deck_pos (N : ℕ) [NeZero N] : 0 < (deck N).card :=
  card_pos.mpr ⟨label N 1,mem_filter.mpr ⟨mem_univ _,1,by simp [At32],rfl⟩⟩

private theorem hit {S : Finset Node} (hn : 32 ∣ N) (hS : Orbit.Complete N (Orbit.Pure s) S)
    (hx : Orbit.Pure s x) (a : deck N) :
    ∃ y : S, ∃ g : SL(2,ℤ), At32 g ∧ label N g = a.val ∧ Sends g x y.val := by
  obtain ⟨g,hg,he⟩ := (mem_filter.mp a.property).2
  obtain ⟨v,hv,hgv⟩ := send_pure hx g
  obtain ⟨y,⟨hy,h,hred,hp,hm⟩,_⟩ := hS.2 v hv
  have hhy : Sends h v y := ⟨hp,hm⟩
  refine ⟨⟨y,hy⟩,h*g,(at32_of_red hn hred).mul hg,?_,hgv.trans hhy⟩
  rw [← he,label_eq]
  left
  rw [sl_mul,map_mul,hred,one_mul]

/-- Lift a complete list of the contributing Γ₀(32)-orbits. It is enough
to cover the nonzero summands, even if some selected values also vanish. -/
theorem cover_sum {I : Type} [Fintype I] {S : Finset Node} (hn : 32 ∣ N)
    (hS : Orbit.Complete N (Orbit.Pure s) S) (Q : I → Node) (f : Node → ℂ)
    (hq : ∀ i, Orbit.Pure s (Q i))
    (hinj : ∀ i j g, At32 g → Sends g (Q i) (Q j) → i = j)
    (hcov : ∀ y, Orbit.Pure s y → f y ≠ 0 → ∃ i g, At32 g ∧ Sends g (Q i) y)
    (hval : ∀ i g y, At32 g → Sends g (Q i) y → f y = f (Q i)) :
    ∑ y ∈ S, f y = ((deck N).card : ℂ) * ∑ i, f (Q i) := by
  choose k hk using fun a : I × ↥(deck N) => hit hn hS (hq a.1) a.2
  let r (a : I × ↥(deck N)) : Node := (k a).val
  have hi : Function.Injective r := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hab
    obtain ⟨g,hg,eg,hx⟩ := hk (i,a)
    obtain ⟨h,hh,eh,hy⟩ := hk (j,b)
    change Sends g (Q i) (r (i,a)) at hx
    change Sends h (Q j) (r (j,b)) at hy
    rw [hab] at hx
    have e := hinj i j _ (hh.inv.mul hg) (hx.trans hy.inv)
    subst j
    have : a = b := Subtype.ext (eg.symm.trans ((label_unique hg hh hx hy).trans eh))
    rw [this]
  have sub : univ.image r ⊆ S := image_subset_iff.mpr fun a _ => (k a).property
  have hzero (y : Node) (hy : y ∈ S) (he : y ∉ univ.image r) : f y = 0 := by
    by_contra hv
    obtain ⟨i,g,hg,hgy⟩ := hcov y (hS.1 _ hy) hv
    let a : deck N := ⟨label N g,mem_filter.mpr ⟨mem_univ _,g,hg,rfl⟩⟩
    obtain ⟨h,_,eh,hh⟩ := hk (i,a)
    have hs := label_similar hgy hh eh
    have idy : Orbit.Similar N y y := ⟨1,by simp,one_smul _ _,by simp⟩
    have eq := (hS.2 y (hS.1 _ hy)).unique ⟨(k (i,a)).property,hs⟩ ⟨hy,idy⟩
    exact he (mem_image.mpr ⟨(i,a),mem_univ _,eq⟩)
  rw [← sum_subset sub hzero,sum_image hi.injOn]
  calc
    _ = ∑ a : I × ↥(deck N), f (Q a.1) := by
      refine sum_congr rfl fun a _ => ?_
      obtain ⟨g,hg,_,he⟩ := hk a
      exact hval a.1 g _ hg he
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp [nsmul_eq_mul]

end
end HqqPT.Packet

end

-- Twists.Packet.Marks
section

/-!
The two oriented CM branches at level 32. See RankTheory/Analytic.md
(indefinite input) and CurveNotes.md. We keep the point z and the mark
of (1+√−s)/2, as in HqqDenominatorGuard.MarkedLattices. For the standard
branch the four coordinates of Curve.mapPt start at 2z. The last step
from 16z to 32z also identifies the j-label of the Fricke branch.
-/

namespace HqqPT.Packet

open HqqTwin HqqTwin.CM Matrix UpperHalfPlane Modular Modular.HqqCM
open scoped Classical MatrixGroups
noncomputable section

variable {s : ℕ} {z w : ℍ} {X Y : IM} {j : ℂ} {o : Bool}

/-- The branch bit is the parity of the upper left entry of the mark.
For the traceless matrix 2X−1 it records the two residues −1 and 1 mod 4. -/
structure Branch (s : ℕ) (o : Bool) (z : ℍ) (X : IM) : Prop where
  mark : Mark s z X
  lower : (32 : ℤ) ∣ X 1 0
  parity : X 0 0 % 2 = if o then 1 else 0

theorem mark_trace (hs : 0 < s) (hx : Mark s z X) : X 0 0 + X 1 1 = 1 := by
  simpa only [Matrix.trace_fin_two] using (trace_det hs hx).1

/-- Lift the chosen 2-adic line one digit. The lower translation by m
preserves normality, and switches exactly the next digit. -/
private theorem raise_line (hx : Normal s z X) {m : ℤ} (hm : 2 ∣ m) (hd : m ∣ X 1 0) :
    ∃ w Y, Normal s w Y ∧ (2*m) ∣ Y 1 0 ∧ jInvariant w = jInvariant z := by
  by_cases h : 2*m ∣ X 1 0
  · exact ⟨z,X,hx,h,rfl⟩
  obtain ⟨Y,hy,he⟩ := sl_mark hx.1 (Curve.lower m)
  have e : red 2 (Curve.lower m) = 1 := by
    have hz : (m : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mpr (by simpa using hm)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Curve.lower,hz]
  have hr := congrArg (red 2) he
  rw [map_mul,map_mul,e,one_mul,mul_one,hx.2] at hr
  refine ⟨_,Y,⟨hy,hr.symm⟩,?_,Genus.j_sl _ _⟩
  obtain ⟨k,hk⟩ := hd
  have ho : ¬ 2 ∣ k := by
    rintro ⟨r,hr⟩
    exact h ⟨r,by rw [hk,hr]; ring⟩
  have hb := congrArg (fun M : IM => M 1 0) he
  simp [Curve.lower,Matrix.mul_apply,Fin.sum_univ_two] at hb
  have h₀ := hx.entries.1
  have h₁ := (show Normal s (Curve.lower m • z) Y from ⟨hy,hr.symm⟩).entries.2.2.2
  obtain ⟨t,ht⟩ := (show 2 ∣ X 0 0 + k - Y 1 1 by omega)
  refine ⟨t,?_⟩
  rw [hk] at hb
  linear_combination -hb + m*ht

theorem standard (h8 : s % 8 = 7) (hj : j ∈ Genus.packet s) :
    ∃ z X, Branch s false z X ∧ jInvariant z = j := by
  obtain ⟨a,A,ha,ea,h4⟩ := Genus.ready h8 hj
  obtain ⟨b,B,hb,h8',eb⟩ := raise_line ha (by decide) h4
  obtain ⟨c,C,hc,h16,ec⟩ := raise_line hb (by decide) h8'
  obtain ⟨z,X,hz,h32,ez⟩ := raise_line hc (by decide) h16
  exact ⟨z,X,⟨hz.1,h32,Int.emod_eq_zero_of_dvd hz.entries.1⟩,ez.trans (ec.trans (eb.trans ea))⟩

/-- Division of the lower left entry by two makes the first mark
normal even when the original upper right entry was odd. -/
private theorem lift_twice (hs : 0 < s) (hx : Mark s z X) (h₀ : X 0 0 % 2 = 0)
    {m : ℤ} (hm : 2 ∣ m) (hl : 2*m ∣ X 1 0) :
    ∃ Y, Normal s (twice z) Y ∧ m ∣ Y 1 0 := by
  obtain ⟨k,hk⟩ := hl
  let Y : IM := !![X 0 0,2*X 0 1;m*k,X 1 1]
  have h : double * X = Y * double := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,double,Y,hk] <;> ring
  refine ⟨Y,⟨hx.transport (double_move z) one_ne_zero h,?_⟩,dvd_mul_right _ _⟩
  have hx₀ : (X 0 0 : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  have hx₁ : (X 1 1 : ZMod 2) = 1 := by
    have he := congrArg (Int.castRingHom (ZMod 2)) (mark_trace hs hx)
    simpa [hx₀] using he
  have hm' : (m : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using hm)
  have h₂ : (2 : ZMod 2) = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y,D,hx₀,hx₁,h₂,hm']

theorem start (hs : Squarefree s) (h8 : s % 8 = 7) (hx : Branch s false z X) :
    Genus.step s (jInvariant z) = jInvariant (twice z) := by
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  have hj : jInvariant z ∈ Genus.packet s := (Genus.mem_packet hpos).mpr ⟨_,_,hx.mark,rfl⟩
  obtain ⟨w,W,hw,ew,_⟩ := Genus.ready h8 hj
  obtain ⟨g,hg⟩ := Genus.orbits.mp ew
  have hm := move_sl g w
  rw [hg] at hm
  have hc := hw.1.intertwine hx.mark hm
  have hh := congrArg (fun M : IM => M 1 0) hc
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at hh
  have ha := hw.entries.1
  have hb := hw.entries.2.2.1
  have hd := hx.lower
  have he : X 0 0 % 2 = 0 := hx.parity
  have ht := mark_trace hpos hx.mark
  have hdv : (2 : ℤ) ∣ g 1 0 := by
    have hdiv : (2 : ℤ) ∣ g 1 0 * (X 1 1 - W 0 0) := by
      rw [show g 1 0 * (X 1 1 - W 0 0) = g 1 1 * W 1 0 - X 1 0 * g 0 0 by
        linear_combination -hh]
      exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left (by omega) _)
    obtain ⟨r,hr⟩ := (show (2 : ℤ) ∣ X 1 1 - W 0 0 - 1 by omega)
    rw [show g 1 0 * (X 1 1 - W 0 0) = g 1 0 + 2*(g 1 0*r) by
      linear_combination g 1 0 * hr] at hdiv
    omega
  obtain ⟨m,he⟩ := hdv
  obtain ⟨δ,_,_,hδ⟩ := Curve.twice_sl g he
  rw [← ew,(Genus.coordinates hs h8 hw).1,hg.symm,hδ,Genus.j_sl]

/-- The fifth j-step exchanges branches by Fricke. -/
def jump (s : ℕ) (o : Bool) (j : ℂ) : ℂ :=
  if o then Genus.step s (Genus.step s (Genus.step s (Genus.step s (Genus.step s j)))) else j

theorem jump_bij (hs : Squarefree s) (h8 : s % 8 = 7) (o : Bool) :
    Set.BijOn (jump s o) (↑(Genus.packet s) : Set ℂ) (↑(Genus.packet s) : Set ℂ) := by
  have h := Genus.step_bij hs h8
  cases o
  · exact Set.bijOn_id _
  · exact h.comp (h.comp (h.comp (h.comp h)))

theorem path (hs : Squarefree s) (h8 : s % 8 = 7) (hx : Branch s false z X) :
    Curve.mapPt z = Genus.pt s (Genus.step s (jInvariant z)) ∧
    jInvariant (Curve.W z) = jump s true (jInvariant z) := by
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨A,ha,h16⟩ := lift_twice hpos hx.mark hx.parity (m := 16) (by decide) hx.lower
  obtain ⟨B,hb,h₈⟩ := lift_twice hpos ha.1 (Int.emod_eq_zero_of_dvd ha.entries.1)
    (m := 8) (by decide) h16
  obtain ⟨C,hc,h₄⟩ := lift_twice hpos hb.1 (Int.emod_eq_zero_of_dvd hb.entries.1)
    (m := 4) (by decide) h₈
  obtain ⟨D,hd,_⟩ := lift_twice hpos hc.1 (Int.emod_eq_zero_of_dvd hc.entries.1)
    (m := 2) (by decide) h₄
  obtain ⟨a,a',_⟩ := Genus.coordinates hs h8 ha
  obtain ⟨b,b',_⟩ := Genus.coordinates hs h8 hb
  obtain ⟨c,c',_⟩ := Genus.coordinates hs h8 hc
  obtain ⟨d,_,_⟩ := Genus.coordinates hs h8 hd
  have h := Genus.charts hs h8
  constructor
  · rw [Curve.mapPt_eq _ (h.good _ _ ha.1) (h.good _ _ hb.1) (h.good _ _ hc.1) (h.good _ _ hd.1)]
    unfold Genus.pt PathData.path
    rw [start hs h8 hx,a,b,c,a',b',c',(Genus.coordinates hs h8 hd).2.1]
  · rw [Curve.W,Genus.j_sl,jump,ite_eq_left rfl,start hs h8 hx,a,b,c,d]

theorem fricke (hs : 0 < s) (hx : Branch s false z X) :
    ∃ Y, Branch s true (Curve.W z) Y := by
  obtain ⟨m,hm⟩ := hx.lower
  let Y : IM := !![X 1 1,-m;-32*X 0 1,X 0 0]
  let R : IM := !![0,-1;32,0]
  have he : R * X = Y * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R,Y,Matrix.mul_apply,Fin.sum_univ_two,hm] <;> ring
  have hn : 32*(z : ℂ) ≠ 0 := mul_ne_zero (by norm_num) z.ne_zero
  have hw : Move R z (Curve.W z) (32*(z : ℂ)) := by
    constructor
    · simp [R,Curve.coe_W,mul_div_cancel₀ _ hn]
    · simp [R]
  refine ⟨Y,hx.mark.transport hw hn he,⟨-X 0 1,by simp [Y]⟩,?_⟩
  have h₀ : X 0 0 % 2 = 0 := hx.parity
  have ht := mark_trace hs hx.mark
  change X 1 1 % 2 = 1
  omega

end
end HqqPT.Packet

/-!
From the trace-zero fixed points to the maximal-order marks.
For s ≡ 7 mod 8 the two eigenvalues ±√−s distinguish the two matrices
at the same point. The parity of the top left entry of a mark separates
the two choices at 2. These two bits and j are complete Γ₀(32)-invariants.
-/

namespace HqqPT.Packet

open HqqTwin HqqTwin.CM Matrix UpperHalfPlane Modular Modular.HqqCM Orbit
open scoped Classical MatrixGroups
noncomputable section

variable {s : ℕ} {X Y A : IM} {z w : ℍ} {e d o r : Bool} {g : SL(2,ℤ)}

/-- The matrix 2X−1, with its four entries explicit. -/
def cut (X : IM) : IM := !![2*X 0 0-1,2*X 0 1;2*X 1 0,2*X 1 1-1]

def node (e : Bool) (z : ℍ) (X : IM) : Node := (if e then -cut X else cut X,z)

theorem cut_move : Mark s z X ↔ Move (cut X) z z (rad s) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    unfold alpha at h₁ h₂
    constructor
    · simp [cut]
      linear_combination 2*h₁
    · simp [cut]
      linear_combination 2*h₂
  · rintro ⟨h₁,h₂⟩
    simp [cut] at h₁ h₂
    constructor
    · unfold alpha
      linear_combination h₁/2
    · unfold alpha
      linear_combination h₂/2

private theorem neg_move {a : ℂ} (h : Move A z z a) : Move (-A) z z (-a) := by
  constructor
  · simp only [Matrix.neg_apply,Int.cast_neg]
    linear_combination -h.top
  · simp only [Matrix.neg_apply,Int.cast_neg]
    linear_combination -h.bot

theorem eigen (hx : Mark s z X) (e : Bool) :
    Move (node e z X).1 z z (if e then -rad s else rad s) := by
  cases e
  · exact cut_move.mp hx
  · exact neg_move (cut_move.mp hx)

theorem node_pure (hs : 0 < s) (hx : Mark s z X) (e : Bool) :
    Orbit.Pure s (node e z X) := by
  have hm := eigen hx e
  have ht : (node e z X).1.trace = 0 := by
    have h := mark_trace hs hx
    cases e <;> simp [node,cut,Matrix.trace_fin_two] <;> omega
  have hd : (node e z X).1.det = (s : ℤ) := by
    have hc := hm.characteristic
    have hsq : (if e then -rad s else rad s)^2 = -(s : ℂ) := by
      split <;> simp [rad_sq]
    rw [ht,Int.cast_zero,zero_mul,sub_zero,hsq] at hc
    have he : ((node e z X).1.det : ℂ) = (s : ℂ) := by linear_combination hc
    exact_mod_cast he
  have hn : rad s ≠ 0 := by
    intro hz
    have hi := rad_im s
    rw [hz,Complex.zero_im] at hi
    exact (Real.sqrt_pos_of_pos (show (0:ℝ) < s by positivity)).ne hi
  exact ⟨hd,iso_of_move hm (by split <;> simp [hn]),ht⟩

/-- The congruences are precisely those needed to divide 1+A by 2.
The sign of the eigenvalue chooses whether to start with A or −A. -/
private theorem recover_mark (hm : Move A z z (rad s)) (ht : A.trace = 0)
    (ha : A 0 0 % 2 = 1) (hb : A 0 1 % 2 = 0) (hc : (64 : ℤ) ∣ A 1 0) :
    ∃ o X, Branch s o z X ∧ cut X = A := by
  rw [trace_fin_two] at ht
  let X : IM := !![(1+A 0 0)/2,A 0 1/2;A 1 0/2,(1+A 1 1)/2]
  have e : cut X = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut,X] <;> omega
  have hx : Mark s z X := cut_move.mpr (by rw [e]; exact hm)
  have hl : (32 : ℤ) ∣ X 1 0 := by change (32 : ℤ) ∣ A 1 0/2; omega
  by_cases h : X 0 0 % 2 = 0
  · exact ⟨false,X,⟨hx,hl,h⟩,e⟩
  · exact ⟨true,X,⟨hx,hl,by change X 0 0 % 2 = 1; omega⟩,e⟩

theorem recover {x : Node} (hx : Orbit.Pure s x) (ha : x.1 0 0 % 2 = 1)
    (hb : x.1 0 1 % 2 = 0) (hc : (64 : ℤ) ∣ x.1 1 0) :
    ∃ o e z X, Branch s o z X ∧ x = node e z X := by
  have hm := move_of_iso hx.2.1
  have he := hm.characteristic
  rw [hx.1,hx.2.2,Int.cast_zero,zero_mul,sub_zero,Int.cast_natCast] at he
  have hs : rowValue x.1 1 x.2 ^ 2 = rad s ^ 2 := by
    rw [rad_sq]
    linear_combination he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h] at hm
    obtain ⟨o,X,hx',e⟩ := recover_mark hm hx.2.2 ha hb hc
    exact ⟨o,false,x.2,X,hx',by simp [node,e]⟩
  · have hn := neg_move hm
    rw [h,neg_neg] at hn
    obtain ⟨o,X,hx',e⟩ := recover_mark hn (by rw [trace_neg,hx.2.2,neg_zero])
      (by rw [Matrix.neg_apply]; omega) (by rw [Matrix.neg_apply]; omega) (dvd_neg.mpr hc)
    exact ⟨o,true,x.2,X,hx',by simp [node,e]⟩

theorem send_node (hx : Mark s z X) (hy : Mark s w Y)
    (hg : g • z = w) (e : Bool) : Sends g (node e z X) (node e w Y) := by
  have hm := move_sl g z
  rw [hg] at hm
  exact ⟨hg,((eigen hx e).intertwine (eigen hy e) hm).symm⟩

private theorem coprime32 {a : ℤ} (h : a % 2 = 1) : IsCoprime (32 : ℤ) a := by
  have hc : IsCoprime (2 : ℤ) a := ⟨-(a/2),1,by omega⟩
  exact (show IsCoprime ((2 : ℤ)^5) a from hc.pow_left)

private theorem odd_entry (hg : At32 g) : g 0 0 % 2 = 1 := by
  have he := g.det_coe
  rw [det_fin_two] at he
  by_contra h
  have h₀ : (2 : ℤ) ∣ g 0 0 := by omega
  have h₁ : (2 : ℤ) ∣ g 1 0 := dvd_trans (by decide : (2 : ℤ) ∣ 32) hg
  have hd := dvd_sub (dvd_mul_of_dvd_left h₀ (g 1 1)) (dvd_mul_of_dvd_right h₁ (g 0 1))
  rw [he] at hd
  contradiction

theorem Branch.transport (hx : Branch s o z X) (hg : At32 g) :
    ∃ Y, Branch s o (g • z) Y := by
  obtain ⟨Y,hy,he⟩ := sl_mark hx.mark g
  have hc := coprime32 (odd_entry hg)
  have h₁ := congrArg (fun B : IM => B 1 0) he
  have h₀ := congrArg (fun B : IM => B 0 0) he
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₀
  have dl (v : ℤ) := dvd_mul_of_dvd_left (show (32 : ℤ) ∣ g 1 0 from hg) v
  have dr (v : ℤ) := dvd_mul_of_dvd_right (show (32 : ℤ) ∣ g 1 0 from hg) v
  have dx (v : ℤ) := dvd_mul_of_dvd_right hx.lower v
  refine ⟨Y,hy,?_,?_⟩
  · apply hc.dvd_of_dvd_mul_left
    rw [show g 0 0 * Y 1 0 = g 1 0 * X 0 0 + g 1 1 * X 1 0 - Y 1 1 * g 1 0 by
      linear_combination -h₁]
    exact dvd_sub (dvd_add (dl _) (dx _)) (dr _)
  · have hd : (32 : ℤ) ∣ Y 0 0 - X 0 0 := by
      apply hc.dvd_of_dvd_mul_left
      rw [show g 0 0 * (Y 0 0 - X 0 0) = g 0 1 * X 1 0 - Y 0 1 * g 1 0 by
        linear_combination -h₀]
      exact dvd_sub (dx _) (dr _)
    rw [← hx.parity]
    omega

theorem Branch.at32 (hs : 0 < s) (hx : Branch s o z X) (hy : Branch s o w Y)
    (he : g • z = w) : At32 g := by
  have hm := move_sl g z
  rw [he] at hm
  have eq := hx.mark.intertwine hy.mark hm
  have h := congrArg (fun B : IM => B 1 0) eq
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h
  have hp := hx.parity.trans hy.parity.symm
  have ht := mark_trace hs hy.mark
  change (32 : ℤ) ∣ g 1 0
  apply (coprime32 (a := X 0 0 - Y 1 1) (by omega)).dvd_of_dvd_mul_left
  rw [show (X 0 0 - Y 1 1) * g 1 0 = Y 1 0 * g 0 0 - g 1 1 * X 1 0 by
    linear_combination h]
  exact dvd_sub (dvd_mul_of_dvd_left hy.lower _) (dvd_mul_of_dvd_right hx.lower _)

theorem Branch.invariants (hs : 0 < s) (hx : Branch s o z X) (hy : Branch s r w Y)
    (hg : At32 g) (h : Sends g (node e z X) (node d w Y)) :
    e = d ∧ o = r ∧ jInvariant z = jInvariant w := by
  have hp : g • z = w := h.point
  obtain ⟨Z,hZ⟩ := hx.transport hg
  rw [hp] at hZ
  have hz := hZ.mark.unique hy.mark
  subst Z
  have ho := hZ.parity.symm.trans hy.parity
  have hm := move_sl g z
  rw [hp] at hm
  have h₁ := (eigen hx.mark e).transport hm (scale_ne _ _) h.mat.symm
  have h₂ := eigen hy.mark d
  have he := h₁.bot.symm.trans h₂.bot
  have hi := congrArg Complex.im he
  have hn : 0 < Real.sqrt s := Real.sqrt_pos_of_pos (by positivity)
  refine ⟨?_,?_,Genus.orbits.mpr ⟨g,hp⟩⟩
  · cases e <;> cases d <;> simp [rad_im] at hi ⊢ <;> linarith
  · cases o <;> cases r <;> simp at ho ⊢

end
end HqqPT.Packet

end

-- Twists.Packet.Comparison
section

/-!
The primary weight on the two branches. The cone sign in Theta.Spin
uses the upper right entry or the negative of the lower left entry.
For 2X−I both differ from a represented unit by the factor −2.
Negating the traceless matrix changes it to +2. We retain the dyadic
character throughout, so the answer is identical for both orientations.
-/

namespace HqqPT.Packet

open HqqTwin HqqTwin.CM Matrix UpperHalfPlane Modular Modular.HqqCM Orbit Finset
open scoped Classical MatrixGroups
noncomputable section

variable {s u p : ℕ} {z : ℍ} {X : IM} {o e : Bool}

def weight (u : ℕ) (x : Node) : ℂ := Indefinite.w u (reduce (64*u) x.1)

def term (u : ℕ) (l : APt →+ ℂ) (x : Node) : ℂ := weight u x * l (Curve.mapPt x.2)

def genusSign (u s : ℕ) (j : ℂ) : ℤ := ∏ p ∈ u.primeFactors, Genus.nu s p j

private theorem shape [NeZero (64*u)] {x : Node} (hx : Orbit.Pure s x)
    {l : APt →+ ℂ} (hne : term u l x ≠ 0) :
    x.1 0 0 % 2 = 1 ∧ x.1 0 1 % 2 = 0 ∧ (64 : ℤ) ∣ x.1 1 0 := by
  unfold term at hne
  have hw : Indefinite.w u (reduce (64*u) x.1) ≠ 0 := left_ne_zero_of_mul hne
  obtain ⟨t,a,b,c,he,ha,hb,hc,_⟩ := Indefinite.w_support.mp hw
  have ht := hx.2.2
  rw [he,Matrix.trace_fin_two] at ht
  simp only [Indefinite.primal,of_apply,cons_val_zero,cons_val_one] at ht
  have hz : 4*(u:ℤ)*t = 0 := by omega
  refine ⟨?_,?_,?_⟩
  · simpa [he,Indefinite.primal,hz] using Int.odd_iff.mp ha
  · simpa [he,Indefinite.primal] using Int.even_iff.mp hb
  · simpa [he,Indefinite.primal] using hc

theorem term_support [NeZero (64*u)] {x : Node} (hx : Orbit.Pure s x)
    {l : APt →+ ℂ} (hne : term u l x ≠ 0) :
    ∃ o e z X, Branch s o z X ∧ x = node e z X := by
  obtain ⟨ha,hb,hc⟩ := shape hx hne
  exact recover hx ha hb hc

private theorem raw (hs : 0 < s) (hx : Branch s o z X) (e : Bool) (u : ℕ) [NeZero (64*u)] :
    weight u (node e z X) =
      (Indefinite.sign u ((node e z X).1 0 0) ((node e z X).1 0 1) ((node e z X).1 1 0) : ℂ) := by
  let A := (node e z X).1
  have ht : A.trace = 0 := (node_pure hs hx.mark e).2.2
  rw [trace_fin_two] at ht
  have he : A = Indefinite.primal u 0 (A 0 0) (A 0 1) (A 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Indefinite.primal]
    omega
  have hl := hx.lower
  change Indefinite.w u (reduce (64*u) A) = (Indefinite.sign u (A 0 0) (A 0 1) (A 1 0) : ℂ)
  conv_lhs => rw [he]
  apply Indefinite.w_primal
  · rw [Int.odd_iff]
    cases e <;> simp [A,node,cut]
  · rw [Int.even_iff]
    cases e <;> simp [A,node,cut]
  · cases e <;> simp [A,node,cut] <;> omega

/-- At a ramified odd prime at least one axis is a unit. If both
vanished then the discriminant would also force the middle term to
vanish, contradicting the primitivity proved in Genus.Area. -/
private theorem axis_unit [Fact p.Prime] (hs : Squarefree s) (hp : p ∈ s.primeFactors)
    (hx : Mark s z X) : (X 0 1 : ZMod p) ≠ 0 ∨ (X 1 0 : ZMod p) ≠ 0 := by
  by_contra! h
  have hd := (mark_shape (Nat.pos_of_ne_zero hs.ne_zero) hx).2.1
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp)
  have hb : (X 1 1 : ZMod p) - X 0 0 = 0 := by
    have he : ((X 1 1 : ZMod p) - X 0 0)^2 = 0 := by
      simpa [h.1,h.2,hz] using congrArg (Int.castRingHom (ZMod p)) hd.symm
    by_contra hne
    exact pow_ne_zero 2 hne he
  obtain ⟨v,hv⟩ := Genus.unit_exists hs hp hx
  exact hv (by simp [area_eq,h.1,h.2,hb])

private theorem local_weight (hs : Squarefree s) (h8 : s % 8 = 7) (hp : p ∈ s.primeFactors)
    (hx : Mark s z X) (e : Bool) :
    Indefinite.localSign p ((node e z X).1 0 0) ((node e z X).1 0 1) ((node e z X).1 1 0) =
      (if e then 1 else ZMod.χ₄ p) * ZMod.χ₈ p * Genus.nu s p (jInvariant z) := by
  obtain ⟨pr,hn⟩ := Genus.prime_odd h8 hp
  let _ : Fact p.Prime := ⟨pr⟩
  let A := (node e z X).1
  let m : ZMod p := if e then 2 else -2
  have hm : m ≠ 0 := by cases e <;> simp [m,Genus.two_unit h8 hp]
  have hb : (A 0 1 : ZMod p) = m * -(X 0 1 : ZMod p) := by
    cases e <;> simp [A,node,cut,m]
  have hc : -(A 1 0 : ZMod p) = m * (X 1 0 : ZMod p) := by
    cases e <;> simp [A,node,cut,m]
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  have hd : A.det = s := (node_pure hpos hx e).1
  have ht : A.trace = 0 := (node_pure hpos hx e).2.2
  rw [trace_fin_two] at ht
  rw [det_fin_two,show A 1 1 = -A 0 0 by omega] at hd
  have hi : (A 0 0 : ZMod p)^2 + A 0 1 * (A 1 0 : ZMod p) = 0 := by
    have he : (A 0 0)^2 + A 0 1*A 1 0 = -(s : ℤ) := by linear_combination -hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp)
    simpa [hz] using congrArg (Int.castRingHom (ZMod p)) he
  have entry : ∃ v : vec p, area (red p X) v ≠ 0 ∧
      (if (A 0 1 : ZMod p) ≠ 0 then (A 0 1 : ZMod p) else -(A 1 0 : ZMod p)) =
        m * area (red p X) v := by
    by_cases h : (X 0 1 : ZMod p) = 0
    · have he := (axis_unit hs hp hx).resolve_left (not_not.mpr h)
      exact ⟨![1,0],by simpa [area_eq] using he,by simp [area_eq,hb,h,hc]⟩
    · exact ⟨![0,1],by simpa [area_eq] using h,by simp [area_eq,hb,h,hm]⟩
  obtain ⟨v,hv,he⟩ := entry
  have h₄ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    simpa [legendreSym] using legendreSym.at_neg_one (p := p) hn
  have h₈ : quadraticChar (ZMod p) 2 = ZMod.χ₈ p := by
    simpa [legendreSym] using legendreSym.at_two (p := p) hn
  have hm' : quadraticChar (ZMod p) m = (if e then 1 else ZMod.χ₄ p) * ZMod.χ₈ p := by
    cases e
    · change quadraticChar (ZMod p) (-2) = ZMod.χ₄ p * ZMod.χ₈ p
      rw [← neg_one_mul (2 : ZMod p),map_mul,h₄,h₈]
    · simpa [m] using h₈
  change Theta.cone p (A 0 0) (A 0 1) (A 1 0) = _
  rw [Theta.cone_char,ite_eq_left hi]
  change quadraticChar (ZMod p)
    (if (A 0 1 : ZMod p) ≠ 0 then (A 0 1 : ZMod p) else -(A 1 0 : ZMod p)) = _
  rw [he,map_mul,hm',Genus.nu_at h8 hp hx hv]

theorem sign_step (hs : Squarefree s) (h8 : s % 8 = 7) (hu : Squarefree u) (hd : u ∣ s)
    {j : ℂ} (hj : j ∈ Genus.packet s) :
    genusSign u s (Genus.step s j) = ZMod.χ₈ u * genusSign u s j := by
  unfold genusSign
  calc
    _ = ∏ p ∈ u.primeFactors, ZMod.χ₈ p * Genus.nu s p j := by
      refine prod_congr rfl fun p hp => ?_
      have h := Nat.primeFactors_mono hd hs.ne_zero hp
      obtain ⟨pr,hn⟩ := Genus.prime_odd h8 h
      let _ : Fact p.Prime := ⟨pr⟩
      have h₂ : quadraticChar (ZMod p) 2 = ZMod.χ₈ p := by
        simpa [legendreSym] using legendreSym.at_two (p := p) hn
      rw [Genus.step_nu hs h8 h hj,h₂]
    _ = _ := by
      rw [prod_mul_distrib,← map_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hu]

private theorem dyadic_factor (hu8 : u % 8=5 ∨ u % 8=7) (hx : Branch s o z X) (e : Bool) :
    Indefinite.twoSign u ((node e z X).1 0 0) *
      ((if e then 1 else ZMod.χ₄ u) * ZMod.χ₈ u) =
      if o then -1 else ZMod.χ₈ u := by
  have h₄ : ZMod.χ₄ u = if u % 8 = 5 then 1 else -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  have h₈ : ZMod.χ₈ u = if u % 8 = 5 then -1 else 1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have he := hx.parity
  rw [Indefinite.twoSign,h₄,h₈]
  rcases hu8 with h|h
  · simp [h]
  · have ha : (node e z X).1 0 0 = if e then -(2*X 0 0-1) else 2*X 0 0-1 := by
      cases e <;> rfl
    rw [ite_eq_left h,ite_eq_right (show u % 8 ≠ 5 by omega),ZMod.χ₄_int_eq_if_mod_four,ha]
    split_ifs at he ⊢ <;> omega

/-- This formula includes both choices of sign of the matrix. -/
theorem weight_eq [NeZero (64*u)] (hs : Squarefree s) (h8 : s % 8 = 7)
    (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7) (hd : u ∣ s)
    (hx : Branch s o z X) (e : Bool) :
    weight u (node e z X) =
      (((if o then -1 else ZMod.χ₈ u) * genusSign u s (jInvariant z) : ℤ) : ℂ) := by
  have he : (∏ p ∈ u.primeFactors,
      Indefinite.localSign p ((node e z X).1 0 0) ((node e z X).1 0 1) ((node e z X).1 1 0)) =
      (if e then 1 else ZMod.χ₄ u) * ZMod.χ₈ u * genusSign u s (jInvariant z) := by
    unfold genusSign
    rw [prod_congr rfl (fun p hp => local_weight hs h8 (Nat.primeFactors_mono hd hs.ne_zero hp)
      hx.mark e),prod_mul_distrib,prod_mul_distrib]
    have h₄ : (∏ p ∈ u.primeFactors, if e then (1 : ℤ) else ZMod.χ₄ p) =
        if e then 1 else ZMod.χ₄ u := by
      by_cases h : e = true
      · simp [h]
      · simp only [ite_eq_right h]
        rw [← map_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hu]
    rw [h₄,← map_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hu]
  rw [raw (Nat.pos_of_ne_zero hs.ne_zero) hx,Indefinite.sign,he,← mul_assoc,dyadic_factor hu8 hx]

theorem term_invariant [NeZero (64*u)] (hs : Squarefree s) (h8 : s % 8 = 7)
    (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7) (hd : u ∣ s)
    (l : APt →+ ℂ) (hx : Branch s o z X) {g : SL(2,ℤ)} {y : Node}
    (hg : At32 g) (h : Sends g (node e z X) y) :
    term u l y = term u l (node e z X) := by
  obtain ⟨Y,hy⟩ := hx.transport hg
  have he := send_node hx.mark hy.mark (g := g) rfl e
  rw [h.unique he,term,term,weight_eq hs h8 hu hu8 hd hy,weight_eq hs h8 hu hu8 hd hx,
    Genus.j_sl]
  change _ * l (Curve.mapPt (g • z)) = _ * l (Curve.mapPt z)
  rw [Curve.mapPt_invariant g hg]

theorem vertical_matrix (k : ℕ) : (Curve.lower 8)^k = Curve.lower (8*(k:ℤ)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Curve.lower]
  | succ k ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    rw [sl_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Curve.lower,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Conjugation by the k-th power of V sends a contributing node
off support unless 4 ∣ k. On its return the entire summand agrees. -/
theorem vertical [NeZero (64*u)] (hs : Squarefree s) (h8 : s % 8 = 7)
    (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7) (hd : u ∣ s)
    (l : APt →+ ℂ) {x y : Node} (hx : Orbit.Pure s x) (hy : Orbit.Pure s y)
    (hn : term u l x ≠ 0) (k : ℤ) (h : Sends (Curve.lower (8*k)) x y) :
    term u l y = if (4 : ℤ) ∣ k then term u l x else 0 := by
  split
  · rename_i hk
    have hg : At32 (Curve.lower (8*k)) := by change (32 : ℤ) ∣ 8*k; omega
    obtain ⟨o,e,z,X,hX,rfl⟩ := term_support hx hn
    exact term_invariant hs h8 hu hu8 hd l hX hg h
  · rename_i hk
    by_contra he
    obtain ⟨ha,_,hc⟩ := shape hx hn
    have hd' := (shape hy he).2.2
    have h₁ := congrArg (fun M : IM => M 1 0) h.mat
    have h₂ := congrArg (fun M : IM => M 1 1) h.mat
    simp [Curve.lower,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
    have ht := hx.2.2
    rw [trace_fin_two] at ht
    have eq : y.1 1 0 - x.1 1 0 + 64*(k^2*x.1 0 1) = 16*(x.1 0 0*k) := by
      linear_combination h₁ - 8*k*h₂ - 8*k*ht
    have hco : IsCoprime (2 : ℤ) (x.1 0 0) := ⟨-(x.1 0 0/2),1,by omega⟩
    have hco' : IsCoprime ((2 : ℤ)^2) (x.1 0 0) := hco.pow_left
    rw [show (2 : ℤ)^2 = 4 by decide] at hco'
    exact hk (hco'.dvd_of_dvd_mul_left (by omega))

end
end HqqPT.Packet

/-!
Basic discriminants in the primal fixed-point sum, as in
RankTheory/Analytic.md, indefinite input. The matrix sign and the two
branches give four copies of the same CM sum. Each copy lifts to the
principal level with exactly the multiplicity computed in Packet.Cover.
-/

namespace HqqPT.Packet

open HqqTwin HqqTwin.CM UpperHalfPlane Modular Modular.HqqCM Orbit Finset
open scoped Classical MatrixGroups
noncomputable section

variable {u v s : ℕ}

/-- The order of the indices is j(z), Fricke branch, matrix sign.
We use j(z) on the standard branch also to index its Fricke partner. -/
abbrev Index (s : ℕ) := ↥(Genus.packet s) × Bool × Bool

structure Frame (s : ℕ) where
  point : Index s → ℍ
  matrix : Index s → IM
  branch : ∀ i, Branch s i.2.1 (point i) (matrix i)
  along : ∀ i, jInvariant (point i) = jump s i.2.1 i.1
  value : ∀ i, ∀ l : APt →+ ℂ, l (Curve.mapPt (point i)) =
    if i.2.1 then -l (Genus.pt s (Genus.step s i.1)) else l (Genus.pt s (Genus.step s i.1))

private theorem map_W (l : APt →+ ℂ) (z : ℍ) :
    l (Curve.mapPt (Curve.W z)) = -l (Curve.mapPt z) := by
  have hc : l cusp = 0 := by
    have h := congrArg l (show cusp+cusp+(cusp+cusp) = 0 by
      rw [HqqTwin.Sum.cusp_double,HqqTwin.Sum.S_double])
    simp only [map_add,map_zero] at h
    linear_combination h/4
  have h := congrArg l (Curve.mapPt_W z)
  rw [map_add,map_neg,hc,neg_zero] at h
  linear_combination h

theorem frame_exists (hs : Squarefree s) (h8 : s % 8 = 7) : Nonempty (Frame s) := by
  have aux (i : Index s) : ∃ z X, Branch s i.2.1 z X ∧ jInvariant z = jump s i.2.1 i.1 ∧
      ∀ l : APt →+ ℂ, l (Curve.mapPt z) =
        if i.2.1 then -l (Genus.pt s (Genus.step s i.1)) else l (Genus.pt s (Genus.step s i.1)) := by
    obtain ⟨j,o,e⟩ := i
    obtain ⟨z,X,hx,hj⟩ := standard h8 j.property
    obtain ⟨hpt,hw⟩ := path hs h8 hx
    rw [hj] at hpt hw
    cases o
    · exact ⟨z,X,hx,hj,fun l => congrArg l hpt⟩
    · obtain ⟨Y,hy⟩ := fricke (Nat.pos_of_ne_zero hs.ne_zero) hx
      exact ⟨Curve.W z,Y,hy,hw,fun l => (map_W l z).trans (congrArg (fun P => -l P) hpt)⟩
  choose z X h using aux
  exact ⟨⟨z,X,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩⟩

def Frame.rep (F : Frame s) (i : Index s) : Node := node i.2.2 (F.point i) (F.matrix i)

theorem Frame.distinct (F : Frame s) (hs : Squarefree s) (h8 : s % 8 = 7)
    (i j : Index s) (g : SL(2,ℤ)) (hg : At32 g) (h : Sends g (F.rep i) (F.rep j)) :
    i = j := by
  obtain ⟨he,ho,hj⟩ := (F.branch i).invariants (Nat.pos_of_ne_zero hs.ne_zero)
    (F.branch j) hg (e := i.2.2) (d := j.2.2) h
  rw [F.along,F.along,ho] at hj
  have hij := (jump_bij hs h8 j.2.1).2.1 i.1.property j.1.property hj
  exact Prod.ext (Subtype.ext hij) (Prod.ext ho he)

theorem Frame.exhaust (F : Frame s) [NeZero (64*u)] (hs : Squarefree s) (h8 : s % 8 = 7)
    (l : APt →+ ℂ) (y : Node) (hy : Orbit.Pure s y) (hn : term u l y ≠ 0) :
    ∃ i g, At32 g ∧ Sends g (F.rep i) y := by
  obtain ⟨o,e,z,X,hx,rfl⟩ := term_support hy hn
  have hpos := Nat.pos_of_ne_zero hs.ne_zero
  have hj : jInvariant z ∈ Genus.packet s :=
    (Genus.mem_packet hpos).mpr ⟨_,_,hx.mark,rfl⟩
  obtain ⟨j,hm,he⟩ := (jump_bij hs h8 o).2.2 hj
  let i : Index s := (⟨j,hm⟩,o,e)
  have eq : jInvariant (F.point i) = jInvariant z := (F.along i).trans he
  obtain ⟨g,hg⟩ := Genus.orbits.mp eq
  exact ⟨i,g,(F.branch i).at32 hpos hx hg,send_node (F.branch i).mark hx.mark hg e⟩

private theorem fifth (hs : Squarefree s) (h8 : s % 8 = 7) (hu : Squarefree u)
    (hu8 : u % 8=5 ∨ u % 8=7) (hd : u ∣ s) {j : ℂ} (hj : j ∈ Genus.packet s) :
    genusSign u s (jump s true j) = genusSign u s (Genus.step s j) := by
  have h₁ := (Genus.progress hs h8 hj).1
  have h₂ := (Genus.progress hs h8 h₁).1
  have h₃ := (Genus.progress hs h8 h₂).1
  have h₄ := (Genus.progress hs h8 h₃).1
  have he : ZMod.χ₈ u = 1 ∨ ZMod.χ₈ u = -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [jump,ite_eq_left rfl,sign_step hs h8 hu hd h₄,sign_step hs h8 hu hd h₃,
    sign_step hs h8 hu hd h₂,sign_step hs h8 hu hd h₁]
  rcases he with h|h <;> simp [h]

def summand (u s : ℕ) (l : APt →+ ℂ) (j : ℂ) : ℂ :=
  (genusSign u s j : ℂ) * l (Genus.pt s j)

theorem Frame.contribution (F : Frame s) [NeZero (64*u)] (hs : Squarefree s)
    (h8 : s % 8 = 7) (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7) (hd : u ∣ s)
    (l : APt →+ ℂ) (i : Index s) :
    term u l (F.rep i) = summand u s l (Genus.step s i.1) := by
  rw [term,Frame.rep,weight_eq hs h8 hu hu8 hd (F.branch i),F.along]
  change _ * l (Curve.mapPt (F.point i)) = _
  rw [F.value,summand]
  cases ho : i.2.1
  · simp only [jump,Bool.false_eq_true,ite_false]
    rw [sign_step hs h8 hu hd i.1.property]
  · simp only [ite_true,fifth hs h8 hu hu8 hd i.1.property,one_mul,Int.cast_neg,neg_mul,
      mul_neg,neg_neg]

private theorem step_sum (hs : Squarefree s) (h8 : s % 8 = 7) (f : ℂ → ℂ) :
    ∑ j : ↥(Genus.packet s), f (Genus.step s j) = ∑ j ∈ Genus.packet s, f j := by
  have h := Genus.step_bij hs h8
  have he : (Genus.packet s).image (Genus.step s) = Genus.packet s := by
    ext j
    exact mem_image.trans (Iff.intro (fun ⟨_,hx,e⟩ => e ▸ h.1 hx) (fun hj => h.2.2 hj))
  rw [sum_coe_sort (Genus.packet s) (fun j => f (Genus.step s j)),← sum_image h.2.1,he]

theorem frame_sum (F : Frame s) [NeZero (64*u)] (hs : Squarefree s)
    (h8 : s % 8 = 7) (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7) (hd : u ∣ s)
    (l : APt →+ ℂ) :
    ∑ i : Index s, term u l (F.rep i) = 4 * ∑ j ∈ Genus.packet s, summand u s l j := by
  simp only [F.contribution hs h8 hu hu8 hd l]
  rw [← step_sum hs h8,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change (∑ _ : Bool × Bool, summand u s l (Genus.step s j)) = _
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num

/-- All four oriented lifts and all principal sheets. The multiplier
is independent of v, the representative set and the additive functional. -/
theorem primary_eq {u : ℕ} [NeZero (64*u)] (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7)
    {v : ℕ} (hs : Squarefree (u*v)) (h8 : (u*v) % 8=7)
    {S : Finset Node} (hS : Orbit.Complete (64*u) (Orbit.Pure (u*v)) S)
    (l : APt →+ ℂ) :
    Orbit.primary u l S = (4 * ((deck (64*u)).card : ℂ)) * l (Genus.H u v) := by
  obtain ⟨F⟩ := frame_exists hs h8
  have hd : u ∣ u*v := dvd_mul_right _ _
  have hn : 32 ∣ 64*u := dvd_mul_of_dvd_left (by decide) _
  have h := cover_sum hn hS F.rep (term u l)
    (fun i => node_pure (Nat.pos_of_ne_zero hs.ne_zero) (F.branch i).mark i.2.2)
    (F.distinct hs h8) (F.exhaust hs h8 l)
    (fun i _ _ hg he => term_invariant hs h8 hu hu8 hd l (F.branch i) (e := i.2.2) hg he)
  have hm : (∑ j ∈ Genus.packet (u*v), summand u (u*v) l j) = l (Genus.H u v) := by
    simp only [Genus.H,map_sum,map_zsmul,zsmul_eq_mul,summand,genusSign]
  rw [frame_sum F hs h8 hu hu8 hd l,hm,mul_left_comm,← mul_assoc] at h
  exact h

theorem comparison {u : ℕ} (hu : Squarefree u) (hu8 : u % 8=5 ∨ u % 8=7) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v : ℕ, Squarefree (u*v) → (u*v) % 8=7 →
      ∀ S : Finset Orbit.Node, Orbit.Complete (64*u) (Orbit.Pure (u*v)) S →
      ∀ l : HqqTwin.APt →+ ℂ, Orbit.primary u l S = c * l (Genus.H u v) := by
  let _ : NeZero (64*u) := ⟨mul_ne_zero (by decide) hu.ne_zero⟩
  have h := deck_pos (64*u)
  refine ⟨4 * ((deck (64*u)).card : ℂ),mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr h.ne'),?_⟩
  exact fun _ hs h8 _ hS l => primary_eq hu hu8 hs h8 hS l

end
end HqqPT.Packet

end
