import Conjectures.Bsd.W28P709RoomTask.RoomLift.Cost
import Conjectures.Bsd.W28P709RoomTask.RoomLift.Coupling

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, one layer estimates, zero centering and the raw volume assembly. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

/- C09/Volume/Wing -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter MeasureTheory
open scoped Topology Classical

namespace Sky
variable {ι : Type} {G : QGroup} {a : ℕ}

/-- Slot/section inequalities used in the width comparison. -/
class Wing (S : Sky G a) : Prop where
  project {ι : Type} [Finite ι] (i : ι)
      (E F : Edges ι (Profile G))
      (hE : E.All S.regular) (hF : F.Lsc) (hEF : (E + F).All S.regular)
      (hoff : F.erase i = 0)
      (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
      (hsame : ∀ j, j ≠ i → p' j = p j)
      (hle : p i ≤ p' i)
      (hrect : ∀ j, j ≠ i → (p j).Rect (F i j) (p' i - p i))
      (w) {W : ℝ} (hW : (p' i).mass < W) :
    S.raw (E.aug p) (vaug w W) - S.raw (E.aug p') (vaug w W) ≤
      ∫ x, S.raw (E + F) (w + atOne i x) ∂S.layer W (p i) (p' i)

  jensen {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (hE : E.All S.regular)
      (x : ι) (w : ι → ℝ) {P} (hP : S.regular P) {W : ℝ} (hW : P.mass < W) :
    let t := W - P.mass
    t * S.raw E (w - atOne x (S.price W P / t)) ≤
      S.raw (E.aug (atOne x P)) (vaug w W)

  couple {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (hE : E.All S.regular)
      {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
      {P} (hP : S.regular P) {W : ℝ} (hW : P.mass < W)
      {F : Profile G} (hF : F.Lsc) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hb : W - P.mass ≤ n * F.mass) (hc : w y - E.cost y ≤ m * F.comass) :
    let U := S.raw (E.aug (atOne x P)) (vaug w W)
    ((n:ℝ)+m-1)/(n*m) * U ≤
      U - S.raw (E.aug (atOne x P + atOne y F)) (vaug w W)

  focus {W : ℝ} (hW : 0 < W) :
    ∃ F : ℕ → Profile G,
      (∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, (F i).ThinAt 1 ε) ∧
      Tendsto (fun i => (F i).mass) atTop (𝓝 0) ∧
      Tendsto (fun i => (F i).comass / (F i).mass) atTop (𝓝 1) ∧
      Tendsto (fun i => (∫ z, |z-W| ∂S.layer W 0 (F i)) / (F i).mass) atTop (𝓝 0)

variable (S : Sky G a) [S.Basic]

private lemma raw_layer_err [Finite ι] {E : Edges ι (Profile G)} (hE : E.Lsc)
    (w : ι → ℝ) (i : ι) {F} (hF : S.regular F) {W : ℝ} (hW : F.mass < W) :
    (∫ z, S.raw E (w + atOne i z) ∂S.layer W 0 F) ≤
      F.mass * S.raw E (w + atOne i W) +
      (∫ z, |z-W| ∂S.layer W 0 F) * budget (verase w i) := by
  obtain ⟨hfin, hmass, hid, _⟩ :=
    Basic.layer_law S.regular_zero hF zero_le hW
  simp only [Profile.mass_zero, sub_zero] at hmass
  let μ := S.layer W 0 F
  have herr : Integrable (fun z => |z-W| * budget (verase w i)) μ :=
    (hid.sub (integrable_const W)).abs.mul_const _
  calc
    _ ≤ ∫ z, S.raw E (w + atOne i W) + |z-W| * budget (verase w i) ∂μ := by
      apply integral_mono (S.integrable_raw hE w i hid)
        ((integrable_const _).add herr)
      intro z
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
        ((S.widthFn_raw hE).secant_abs w i z W))
    _ = _ := by
      rw [integral_add (integrable_const _) herr,
        integral_const, smul_eq_mul, integral_mul_const]
      simp only [μ, hmass]

variable [S.Wing]

private lemma finite_step [Finite ι] {E : Edges ι (Profile G)} (hE : E.All S.regular)
    {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
    {P} (hP : S.regular P) {W : ℝ} (hW : P.mass < W)
    {Q : Profile G} (hQ : Q.Lsc) (hadd : (E + Edges.single x y Q).All S.regular)
    {F} (hF : S.regular F) (hle : F.mass < W) (rect : P.Rect (star Q) F)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb : W - P.mass ≤ n * F.mass) (hc : w y - E.cost y ≤ m * F.comass) :
    ((n:ℝ)+m-1)/(n*m) * S.raw (E.aug (atOne x P)) (vaug w W) ≤
      F.mass * S.raw (E + Edges.single x y Q) (w + atOne y W) +
      (∫ z, |z-W| ∂S.layer W 0 F) * budget (verase w y) := by
  apply (Wing.couple hE hne hw hP hW (Basic.regular_lsc hF) hn hm hb hc).trans
  refine le_trans ?_ (S.raw_layer_err (S.lsc_of_regular hadd) w y hF hle)
  let p := atOne x P
  let q := p + atOne y F
  have ep : p y = 0 := atOne_other hne.symm _
  have eq : q y = F := by simp [q, ep]
  have off (j) (hj : j ≠ y) : q j = p j := by simp [q, hj]
  have hr (j) (_ : j ≠ y) : (p j).Rect (Edges.single x y Q y j) (q y - p y) := by
    rw [ep, eq, tsub_zero]
    by_cases h : j = x
    · subst j
      rw [Edges.single_self_symm hne, show p x = P from atOne_self _ _]
      exact rect
    · have hz : Edges.single x y Q y j = 0 := by
        simp [Edges.single_apply, h, hne.symm]
      rw [hz]
      intro _ _ hp
      simp at hp
  have z := Wing.project y E _ hE (Edges.lsc_single x y hQ) hadd
    (Edges.erase_single_right ..) p q (S.regular_atOne x hP)
    (by rw [eq]; exact hF) off (by rw [ep]; exact zero_le) hr w (W := W)
    (by rw [eq]; exact hle)
  rw [ep, eq] at z
  exact z

private lemma limit_ceil {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ}
    (hpos : ∀ᶠ i in atTop, 0 < f i) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun i => (⌈t/f i⌉₊:ℝ) * f i) atTop (𝓝 t) := by
  have g := h.const_add t
  rw [add_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g ?_ ?_
  · filter_upwards [hpos] with i hi
    exact (div_le_iff₀ hi).mp (Nat.le_ceil _)
  · filter_upwards [hpos] with i hi
    calc
      _ ≤ (t/f i+1) * f i := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg ht.le hi.le)).le hi.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hi.ne', one_mul]

private lemma scale_step {n m f D U V L : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hf : 0 < f)
    (h : (n+m-1)/(n*m) * U ≤ f * V + D * L) :
    (n*f + m*f - f) * U ≤ (n*f) * (m*f) * (V + D/f * L) := by
  calc
    _ = (n*m*f) * ((n+m-1)/(n*m) * U) := by field_simp
    _ ≤ (n*m*f) * (f * V + D * L) := by gcongr
    _ = _ := by field_simp

private lemma limit_step [Finite ι] {E : Edges ι (Profile G)} (hE : E.All S.regular)
    {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
    {P} (hP : S.regular P) {W t u : ℝ}
    (et : W - P.mass = t) (ht : 0 < t)
    (eu : w y - E.cost y = u) (hu : 0 < u)
    {Q : Profile G} (hQ : Q.Lsc) (hadd : (E + Edges.single x y Q).All S.regular)
    (hbelow : Profile.CompactlyBelow Q P) :
    (t+u) * S.raw (E.aug (atOne x P)) (vaug w W) ≤
      t * u * S.raw (E + Edges.single x y Q) (w + atOne y W) := by
  have hW : P.mass < W := sub_pos.mp (et.symm ▸ ht)
  have hW' := P.mass_nonneg.trans_lt hW
  obtain ⟨F,hpos,hthin,hmass,hratio,herr⟩ := Wing.focus (S := S) hW'
  obtain ⟨δ,hδ,r⟩ := hbelow.rev.thin_rect (Basic.regular_lsc hP).rev
  have hf := hpos.mono (fun i hi => hi.2)
  have hg : ∀ᶠ i in atTop, 0 < (F i).comass := by
    filter_upwards [hf, hratio.eventually (lt_mem_nhds zero_lt_one)] with i hi h
    have : 0 < (F i).comass / (F i).mass := h
    rwa [lt_div_iff₀ hi, zero_mul] at this
  have tg : Tendsto (fun i => (F i).comass) atTop (𝓝 0) := by
    have h := hratio.mul hmass
    rw [mul_zero] at h
    exact h.congr' (hf.mono fun i hi => div_mul_cancel₀ _ hi.ne')
  have tn := limit_ceil ht hf hmass
  have tm : Tendsto (fun i => (⌈u / (F i).comass⌉₊:ℝ) * (F i).mass) atTop (𝓝 u) := by
    have h := (limit_ceil hu hg tg).div hratio one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hg,hf] with i hi hi'
    dsimp
    field_simp
  have tr := (herr.mul_const (budget (verase w y))).const_add
    (S.raw (E + Edges.single x y Q) (w + atOne y W))
  rw [zero_mul, add_zero] at tr
  have tl := (tn.add tm).sub hmass
  rw [sub_zero] at tl
  apply le_of_tendsto_of_tendsto (tl.mul_const _) ((tn.mul tm).mul tr)
  filter_upwards [hpos, hg, hmass.eventually (gt_mem_nhds hW'), hthin δ hδ]
    with i hi hc hle hd
  have rect : P.Rect (star Q) (F i) := by simpa using (r hd).rev
  have hn : 0 < ⌈t / (F i).mass⌉₊ := Nat.ceil_pos.mpr (div_pos ht hi.2)
  have hm : 0 < ⌈u / (F i).comass⌉₊ := Nat.ceil_pos.mpr (div_pos hu hc)
  apply scale_step (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm) hi.2
  apply S.finite_step hE hne hw hP hW hQ hadd hi.1 hle rect hn hm
  · rw [et]; exact (div_le_iff₀ hi.2).mp (Nat.le_ceil _)
  · rw [eu]; exact (div_le_iff₀ hc).mp (Nat.le_ceil _)

variable [S.ShrinkLaw]

private lemma packet_step [Finite ι] (B : Edges ι Packet) (p : Packet)
    {x y : ι} (hne : x ≠ y) (w : ι → ℝ)
    {W t u : ℝ} (et : W - (p.profile G).mass = t) (ht : 0 < t)
    (eu : w y - (B.profile G).cost y = u) (hu : 0 < u) :
    (t+u) * S.raw ((B.profile G).aug (atOne x (p.profile G))) (vaug w W) ≤
      t * u * S.raw ((B + Edges.single x y p).profile G) (w + atOne y W) := by
  have hp := Basic.regular_profile (S := S) p
  rcases le_total (w x) 0 with h|hw
  · have hl := (B.profile_lsc G).aug (fun i =>
      Basic.regular_lsc (S.regular_atOne x hp i))
    rw [(S.widthFn_raw hl).vanish (i := Sum.inl x) h, mul_zero]
    exact mul_nonneg (mul_nonneg ht.le hu.le) (S.raw_nonneg _ _)
  apply ge_of_tendsto' ((ShrinkLaw.raw_shrink _ _).const_mul (t*u))
  intro n
  let q := p.shrink n
  have hz := S.profile_regular (B + Edges.single x y q)
  rw [Edges.profile_add, Edges.profile_single] at hz
  apply (S.limit_step (S.profile_regular B) hne hw hp et ht eu hu
    (Packet.lsc_profile G q) hz (p.shrink_compactlyBelow G n)).trans
  refine mul_le_mul_of_nonneg_left
    (Basic.raw_le (Edges.profile_lsc _ _) (S.lsc_of_regular hz) ?_ _) (mul_nonneg ht.le hu.le)
  rw [Edges.shrink_add, Edges.shrink_single, Edges.profile_add, Edges.profile_single]
  intro i j
  rw [Edges.add_apply, Edges.add_apply]
  exact add_le_add_left ((B i j).profile_shrink_le G n) _

theorem wing_layered : S.Layered where
  project := Wing.project
  width B k x y hne hy p t ht := by
    let w := k + B.fee + atOne x p.comass
    let W := t + p.mass
    have et : W - (p.profile G).mass = t := by
      rw [p.mass_profile S.full]
      exact add_sub_cancel_right _ _
    have hw : w y - (B.profile G).cost y = k y := by
      rw [B.cost_profile S.full]
      simp [w, hne.symm]
    have hW : (p.profile G).mass < W := sub_pos.mp (et.symm ▸ ht)
    have z := Wing.jensen (S.profile_regular B) x w
      (Basic.regular_profile p) hW
    rw [et] at z
    dsimp only at z
    have step := (mul_le_mul_of_nonneg_left z (add_nonneg ht.le hy.le)).trans
      (S.packet_step B p hne w et ht hw hy)
    rw [S.v_eq_raw, S.v_eq_raw, div_le_div_iff₀ hy (add_pos hy ht)]
    have e : k - atOne x (S.energy p t / t) + B.fee =
        w - atOne x (S.price W (p.profile G) / t) := by
      rw [energy, sub_div, mul_div_cancel_left₀ _ ht.ne', atOne_sub]
      dsimp [w, W]
      abel
    have e' : k + atOne y t + (B + Edges.single x y p).fee =
        w + atOne y W := by
      rw [Edges.fee_add, Edges.fee_single hne]
      dsimp [w, W]
      rw [atOne_add]
      abel
    rw [e, e']
    apply le_of_mul_le_mul_left _ ht
    rw [add_comm (k y) t]
    convert step using 1 <;> ring

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Zip -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

variable {ι : Type} {G : QGroup} {a : ℕ}

namespace Edges

section
variable {M : Type} [AddCommMonoid M] [StarAddMonoid M]
variable (B : Edges ι M) (x : ι)

/-- Edges not incident to x. -/
def away : Edges ι M where
  toFun i j := if i = x ∨ j = x then 0 else B i j
  diag _ := by simp
  flip i j := by simp only [or_comm]; split <;> simp [flip]

/-- Edges incident to x. -/
def incident : Edges ι M where
  toFun i j := if i = x ∨ j = x then B i j else 0
  diag _ := by simp
  flip i j := by simp only [or_comm]; split <;> simp [flip]

lemma away_apply (i j : ι) :
    B.away x i j = if i = x ∨ j = x then 0 else B i j := rfl

lemma incident_apply (i j : ι) :
    B.incident x i j = if i = x ∨ j = x then B i j else 0 := rfl

@[simp] lemma away_left (j : ι) : B.away x x j = 0 := by simp [away_apply]

@[simp] lemma away_right (i : ι) : B.away x i x = 0 := by simp [away_apply]

@[simp] lemma away_add_incident : B.away x + B.incident x = B := by
  apply Edges.ext; intro i j
  simp only [add_apply, away_apply, incident_apply]
  split <;> simp

@[simp] lemma erase_away : (B.away x).erase x = B.erase x := by
  apply Edges.ext; intro i j
  simp [away_apply, i.2, j.2]

end

variable (B : Edges ι Packet) (x : ι)

@[simp] lemma fee_away_self : (B.away x).fee x = 0 := by simp [fee]

lemma verase_fee_away [Finite ι] :
    verase (B.away x).fee x = (B.erase x).fee := by
  funext i
  have h := fee_erase (B.away x) x i
  simpa using h.symm

lemma fee_away [Finite ι] :
    B.fee - atOne x (B.fee x) - (fun j => (B x j).mass) = (B.away x).fee := by
  funext j
  by_cases h : j = x
  · simp [h]
  have t := congrFun (B.verase_fee_away x) ⟨j,h⟩
  rw [fee_erase] at t
  simp [h]
  exact t.symm

end Edges

namespace Sky

/-- Numerical estimate by uniform star comparison at a single vertex.
Actual width there fixed, shifting additions into kernel slots. -/
class Zip (S : Sky G a) : Prop where
  step {ι : Type} [Finite ι] (B : Edges ι Packet) (x : ι) (n : ℕ)
      {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Edges ι Packet) (w : ι → ℝ), w x = u →
      let w' := w - (fun j => (A x j).mass)
      let m := S.raw (((B+A).erase x).profile G) (verase w' x)
      S.raw ((B+A).profile G) w ≤
        S.raw ((B.shrink n + A.away x).profile G) w' +
        ε * m + C * (u*m - S.raw ((B.away x + A).profile G) w)

variable (S : Sky G a) [S.Basic]

lemma v_isolated [Finite ι] (A : Edges ι Packet) (k : ι → ℝ) (x : ι)
    (h : ∀ j, A j x = 0) :
    S.v A k = S.v (A.erase x) (verase k x) * max (k x) 0 := by
  rw [S.v_as_aug A k x, ← S.v_aug_zero]
  rw [show (fun j : {j // j ≠ x} => A j x) = 0 from funext fun j => h j]

variable [Fintype ι] [S.Layered]

private lemma deficit (B A : Edges ι Packet) (x : ι) (k : ι → ℝ) (hk : 0 ≤ k x) :
    k x * S.v ((B+A).erase x) (verase k x) -
      S.v (B.away x + A) (k - atOne x (A.fee x)) ≤
    (∑ i, ∑ j, S.p (A.incident x i j)) * budget k * Real.exp 1 +
      A.fee x * budget (verase k x) := by
  rw [← sub_add_sub_cancel _ (S.v (B.away x + A) k)]
  apply add_le_add
  · have h := S.add_bound (B.away x + A.away x) (A.incident x) k
    rw [add_assoc, Edges.away_add_incident, S.v_isolated _ _ x (by simp),
      max_eq_left hk, mul_comm _ (k x), Edges.erase_add, Edges.erase_away,
      Edges.erase_away, ← Edges.erase_add] at h
    exact h
  · exact (S.v_secant_sub _ k x (A.fee_nonneg x)).2.trans
      (mul_le_mul_of_nonneg_left (S.v_budget _ _) (A.fee_nonneg x))

variable [S.Zip]

private lemma step_bound (B : Edges ι Packet) (x : ι) (n : ℕ)
    (k : ι → ℝ) (hk : 0 < k x) {ε : ℝ} (hε : 0 < ε) :
    let l := k + B.fee - (B.away x).fee
    ∃ C : ℝ, ∀ A : Edges ι Packet,
      S.v (B + A) k ≤
        S.v (B.shrink n + A.away x) (k + B.fee - (B.shrink n).fee) +
        ε * budget (verase l x) +
        C * ((∑ i, ∑ j, S.p (A.incident x i j)) * budget l * Real.exp 1 +
          A.fee x * budget (verase l x)) +
        A.fee x * budget (verase k x) := by
  intro l
  have hl : 0 < l x := by
    simp only [l, Pi.sub_apply, Pi.add_apply, Edges.fee_away_self, sub_zero]
    exact add_pos_of_pos_of_nonneg hk (B.fee_nonneg x)
  obtain ⟨C,hC,h⟩ := Zip.step (S := S) B x n hl hε
  refine ⟨C, fun A => ?_⟩
  have sec := (S.v_secant_sub (B+A) k x (A.fee_nonneg x)).2.trans
    (mul_le_mul_of_nonneg_left (S.v_budget _ _) (A.fee_nonneg x))
  apply (sub_le_iff_le_add'.mp sec).trans
  apply add_le_add_left
  rw [S.v_eq_raw]
  let w := k - atOne x (A.fee x) + (B+A).fee
  have hw : w x = l x := by
    simp only [w, l, Edges.fee_add, Pi.add_apply, Pi.sub_apply, atOne_self,
      Edges.fee_away_self]
    abel
  have hw' : w - (fun j => (A x j).mass) = k + B.fee + (A.away x).fee := by
    rw [← A.fee_away x]
    unfold w
    rw [Edges.fee_add]
    abel
  apply (h A w hw).trans
  simp only [hw', raw_profile]
  rw [show verase (k + B.fee + (A.away x).fee) x - ((B+A).erase x).fee =
      verase l x by
    unfold l
    rw [verase_add, A.verase_fee_away, Edges.erase_add, Edges.fee_add, add_sub_add_right_eq_sub,
      ← B.verase_fee_away]
    rfl]
  apply add_le_add
  · apply add_le_add
    · rw [Edges.fee_add, add_sub_add_right_eq_sub]
    · exact mul_le_mul_of_nonneg_left (S.v_budget _ _) hε.le
  · apply mul_le_mul_of_nonneg_left _ hC
    rw [show w - (B.away x + A).fee = l - atOne x (A.fee x) by
      unfold w l
      rw [Edges.fee_add, Edges.fee_add]
      abel]
    exact S.deficit B A x l hl.le

variable [S.ShrinkLaw]

private lemma zero_aux (r : ι → ℕ) (s : Finset ι)
    (B : Edges ι Packet) (k : ι → ℝ) (A : ℕ → Edges ι Packet)
    (hp : ∀ i j, Tendsto (fun e => S.p (A e i j)) atTop (𝓝 0))
    (hc : ∀ i j, r i ≤ r j → Tendsto (fun e => (A e i j).comass) atTop (𝓝 0))
    (hs : ∀ i ∉ s, ∀ j e, A e i j = 0) :
    Tendsto (fun e => S.v (B + A e) k) atTop (𝓝 (S.v B k)) := by
  induction s using Finset.strongInductionOn generalizing B k A with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with h|h
  · have eA (e) : A e = 0 := by
      apply Edges.ext; intro i j
      exact hs i (by simp [h]) j e
    simp [eA]
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image s r h
  rcases le_or_gt (k x) 0 with hk|hk
  · simp [S.v_vanish _ hk]
  apply tendsto_order.2
  constructor
  · intro a ha
    have hp' : Tendsto (fun e => ∑ i, ∑ j, S.p (A e i j)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hp i j
    have z := (hp'.mul_const (budget k)).mul_const (Real.exp 1)
    rw [zero_mul, zero_mul] at z
    filter_upwards [z.eventually (gt_mem_nhds (sub_pos.mpr ha))] with e he
    exact sub_lt_sub_iff_left _ |>.mp ((S.add_bound B (A e) k).trans_lt he)
  intro a ha
  have hk' := tendsto_const_nhds (x := k+B.fee) |>.sub B.tendsto_fee_shrink
  rw [add_sub_cancel_right] at hk'
  obtain ⟨n,hn⟩ := ((S.v_shrink B hk').eventually (gt_mem_nhds ha)).exists
  let k' := k + B.fee - (B.shrink n).fee
  change S.v (B.shrink n) k' < a at hn
  have tv : Tendsto (fun e => S.v (B.shrink n + (A e).away x) k')
      atTop (𝓝 (S.v (B.shrink n) k')) := by
    apply ih _ (Finset.erase_ssubset hx)
    · intro i j
      by_cases g : i = x ∨ j = x
      · simp [Edges.away_apply, g]
      · simpa only [Edges.away_apply, ite_eq_right g] using hp i j
    · intro i j hij
      by_cases g : i = x ∨ j = x
      · simp [Edges.away_apply, g]
      · simpa only [Edges.away_apply, ite_eq_right g] using hc i j hij
    · intro i hi j e
      by_cases g : i = x
      · simp [g]
      simp [Finset.mem_erase, g] at hi
      simp [Edges.away_apply, hs i hi]
  have tf : Tendsto (fun e => (A e).fee x) atTop (𝓝 0) := by
    simp_rw [Edges.fee_eq]
    have tj (j) : Tendsto (fun e => (A e j x).mass) atTop (𝓝 0) := by
      by_cases hj : j ∈ s
      · simpa only [← Packet.mass_star, Edges.flip] using hc x j (hmin j hj)
      · simp [hs j hj]
    simpa using tendsto_finsetSum Finset.univ fun j _ => tj j
  have tp : Tendsto (fun e => ∑ i, ∑ j, S.p ((A e).incident x i j))
      atTop (𝓝 0) := by
    have tij (i j) : Tendsto (fun e => S.p ((A e).incident x i j)) atTop (𝓝 0) := by
      by_cases g : i = x ∨ j = x
      · simpa only [Edges.incident_apply, ite_eq_left g] using hp i j
      · simp only [Edges.incident_apply, ite_eq_right g, p_zero]; exact tendsto_const_nhds
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => tij i j
  let l := k + B.fee - (B.away x).fee
  let d := budget (verase l x)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (sub_pos.mpr hn) (show 0 < d from budget_pos _))
  have hgap : S.v (B.shrink n) k' + ε * d < a :=
    lt_sub_iff_add_lt'.mp ((lt_div_iff₀ (budget_pos _)).mp hε')
  obtain ⟨C,hC⟩ := S.step_bound B x n k hk hε
  have t1 := ((tp.mul_const (budget l)).mul_const (Real.exp 1)).add (tf.mul_const d)
  have t2 := ((tv.add_const (ε*d)).add (t1.const_mul C)).add
    (tf.mul_const (budget (verase k x)))
  simp only [zero_mul, add_zero, mul_zero] at t2
  filter_upwards [t2.eventually (gt_mem_nhds hgap)] with e he
  exact (hC (A e)).trans_lt he

theorem zip_zeroCenter {κ : Type} [Finite κ]
    (B : Edges κ Packet) (k : κ → ℝ) (r : κ → ℕ)
    (A : ℕ → Edges κ Packet) (he : Tendsto (fun n => (A n).err r) atTop (𝓝 0))
    (hzero : ∀ n i j, (A n i j).q = 0) :
    Tendsto (fun n => S.v (B + A n) k) atTop (𝓝 (S.v B k)) := by
  let := Fintype.ofFinite κ
  obtain ⟨hd,hc⟩ := (Edges.tendsto_err_iff ..).mp he
  apply S.zero_aux r Finset.univ B k A _ hc (by simp)
  intro i j
  simpa [p, hzero] using (hd i j).const_mul (Real.sqrt S.C)

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/RawLaws -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

/-! ## Numerical views through a probe -/

/-- Slot profiles on the base (reverse of oriented augmenting packets). -/
def fins (G : QGroup) (p : ι → Packet) (i : ι) : Profile G := (star (p i)).profile G

/-- Base shift, effective to actual widths with an augmentation. -/
def paid (B : Edges ι Packet) (p : ι → Packet) : ι → ℝ :=
  B.fee + fun i => (p i).comass

@[simp] lemma fins_zero : fins G (0 : ι → Packet) = 0 := by funext; simp [fins]

@[simp] lemma fins_add (G : QGroup) (p q : ι → Packet) :
    fins G (p+q) = fins G p + fins G q := by funext; simp [fins]

@[simp] lemma fins_vaug (G : QGroup) (p : ι → Packet) :
    fins G (vaug p 0) = vaug (fins G p) 0 := by funext i; cases i <;> simp [fins]

lemma mass_fins (h : G.Full) (p : ι → Packet) (i : ι) :
    (fins G p i).mass = (p i).comass := by rw [fins, Packet.mass_profile _ h, Packet.mass_star]

lemma rev_fins (G : QGroup) (p : ι → Packet) :
    (fun i => (fins G p i).rev) = fun i => (p i).profile G := by
  funext; simp [fins]

lemma paid_more (B : Edges ι Packet) (p q : ι → Packet) :
    paid B (p+q) = paid B p + fun i => (q i).comass := by
  funext; simp [paid, add_assoc]

lemma paid_aug [Fintype ι] (B : Edges ι Packet) (p q : ι → Packet) :
    paid (B.aug p) (vaug q 0) =
      vaug (paid B q + fun i => (p i).comass) (∑ i, (p i).mass) := by
  funext i; cases i
  · simp only [paid, Pi.add_apply, Edges.fee_aug_inl, vaug_inl]
    rw [add_right_comm]
  · simp [paid, Edges.fee_aug_inr]

lemma paid_nonneg [Finite ι] (B : Edges ι Packet) (p : ι → Packet) (i : ι) :
    0 ≤ paid B p i := add_nonneg (B.fee_nonneg i) (p i).comass_nonneg

namespace Sky

variable (S : Sky G a)

/-- Volume on the base with kernel charges. -/
def irisLen [Finite ι] (E : Edges ι (Profile G)) (q : ι → Profile G) (w : ι → ℝ) :=
  S.raw E (w - fun i => (q i).mass)

/-- Augmented volume at probe width t (actual widths). Argument q is
the list of profiles from probe, so capacity on the opposite domain. -/
def iris [Finite ι] (E : Edges ι (Profile G)) (q : ι → Profile G) (w : ι → ℝ) (t : ℝ) :=
  S.raw (E.aug (fun i => (q i).rev)) (vaug w t)

variable [S.Basic]

lemma fins_regular (p : ι → Packet) (i : ι) : S.regular (fins G p i) :=
  Basic.regular_profile _

lemma irisLen_paid [Finite ι] (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) :
    S.irisLen (B.profile G) (fins G p) (k + paid B p) = S.v B k := by
  simp only [irisLen, paid, raw_profile, mass_fins S.full, ← add_assoc, add_sub_cancel_right]

lemma iris_paid [Fintype ι] (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) (t : ℝ) :
    S.iris (B.profile G) (fins G p) (k + paid B p) (t + ∑ i, (p i).mass) =
      S.v (B.aug p) (vaug k t) := by
  rw [iris, rev_fins, paid, ← add_assoc, ← v_aug_eq_raw]

variable [Finite ι] {E : Edges ι (Profile G)} {q : ι → Profile G}

lemma continuous_irisLen (h : E.Lsc) (p : ι → Profile G) :
    Continuous (S.irisLen E p) :=
  (S.continuous_raw h).comp (continuous_id.sub continuous_const)

lemma continuous_iris (h : E.Lsc) (g : ∀ i, S.regular (q i)) (t : ℝ) :
    Continuous (fun w => S.iris E q w t) :=
  (S.continuous_raw (h.aug fun i => (Basic.regular_lsc (g i)).rev)).comp
    (continuous_pi fun | .inl i => continuous_apply i | .inr _ => continuous_const)

lemma mono_iris (h : E.Lsc) (g : ∀ i, S.regular (q i)) (t : ℝ) :
    Monotone (fun w => S.iris E q w t) :=
  fun _ _ le => S.raw_mono (h.aug fun i => (Basic.regular_lsc (g i)).rev)
    (fun | .inl i => le i | .inr _ => le_rfl)

end Sky

/-! ## Passing internal estimates to effective widths -/

namespace Sky
variable (S : Sky G a)

/-- Internal comparison at actual widths. -/
def InternalRaw : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ]
    {E : Edges (ι ⊕ κ) (Profile G)} {F : Edges ι (Profile G)}
    {q : ι ⊕ κ → Profile G}
    (_ : E.Lsc) (_ : F.Lsc) (_ : ∀ i, S.regular (q i))
    (w : ι ⊕ κ → ℝ) {u : ι → ℝ} (_ : 0 ≤ u)
    {s t : ℝ} (_ : 0 ≤ s) (_ : s ≤ t),
    let E' := E + F.block 0 0
    let w' := w - Sum.elim u 0
    S.iris E q w t - S.iris E' q w' t ≤
      (t-s) * (S.irisLen E q w - S.irisLen E' q w') +
      budget (w ∘ Sum.inl) * S.iris (E.submatrix Sum.inr) (q ∘ Sum.inr) (w ∘ Sum.inr) s

variable [Fintype ι] [Fintype κ]
variable (B : Edges (ι ⊕ κ) Packet) (A : Edges ι Packet)
  (p : ι ⊕ κ → Packet) (k : ι ⊕ κ → ℝ)

private lemma sub_paid (d : ι → ℝ) :
    k + paid B p - Sum.elim (d - A.fee) 0 =
      k - Sum.elim d 0 + paid (B + A.block 0 0) p := by
  funext i
  cases i <;> simp [paid, Edges.fee_block_inl, Edges.fee_block_inr]
  abel

private lemma inr_paid :
    (k + paid B p) ∘ Sum.inr =
      (fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass)
      + paid (B.submatrix Sum.inr) (p ∘ Sum.inr) := by
  funext j
  simp [paid, Edges.fee_eq, Fintype.sum_sum_type, add_assoc]

variable [S.Basic] {S}

lemma InternalRaw.internal (h : S.InternalRaw)
      (B : Edges (ι ⊕ κ) Packet) (k : ι ⊕ κ → ℝ) (_hk : ∀ i, 0 < k i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (p : ι ⊕ κ → Packet) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) :
    let B' := B + A.block 0 0
    let k' := k - Sum.elim d 0
    let c := ∑ i : ι, (p (.inl i)).mass
    let w := fun i : ι => k (.inl i) + B.fee (.inl i) + (p (.inl i)).comass
    let E := (B.aug p).submatrix (Sum.map (Sum.inr (α := ι)) id)
    let l := fun j : κ => k (.inr j) + ∑ i : ι, (B (.inl i) (.inr j)).mass
    S.v (B.aug p) (vaug k t) - S.v (B'.aug p) (vaug k' t) ≤
      (t+c-b) * (S.v B k - S.v B' k') +
        budget w * S.v E (vaug l b) := by
  have hc : b + ∑ j : κ, (p (.inr j)).mass ≤ t + ∑ j, (p j).mass := by
    rw [Fintype.sum_sum_type]
    exact add_le_add ht (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Packet.mass_nonneg _))
  have H := h (B.profile_lsc G) (A.profile_lsc G) (S.fins_regular p)
    (k + paid B p) (sub_nonneg.mpr hd)
    (add_nonneg hb (Finset.sum_nonneg fun _ _ => Packet.mass_nonneg _)) hc
  dsimp only at H
  rw [← Edges.profile_zero, ← Edges.profile_block_zero, ← Edges.profile_add, sub_paid,
      iris_paid, iris_paid, irisLen_paid, irisLen_paid,
      ← Edges.profile_submatrix, inr_paid,
      show fins G p ∘ Sum.inr = fins G (p ∘ Sum.inr) by rfl] at H
  intro B' k' c w E l
  have he := S.iris_paid (B.submatrix Sum.inr) (p ∘ Sum.inr) l b
  simp only [Function.comp_apply] at he
  rw [he,
      show (k + paid B p) ∘ Sum.inl = w by funext; simp [paid, w, add_assoc],
      show t + ∑ j, (p j).mass - (b + ∑ j : κ, (p (.inr j)).mass) = t+c-b by
        rw [Fintype.sum_sum_type]; unfold c; abel,
      show (B.submatrix Sum.inr).aug (p ∘ Sum.inr) = E by
        apply Edges.ext; intro i j; cases i <;> cases j <;> rfl] at H
  exact H

end Sky

/-! ## Passing capacity split estimates to probe losses -/

namespace Sky
variable (S : Sky G a)

def irisInc [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ)
    (s t : ℝ) (q : ι → Profile G) := S.iris E q w t - S.iris E q w s

/-- Increment comparison at actual widths. -/
def SplitRaw : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (_ : E.Lsc) (w)
    {s t : ℝ} (_ : s ≤ t) {p q r : ι → Profile G}
    (_ : ∀ i, S.regular (p i)) (_ : ∀ i, S.regular (q i)) (_ : ∀ i, S.regular (r i))
    (_ : p ≤ q) (_ : p ≤ r),
    S.irisInc E w s t q + S.irisInc E w s t r ≤
      S.irisInc E w s t p + (t-s) * S.irisLen E (q ⊔ r) w

variable [S.Basic] [Fintype ι]

lemma irisInc_paid (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) (t T : ℝ) :
    S.irisInc (B.profile G) (k + paid B p) (t + ∑ i, (p i).mass) (T + ∑ i, (p i).mass)
      (fins G p) = (T-t) * S.v B k - (S.probeLoss B k p T - S.probeLoss B k p t) := by
  rw [irisInc, iris_paid, iris_paid, probeLoss, probeLoss]
  ring

lemma le_irisInc_add (B : Edges ι Packet) (p q : ι → Packet) (k : ι → ℝ)
    {t : ℝ} (h : (∑ i, (q i).mass) ≤ t) (T : ℝ) :
    let l := k - fun i => (q i).comass
    (T-t) * S.v B l - S.probeLoss B l (p+q) (T-∑ i, (q i).mass) ≤
      S.irisInc (B.profile G) (k + paid B p) (t + ∑ i, (p i).mass) (T + ∑ i, (p i).mass)
        (fins G (p+q)) := by
  intro l
  let c := ∑ i, (q i).mass
  have add x : x + ∑ i, (p i).mass = x - c + ∑ i, ((p+q) i).mass := by
    simp only [Pi.add_apply, Packet.mass_add, Finset.sum_add_distrib, c]; abel
  rw [show k + paid B p = l + paid B (p+q) by rw [paid_more]; unfold l; abel,
      add t, add T, irisInc_paid, sub_sub_sub_cancel_right]
  gcongr
  exact sub_le_self _ (S.probeLoss_nonneg _ _ _ (sub_nonneg.mpr h))

omit [Fintype ι] in
lemma fins_sup (p q r : ι → Packet)
    (hd : ∀ i, Disjoint ((q i).profile G).support ((r i).profile G).support) :
    fins G (p+q) ⊔ fins G (p+r) = fins G (p+q+r) := by
  funext i
  simp only [Pi.sup_apply, fins, Pi.add_apply, Packet.profile_star,
    Packet.profile_add]
  have e (X Y Z : Profile G) : (X+Y) ⊔ (X+Z) = X + (Y ⊔ Z) := by
    apply Profile.ext; intro z; simp [max_add_add_left]
  rw [← Profile.rev_sup, e, CellTools.sup_eq_add (hd i), add_assoc]

omit [Fintype ι] in
lemma fins_le_more (G : QGroup) (p q : ι → Packet) :
    fins G p ≤ fins G (p+q) := by
  rw [fins_add]; intro; exact le_self_add

variable {S}

lemma SplitRaw.probeSplit (h : S.SplitRaw) (B : Edges ι Packet) (k : ι → ℝ)
      (p p' p'' : ι → Packet)
      (hdisj : ∀ i, Disjoint ((p' i).profile G).support ((p'' i).profile G).support)
      {t T : ℝ}
      (h' : (∑ i, (p' i).mass) ≤ t) (h'' : (∑ i, (p'' i).mass) ≤ t) (hT : t ≤ T) :
    let u := fun i => (p' i).comass
    let v := fun i => (p'' i).comass
    S.probeLoss B k p T - S.probeLoss B k p t ≤
      S.probeLoss B (k-u) (p+p') (T-∑ i, (p' i).mass) +
      S.probeLoss B (k-v) (p+p'') (T-∑ i, (p'' i).mass) +
      (T-t) * (S.v B k - S.v B (k-u) - S.v B (k-v) + S.v B (k-u-v)) := by
  intro u v
  have H := (add_le_add (S.le_irisInc_add B p p' k h' T)
    (S.le_irisInc_add B p p'' k h'' T)).trans
    (h (B.profile_lsc _) _ (add_le_add hT le_rfl)
      (S.fins_regular _) (S.fins_regular _) (S.fins_regular _)
      (fins_le_more _ _ _) (fins_le_more _ _ _))
  rw [fins_sup _ _ _ hdisj, irisInc_paid, add_sub_add_right_eq_sub,
      show k + paid B p = k-u-v + paid B (p+p'+p'') by
        rw [paid_more, paid_more]; unfold u v; abel,
      irisLen_paid] at H
  linear_combination H

end Sky

/-! ## Passing two-projection estimates to effective widths -/

structure IsTest (P Q : ι → Profile G) : Prop where
  below (i : ι) : (Q i).CompactlyBelow (P i)
  lsc (i : ι) : (Q i).Lsc

lemma exists_tests (P : ι → Profile G) (hp : ∀ i, (P i).Lsc) :
    ∃ Q : ℕ → ι → Profile G, (∀ n, IsTest P (Q n)) ∧
      Tendsto (fun n i => (Q n i).mass) atTop (𝓝 (fun i => (P i).mass)) := by
  choose s hs using fun i => (hp i).exhaust
  refine ⟨fun n i => s i n, fun n => ⟨fun i => (hs i).below n, fun i => (hs i).lsc n⟩, ?_⟩
  exact tendsto_pi_nhds.mpr fun i => Profile.continuous_mass.continuousAt.tendsto.comp (hs i).tendsto

/-- Incoming list at a surviving vertex from a removed vertex `x`. -/
def Edges.out {M : Type} [AddCommMonoid M] [StarAddMonoid M]
    (E : Edges ι M) (x : ι) (i : {j // j ≠ x}) := E x i

namespace Sky

variable (S : Sky G a)

/-- Remove a vertex and charge a vector of incoming slot masses to the
surviving vertices (all in actual widths). -/
def ghost [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ)
    (x : ι) (m : {i // i ≠ x} → ℝ) :=
  S.raw (E.erase x) (verase w x - m)

/-- Two projections, tested with inner profiles. -/
def TwoRaw : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (_ : E.Lsc) (w)
    {x z : ι} (_ : x ≠ z) {P Q} (_ : IsTest (E.out x) P) (_ : IsTest (E.out z) Q)
    {s t : ℝ} (_ : 0 ≤ s) (_ : 0 ≤ t),
  S.raw E w - S.raw E (w - atOne x s) ≤
    t * (S.ghost E w z (fun i => (Q i).mass)
      - S.ghost E (w - atOne x s) z (fun i => (Q i).mass)) +
    s * S.ghost E (w - atOne z t) x (fun i => (P i).mass)

variable [S.Basic] [Finite ι]

lemma ghost_tendsto {E : Edges ι (Profile G)} (h : E.Lsc)
    (x : ι) {m : ℕ → {i // i ≠ x} → ℝ}
    (hm : Tendsto m atTop (𝓝 (fun i => (E x i).mass))) (k : ι → ℝ) :
    Tendsto (fun n => S.ghost E (k + E.cost) x (m n))
      atTop (𝓝 (S.vol (E.erase x) (verase k x))) := by
  have e := S.raw_erase E (k + E.cost) x
  rw [add_sub_cancel_right] at e
  rw [← e]
  exact (S.continuous_raw (h.erase x)).continuousAt.tendsto.comp (tendsto_const_nhds.sub hm)

variable {S}

lemma TwoRaw.vol (h : S.TwoRaw) {E : Edges ι (Profile G)} (hE : E.Lsc) (k : ι → ℝ)
    {x z : ι} (hne : x ≠ z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.vol E k - S.vol E (k - atOne x s) ≤
      t * (S.vol (E.erase z) (verase k z) - S.vol (E.erase z) (verase (k-atOne x s) z)) +
        s * S.vol (E.erase x) (verase (k-atOne z t) x) := by
  obtain ⟨P,hP,hp⟩ := exists_tests (E.out x) (fun i => hE x i)
  obtain ⟨Q,hQ,hq⟩ := exists_tests (E.out z) (fun i => hE z i)
  refine ge_of_tendsto'
    ((((S.ghost_tendsto hE z hq k).sub (S.ghost_tendsto hE z hq _)).const_mul t).add
      ((S.ghost_tendsto hE x hp _).const_mul s)) (fun n => ?_)
  have H := h hE (k+E.cost) hne (hP n) (hQ n) hs ht
  rw [add_sub_right_comm, add_sub_right_comm k, raw_add_cost, raw_add_cost] at H
  exact H

lemma TwoRaw.v (h : S.TwoRaw) (B : Edges ι Packet) (k : ι → ℝ)
    {x z : ι} (hne : x ≠ z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.v B k - S.v B (k - atOne x s) ≤
      t * (S.v (B.erase z) (verase k z) - S.v (B.erase z) (verase (k-atOne x s) z)) +
        s * S.v (B.erase x) (verase (k-atOne z t) x) :=
  h.vol (B.profile_lsc _) k hne hs ht

lemma TwoRaw.projectTwo (h : S.TwoRaw) (B : Edges ι Packet) (k : ι → ℝ) (x : ι)
      (p : ι → Packet) {s t T : ℝ} (hs : 0 ≤ s) (_ht : 0 ≤ t) (hT : t ≤ T) :
    S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T) ≤
      (T-t) * (S.v B (k + atOne x s) - S.v B k) +
        s * S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t) := by
  have H := h.v (B.aug p) (vaug (k + atOne x s) T)
    (show Sum.inl x ≠ Sum.inr () by simp) hs (sub_nonneg.mpr hT)
  rw [show vaug (k + atOne x s) T - atOne (.inl x) s = vaug k T by
        funext j; cases j <;> simp [atOne],
      show vaug (k + atOne x s) T - atOne (.inr ()) (T-t) = vaug (k+atOne x s) t by
        funext j; cases j <;> simp [atOne]] at H
  simpa only [v_erase_aug_inr, v_erase_aug_inl, verase_add, verase_atOne, add_zero] using H

end Sky

/-! ## Passing double-probe estimates to effective widths -/

namespace Sky
variable (S : Sky G a)

/-- Excess over the trivial upper bound. -/
def surplus [Finite ι] (E : Edges ι (Profile G)) (q : ι → Profile G)
    (w : ι → ℝ) (t : ℝ) :=
  S.iris E q w t - t * S.irisLen E q w

/-- Double-probe test at actual widths. -/
def DoubleRaw : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Edges ι (Profile G)} {p q Q : ι → Profile G}
    (_ : E.Lsc) (_ : ∀ i, (p i).Lsc) (_ : ∀ i, S.regular (q i))
    (_ : IsTest p Q)
    (w : ι → ℝ) {s t : ℝ} (_ : 0 ≤ s) (_ : 0 ≤ t),
  s * S.surplus E q (w - fun i => (Q i).mass) t ≤
    S.surplus (E.aug (fun i => (p i).rev)) (vaug q 0) (vaug w s) t

variable [S.Basic]

lemma continuous_surplus [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc)
    {q : ι → Profile G} (g : ∀ i, S.regular (q i)) (t : ℝ) :
    Continuous (fun w => S.surplus E q w t) :=
  (S.continuous_iris h g t).sub (continuous_const.mul (S.continuous_irisLen h _))

lemma surplus_paid [Fintype ι] (B : Edges ι Packet) (p : ι → Packet)
    (k : ι → ℝ) (t : ℝ) :
    S.surplus (B.profile G) (fins G p) (k + paid B p) (t + ∑ i, (p i).mass) =
      S.v (B.aug p) (vaug k t) - (t + ∑ i, (p i).mass) * S.v B k := by
  rw [surplus, iris_paid, irisLen_paid]

variable {S}

lemma DoubleRaw.full (h : S.DoubleRaw) [Finite ι] {E : Edges ι (Profile G)}
    {p q : ι → Profile G} (hE : E.Lsc) (hp : ∀ i, (p i).Lsc) (hq : ∀ i, S.regular (q i))
    (w : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * S.surplus E q (w - fun i => (p i).mass) t ≤
      S.surplus (E.aug (fun i => (p i).rev)) (vaug q 0) (vaug w s) t := by
  obtain ⟨Q,hQ,H⟩ := exists_tests p hp
  exact le_of_tendsto'
    (((S.continuous_surplus hE hq t).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := w)).sub H)).const_mul s)
    (fun n => h hE hp hq (hQ n) w hs ht)

lemma DoubleRaw.probeDouble (h : S.DoubleRaw) [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p q : ι → Packet) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let w := s + ∑ i, (p i).mass
    let u := t + ∑ i, (q i).mass
    u * S.v (B.aug p) (vaug k s) + w * S.v (B.aug q) (vaug k t)
        - w * u * S.v B k ≤
      S.v ((B.aug p).aug (vaug q 0)) (vaug (vaug k s) t) := by
  have H := h.full (B.profile_lsc _) (fun i => Basic.regular_lsc (S.fins_regular p i))
    (S.fins_regular q) (k + (paid B q + fun i => (p i).comass))
    (add_nonneg hs (Finset.sum_nonneg (fun i _ => (p i).mass_nonneg) (s := Finset.univ)))
    (add_nonneg ht (Finset.sum_nonneg (fun i _ => (q i).mass_nonneg) (s := Finset.univ)))
  simp only [mass_fins S.full, add_sub_assoc, sub_self, add_zero, rev_fins] at H
  rw [surplus_paid, ← Edges.profile_aug, ← fins_vaug, vaug_add, ← paid_aug] at H
  have U := S.surplus_paid (B.aug p) (vaug q 0) (vaug k s) t
  rw [show (∑ i, (vaug q 0 i).mass) = ∑ i, (q i).mass by simp [Fintype.sum_sum_type]] at U
  rw [U] at H
  dsimp only
  linear_combination H

end Sky

/-! ## Passing the three-vertex estimate to effective widths -/

namespace Sky
variable (S : Sky G a)

/-- Two-vertex volume; parameters `u,b` actual widths of base vertex and probe. -/
def duo (Q : Profile G) (u b : ℝ) :=
  S.iris (ι := Unit) 0 (fun _ => Q) (fun _ => u) b

/-- Three-vertex volume; base edge P goes first to second.
Edges Q,R are oriented from probe. -/
def trio (P Q R : Profile G) (u v b : ℝ) :=
  S.iris (ι := Unit ⊕ Unit) (Edges.aug 0 (fun _ => P))
    (vaug (fun _ => Q) R) (vaug (fun _ => u) v) b

/-- Three-vertex comparison at actual widths, for single slot reduction. -/
def ThreeRaw : Prop :=
  ∀ {P Q R : Profile G} (_ : P.Lsc) (_ : S.regular Q) (_ : S.regular R)
    (u v : ℝ) {b : ℝ} (_ : 0 < b)
    {F N : Profile G} (_ : F.Lsc) (_ : N.Lsc) (_ : P.Rect F N),
    b * (S.trio P Q R u v b - S.trio P Q R (u-F.mass) v b) ≤
      (S.duo Q u b - S.duo Q (u-F.mass) b) * S.duo R (v-N.mass) b

namespace ThreeRaw

variable {S}
private lemma telescope (f g : ℝ → ℝ) (b c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ d ∈ Set.Icc 0 δ, ∀ u, b * (f u - f (u-d)) ≤ (g u - g (u-d)) * c)
    (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    b * (f (u+s) - f u) ≤ (g (u+s) - g u) * c := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/δ)
  have npos : 0 < (n:ℝ) := (div_nonneg hs hδ.le).trans_lt hn
  let d := s / n
  have hd : d ∈ Set.Icc 0 δ := ⟨div_nonneg hs npos.le,
    (div_le_iff₀ npos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hn.le)⟩
  let U (i : ℕ) := u + i*d
  have H (i : ℕ) : b * (f (U i) - f u) ≤ (g (U i) - g u) * c := by
    induction i with
    | zero => simp [U]
    | succ i ih =>
      have h' := h d hd (U (i+1))
      rw [show U (i+1) - d = U i by unfold U; push_cast; ring] at h'
      linear_combination ih + h'
  rw [← show U n = u+s by simp [U, d, mul_div_cancel₀ _ npos.ne']]
  exact H n

lemma full [S.Basic] (h : S.ThreeRaw)
    {P Q R : Profile G} (hp : P.Lsc) (hq : S.regular Q) (hr : S.regular R)
    (u v : ℝ) {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : 0 ≤ s) :
    b * (S.trio P Q R (u+s) v b - S.trio P Q R u v b) ≤
      (S.duo Q (u+s) b - S.duo Q u b) * S.duo R (v-P.mass) b := by
  obtain ⟨N,hN⟩ := hp.exhaust
  have ht : Tendsto (fun n => S.duo R (v-(N n).mass) b)
      atTop (𝓝 (S.duo R (v-P.mass) b)) :=
    (S.continuous_iris (ι := Unit) Edges.lsc_zero (fun _ => hr) b).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun _ => tendsto_const_nhds.sub
        (Profile.continuous_mass.continuousAt.tendsto.comp hN.tendsto))
  refine ge_of_tendsto' (ht.const_mul _) fun n => ?_
  obtain ⟨δ,hδ,hrect⟩ := (hN.below n).thin_rect hp
  obtain ⟨e,he,step⟩ := CellTools.exists_cell G hδ
  refine telescope (fun x => S.trio P Q R x v b) (fun x => S.duo Q x b) _ _ he
    (fun d hd x => ?_) u hs
  obtain ⟨F,rfl,hF,hthin⟩ := step d hd
  exact h hp hq hr x v hb hF (hN.lsc n) (by simpa using hrect hthin)

private def twoEquiv (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y) :
    Unit ⊕ Unit ≃ ι :=
  Equiv.ofBijective (vaug (fun _ => x) y)
    ⟨by rintro (i|i) (j|j) <;> simp [hne, Ne.symm hne],
      fun i => (hc i).elim (fun h => ⟨.inl (),h.symm⟩) (fun h => ⟨.inr (),h.symm⟩)⟩

private def threeEquiv (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y) :
    ((Unit ⊕ Unit) ⊕ Unit) ≃ ι ⊕ Unit :=
  Equiv.ofBijective (vaug (vaug (fun _ => .inl x) (.inr ())) (.inl y))
    ⟨by rintro ((i|i)|i) ((j|j)|j) <;> simp [hne, Ne.symm hne],
      fun | .inr _ => ⟨.inl (.inr ()),rfl⟩
          | .inl i => (hc i).elim
            (fun h => ⟨.inl (.inl ()),congrArg Sum.inl h.symm⟩)
            (fun h => ⟨.inr (),congrArg Sum.inl h.symm⟩)⟩

section
variable (S) [S.Basic] [Finite ι]
variable (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y)

include hne hc

private lemma raw_duo {E : Edges ι (Profile G)} (h : E.Lsc) (w : ι → ℝ) :
    S.raw E w = S.duo (E y x) (w x) (w y) := by
  rw [← S.raw_reindex h (twoEquiv x y hne hc)]
  unfold duo iris
  congr 1
  · apply Edges.ext; intro i j
    cases i <;> cases j <;> simp [twoEquiv, Edges.rev_flip] <;> rfl
  · funext i; cases i <;> rfl

private lemma raw_trio {E : Edges (ι ⊕ Unit) (Profile G)}
    (h : E.Lsc) (w : ι ⊕ Unit → ℝ) :
    let X := Sum.inl x
    let Y := Sum.inl y
    let Z := Sum.inr ()
    S.raw E w = S.trio (E X Z) (E Y X) (E Y Z) (w X) (w Z) (w Y) := by
  dsimp only
  rw [← S.raw_reindex h (threeEquiv x y hne hc)]
  unfold trio iris
  congr 1
  · apply Edges.ext
    rintro ((i|i)|i) ((j|j)|j) <;> simp [threeEquiv, Edges.rev_flip] <;> rfl
  · funext i; rcases i with ((i|i)|i) <;> rfl

end

section

variable (S) [S.Basic] [Fintype ι]
variable (x y : ι) (hne : x ≠ y) (hc : ∀ i, i = x ∨ i = y)
variable (B : Edges ι Packet) (p : ι → Packet) (k : ι → ℝ) (T : ℝ)
include hne hc

private lemma three_v :
    S.v (B.aug p) (vaug k T) =
      S.trio ((p x).profile G) ((B y x).profile G) ((p y).profile G)
        (k x + paid B p x) (T + ∑ i, (p i).mass) (k y + paid B p y) := by
  rw [v_eq_raw, raw_trio S x y hne hc ((B.aug p).profile_lsc _)]
  simp [paid, Edges.fee_aug_inr]

private lemma two_v :
    S.v B k =
      S.duo ((B y x).profile G) (k x + B.fee x) (k y + B.fee y) := by
  rw [v_eq_raw, raw_duo S x y hne hc (B.profile_lsc _)]
  rfl

private lemma last_v :
    S.v ((B.erase x).aug (verase p x))
        (vaug (verase (k + fun i => (B x i).mass) x) T) =
      S.duo ((p y).profile G) (T + ∑ i, (p i).mass - (p x).mass) (k y + paid B p y) := by
  have hcov : ∀ i : {j // j ≠ x} ⊕ Unit, i = .inr () ∨ i = .inl ⟨y,hne.symm⟩
    | .inr _ => Or.inl rfl
    | .inl i => Or.inr (congrArg _ (Subtype.ext ((hc i).resolve_left i.2)))
  rw [two_v S _ _ (by simp) hcov]
  simp [Edges.fee_erase, Edges.fee_aug_inr, paid,
    ← sum_verase x (fun i => (p i).mass)]
  congr 1 <;> abel

end

lemma three [S.Basic] (h : S.ThreeRaw) [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (hk : ∀ i, 0 < k i)
      (x y : ι) (hne : x ≠ y) (hcover : ∀ i, i = x ∨ i = y)
      (p : ι → Packet) {s T : ℝ} (hs : 0 ≤ s) (_hT : 0 < T) :
    let k' := k + fun i => (p i).comass
    let k'' := verase (k + fun i => (B x i).mass) x
    k y * (S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T)) ≤
      (S.v B (k' + atOne x s) - S.v B k') *
        S.v ((B.erase x).aug (verase p x)) (vaug k'' T) := by
  let := Fintype.ofFinite ι
  dsimp only
  calc
    _ ≤ (k y + paid B p y) * _ := by
      apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (paid_nonneg ..))
      apply sub_nonneg.mpr
      apply S.v_mono
      rintro (i|i)
      · exact le_add_of_nonneg_right (atOne_nonneg x hs i)
      · exact le_rfl
    _ ≤ _ := by
      have hb := add_pos_of_pos_of_nonneg (hk y) (paid_nonneg B p y)
      have H := h.full (Packet.lsc_profile G (p x))
        (Basic.regular_profile (B y x)) (Basic.regular_profile (p y))
        (k x + paid B p x) (T + ∑ i, (p i).mass) hb hs
      rw [Packet.mass_profile _ S.full] at H
      rw [three_v S x y hne hcover, three_v S x y hne hcover,
          two_v S x y hne hcover, two_v S x y hne hcover, last_v S x y hne hcover]
      simp only [paid, Pi.add_apply, atOne_self, atOne_other hne.symm, add_zero] at H ⊢
      convert H using 1 <;> congr 3 <;> abel

end ThreeRaw
end Sky

/-! ## Assembly of numerical comparisons -/

namespace Sky

variable (S : Sky G a)

theorem laws_raw [S.Basic] [S.ShrinkLaw] [S.Wing] [S.Zip]
    (two : S.TwoRaw) (split : S.SplitRaw) (double : S.DoubleRaw)
    (trio : S.ThreeRaw) (int : S.InternalRaw) : S.Laws := by
  have : S.Layered := S.wing_layered
  exact {
    zeroCenter := S.zip_zeroCenter
    projectTwo := two.projectTwo
    probeSplit := split.probeSplit
    probeDouble := double.probeDouble
    three := trio.three
    internal := int.internal
  }

end Sky

end Conjectures.Bsd.SpineP677.C09.Raw

end
