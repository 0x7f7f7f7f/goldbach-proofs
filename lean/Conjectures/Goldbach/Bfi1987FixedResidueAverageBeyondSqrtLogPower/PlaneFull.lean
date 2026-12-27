import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneCells
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.SeparatedPieces -/
section
/-! # Separating the first column by disjoint integral cuts -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S L B : ℝ} {M n : ℕ} {u : Point} {s : Finset Point}

def directions : Finset Point := {(1,0),(-1,0),(0,1),(0,-1)}

theorem directions_card : directions.card = 4 := by decide

theorem coordinate (hu : u ∈ directions) (v : Point) :
    |((dot u v:ℤ):ℝ)| ≤ size v := by
  simp only [directions,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> simp [size,dot]

theorem attains (v : Point) :
    ∃ u ∈ directions, ((dot u v:ℤ):ℝ) = size v := by
  unfold size
  rcases max_choice |(v.1:ℝ)| |(v.2:ℝ)| with h|h
  · rcases le_total 0 (v.1:ℝ) with hx|hx
    · exact ⟨(1,0),by simp [directions],by rw [h,abs_of_nonneg hx];simp [dot]⟩
    exact ⟨(-1,0),by simp [directions],by rw [h,abs_of_nonpos hx];simp [dot]⟩
  rcases le_total 0 (v.2:ℝ) with hx|hx
  · exact ⟨(0,1),by simp [directions],by rw [h,abs_of_nonneg hx];simp [dot]⟩
  exact ⟨(0,-1),by simp [directions],by rw [h,abs_of_nonpos hx];simp [dot]⟩

def side (s : Finset Point) (u : Point) (L : ℝ) :=
  below s ((-1:ℤ) • u) (⌊-L⌋+1)

theorem side_mem {v : Point} :
    v ∈ side s u L ↔ v ∈ s ∧ L ≤ ((dot u v:ℤ):ℝ) := by
  rw [side,below,mem_filter,dot_scale_row,neg_one_mul,Int.lt_add_one_iff,Int.le_floor,
    Int.cast_neg,neg_le_neg_iff]

theorem split_sum (s : Finset Point) (u : Point) (L : ℝ) (G : Point → ℂ) :
    ∑ v ∈ visible s, G v = (∑ v ∈ visible (side s u L), G v) +
      ∑ v ∈ visible (below s u ⌈L⌉), G v := by
  have he : visible (side s u L) = (visible s).filter fun v => L ≤ ((dot u v:ℤ):ℝ) := by
    ext x; simp [side_mem,and_assoc,and_comm]
  have he' : visible (below s u ⌈L⌉) =
      (visible s).filter fun v => ¬ L ≤ ((dot u v:ℤ):ℝ) := by
    ext x; simp [below,Int.lt_ceil,and_assoc,and_comm]
  rw [he,he',sum_filter_add_sum_filter_not]

theorem separated_pieces (G : Point → ℂ) (hm : S ≤ M) (I : Finset Point)
    (hi : I ⊆ directions) (hs : Region S M n s)
    (hv : ∀ v ∈ visible s, G v ≠ 0 → ∃ u ∈ I, L ≤ ((dot u v:ℤ):ℝ))
    (h : ∀ t, Region S M (n + I.card) t → separated L t → ‖∑ v ∈ visible t, G v‖ ≤ B) :
    ‖∑ v ∈ visible s, G v‖ ≤ I.card * B := by
  induction I using Finset.induction_on generalizing s n with
  | empty =>
    have he (v : Point) (hx : v ∈ visible s) : G v = 0 := by
      by_contra hn
      simpa using hv v hx hn
    simp [sum_eq_zero he]
  | @insert u I hu ih =>
    have hh := hi (mem_insert_self _ _)
    have h₀ (v : Point) (hx : v ∈ s) : |dot u v| ≤ (M:ℤ) := by
      exact_mod_cast ((coordinate hh v).trans (size_le.mpr (hs.inside hx))).trans hm
    rw [card_insert_of_notMem hu] at h ⊢
    rw [split_sum s u L,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((I.card:ℝ)*B)]
    refine (norm_add_le ..).trans (add_le_add (h _ ?_ ?_) ?_)
    · exact (hs.cut (u := (-1:ℤ) • u) (fun v hx => by
        rw [dot_scale_row,neg_one_mul,abs_neg]; exact h₀ v hx) _).extend (by omega)
    · intro v hx
      exact (side_mem.mp hx).2.trans ((le_abs_self _).trans (coordinate hh v))
    apply ih (fun _ hx => hi (mem_insert_of_mem hx)) (hs.cut h₀ ⌈L⌉)
    · intro v hx hn
      obtain ⟨hx,hp⟩ := mem_visible.mp hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      obtain ⟨a,ha,he⟩ := hv v (mem_visible.mpr ⟨hx,hp⟩) hn
      exact ⟨a,(mem_insert.mp ha).resolve_left (by rintro rfl;exact (Int.lt_ceil.mp hl).not_ge he),he⟩
    · simpa only [show n+1+I.card = n+(I.card+1) by omega] using h

theorem four_pieces (G : Point → ℂ) (hm : S ≤ M)
    (hv : ∀ v ∈ visible (square S), G v ≠ 0 → L ≤ size v)
    (h : ∀ t, Region S M 4 t → separated L t → ‖∑ v ∈ visible t, G v‖ ≤ B) :
    ‖∑ v ∈ visible (square S), G v‖ ≤ 4 * B := by
  have H (v : Point) (hx : v ∈ visible (square S)) (hn : G v ≠ 0) :
      ∃ u ∈ directions, L ≤ ((dot u v:ℤ):ℝ) := by
    obtain ⟨u,hu,he⟩ := attains v
    exact ⟨u,hu,(hv v hx hn).trans_eq he.symm⟩
  simpa only [directions_card,Nat.cast_ofNat] using separated_pieces G hm directions
    Subset.rfl (Region.box S M) H (by simpa [directions_card] using h)

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.ContentSum -/
section
/-! # Grouping the full determinant sum by the positive content of its first column -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {d p h : ℕ} {D : ℤ} {β : Residue d} {g : Residue d → Residue d → ℂ}
  {F : Finset Face} {v w : Point} {Q : Quad p} {N : ℝ}

theorem content_multiple (h : ℕ) (v : Point) :
    content ((h:ℤ) • v) = h*content v := by
  simp only [content,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Int.gcd_mul_left,Int.natAbs_natCast]

theorem primitive_iff_content : primitive v ↔ content v = 1 := Int.isCoprime_iff_gcd_eq_one

theorem content_divides (hd : det v w = D) : content v ∣ D.natAbs := by
  obtain ⟨x,hx⟩ := divides_split (x := v) (dvd_refl (content v))
  rw [← Int.natCast_dvd]
  exact ⟨det x w,by rw [← det_multiple,hx,hd]⟩

theorem content_class (hh : 0 < h) (G : Point → ℂ) (N : ℝ) :
    ∑ v ∈ square N with content v = h, G v =
    ∑ v ∈ visible (square (N/h)), G ((h:ℤ) • v) := by
  have hp : (0:ℝ) < h := by positivity
  have hn : (h:ℤ) ≠ 0 := by positivity
  symm
  refine sum_bij (fun v _ => (h:ℤ) • v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hx,hp'⟩ := mem_visible.mp hx
    apply mem_filter.mpr
    rw [content_multiple,primitive_iff_content.mp hp',mul_one,← size_le,size_multiple]
    exact ⟨(le_div_iff₀' hp).mp (size_le.mpr hx),rfl⟩
  · intro x _ y _ he
    exact Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst he))
      (mul_left_cancel₀ hn (congrArg Prod.snd he))
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨y,rfl⟩ := divides_split (dvd_of_eq he.symm)
    rw [content_multiple] at he
    rw [← size_le,size_multiple] at hx
    exact ⟨y,mem_visible.mpr ⟨size_le.mp ((le_div_iff₀' hp).mpr hx),
      primitive_iff_content.mpr (Nat.eq_of_mul_eq_mul_left hh (he.trans (mul_one h).symm))⟩,rfl⟩

def rescale (g : Residue d → Residue d → ℂ) (h : ℕ) (a b : Residue d) :=
  g ((h:ZMod d) • a) b

theorem unit.rescale_le (hg : unit g) (h : ℕ) : unit (rescale g h) :=
  fun _ _ => hg _ _

def originalValue (F : Finset Face) (Q : Quad p) (g : Residue d → Residue d → ℂ)
    (v w : Point) :=
  if inside F v w then g (red d v) (red d w) * Q.weight v else 0

def inner (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (v : Point) :=
  ∑ w ∈ square N with det v w = D, originalValue F Q g v w

def columnSum (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∑ v ∈ square N, inner N F Q D g v

def partValue (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (h : ℕ) :=
  sectionValue N F (Q.multiple h) (D/(h:ℤ)) (rescale g h) h

theorem scale_value :
    originalValue F Q g ((h:ℤ) • v) w =
      pairValue F (Q.multiple h) (rescale g h) h v w := by
  simp only [originalValue,pairValue,red_zsmul,Int.cast_natCast,rescale,Quad.multiple_eq]

theorem scale_det (hh : h ∈ D.natAbs.divisors) :
    det ((h:ℤ) • v) w = D ↔ det v w = D/(h:ℤ) := by
  have hn : (h:ℤ) ≠ 0 := by have := Nat.pos_of_mem_divisors hh;positivity
  have he := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.mem_divisors.mp hh).1)
  rw [det_multiple]
  exact ⟨fun h => mul_left_cancel₀ hn (h.trans he.symm),fun h => by rw [h,he]⟩

theorem inner_part (hh : h ∈ D.natAbs.divisors) :
    inner N F Q D g ((h:ℤ) • v) = partValue N F Q D g h v := by
  simp only [inner,partValue,sectionValue,scale_det hh,scale_value]

theorem column_split (hD : D ≠ 0) :
    columnSum N F Q D g =
    ∑ h ∈ D.natAbs.divisors, ∑ v ∈ visible (square (N/h)), partValue N F Q D g h v := by
  let G := inner N F Q D g
  have he (v : Point) (_ : v ∈ square N) (hn : G v ≠ 0) : content v ∈ D.natAbs.divisors := by
    obtain ⟨w,hw,_⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact Nat.mem_divisors.mpr ⟨content_divides (mem_filter.mp hw).2,by omega⟩
  calc
    _ = ∑ h ∈ D.natAbs.divisors, ∑ v ∈ square N with content v = h, G v := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      by_cases hh : G v = 0
      · change G v = _
        simp [hh]
      change G v = _
      simp [he v hv hh]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      rw [content_class (Nat.pos_of_mem_divisors hi)]
      exact sum_congr rfl fun _ _ => inner_part hi

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FullColumns -/
section
/-! # A reduction of the full determinant sum to explicit estimates for each divisor -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L R Y B A K H W δ P E : ℝ} {M n d T h p : ℕ} {D : ℤ} {s : Finset Point}
  {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p}
variable {N L₀ : ℝ}

def confined (L₀ N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∀ v w, det v w = D → originalValue F Q g v w ≠ 0 →
    L₀ ≤ size v ∧ size v ≤ N ∧ size w ≤ N

theorem confined.scaled (hv : confined L₀ N F Q D g) (hh : h ∈ D.natAbs.divisors) :
    supported N F (Q.multiple h) (D/(h:ℤ)) (rescale g h) h := by
  intro v w hd hn
  rw [← scale_value] at hn
  exact (hv _ _ ((scale_det hh).mpr hd) hn).2.2

theorem confined.away (hv : confined L₀ N F Q D g) (hh : h ∈ D.natAbs.divisors)
    (v : Point) (hn : partValue N F Q D g h v ≠ 0) : L₀/h ≤ size v := by
  obtain ⟨w,hw,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hp := Nat.pos_of_mem_divisors hh
  rw [← scale_value] at he
  have H := (hv _ _ ((scale_det hh).mpr (mem_filter.mp hw).2) he).1
  rw [size_multiple] at H
  exact (div_le_iff₀' (by positivity : 0 < (h:ℝ))).mpr H

theorem confined.box (hv : confined L₀ N F Q D g) {v w : Point} (hd : det v w = D)
    (hn : originalValue F Q g v w ≠ 0) : v ∈ square N ∧ w ∈ square N :=
  ⟨size_le.mp (hv _ _ hd hn).2.1,size_le.mp (hv _ _ hd hn).2.2⟩

theorem column_sum_bound {X : ℝ} (hD : D ≠ 0)
    (h : ∀ i ∈ D.natAbs.divisors, ‖∑ v ∈ visible (square (N/i)), partValue N F Q D g i v‖ ≤ X) :
    ‖columnSum N F Q D g‖ ≤ D.natAbs.divisors.card * X := by
  rw [column_split hD]
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h

variable [NeZero d] [NeZero T] [Fact p.Prime]

def perContent (Q : Quad p) (S δ K P E B A : ℝ) (M T d J : ℕ) :=
  4 * stepCost S δ K P E B (budget Q S A M (4+J) d) T d J

theorem split_bound (hh : h ∈ D.natAbs.divisors)
    (hconf : confined L₀ N F Q D g) (hg : unit g) (hf : ∀ f ∈ F, Face.low H f)
    (hS : N/h = S) (hL : L₀/h = L)
    (hc : controls S L R B T d (D/(h:ℤ))) (hb : 0 ≤ B)
    (hq : (Q.multiple h).Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hk : 1 ≤ K) (hm : Face.height S H K h d T ≤ M) (ha : 0 < A)
    (hn : 4*R*S ≤ M) (hw : width H L δ S (D/(h:ℤ)) d ≤ W) (hd : 0 < δ)
    (hp : 1 ≤ P) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P) (hK : 2*N/L/d ≤ K-2) :
    ‖∑ v ∈ visible (square (N/h)), partValue N F Q D g h v‖ ≤
      perContent (Q.multiple h) S δ K P E B A M T d F.card := by
  have hM : S ≤ M := by nlinarith [hq.large]
  rw [hS,perContent]
  refine four_pieces _ hM (L := L) (fun v _ hv => hL ▸ hconf.away hh v hv) ?_
  intro t hr hv
  exact fixed_content hc hb hq hs hl hr hv hf hk hm (hg.rescale_le h)
    ha hn hw hd hp hu he hK (hconf.scaled hh)

end Columns

end Plane

end
end
end Complements
end
