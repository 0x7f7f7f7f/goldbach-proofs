import Mathlib
import Conjectures.Erdos.P89.LocalVariance

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FilterLoss -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma prime_pos (F : Type*) [Field F] [Fintype F] : 0 < (ringChar F:ℝ) :=
  Nat.cast_pos.mpr (CharP.prime_ringChar _).pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.add_unique {U W : Finset (F i)} (hu : Ray U) (hw : Ray W) (he : U ≠ W) :
    Set.InjOn (fun p : F i × F i => p.1+p.2) ↑(U ×ˢ W) := by
  rintro ⟨a,b⟩ hp ⟨x,y⟩ hq hh
  change a+b=x+y at hh
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  have hd : a-x = y-b := by linear_combination hh
  have h : a-x = 0 := by
    by_contra h
    exact he (hu.unique hw (hu.sub ha hx) (hd.symm ▸ hw.sub hy hb) h)
  exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp (hd.symm.trans h)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.cross {U W : Finset (F i)} (h : Caps a r P A) (hu : Ray U) (hw : Ray W)
    (he : U ≠ W) (x : Space F) :
    |mean i U (mean i W a) x| ≤ A/(ringChar (F i):ℝ) := by
  have hp := prime_pos (F i)
  have hh : (∑ u ∈ U, ∑ w ∈ W, |a (x+Pi.single i u+Pi.single i w)|) ≤
      ringChar (F i)*A := by
    refine le_trans ?_ (h.slice i x)
    have hh := inject_sum _ (fun _ _ => mem_univ _) (hu.add_unique hw he)
      (fun t => |a (x+Pi.single i t)|) (fun _ => abs_nonneg _)
    simpa only [sum_product,Pi.single_add,add_assoc] using hh
  simp only [mean,← sum_div,hu.card,hw.card,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [div_le_iff₀ hp,mul_comm A]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hh)
  exact fun _ _ => abs_sum_le_sum_abs _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.cross_dot {U W : Finset (F i)} (h : Caps a r P A) (hu : Ray U) (hw : Ray W)
    (he : U ≠ W) (ha : 0 ≤ A) :
    dot (mean i U a) (mean i W a) ≤ r*A^2 / (ringChar (F i):ℝ) := by
  rw [mean_adjoint hu]
  refine (dot_bound _ _ (h.cross hu hw he)).trans ?_
  refine (mul_le_mul_of_nonneg_right h.total (div_nonneg ha (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.cross_row {U : Finset (F i)} (h : Caps a r P A)
    (hR : ∀ W ∈ R, Ray W) (hu : U ∈ R) (ha : 0 ≤ A) (hr : 0 < r) :
    ∑ W ∈ R, dot (mean i U a) (mean i W a) ≤ sqMass (mean i U a) +
      R.card * (r*A^2 / (ringChar (F i):ℝ)) := by
  have hh : (∑ W ∈ R, if U = W then sqMass (mean i U a) else 0) =
      sqMass (mean i U a) := by rw [sum_ite_eq,if_pos hu]
  rw [← hh,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  by_cases he : U = W
  · subst W
    rw [if_pos rfl,dot_self]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg he,zero_add]
    exact h.cross_dot (hR _ hu) (hR _ hw) he ha

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dot_many (a : Space F → ℝ) (R : Finset (Finset (F i))) (hR : ∀ U ∈ R, Ray U) :
    dot a (fun x => ∑ U ∈ R, mean i U a x) = ∑ U ∈ R, sqMass (mean i U a) := by
  simp only [dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ h => mean_project (hR _ h) a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma energy_many (f : Finset (F i) → Space F → ℝ) (R : Finset (Finset (F i))) :
    sqMass (fun x => ∑ U ∈ R, f U x) = ∑ U ∈ R, ∑ W ∈ R, dot (f U) (f W) := by
  simp only [sqMass,dot,sq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=R) (t:=(univ : Finset (Space F)))]
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.cut_gain (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (ha : 0 ≤ A) (hr : 0 < r) :
    sqMass (Symmetry.cut i R a) + (∑ U ∈ R, sqMass (mean i U a)) ≤
      sqMass a + R.card^2 * (r*A^2 / (ringChar (F i):ℝ)) := by
  have hh := sum_le_sum fun U hu => h.cross_row hR hu ha hr
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc,← sq] at hh
  unfold Symmetry.cut
  rw [remove_square,dot_many a R hR,energy_many]
  linarith only [hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma selected_formula {U : Finset (F i)} (hR : ∀ U ∈ R, Ray U)
    (hu : U ∈ R) (a : Space F → ℝ) (x : Space F) :
    mean i U (Symmetry.cut i R a) x = -∑ W ∈ R.erase U, mean i U (mean i W a) x := by
  rw [mean_cut,cut,← add_sum_erase _ _ hu,mean_mean (hR _ hu),sub_add_cancel_left]
  exact congrArg Neg.neg (sum_congr rfl fun _ _ => congrFun (mean_comm _ _ _) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.selected (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (hu : D₀ ∈ R) (ha : 0 ≤ A) (x : Space F) :
    |mean i D₀ (Symmetry.cut i R a) x| ≤ R.card * (A/(ringChar (F i):ℝ)) := by
  rw [selected_formula hR hu,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (U) (hU : U ∈ R.erase D₀) :=
    h.cross (hR _ hu) (hR _ (mem_erase.mp hU).2) (mem_erase.mp hU).1.symm x
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
    (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Caps.selected_energy (h : Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (hu : D₀ ∈ R) (ha : 0 ≤ A) :
    sqMass (mean i D₀ (Symmetry.cut i R a)) ≤
      r * (A*(1+R.card)) * (R.card * (A/(ringChar (F i):ℝ))) :=
  (mass_sq _ (h.selected hR hu ha)).trans (mul_le_mul_of_nonneg_right
    (((h.cut hR).average (hR _ hu)).total) (by positivity))

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def wide (i : ι) (a : Space F → ℝ) (x : Space F) :=
  (∑ t : F i, a (x+Pi.single i t)) / (ringChar (F i):ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma fan_sum {U : Type*} [Field U] [Fintype U] [DecidableEq U]
    {R : Finset (Finset U)} (hR : ∀ V ∈ R, Ray V) (w : U → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ V ∈ R, ∑ t ∈ V, w t ≤ R.card * w 0 + ∑ t, w t := by
  have hh : (∑ V ∈ R, ∑ t ∈ V, w t) =
      ∑ V ∈ R, (w 0 + ∑ t ∈ V.erase 0, w t) :=
    sum_congr rfl fun _ h => (add_sum_erase _ _ (hR _ h).zero).symm
  rw [hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  let D := R.sigma fun V => V.erase 0
  rw [sum_sigma' R (fun V => V.erase 0) (fun _ t => w t)]
  apply inject_sum (A:=D) Sigma.snd (fun _ _ => mem_univ _) _ w hw
  rintro ⟨V,x⟩ hx ⟨W,y⟩ hy h
  change x = y at h
  subst y
  obtain ⟨hv,hx⟩ := mem_sigma.mp hx
  obtain ⟨hw,hy⟩ := mem_sigma.mp hy
  obtain ⟨hx₀,hx⟩ := mem_erase.mp hx
  obtain ⟨_,hy⟩ := mem_erase.mp hy
  have he := (hR _ hv).unique (hR _ hw) hx hy hx₀
  change V = W at he
  subst W; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma fan_bound (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x) (x : Space F) :
    ∑ U ∈ R, mean i U a x ≤ (R.card/(ringChar (F i):ℝ))*a x + wide i a x := by
  simp only [mean,wide]
  rw [sum_congr rfl (fun U h => by rw [(hR U h).card]),← sum_div,
    div_mul_eq_mul_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [Pi.single_zero,add_zero] using fan_sum hR (fun t => a (x+Pi.single i t))
    (fun _ => ha _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma wide_bound (h : Caps a r P A) (i : ι) (x : Space F) : wide i a x ≤ A := by
  unfold wide
  rw [div_le_iff₀ (prime_pos _),mul_comm]
  exact (sum_le_sum fun y _ => le_abs_self _).trans (h.slice i x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def selected (a : Space F → ℝ) (r Z : ℝ) (i : ι) :=
  (univ : Finset (Finset (F i))).filter fun U => Ray U ∧ r/Z^9 ≤ sqMass (mean i U a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma selected_ray (h : D₀ ∈ selected a r Z i) : Ray D₀ := (mem_filter.mp h).2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma selected_total (h : Caps a r P A) (ha : ∀ x, 0 ≤ a x)
    (hA : 0 ≤ A) (Z : ℝ) (i : ι) :
    (selected a r Z i).card * (r/Z^9) ≤
      r*A * (((selected a r Z i).card/(ringChar (F i):ℝ))*A + A) := by
  let R := selected a r Z i
  let q := fun x => ∑ U ∈ R, mean i U a x
  let M := (R.card/(ringChar (F i):ℝ))*A + A
  have hm : 0 ≤ M := by unfold M; positivity
  have hh (x) : q x ≤ M := by
    refine (fan_bound (R:=R) (fun _ => selected_ray) ha x).trans (add_le_add ?_
      (wide_bound h _ _))
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.bound _)) (by positivity)
  have hb : dot a q ≤ r*A*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total hm)
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (hh _) (ha x)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hm)
  unfold q at hb
  rw [dot_many a R (fun _ => selected_ray)] at hb
  rw [← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum fun _ h => (mem_filter.mp h).2.2) hb

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma selected_size (h : Caps a r P Z) (ha : ∀ x, 0 ≤ a x)
    (hr : 0 < r) (hz : 10 ≤ Z) (hp : Z^12 ≤ (ringChar (F i):ℝ)) :
    ((selected a r Z i).card:ℝ) ≤ Z^12 := by
  have hz' : 0 < Z := by linarith
  let N := ((selected a r Z i).card:ℝ)
  have h₁ : 0 ≤ N := Nat.cast_nonneg _
  have h₂ : N * (r/Z^9) ≤ r*Z*(N/Z^12*Z+Z) := by
    refine (selected_total h ha hz'.le Z i).trans ?_
    dsimp [N]; gcongr
  have he : N*Z ≤ N + Z^12 := by
    field_simp at h₂
    linarith only [h₂]
  change N ≤ _
  nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def amp (Z : ℝ) (m : ℕ) := Z * (Z^13)^m

structure Filtering (a : Space F → ℝ) (r P A Z L : ℝ) : Prop where
  pos : 0 < r
  height : 0 < P
  scale : 10 ≤ Z
  input : Caps a r P A
  nonneg : ∀ x, 0 ≤ a x
  prior : 0 ≤ A
  cheap : A ≤ Z
  dim : (Fintype.card ι:ℝ) ≤ Z
  large : Z^13 ≤ L
  enough : amp Z (Fintype.card ι) ≤ L
  many : (10:ℝ)^(2*Fintype.card ι) ≤ L
  prime : ∀ i, L^18 ≤ (ringChar (F i):ℝ)

namespace Filtering
variable (u : Filtering a r P A Z L)
include u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zpos : 0 < Z := by linarith [u.scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zl : Z ≤ L := le_trans (le_self_pow₀ (by linarith [u.scale]) (by decide)) u.large
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma lpos : 0 < L := u.zpos.trans_le u.zl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma count (i : ι) : ((selected a r Z i).card:ℝ) ≤ Z^12 := by
  refine selected_size (u.input.up u.pos u.height u.cheap) u.nonneg u.pos u.scale
    (le_trans ?_ (u.prime i))
  exact (pow_le_pow_right₀ (by linarith [u.scale]) (by decide : 12 ≤ 18)).trans
    (pow_le_pow_left₀ u.zpos.le u.zl _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma growth (i : ι) : 1 + ((selected a r Z i).card:ℝ) ≤ Z^13 := by
  rw [pow_succ]
  nlinarith [u.count i,u.scale,one_le_pow₀ (by linarith [u.scale] : (1:ℝ) ≤ Z) (n:=12)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma degree (i : ι) : 1 + ((selected a r Z i).card:ℝ) ≤ L := (u.growth i).trans u.large
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rank (i : ι) : ((selected a r Z i).card:ℝ) ≤ L := by linarith [u.degree i]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma error (i : ι) : r*L^4 / (ringChar (F i):ℝ) ≤ r/Z^10 := by
  have hr := u.pos
  have hl := u.lpos
  have hz := u.zpos
  calc
    _ ≤ r*L^4/L^18 := div_le_div_of_nonneg_left (by positivity) (by positivity) (u.prime i)
    _ = r/L^14 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hr.le (by positivity)
      ((pow_le_pow_right₀ (by linarith [u.scale]) (by decide : 10 ≤ 14)).trans
        (pow_le_pow_left₀ hz.le u.zl _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma increase (h : Caps b r P L) (i : ι) :
    sqMass (cut i (selected a r Z i) b) ≤ sqMass b + r/Z^10 := by
  have hr := u.pos
  have hl := u.lpos
  have hh := h.cut_gain (R:=selected a r Z i) (fun _ => selected_ray) hl.le hr
  refine le_trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sqMass_nn _))) (hh.trans ?_)
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (u.rank i) 2) (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) (u.error i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma hits (h : Caps b r P L) (hu : D₀ ∈ selected a r Z i) :
    sqMass (mean i D₀ (cut i (selected a r Z i) b)) ≤ r/Z^10 := by
  have hr := u.pos
  have hl := u.lpos
  refine (h.selected_energy (fun _ => selected_ray) hu hl.le).trans ?_
  calc
    _ ≤ r * (L*L) * (L * (L/(ringChar (F i):ℝ))) := by
      gcongr
      · exact u.degree i
      · exact u.rank i
    _ = r*L^4/(ringChar (F i):ℝ) := by ring
    _ ≤ _ := u.error i

end Filtering

end Erdos89.Symmetry

end
end


/- ContrastCount -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Agrees (I : Finset ι) (x y : Space F) := ∀ i ∉ I, x i = y i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def look (I : Finset ι) (b : Space F → ℝ) (x : Space F) :=
  ∑ y with Agrees I x y, b y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def probed (I : Finset ι) (a b : Space F → ℝ) (g : Moves F) :=
  dot a (look I (pull g b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def moduli (F : ι → Type*) [∀ i, Field (F i)] (I : Finset ι) : ℝ :=
  ∏ i ∈ I, (ringChar (F i):ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moduli_pos (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)] (I : Finset ι) :
    0 < moduli F I := prod_pos (fun i _ => prime_pos (F i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma agrees_empty : Agrees ∅ x y ↔ x = y := by simp [Agrees,funext_iff]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma look_empty (a : Space F → ℝ) : look ∅ a = a := by
  ext x
  simp [look,sum_filter,agrees_empty]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_empty (a b : Space F → ℝ) (g : Moves F) :
    probed ∅ a b g = corr b a g := by
  rw [probed,look_empty,dot_symm]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma look_nonneg (hb : ∀ y, 0 ≤ b y) (I : Finset ι) (x : Space F) : 0 ≤ look I b x :=
  sum_nonneg fun _ _ => hb _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_nonneg (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (I : Finset ι) (g : Moves F) : 0 ≤ probed I a b g :=
  sum_nonneg fun _ _ => mul_nonneg (ha _) (look_nonneg (fun y => hb (g • y)) _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma agrees_shift (hi : i ∉ I) (t : F i) :
    Agrees I (x+Pi.single i t) y ↔ Agrees (insert i I) x y ∧ t = y i-x i := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · simp only [mem_insert,not_or] at hj
      simpa [Pi.single_eq_of_ne hj.1] using h j hj.2
    · have he := h i hi
      rw [Pi.add_apply,Pi.single_eq_same] at he
      exact eq_sub_of_add_eq' he
  · rintro ⟨h,rfl⟩ j hj
    by_cases he : j = i
    · subst j; simp
    · rw [Pi.add_apply,Pi.single_eq_of_ne he,add_zero]
      exact h j (by simp [he,hj])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma look_wide (hi : i ∉ I) (b : Space F → ℝ) (x : Space F) :
    wide i (look I b) x = look (insert i I) b x / (ringChar (F i):ℝ) := by
  simp only [wide,look,sum_filter,agrees_shift hi]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Agrees (insert i I) x y <;> simp [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma wide_adjoint (i : ι) (a b : Space F → ℝ) :
    dot (wide i a) b = dot a (wide i b) := by
  unfold dot wide
  simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (s:=(univ : Finset (Space F))) (t:=(univ : Finset (F i)))]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg (F i))
  intro t
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
  intro x
  simp [Pi.single_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_wide (hi : i ∉ I) (a b : Space F → ℝ) (g : Moves F) :
    probed I (wide i a) b g = probed (insert i I) a b g / (ringChar (F i):ℝ) := by
  rw [probed,wide_adjoint,probed]
  simp only [dot,look_wide hi,mul_div_assoc',sum_div]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def err (a f : Space F → ℝ) (x : Space F) := |f x-a x|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma abs_est (a f : Space F → ℝ) (ha : ∀ x, 0 ≤ a x) (x : Space F) : |f x| ≤ err a f x + a x := by
  rw [err]
  have h := abs_sub_abs_le_abs_sub (f x) (a x)
  rw [abs_of_nonneg (ha x)] at h
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma point_error (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x)
    (f : Space F → ℝ) (x : Space F) :
    err a (cut i R f) x ≤ err a f x + ((R.card/(ringChar (F i):ℝ))*
      (err a f x + a x) + wide i (err a f + a) x) := by
  let v := err a f + a
  have hv (y) : |f y| ≤ v y := abs_est a f ha y
  have hm (U : Finset (F i)) : |mean i U f x| ≤ mean i U v x := by
    apply (mean_abs _ _ _ _).trans
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hv _) (Nat.cast_nonneg _)
  change |f x - (∑ U ∈ R, mean i U f x) - a x| ≤ _
  rw [sub_right_comm]
  apply (abs_sub _ _).trans
  exact add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => hm _).trans
    (fan_bound hR (fun y => (abs_nonneg _).trans (hv y)) _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_add (I : Finset ι) (a f b : Space F → ℝ) (g : Moves F) :
    probed I (a+f) b g = probed I a b g + probed I f b g := by
  simp only [probed,dot,Pi.add_apply,add_mul,sum_add_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_mono (h : ∀ x, a x ≤ f x) (hb : ∀ x, 0 ≤ b x) (I : Finset ι) (g : Moves F) :
    probed I a b g ≤ probed I f b g := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) ?_
  exact look_nonneg (fun y => hb (g • y)) _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_cut (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hi : i ∉ I) (f : Space F → ℝ) (g : Moves F) :
    probed I (err a (cut i R f)) b g ≤
      probed I (err a f) b g +
      (R.card/(ringChar (F i):ℝ) * (probed I (err a f) b g + probed I a b g) +
        (probed (insert i I) (err a f) b g + probed (insert i I) a b g) /
          (ringChar (F i):ℝ)) := by
  let c := (R.card:ℝ)/(ringChar (F i):ℝ)
  refine le_trans (probed_mono (f:=err a f + ((fun x => c*((err a f + a) x)) +
    wide i (err a f + a))) (point_error hR ha f) hb I g) ?_
  rw [probed_add,probed_add I _ (wide _ _),probed_wide hi,probed_add (insert i I),
    ← probed_add I]
  exact le_of_eq (by simp only [probed,dot,c,mul_sum,mul_assoc])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma probed_err (ha : ∀ x, 0 ≤ b x) (a f : Space F → ℝ) (g : Moves F) :
    corr b a g ≤ corr b f g + probed ∅ (err a f) b g := by
  rw [probed_empty,corr,corr,corr,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold err; linarith [neg_le_abs (f x-a x)]) (ha _)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Contrast (d : ℝ) (a b : Space F → ℝ) (g : Moves F) :=
  ∀ I : Finset ι, I.Nonempty → probed I a b g ≤ moduli F I * (corr b a g/d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Close (J : Finset ι) (a f : Space F → ℝ) (d : ℝ) :=
  ∀ b : Space F → ℝ, (∀ x, 0 ≤ b x) → ∀ g : Moves F, Contrast d a b g →
  ∀ I : Finset ι, Disjoint I J → probed I (err a f) b g ≤
    moduli F I * (5^J.card * (corr b a g/d))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma corr_pos (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (g : Moves F) :
    0 ≤ corr b a g := sum_nonneg fun _ _ => mul_nonneg (hb _) (ha _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma close_nil (ha : ∀ x, 0 ≤ a x) (hd : 1 ≤ d) : Close ∅ a a d := by
  intro b hb g _ I _
  have hh := corr_pos ha hb g
  have hh' := moduli_pos F I
  have hp : 0 < d := by linarith
  simp only [probed,dot,err,sub_self,abs_zero,zero_mul,sum_const_zero]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Contrast.normal (hg : Contrast d a b g)
    (hd : 1 ≤ d) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (I : Finset ι) :
    probed I a b g ≤ moduli F I * corr b a g := by
  rcases I.eq_empty_or_nonempty with h | h
  · subst I
    simp [probed_empty,moduli]
  · exact (hg I h).trans (mul_le_mul_of_nonneg_left
      (div_le_self (corr_pos ha hb _) hd) (moduli_pos F _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Close.next (h : Close J a f d) (ha : ∀ x, 0 ≤ a x) (hd : 1 ≤ d)
    (hR : ∀ V ∈ R, Ray V) (hr : R.card/(ringChar (F i):ℝ) ≤ 1/d) (hi : i ∉ J) :
    Close (insert i J) a (cut i R f) d := by
  intro b hb g hg I hI
  rw [disjoint_insert_right] at hI
  obtain ⟨hi',hI⟩ := hI
  have h' := h b hb g hg
  let W := 5^J.card * (corr b a g/d)
  let q := moduli F I
  have hq := moduli_pos F I
  have hv := corr_pos ha hb g
  have hd' : 0 < d := by linarith
  have hw : corr b a g/d ≤ W := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hw' : 0 ≤ W := le_trans (by positivity) hw
  have he : q * (corr b a g/d) ≤ q*W := mul_le_mul_of_nonneg_left hw hq.le
  have ht : moduli F (insert i I) = (ringChar (F i):ℝ)*q := prod_insert hi'
  have hh : (probed (insert i I) (err a f) b g + probed (insert i I) a b g) /
      (ringChar (F i):ℝ) ≤ q*W + q*W := by
    rw [div_le_iff₀ (prime_pos _)]
    refine le_trans (add_le_add (h' _ (disjoint_insert_left.mpr ⟨hi,hI⟩))
      (hg _ (insert_nonempty _ _))) ?_
    rw [ht]
    change _ * q * W + _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left he (prime_pos (F i)).le]
  have hs : R.card/(ringChar (F i):ℝ) * (probed I (err a f) b g + probed I a b g) ≤
      q*W + q*W := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (h' _ hI) (by positivity)).trans
        (mul_le_of_le_one_left (mul_nonneg hq.le hw') (hr.trans (one_div_le_one_div_of_le
          (by norm_num) hd |>.trans (by norm_num))))
    · refine (mul_le_mul hr (hg.normal hd ha hb I) (probed_nonneg ha hb _ _)
        (by positivity)).trans (le_trans (le_of_eq ?_) he)
      unfold q
      ring
  refine (probed_cut hR ha hb hi' f g).trans ?_
  rw [card_insert_of_notMem hi,pow_succ']
  apply le_trans (add_le_add (h' _ hI) (add_le_add hs hh))
  unfold q W
  exact le_of_eq (by ring)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

namespace Filtering
variable (u : Filtering a r P A Z L)
include u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partial_amp (I : Finset ι) : amp Z I.card ≤ L := by
  have hz := u.zpos
  refine le_trans ?_ u.enough
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀
    (by linarith [u.scale])) (card_le_univ _)) hz.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma overhead (hd : 1 ≤ d) (hL : d ≤ L) (i : ι) :
    (selected a r Z i).card/(ringChar (F i):ℝ) ≤ 1/d := by
  rw [div_le_div_iff₀ (prime_pos _) (by linarith),one_mul]
  have h : 1 ≤ L := by linarith
  exact (mul_le_mul (u.rank i) hL (by linarith) (by linarith)).trans
    (by rw [← sq]; exact (pow_le_pow_right₀ h (by decide : 2 ≤ 18)).trans (u.prime i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem construct (hd : 1 ≤ d) (hL : d ≤ L) (I : Finset ι) :
    ∃ f : Space F → ℝ, Close I a f d ∧ Caps f r P (amp Z I.card) ∧
      sqMass f ≤ r*A^2 + I.card * (r/Z^10) ∧
      ∀ j U, Ray U → (j ∈ I ∨ U ∉ selected a r Z j) →
       sqMass (mean j U f) ≤ r/Z^9 + I.card*(r/Z^10) := by
  have hr := u.pos
  have hz := u.zpos
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨a,close_nil u.nonneg hd,?_,?_,?_⟩
    · simpa [amp] using u.input.up u.pos u.height u.cheap
    · simpa using u.input.energy u.prior
    · intro j U hu h
      have h' : U ∉ selected a r Z j := h.resolve_left (notMem_empty _)
      simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      exact le_of_not_ge fun h => h' (mem_filter.mpr ⟨mem_univ _,hu,h⟩)
  | @insert i I hi ih =>
    obtain ⟨f,hc,hf,he,hq⟩ := ih
    let R := selected a r Z i
    have hR : ∀ U ∈ R, Ray U := fun _ => selected_ray
    have hf' := hf.up u.pos u.height (u.partial_amp I)
    refine ⟨cut i R f,hc.next u.nonneg hd hR (u.overhead hd hL _) hi,?_,?_,?_⟩
    · refine (hf.cut hR).up u.pos u.height ?_
      unfold amp
      rw [card_insert_of_notMem hi,pow_succ (Z^13),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (u.growth i) (by positivity)
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (u.increase hf' _).trans (by linarith only [he])
    · intro j U hU hh
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      by_cases hv : j ∈ I ∨ U ∉ selected a r Z j
      · rw [mean_cut]
        exact (u.increase (hf'.average hU) _).trans (by linarith only [hq j U hU hv])
      push Not at hv
      have e : j = i := (mem_insert.mp (hh.resolve_right (not_not.mpr hv.2))).resolve_right hv.1
      subst j
      exact (u.hits hf' hv.2).trans (by
        rw [add_mul,one_mul,← add_assoc]
        exact le_add_of_nonneg_left (by positivity))

end Filtering

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

namespace Filtering
variable (u : Filtering a r P A Z L)
include u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem finish (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hL : d ≤ L) :
    ∃ f : Space F → ℝ, Caps f r P L ∧ sqMass f ≤ r*(A^2+1) ∧ Quiet f r Z ∧
      ∀ b : Space F → ℝ, (∀ x, 0 ≤ b x) → ∀ g : Moves F, Contrast d a b g →
        corr b a g / 2 ≤ corr b f g := by
  have hd' : 1 ≤ d := by
    have : 1 ≤ (5:ℝ)^Fintype.card ι := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨f,hc,hf,he,hq⟩ := u.construct hd' hL univ
  have hz := u.zpos
  have hz' := u.scale
  have hr := u.pos
  have hh : (univ : Finset ι).card * (r/Z^10) ≤ r/Z^9 := by
    rw [card_univ]
    refine (mul_le_mul_of_nonneg_right u.dim (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  refine ⟨f,hf.up hr u.height (u.partial_amp _),?_,?_,?_⟩
  · have hh' := hh.trans (div_le_self hr.le (one_le_pow₀ (by linarith)))
    linarith
  · intro i U hu
    apply (hq i U hu (Or.inl (mem_univ _))).trans
    refine (add_le_add le_rfl hh).trans ?_
    field_simp
    linarith
  · intro b hb g hg
    have hh' := hc b hb g hg ∅ (by simp)
    simp only [moduli,prod_empty,one_mul,card_univ] at hh'
    have hh₁ := corr_pos u.nonneg hb g
    have hh₂ : 5^Fintype.card ι * (corr b a g/d) ≤ corr b a g/2 := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith only [mul_le_mul_of_nonneg_right hd hh₁]
    linarith only [hh',hh₂,probed_err hb a f g]

end Filtering

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

variable {l : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Costs.contrast_count (u : Costs (Fintype.card ι) n l P T L Z K L r)
    (v : Filtering a r P A Z L) (hb : ∀ x, 0 ≤ b x)
    (hb' : sqMass b ≤ r*K) (hA : A^2+1 ≤ K)
    (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ L)
    (hS : ∀ g ∈ S, 2*(r/K) ≤ corr b a g ∧ Contrast d a b g)
    (hp : ∀ i, T^4 < (ringChar (F i):ℝ))
    (hchar : Function.Injective (fun i => ringChar (F i))) :
    (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι) := by
  obtain ⟨f,hf,he,hq,hh⟩ := v.finish hd hd'
  refine u.quiet_count hf (he.trans (mul_le_mul_of_nonneg_left hA v.pos.le)) hb' ?_ hp hchar hq
  intro g hg
  obtain ⟨h₁,h₂⟩ := hS _ hg
  exact (show r/K ≤ corr b a g / 2 by linarith).trans (hh _ hb _ h₂)

end Erdos89.Symmetry

end
end


/- AffineCount -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {m n l b e d : ℕ} {A P r T L Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Ready (m : ℕ) (A P r : ℝ) :=
  ∃ n l T L Z, Costs m n l P T L Z (A^4) L r ∧ A ≤ Z ∧
    Z^13 ≤ L ∧ amp Z m ≤ L ∧ (10:ℝ)^(2*m) ≤ L ∧ L^18 ≤ P ∧
    T^5 < P ∧ T^(82+2*m) ≤ P^((1:ℝ)/100)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma make_ready
    (ha : 10 ≤ A) (hm : (m:ℝ) ≤ A) (hd : (10:ℝ)^(2*m) ≤ A) (hr : 0 < r)
    (hT : T^d = P) (hL : L^e = T) (hZ : Z = (A^4)^(6^(l+1))) (hl₁ : 0 < L)
    (h₁ : Z^(14*(m+1)) ≤ L) (h₂ : 96*(total n m+1) ≤ e)
    (h₃ : r*L^11 < L^l) (h₄ : r^2 * L^10 ≤ T^n)
    (h₅ : 100*(82+2*m) ≤ d) : Ready m A P r := by
  have ha' : 1 ≤ A := by linarith
  have hk : 10 ≤ A^4 := ten_pow ha (by decide)
  have hz : A ≤ Z := by
    rw [hZ]
    exact (le_self_pow₀ ha' (by decide : 4 ≠ 0)).trans
      (le_self_pow₀ (by linarith) (by positivity))
  have hz' : 1 ≤ Z := ha'.trans hz
  have h₁' : Z^13 ≤ L :=
    (pow_le_pow_right₀ hz' (by omega : 13 ≤ 14*(m+1))).trans h₁
  have hzl : Z ≤ L := (le_self_pow₀ hz' (by decide)).trans h₁'
  have hal := hz.trans hzl
  have hl : 1 ≤ L := ha'.trans hal
  have ht : L^2 ≤ T := by rw [← hL]; exact pow_le_pow_right₀ hl (by omega)
  have hlt : L ≤ T := (le_self_pow₀ hl (by decide)).trans ht
  have ht' := hl.trans hlt
  have ht'' : 1 < T := by linarith
  have h₆ : T^9 ≤ P := by rw [← hT]; exact pow_le_pow_right₀ ht' (by omega)
  refine ⟨n,l,T,L,Z,⟨hk,hm.trans hz,hr,hl₁.le,hZ.symm.le,hzl,le_rfl,ht,?_,h₆,h₃,?_,h₄⟩,
    hz,h₁',?_,hd.trans hal,?_,?_,?_⟩
  · have hh : (2:ℝ)^m ≤ L := by
      refine le_trans ?_ (hd.trans hal)
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 10) m).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_left hh hl₁.le).trans (by rwa [← sq])
  · rw [← pow_mul,← hL]
    exact pow_le_pow_right₀ hl h₂
  · unfold amp
    rw [← pow_mul,← pow_succ']
    exact (pow_le_pow_right₀ hz' (by omega)).trans h₁
  · rw [← hT,← hL,← pow_mul]
    exact pow_le_pow_right₀ hl (by nlinarith)
  · rw [← hT]
    exact pow_lt_pow_right₀ ht'' (by omega)
  · rw [← hT,← rpow_natCast,← rpow_natCast,← rpow_mul (by linarith : 0 ≤ T)]
    apply rpow_le_rpow_of_exponent_le ht'
    norm_num
    have hh : 100 * (82 + 2*(m:ℝ)) ≤ d := by exact_mod_cast h₅
    linarith

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {m n l b e d : ℕ} {A P r T L Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ready_exponent (m b : ℕ) :
    ∃ N : ℕ, ∀ A P r : ℝ, 10 ≤ A → (m:ℝ) ≤ A → (10:ℝ)^(2*m) ≤ A →
      0 < P → A^N ≤ P → 0 < r → r ≤ P^b → Ready m A P r := by
  let d := 100*(82+2*m)
  let n := d*(b*2)+10
  let e := 96*(total n m+1)
  let l := e*(d*b)+12
  let j := 6^(l+1)
  let N := 4*j*(14*(m+1))*e*d
  refine ⟨N,fun A P r ha hm hd hp hN hr hr' => ?_⟩
  have hd' : d ≠ 0 := by unfold d; omega
  have he' : e ≠ 0 := by unfold e; omega
  let T := P^((d:ℝ)⁻¹)
  let L := T^((e:ℝ)⁻¹)
  let Z := (A^4)^j
  have ht : 0 < T := rpow_pos_of_pos hp _
  have hl : 0 < L := rpow_pos_of_pos ht _
  have hT : T^d = P := rpow_inv_natCast_pow hp.le hd'
  have hL : L^e = T := rpow_inv_natCast_pow ht.le he'
  have ha' : 1 < A := by linarith
  have hz : Z^(14*(m+1)) ≤ L := by
    apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) hl.le he').mp
    apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) (by positivity) hd').mp
    rw [hL,hT]
    unfold Z
    simp only [← pow_mul]
    exact hN
  have hz' : 1 < L := lt_of_lt_of_le
    (one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ ha' (by decide : 4 ≠ 0))
      (by unfold j; positivity)) (by positivity)) hz
  have hlt : L ≤ T := (le_self_pow₀ hz'.le he').trans hL.le
  have h₂ : r ≤ T^(d*b) := hr'.trans (by rw [← hT,pow_mul T d b])
  refine make_ready (n:=n) (l:=l) ha hm hd hr hT hL rfl hl hz le_rfl ?_ ?_ le_rfl
  · have h₃ : r ≤ L^(e*(d*b)) := h₂.trans (by rw [pow_mul L e (d*b),hL])
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ L^11)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hz' (by unfold l; omega)
  · unfold n
    rw [pow_add,← mul_assoc d b 2,pow_mul T (d*b)]
    exact mul_le_mul (pow_le_pow_left₀ hr.le h₂ _) (pow_le_pow_left₀ hl.le hlt _)
      (by positivity) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Adequate (b : ℕ) (A P : ℝ) :=
  ∀ m ≤ b, ∀ r, 0 < r → r ≤ P^b → Ready m A P r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem adequate_exponent (b : ℕ) :
    ∃ N : ℕ, ∀ A P : ℝ, 10 ≤ A → (b:ℝ) ≤ A → (10:ℝ)^(2*b) ≤ A →
      0 < P → A^N ≤ P → Adequate b A P := by
  choose k hk using fun m => ready_exponent m b
  refine ⟨(range (b+1)).sup k,fun A P ha hb hd hp he m hm r hr hr' =>
    hk m A P r ha ((Nat.cast_le.mpr hm).trans hb)
      ((pow_le_pow_right₀ (by norm_num) (by omega)).trans hd) hp ?_ hr hr'⟩
  exact (pow_le_pow_right₀ (by linarith) (le_sup (f:=k) (mem_range.mpr (by omega)))).trans he

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ready_large (h : Ready m A P r) : A ≤ P := by
  obtain ⟨n,l,T,L,Z,u,hz,_⟩ := h
  exact hz.trans (u.small.trans (u.lt.trans ((le_self_pow₀ (by linarith [u.top])
    (by decide)).trans u.thin)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma initial_loss (ha : 10 ≤ A) : A^2 + 1 ≤ A^4 := by
  nlinarith [show 2 ≤ A^2 by nlinarith,show A^4 = (A^2)^2 by ring]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma first_corr (ha : 10 ≤ A) (hr : 0 < r) : 2*(r/A^4) ≤ r/A := by
  have h : 0 < A := by linarith
  field_simp
  nlinarith [show A^2 ≤ A^3 from pow_le_pow_right₀ (by linarith) (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem affine_count (u : Ready (Fintype.card ι) A P r) (ha : 10 ≤ A)
    (hp : ∀ i, P ≤ (ringChar (F i):ℝ)) (hchar : Function.Injective (fun i => ringChar (F i)))
    (hx : Caps a r P A) (hx' : ∀ x, 0 ≤ a x) (hy : Caps b r P A) (hy' : ∀ x, 0 ≤ b x)
    (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ A)
    (hS : ∀ g ∈ S, r/A ≤ corr b a g ∧ Contrast d a b g) :
    (S.card:ℝ) ≤ r*P^((1:ℝ)/100) := by
  obtain ⟨n,l,T,L,Z,w,hZ,hL,hA,hm,hP,hT,he⟩ := u
  have ht : 0 < T := by linarith [w.top]
  have hv : 0 < P := lt_trans (by positivity) hT
  have h₀ : 0 ≤ A := by linarith
  have v : Filtering a r P A Z L := ⟨w.pos,hv,w.z_floor,hx,hx',h₀,hZ,w.dim,hL,hA,hm,
    fun i => hP.trans (hp _)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he w.pos.le)
  refine w.contrast_count v hy' ((hy.energy h₀).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (initial_loss ha)) w.pos.le))
    (initial_loss ha) hd (hd'.trans (hZ.trans w.small)) ?_ ?_ hchar
  · intro g hg
    exact ⟨(first_corr ha w.pos).trans (hS _ hg).1,(hS _ hg).2⟩
  · intro i
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide : 4 ≤ 5))
      (hT.trans_le (hp _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reciprocal_count {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {f b : Space (Twin E) → ℝ} {S : Finset (Moves (Twin E))}
    (u : Ready 2 A P r) (ha : 10 ≤ A) (hp : P ≤ (ringChar E:ℝ)) (hr : r ≤ ringChar E*A)
    (hx : Caps f r P A) (hy : Caps b r P A) (hs : ∀ i, SliceBound f i A)
    (hS : ∀ g ∈ S, r/A ≤ corr b f g ∧ Reciprocal g) :
    (S.card:ℝ) ≤ r*P^((1:ℝ)/100) := by
  obtain ⟨n,l,T,L,Z,w,hZ,_,_,_,_,hT,he⟩ := u
  have ht : 0 < T := by linarith [w.top]
  have hv := prime_pos E
  have h₀ : 0 ≤ A := by linarith
  have ha' := hZ.trans (w.small.trans w.lt)
  have h₁ : A^2 ≤ A^4 := (le_add_of_nonneg_right zero_le_one).trans (initial_loss ha)
  have h₂ : T^4 < (ringChar E:ℝ) :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide : 4 ≤ 5)) (hT.trans_le hp)
  have h₃ : T^3 * (r*T) < (ringChar E:ℝ)^2 := by
    calc
      _ ≤ T^3*(ringChar E*T*T) := by gcongr; exact hr.trans (mul_le_mul_of_nonneg_left ha' hv.le)
      _ = T^5*(ringChar E:ℝ) := by ring
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_right (hT.trans_le hp) hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he w.pos.le)
  have he' := mul_le_mul_of_nonneg_left h₁ w.pos.le
  exact w.twin_count (hx.up w.pos (lt_trans (by positivity) hT) (hZ.trans w.small)) ((hx.energy h₀).trans he') ((hy.energy h₀).trans he')
    (fun g hg => (div_le_div_of_nonneg_left w.pos.le (by linarith : 0 < A)
      (le_self_pow₀ (by linarith) (by decide))).trans (hS _ hg).1)
    (fun _ hg => (hS _ hg).2) h₂ h₃ (fun i x => (hs i x).trans ha')

end Erdos89.Symmetry

end
end
