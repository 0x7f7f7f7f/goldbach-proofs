import Conjectures.Goldbach.Ogp01AnglesTypical.Book048Eich
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- DiagonalMean.Screen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet)
structure Screen where
  first : Packet
  second : Packet
  mask : Mask
  R : ℝ
  x : ℝ
  t : ℝ
  u : ℝ
namespace Screen
variable (D : Screen)
def term (q : ℕ) (v : ℕ × ℕ) : ℂ :=
  (bellReal (((q:ℝ)*D.R)^2/(v.1*v.2:ℝ)):ℂ) *
    product (Band.Vary.direct D.first D.x D.t)
      (Band.Vary.tinted D.second D.mask D.x D.u) v
def normWeight (v : ℕ × ℕ) : ℝ :=
  ((v.1:ℝ) * ‖Band.Vary.direct D.first D.x D.t v.1‖) *
  ((v.2:ℝ) * ‖Band.Vary.tinted D.second D.mask D.x D.u v.2‖)
lemma normWeight_nonneg (v : ℕ × ℕ) : 0 ≤ D.normWeight v := by unfold normWeight; positivity
lemma normWeight_sum : Summable D.normWeight :=
  (Band.Vary.up_sum D.first D.x D.t).mul_of_nonneg
    (Band.Vary.up_tinted D.second D.mask D.x D.u) (fun _ => by dsimp; positivity)
      (fun _ => by dsimp; positivity)
lemma term_norm (q : ℕ) (v : ℕ × ℕ) :
    ‖D.term q v‖ ≤ (6/D.R^2/(q:ℝ)^2) * D.normWeight v := by
  rw [term,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Band.bellReal_nn _),product,
    norm_mul,RCLike.norm_conj]
  refine (mul_le_mul_of_nonneg_right (Band.bellReal_le (by positivity)) (by positivity)).trans_eq ?_
  rw [div_div_eq_mul_div,mul_pow]
  unfold normWeight
  ring
lemma term_sum (q : ℕ) : Summable (D.term q) :=
  Summable.of_norm_bounded (D.normWeight_sum.mul_left _) (D.term_norm q)
lemma term_zero (v : ℕ × ℕ) : D.term 0 v = 0 := by simp [term,bellReal]
def bill := 6/D.R^2 * ∑' v, D.normWeight v
lemma bill_nn : 0 ≤ D.bill := mul_nonneg (by positivity) (tsum_nonneg D.normWeight_nonneg)
def against (q : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑' v : ℕ × ℕ, f v.1 v.2 * D.term q v
lemma against_zero (f : ℕ → ℕ → ℂ) : D.against 0 f = 0 := by simp [against,term_zero]
variable {F : ℕ → ℕ → ℂ}
lemma against_sum (q : ℕ) (hf : ∀ i j, ‖F i j‖ ≤ 1) :
    Summable (fun v : ℕ × ℕ => F v.1 v.2 * D.term q v) := by
  refine Summable.of_norm_bounded (D.term_sum q).norm fun v => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _ _)
lemma against_bound (q : ℕ) (hf : ∀ i j, ‖F i j‖ ≤ 1) :
    ‖D.against q F‖ ≤ D.bill/(q:ℝ)^2 := by
  refine (norm_tsum_le_tsum_norm (D.against_sum q hf).norm).trans ?_
  unfold bill
  rw [mul_div_right_comm,← tsum_mul_left]
  refine (D.against_sum q hf).norm.tsum_le_tsum (fun v => ?_) (D.normWeight_sum.mul_left _)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ _)).trans (D.term_norm _ _)
lemma against_add {ι : Type*} (q : ℕ) (S : Finset ι) (F : ι → ℕ → ℕ → ℂ)
    (hf : ∀ a ∈ S, ∀ i j, ‖F a i j‖ ≤ 1) :
    D.against q (fun i j => ∑ a ∈ S, F a i j) = ∑ a ∈ S, D.against q (F a) := by
  simp only [against,sum_mul]
  exact Summable.tsum_finsetSum (fun a ha => D.against_sum q (hf a ha))
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Chunk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
def allowedModulus (b p q : ℕ) : Prop := (b^2)^2 ∣ q ∧ p.Coprime q
def lateral (f : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := if i=j then 0 else f i j
lemma lateral_small {F : ℕ → ℕ → ℂ} (hf : ∀ i j, ‖F i j‖ ≤ 1) (i j : ℕ) :
    ‖lateral F i j‖ ≤ 1 := by
  rw [lateral]
  split
  · simp
  exact hf _ _
lemma cell_small (r d i j : ℕ) : ‖cell r d i j‖ ≤ 1 := by
  rw [cell]
  split
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Dual.ratio_norm _ _)).trans (Select.mu_small _)
  simp
lemma two_sum {F : ℕ → ℕ → ℂ} (h : ∀ i j, ‖F i j‖ ≤ A/((↑(i*j:ℕ):ℝ)^2)) :
    Summable (Function.uncurry F) := by
  have hi := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have hn (n : ℕ) : 0 ≤ ((n:ℝ)^2)⁻¹ := by positivity
  refine Summable.of_norm_bounded ((hi.mul_of_nonneg hi hn hn).mul_left A) ?_
  rintro ⟨i,j⟩
  refine (h i j).trans_eq ?_
  dsimp
  rw [Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv]
namespace Screen
variable (D : Screen) (b p : ℕ)
def chunk (q : ℕ) (F : ℕ → ℕ → ℂ) :=
  if allowedModulus b p q then D.against q (lateral F) else 0
lemma chunk_zero (F : ℕ → ℕ → ℂ) : D.chunk b p 0 F = 0 := by simp [chunk,against_zero]
lemma chunk_bound (q : ℕ) {F : ℕ → ℕ → ℂ} (hf : ∀ i j, ‖F i j‖ ≤ 1) :
    ‖D.chunk b p q F‖ ≤ D.bill/(q:ℝ)^2 := by
  rw [chunk]
  split
  · exact D.against_bound q (lateral_small hf)
  rw [norm_zero]
  exact div_nonneg D.bill_nn (sq_nonneg _)
lemma chunk_add {ι : Type*} (q : ℕ) (S : Finset ι) (F : ι → ℕ → ℕ → ℂ)
    (hf : ∀ a ∈ S, ∀ i j, ‖F a i j‖ ≤ 1) :
    D.chunk b p q (fun i j => ∑ a ∈ S, F a i j) = ∑ a ∈ S, D.chunk b p q (F a) := by
  by_cases hp : allowedModulus b p q
  · simp only [chunk,ite_eq_left hp]
    have he : lateral (fun i j => ∑ a ∈ S, F a i j) =
        fun i j => ∑ a ∈ S, lateral (F a) i j := by
      ext i j
      by_cases h : i = j <;> simp [lateral,h]
    rw [he]
    exact D.against_add _ _ _ fun a ha => lateral_small (hf a ha)
  simp [chunk,hp]
def raw (q : ℕ) := D.chunk b p q (orth q)
def outer (r d : ℕ) := D.chunk b p (r*d) (cell r d)
def inner (r h c : ℕ) := D.chunk b p (r*(h*c)) (pin r h c)
lemma outer_sum : Summable (Function.uncurry (D.outer b p)) :=
  two_sum (A:=D.bill) fun r d => D.chunk_bound b p (r*d) (cell_small _ _)
lemma inner_sum (r : ℕ) : Summable (Function.uncurry (D.inner b p r)) := by
  refine two_sum (A:=D.bill/(r:ℝ)^2) fun h c => ?_
  refine (D.chunk_bound b p (r*(h*c)) (pin_small r h c)).trans_eq ?_
  rw [Nat.cast_mul,mul_pow]
  ring
lemma raw_outer : HasSum (D.raw b p) (∑' r, ∑' d, D.outer b p r d) := by
  have h := pack_hasSum (D.outer_sum b p) (fun r d he => by rw [outer,he,chunk_zero])
  refine h.congr_fun fun q => ?_
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · simp [raw,chunk_zero,pack]
  have he : orth q = fun i j => ∑ r ∈ q.divisors, cell r (q/r) i j :=
    funext fun i => funext fun j => orth_eq hq i j
  rw [raw,he,D.chunk_add b p q _ (fun r => cell r (q/r)) (fun r _ => cell_small r _),pack]
  refine sum_congr rfl fun r hr => ?_
  rw [outer,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)]
lemma outer_inner (r : ℕ) : HasSum (D.outer b p r) (∑' h, ∑' c, D.inner b p r h c) := by
  have hs := pack_hasSum (D.inner_sum b p r) (fun h c he => by rw [inner,he,mul_zero,chunk_zero])
  refine hs.congr_fun fun d => ?_
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [outer,chunk_zero,pack]
  have he : cell r d = fun i j => ∑ h ∈ d.divisors, pin r h (d/h) i j :=
    funext fun i => funext fun j => pin_sum hd r i j
  rw [outer,he,D.chunk_add b p (r*d) _ (fun h => pin r h (d/h))
    (fun h _ => pin_small _ h _),pack]
  refine sum_congr rfl fun h hh => ?_
  rw [inner,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hh)]
lemma grid : HasSum (D.raw b p) (∑' r, ∑' h, ∑' c, D.inner b p r h c) := by
  simpa only [← fun r => (D.outer_inner b p r).tsum_eq] using D.raw_outer b p
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Multiply
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
def strip (i : ℕ) (hh : 0 < h) (hr : 0 < r) : Packet :=
  Quartic.Lattice.marked D hh (Nat.mul_pos hr hp) (pow_pos hp i)
lemma strip_value (i : ℕ) (hh : 0 < h) (hr : 0 < r) (n : ℕ) :
    strip D hp i hh hr n =
      if p^i ∣ n then if (n/p^i).Coprime (r*p) then coeff D (h*(n/p^i)) else 0 else 0 := rfl
lemma strip_at (i : ℕ) (n : ℕ) :
    strip D hp i Nat.one_pos Nat.one_pos n =
      if p^i ∣ n then if (n/p^i).Coprime p then coeff D (n/p^i) else 0 else 0 := by
  simp only [strip_value,one_mul]
lemma coprime_dilated (hpr : p.Coprime r) (hdiv : p^i ∣ n) :
    n.Coprime r ↔ (n/p^i).Coprime r := by
  have h := Nat.coprime_mul_iff_left (m:=p^i) (n:=n/p^i) (k:=r)
  rw [Nat.mul_div_cancel' hdiv,and_iff_right (hpr.pow_left _)] at h
  exact h
lemma strip_remove (i : ℕ) (hh : 0 < h) (hr : 0 < r)
    (hph : p.Coprime h) (hpr : p.Coprime r) (n : ℕ) :
    (if n.Coprime r then strip D hp i Nat.one_pos Nat.one_pos (h*n) else 0) =
      strip D hp i hh hr n := by
  rw [strip_at,strip_value]
  by_cases hd : p^i ∣ n
  · rw [ite_eq_left hd,ite_eq_left (dvd_mul_of_dvd_right hd _),Nat.mul_div_assoc h hd]
    have he : (h*(n/p^i)).Coprime p ↔ (n/p^i).Coprime p :=
      Nat.coprime_mul_iff_left.trans (and_iff_right hph.symm)
    simp only [he,coprime_dilated hpr hd,Nat.coprime_mul_iff_right]
    split_ifs <;> first | rfl | tauto
  simp [hd,((hph.pow_left i).dvd_mul_left).not.mpr hd]
lemma direct_remove (i : ℕ) (hh : 0 < h) (hr : 0 < r)
    (hph : p.Coprime h) (hpr : p.Coprime r) (x t : ℝ) (n : ℕ) :
    (if n.Coprime r then Band.Vary.direct (strip D hp i Nat.one_pos Nat.one_pos) x t (h*n)
      else 0) = raw h * Band.Vary.direct (strip D hp i hh hr) (x-Real.log h) t n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [Band.Vary.direct_zero]
  rw [Band.Vary.direct,Quartic.Lattice.pulse,Band.Vary.direct,Quartic.Lattice.pulse,
    ← strip_remove D hp i hh hr hph hpr,sample_mul hh hn,mul_left_comm (raw h),ite_mul,zero_mul]
lemma raw_sq (hh : 0 < h) : conj (raw h) * raw h = (h:ℂ)⁻¹ := by
  rw [conj_mul',← ofReal_pow,Quartic.Lattice.norm_raw_sq hh,ofReal_inv,ofReal_natCast]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Scaled
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ)
def trial : Screen :=
  ⟨strip D hp i Nat.one_pos Nat.one_pos,strip D hp j Nat.one_pos Nat.one_pos,base ψ,R,x,t,u⟩
def descended (hh : 0 < h) (hr : 0 < r) : Screen :=
  ⟨strip D hp i hh hr,strip D hp j hh hr,base ψ,r*R,x-Real.log h,t,u⟩
lemma cancel_scale (hh : 0 < h) (r c m n : ℕ) :
    (((↑(r*(h*c):ℕ):ℝ)*R)^2/(↑(h*m:ℕ)*↑(h*n:ℕ):ℝ)) =
      ((c:ℝ)*(r*R))^2/(m*n:ℝ) := by
  have he : ((h:ℝ)*m)*((h:ℝ)*n) = (h:ℝ)^2 * (m*n) := by ring
  have hn : ((r:ℝ)*(h*c)*R)^2 = (h:ℝ)^2*((c:ℝ)*(r*R))^2 := by ring
  simp only [Nat.cast_mul,he,hn,mul_div_mul_left _ _ (by positivity : (h:ℝ)^2 ≠ 0)]
lemma shift_base (h n : ℕ) : (base ψ) (h*n) = ψ h * (base ψ) n := by
  simp [base,Nat.cast_mul]
lemma term_cut (hh : 0 < h) (hr : 0 < r) (hph : p.Coprime h) (hpr : p.Coprime r)
    (c : ℕ) (v : ℕ × ℕ) :
    (if v.1.Coprime r ∧ v.2.Coprime r then
      (trial D hp ψ i j R x t u).term (r*(h*c)) (double h v) else 0) =
      ψ h / (h:ℂ) * (descended D hp ψ i j R x t u hh hr).term c v := by
  simp only [Screen.term,trial,descended,product,double,Band.Vary.tinted,Mask.apply,
    shift_base,cancel_scale R hh]
  have h₁ := direct_remove D hp i hh hr hph hpr x t v.1
  have h₂ := direct_remove D hp j hh hr hph hpr x u v.2
  conv_rhs =>
    rw [div_eq_mul_inv,← raw_sq hh]
  let a := Band.Vary.direct (strip D hp i hh hr) (x-Real.log h) t v.1
  let b' := Band.Vary.direct (strip D hp j hh hr) (x-Real.log h) u v.2
  let g := (bellReal (((c:ℝ)*(r*R))^2/(v.1*v.2:ℝ)):ℂ)
  have fe : ψ h * (conj (raw h) * raw h) *
        (g * (conj a * ((base ψ) v.2 * b'))) =
      g * (conj (raw h * a) * (ψ h * (base ψ) v.2 * (raw h * b'))) := by
    rw [map_mul]
    ring
  dsimp [a,b',g] at fe
  rw [fe,← h₁,← h₂]
  split_ifs <;> first | rfl | tauto | simp_all
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Divide
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ)
lemma pin_support (hh : 0 < h) (D : Screen) (r c : ℕ) :
    Function.support (fun v : ℕ × ℕ =>
      lateral (pin r h c) v.1 v.2 * D.term (r*(h*c)) v) ⊆ Set.range (double h) := by
  intro v hv
  have hh' : h ∣ v.1 ∧ v.1 ≡ v.2 [MOD h*c] := by
    by_contra hn
    have he : ¬ (v.1.Coprime r ∧ v.2.Coprime r ∧ h ∣ v.1 ∧ v.1 ≡ v.2 [MOD h*c]) := by tauto
    exact hv (by simp [lateral,pin,he])
  have h₁ : h ∣ v.1 := hh'.1
  have h₂ : h ∣ v.2 := (hh'.2.dvd_iff (dvd_mul_right _ _)).mp h₁
  exact ⟨(v.1/h,v.2/h),Prod.ext (Nat.mul_div_cancel' h₁) (Nat.mul_div_cancel' h₂)⟩
lemma pin_scaled (hh : 0 < h) (hu : h.Coprime r) (c : ℕ) (v : ℕ × ℕ) :
    lateral (pin r h c) (double h v).1 (double h v).2 =
      if v.1=v.2 then 0 else
      if v.1 ≡ v.2 [MOD c] then
        if v.1.Coprime r ∧ v.2.Coprime r then mu r*mu h*Dual.ratio r (h*c) else 0 else 0 := by
  have hd : h*v.1 ≡ h*v.2 [MOD h*c] ↔ v.1 ≡ v.2 [MOD c] :=
    ⟨Nat.ModEq.mul_left_cancel' hh.ne',Nat.ModEq.mul_left' h⟩
  simp only [lateral,double,pin,mul_right_inj' hh.ne',Nat.coprime_mul_iff_left,hu,
    true_and,dvd_mul_right,hd]
  split_ifs <;> first | rfl | tauto
def Screen.residual (U : Screen) (c : ℕ) (v : ℕ × ℕ) : ℂ :=
  if v.1=v.2 then 0 else if v.1 ≡ v.2 [MOD c] then U.term c v else 0
def Screen.residues (U : Screen) (c : ℕ) := ∑' v, U.residual c v
lemma Screen.residue_zero (U : Screen) : U.residues 0 = 0 := by
  simp [residues,residual,term_zero]
def factor (ψ : DirichletCharacter ℂ b) (r h : ℕ) := mu r * mu h * (ψ h / (h:ℂ))
lemma divided (hh : 0 < h) (hr : 0 < r) (hph : p.Coprime h) (hpr : p.Coprime r)
    (hu : h.Coprime r) (c : ℕ) :
    (trial D hp ψ i j R x t u).against (r*(h*c)) (lateral (pin r h c)) =
      factor ψ r h * Dual.ratio r (h*c) *
        (descended D hp ψ i j R x t u hh hr).residues c := by
  rw [Screen.against,← (double_inj hh).tsum_eq (pin_support hh _ r c),
    Screen.residues,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [pin_scaled hh hu,Screen.residual]
  by_cases he : v.1=v.2
  · simp [he]
  by_cases hw : v.1 ≡ v.2 [MOD c]
  · rw [ite_eq_right he,ite_eq_left hw,ite_eq_right he,ite_eq_left hw,ite_mul,zero_mul]
    have hh' := term_cut D hp ψ i j R x t u hh hr hph hpr c v
    rw [show (if v.1.Coprime r ∧ v.2.Coprime r then mu r*mu h*Dual.ratio r (h*c) *
      (trial D hp ψ i j R x t u).term (r*(h*c)) (double h v) else 0) =
      mu r*mu h*Dual.ratio r (h*c) * (ψ h / (h:ℂ) *
      (descended D hp ψ i j R x t u hh hr).term c v) by rw [← hh',mul_ite,mul_zero]]
    unfold factor
    ring
  simp [hw]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Levels
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
def rest (B d : ℕ) := B.lcm d / d
lemma rest_dvd {B : ℕ} (hd : 0 < d) : rest B d ∣ c ↔ B ∣ d*c := by
  rw [rest,Nat.div_dvd_iff_dvd_mul (Nat.dvd_lcm_right _ _) hd,
    Nat.lcm_dvd_iff,and_iff_left (dvd_mul_right _ _)]
lemma rest_pos {B : ℕ} (hB : 0 < B) (hd : 0 < d) : 0 < rest B d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hB hd) (Nat.dvd_lcm_right _ _)) hd
lemma rest_le {B : ℕ} (hB : 0 < B) (hd : 0 < d) : rest B d ≤ B :=
  Nat.le_of_dvd hB ((rest_dvd hd).mpr (dvd_mul_left _ _))
def stride (b r h l : ℕ) := (rest ((b^2)^2) (r*h)).lcm (rest l h)
lemma stride_pos (hb : 0 < b) (hr : 0 < r) (hh : 0 < h) (hl : 0 < l) :
    0 < stride b r h l := Nat.lcm_pos
      (rest_pos (by positivity) (Nat.mul_pos hr hh)) (rest_pos hl hh)
lemma stride_le (hb : 0 < b) (hr : 0 < r) (hh : 0 < h) (hl : 0 < l) :
    stride b r h l ≤ (b^2)^2*l := by
  have hv : 0 < (b^2)^2 := by positivity
  exact (Nat.lcm_le_mul (rest_pos hv (Nat.mul_pos hr hh)) (rest_pos hl hh)).trans
    (Nat.mul_le_mul (rest_le hv (Nat.mul_pos hr hh)) (rest_le hl hh))
lemma stride_dvd (hr : 0 < r) (hh : 0 < h) :
    stride b r h l ∣ c ↔ (b^2)^2 ∣ r*(h*c) ∧ l ∣ h*c := by
  rw [stride,Nat.lcm_dvd_iff,rest_dvd (Nat.mul_pos hr hh),rest_dvd hh,Nat.mul_assoc]
lemma lower (hr : 0 < r) (hh : 0 < h) (hm : mu r ≠ 0) (hn : mu h ≠ 0)
    (hb : (b^2)^2 ∣ r*(h*c)) : b ∣ c := by
  have h₁ := Select.base_in_lower hb (dvd_mul_right _ _) hm
  rw [Nat.mul_div_cancel_left _ hr] at h₁
  have h₂ := Select.base_in_lower h₁ (dvd_mul_right _ _) hn
  rwa [Nat.mul_div_cancel_left _ hh] at h₂
lemma stride_base (hr : 0 < r) (hh : 0 < h) (hm : mu r ≠ 0) (hn : mu h ≠ 0)
    (b l : ℕ) : b ∣ stride b r h l :=
  lower hr hh hm hn ((stride_dvd hr hh).mp (dvd_refl _)).1
def eligible (p r h : ℕ) := h.Coprime r ∧ p.Coprime h ∧ p.Coprime r ∧ mu r ≠ 0 ∧ mu h ≠ 0
lemma include_exclude (hp : p.Prime) (hr : 0 < r) (hh : 0 < h) (he : eligible p r h)
    (b l c : ℕ) (z : ℂ) :
    (if allowedModulus b p (r*(h*c)) ∧ l ∣ h*c then z else 0) =
      (if stride b r h l ∣ c then z else 0) -
        (if (stride b r h l).lcm p ∣ c then z else 0) := by
  have hc : p.Coprime (r*(h*c)) ↔ ¬p ∣ c := by
    rw [Nat.coprime_mul_iff_right,and_iff_right he.2.2.1,Nat.coprime_mul_iff_right,
      and_iff_right he.2.1,hp.coprime_iff_not_dvd]
  simp only [allowedModulus,hc,Nat.lcm_dvd_iff,stride_dvd hr hh]
  split_ifs <;> first | tauto | ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Strided
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
namespace Screen
variable (D : Screen)
def along (v c : ℕ) := if v ∣ c then D.residues c else 0
def strided (v : ℕ) :=
  ∑' c, Band.Vary.delta D.first D.second D.mask v (v*D.R) D.x D.t D.u c
lemma along_eq (v c : ℕ) :
    D.along v (v*c) = Band.Vary.delta D.first D.second D.mask v (v*D.R) D.x D.t D.u c := by
  rw [along,ite_eq_left (dvd_mul_right _ _),residues,Band.Vary.delta]
  refine tsum_congr fun w => ?_
  rw [residual,Band.Vary.off,Band.Vary.kernel,term,
    Nat.cast_mul,show (v:ℝ)*c*D.R=c*(v*D.R) by ring]
lemma along_sum (hv : 0 < v) : HasSum (D.along v) (D.strided v) := by
  refine ((Quartic.Lattice.nat_inj hv).hasSum_iff (f:=D.along v) ?_).mp ?_
  · intro c hc
    exact ite_eq_right (show ¬v ∣ c from by rintro ⟨k,rfl⟩;exact hc ⟨k,rfl⟩)
  simp only [Function.comp_def,along_eq]
  exact (Band.Vary.delta_sum _ _ _ _ _ _ _ _).hasSum
lemma impossible (b : ℕ) (he : ¬eligible p r h) (c : ℕ) :
    D.inner b p r h c = 0 := by
  rw [inner,chunk]
  split
  next hq =>
    obtain ⟨hp₁,hp₂⟩ := Nat.coprime_mul_iff_right.mp hq.2
    have hph := (Nat.coprime_mul_iff_right.mp hp₂).1
    rw [against]
    refine (tsum_congr (g:=fun _ => (0:ℂ)) fun v => ?_).trans tsum_zero
    by_cases hm : mu r = 0
    · simp [lateral,pin,hm]
    by_cases hn : mu h = 0
    · simp [lateral,pin,hn]
    have h₀ : ¬ (v.1.Coprime r ∧ v.2.Coprime r ∧ h ∣ v.1 ∧ v.1 ≡ v.2 [MOD h*c]) :=
      fun hv => he ⟨Nat.Coprime.of_dvd_left hv.2.2.1 hv.1,hph,hp₁,hm,hn⟩
    simp [lateral,pin,h₀]
  rfl
def step {b : ℕ} (p r h l c : ℕ) :=
  D.along (stride b r h l) c - D.along ((stride b r h l).lcm p) c
def column {b : ℕ} (p r h l : ℕ) :=
  D.strided (stride b r h l) - D.strided ((stride b r h l).lcm p)
lemma step_sum (hp : 0 < p) (hb : 0 < b) (hr : 0 < r) (hh : 0 < h) (hl : 0 < l) :
    HasSum (D.step (b:=b) p r h l) (D.column (b:=b) p r h l) :=
  (D.along_sum (stride_pos hb hr hh hl)).sub (D.along_sum
    (Nat.lcm_pos (stride_pos hb hr hh hl) hp))
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Divisor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ)
def multiplier (r h l : ℕ) : ℂ := factor ψ r h * (mu l / (l:ℂ) / r.totient)
lemma multiplier_le (hh : 0 < h) (hr : 0 < r) (hl : 0 < l) :
    ‖multiplier ψ r h l‖ ≤ (h:ℝ)⁻¹ * (r.totient:ℝ)⁻¹ := by
  have h₀ : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h₁ := Nat.totient_pos.mpr hr
  rw [multiplier,factor,norm_mul,norm_mul,norm_mul,norm_div,norm_div,norm_div,
    norm_natCast,norm_natCast,norm_natCast]
  have hn := Select.mu_small h
  have hm := Select.mu_small r
  have hp := Select.mu_small l
  have hu := ψ.norm_le_one (h:ZMod b)
  apply le_trans (b:=(1*1*(1/(h:ℝ)))*(1/1/(r.totient:ℝ)))
  · gcongr
  simp
lemma step_eq (hp' : p.Prime) (hr : 0 < r) (hh : 0 < h) (he : eligible p r h) (c : ℕ) :
    (trial D hp ψ i j R x t u).inner b p r h c =
      ∑ l ∈ r.divisors, multiplier ψ r h l *
        (descended D hp ψ i j R x t u hh hr).step (b:=b) p r h l c := by
  rcases Nat.eq_zero_or_pos c with rfl|hc
  · simp [Screen.inner,Screen.chunk_zero,Screen.step,Screen.along,Screen.residue_zero]
  rw [Screen.inner,Screen.chunk,divided D hp ψ i j R x t u hh hr he.2.1 he.2.2.1 he.1 c,
    ratio_expand (Nat.mul_pos hh hc),Finset.mul_sum,Finset.sum_mul]
  have hh' (l : ℕ) :
      (descended D hp ψ i j R x t u hh hr).step (b:=b) p r h l c =
      if allowedModulus b p (r*(h*c)) ∧ l ∣ h*c then
        (descended D hp ψ i j R x t u hh hr).residues c else 0 :=
    (include_exclude hp' hr hh he b l c _).symm
  by_cases hq : allowedModulus b p (r*(h*c))
  · rw [ite_eq_left hq]
    refine sum_congr rfl fun l _ => ?_
    rw [hh',multiplier]
    by_cases hd : l ∣ h*c <;> simp [hq,hd]
  simp [hh',hq]
lemma columns (hp' : p.Prime) (hb : 0 < b) (hr : 0 < r) (hh : 0 < h) (he : eligible p r h) :
    HasSum ((trial D hp ψ i j R x t u).inner b p r h)
      (∑ l ∈ r.divisors, multiplier ψ r h l *
        (descended D hp ψ i j R x t u hh hr).column (b:=b) p r h l) := by
  refine (hasSum_sum (s:=r.divisors) fun l hl =>
    ((descended D hp ψ i j R x t u hh hr).step_sum hp hb hr hh (Nat.pos_of_mem_divisors hl)).mul_left
      (multiplier ψ r h l)).congr_fun ?_
  exact step_eq D hp ψ i j R x t u hp' hr hh he
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Save
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
lemma mix {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    min (a^(1+2*(1/80:ℝ))) (d^(1+2*(1/80:ℝ))) ≤ a^(1/4:ℝ) * d^(31/40:ℝ) := by
  rw [show (1+2*(1/80:ℝ)) = 1/4+31/40 by norm_num, Real.rpow_add ha, Real.rpow_add hd]
  rcases le_total a d with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le h (by norm_num)) (by positivity))
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hd.le h (by norm_num)) (by positivity))
def costScale (x R : ℝ) := Real.exp ((31/40+1/3200)*x) * R^(-(21/40):ℝ)
def saving (h r : ℕ) := (h:ℝ)^(-(1/4):ℝ) * (r:ℝ)^(-(1/4):ℝ)
def baseCost (b p : ℕ) := (((b:ℝ)^2)^2*p)^(1/4:ℝ) * (p:ℝ)^(1/80:ℝ)
lemma costScale_nn (x : ℝ) (hR : 0 < R) : 0 ≤ costScale x R := by unfold costScale; positivity
lemma baseCost_pos (hb : 0 < b) (hp : 0 < p) : 0 < baseCost b p := by unfold baseCost; positivity
set_option maxHeartbeats 600000 in
lemma save_scale (hb : 0 < b) (hp : 0 < p) (hh : 0 < h) (hr : 0 < r)
    (hv : 0 < v) (hv' : v ≤ (b^2)^2 * p * r) (hR : 0 < R) (x : ℝ) :
    ((h:ℝ)*↑(r*p:ℕ))^(1/80:ℝ) * Real.exp (1/80/40*(x-Real.log h)) *
      min (((v:ℝ)*(r*R))^(1+2*(1/80:ℝ)))
        (((v:ℝ)*(Real.exp (x-Real.log h)/((v:ℝ)*(r*R))))^(1+2*(1/80:ℝ))) ≤
      baseCost b p * costScale x R * saving h r := by
  have hb' : 0 < (b:ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := by positivity
  have hr' : 0 < (r:ℝ) := by positivity
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh'' := zero_lt_one.trans_le hh'
  have hv₁ : 0 < (v:ℝ) := by positivity
  rw [show (v:ℝ)*(Real.exp (x-Real.log h)/((v:ℝ)*(r*R))) =
    Real.exp (x-Real.log h)/(r*R) by field_simp]
  refine (mul_le_mul_of_nonneg_left (mix (by positivity) (by positivity))
      (by positivity)).trans ?_
  have hv₂ : (v:ℝ) ≤ ((b:ℝ)^2)^2*p*r := by exact_mod_cast hv'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hv₂
      (show 0 ≤ (r:ℝ)*R by positivity)) (by norm_num : (0:ℝ) ≤ 1/4))
    (by positivity)) (by positivity)).trans ?_
  rw [baseCost,costScale,saving,Nat.cast_mul]
  simp only [Real.rpow_def_of_pos (by positivity : 0 < (h:ℝ)*(r*p)),
    Real.rpow_def_of_pos (by positivity : 0 < ((b:ℝ)^2)^2*p*r*(r*R)),
    Real.rpow_def_of_pos (by positivity : 0 < Real.exp (x-Real.log h)/(r*R)),
    Real.rpow_def_of_pos (by positivity : 0 < ((b:ℝ)^2)^2*p),
    Real.rpow_def_of_pos hp',Real.rpow_def_of_pos hr',Real.rpow_def_of_pos hh'',
    Real.rpow_def_of_pos hR,← Real.exp_add,Real.exp_le_exp]
  simp only [Real.log_div (Real.exp_pos _).ne' (by positivity : (r:ℝ)*R ≠ 0),
    Real.log_mul (by positivity : ((b:ℝ)^2)^2*p*r ≠ 0) (by positivity : (r:ℝ)*R ≠ 0),
    Real.log_mul (by positivity : ((b:ℝ)^2)^2*p ≠ 0) hr'.ne',
    Real.log_mul hh''.ne' (by positivity : (r:ℝ)*p ≠ 0),
    Real.log_mul hr'.ne' hp'.ne',Real.log_mul hr'.ne' hR.ne',Real.log_exp]
  linarith only [Real.log_nonneg hh',Real.log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ r)]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Budget
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
def envelope (x R t u : ℝ) := costScale x R * pairHeight t u
lemma envelope_nn (x t u : ℝ) (hR : 0 < R) : 0 ≤ envelope x R t u :=
  mul_nonneg (costScale_nn x hR) (Band.pairHeight_pos _ _).le
def StrideBound (p b : ℕ) (A : ℝ) : Prop :=
  ∀ (hp : 0 < p) (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ), 0 < R →
    ∀ {r h v : ℕ} (hh : 0 < h) (hr : 0 < r), 0 < v → b ∣ v → v ≤ (b^2)^2*p*r →
      ‖(descended D hp ψ i j R x t u hh hr).strided v‖ ≤
        A * envelope x R t u * saving h r
lemma stride_bound (hb : 0 < b) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ StrideBound D p b A := by
  obtain ⟨C,hC,h⟩ := Band.Vary.uniform D (by norm_num : 0 < (1/80:ℝ)) (by norm_num)
  refine ⟨C * baseCost b p, mul_pos hC (baseCost_pos hb hp),?_⟩
  intro hp' ψ i j R x t u hR r h₁ v hh hr hv hd hv'
  have ha := h hh (Nat.mul_pos hr hp) (pow_pos hp i) (pow_pos hp j)
    (base ψ) hv ((Select.base_mod ψ).mult hd) (x-Real.log h₁) t u (v*(r*R)) (by positivity)
  refine ha.trans ?_
  have ht := Band.pairHeight_pos t u
  have hs := mul_le_mul_of_nonneg_left (save_scale hb hp hh hr hv hv' hR x)
    (by positivity : 0 ≤ C*pairHeight t u)
  unfold envelope
  exact (le_of_eq (by ring)).trans (hs.trans_eq (by ring))
lemma StrideBound.column (ha : StrideBound D p b A) (hb : 0 < b)
    (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ) (hR : 0 < R)
    (hh : 0 < h) (hr : 0 < r) (he : eligible p r h) (hl : l ∈ r.divisors) :
    ‖(descended D hp ψ i j R x t u hh hr).column (b:=b) p r h l‖ ≤
      2 * A * envelope x R t u * saving h r := by
  let v := stride b r h l
  have hl' := Nat.pos_of_mem_divisors hl
  have hl'' := Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hl)
  have hv := stride_pos hb hr hh hl'
  have hd := stride_base hr hh he.2.2.2.1 he.2.2.2.2 b l
  have h₁ : v.lcm p ≤ (b^2)^2*p*r :=
    (Nat.lcm_le_mul hv hp).trans ((Nat.mul_le_mul_right p
      ((stride_le hb hr hh hl').trans (Nat.mul_le_mul_left _ hl''))).trans_eq
      (by rw [mul_right_comm]))
  have h₂ : v ≤ (b^2)^2*p*r :=
    (Nat.le_of_dvd (Nat.lcm_pos hv hp) (Nat.dvd_lcm_left _ _)).trans h₁
  rw [Screen.column]
  refine (norm_sub_le _ _).trans ((add_le_add
    (ha hp ψ i j R x t u hR hh hr hv hd h₂)
    (ha hp ψ i j R x t u hR hh hr (Nat.lcm_pos hv hp)
      (dvd_trans hd (Nat.dvd_lcm_left _ _)) h₁)).trans_eq ?_)
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ)
lemma tax (hr : 0 < r) (hc : tauD r ≤ C*(r:ℝ)^(1/16:ℝ)) :
    (r.divisors.card:ℝ) * (r.totient:ℝ)⁻¹ * (r:ℝ)^(-(1/4):ℝ) ≤
      C^2 * Band.decay (1/8) r := by
  have hh := Nat.totient_pos.mpr hr
  have ht := totient_weight r hr
  have hk : (r.totient:ℝ)⁻¹ ≤ tauD r / r := by
    rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm (r.totient:ℝ)]
    exact ht
  have h₁ : (r.divisors.card:ℝ) * (r.totient:ℝ)⁻¹ ≤ (C*(r:ℝ)^(1/16:ℝ))^2 / r := by
    change tauD r * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hk (tauD_nn _)).trans ?_
    rw [← mul_div_assoc,← sq]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tauD_nn _) hc 2) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_
  have hp : 0 < (r:ℝ) := by positivity
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,div_eq_mul_inv,← Real.rpow_neg_one,
    mul_assoc (C^2),mul_assoc (C^2),← Real.rpow_add hp,← Real.rpow_add hp,Band.decay]
  norm_num
lemma both_fees (hr : 0 < r) (hh : 0 < h) (hc : tauD r ≤ C*(r:ℝ)^(1/16:ℝ))
    (hA : 0 ≤ A) (hR : 0 < R) (x t u : ℝ) :
    (r.divisors.card:ℝ) * ((h:ℝ)⁻¹ * (r.totient:ℝ)⁻¹ *
      (2 * A * envelope x R t u * saving h r)) ≤
      2*A*C^2 * envelope x R t u * Band.decay (1/8) r * Band.decay (1/4) h := by
  have hs := envelope_nn x t u hR
  have hh' : (h:ℝ)⁻¹ * (h:ℝ)^(-(1/4):ℝ) = Band.decay (1/4) h := by
    rw [← Real.rpow_neg_one,← Real.rpow_add (by positivity : 0 < (h:ℝ)),Band.decay,sub_eq_add_neg]
  have h₁ := mul_le_mul_of_nonneg_left (tax hr hc) (by positivity :
    0 ≤ 2*A*envelope x R t u*((h:ℝ)⁻¹ * (h:ℝ)^(-(1/4):ℝ)))
  unfold saving
  rw [← hh']
  exact (le_of_eq (by ring)).trans (h₁.trans_eq (by ring))
lemma inner_bound (hp' : p.Prime) (hA : 0 ≤ A) (ha : StrideBound D p b A) (hb : 0 < b)
    (hR : 0 < R) (hc : ∀ n : ℕ, tauD n ≤ C*(n:ℝ)^(1/16:ℝ)) (r h : ℕ) :
    ‖∑' c, (trial D hp ψ i j R x t u).inner b p r h c‖ ≤
      2*A*C^2 * envelope x R t u * Band.decay (1/8) r * Band.decay (1/4) h := by
  have hn := envelope_nn x t u hR
  have ho := Band.decay_nn (1/8) r
  have hv := Band.decay_nn (1/4) h
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · simp only [Screen.inner,zero_mul,Screen.chunk_zero,tsum_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) ho) hv
  rcases Nat.eq_zero_or_pos h with rfl|hh
  · simp only [Screen.inner,zero_mul,mul_zero,Screen.chunk_zero,tsum_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) ho) hv
  by_cases he : eligible p r h
  · rw [(columns D hp ψ i j R x t u hp' hb hr hh he).tsum_eq]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (both_fees R hr hh (hc r) hA hR x t u)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun l hl => ?_
    rw [norm_mul]
    exact mul_le_mul (multiplier_le ψ hh hr (Nat.pos_of_mem_divisors hl))
      (ha.column D hp hb ψ i j R x t u hR hh hr he hl) (norm_nonneg _) (by positivity)
  simp only [Screen.impossible _ _ he,tsum_zero,norm_zero]
  exact mul_nonneg (mul_nonneg (by positivity) ho) hv
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Raw
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Quartic.Lattice (Packet spread)
variable (D : Datum) (hp : 0 < p)
lemma sum_major {F : ℕ → ℂ} {H : ℕ → ℝ} (hs : Summable H)
    (hf : ∀ n, ‖F n‖ ≤ H n) : ‖∑' n, F n‖ ≤ ∑' n, H n := by
  have h := Summable.of_norm_bounded hs hf
  exact (norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum hf hs)
lemma grid_major {F : ℕ → ℕ → ℂ}
    (hf : ∀ r h, ‖F r h‖ ≤ A * Band.decay (1/8) r * Band.decay (1/4) h) :
    ‖∑' r, ∑' h, F r h‖ ≤ A * Band.decayCost (1/8) * Band.decayCost (1/4) := by
  have h₁ := Band.decay_sum (by norm_num : (0:ℝ) < 1/8)
  have h₂ := Band.decay_sum (by norm_num : (0:ℝ) < 1/4)
  have h (r : ℕ) := sum_major (F:=F r)
    (h₂.mul_left (A * Band.decay (1/8) r)) (hf r)
  simp only [tsum_mul_left] at h
  unfold Band.decayCost
  have hu := sum_major (F:=fun r => ∑' j, F r j)
    ((h₁.mul_left A).mul_right (∑' j, Band.decay (1/4) j)) h
  simpa only [tsum_mul_right,tsum_mul_left] using hu
theorem raw_bound (hp' : p.Prime) (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ψ : DirichletCharacter ℂ b) (i j : ℕ) (R x t u : ℝ),
      0 < R → ‖∑' q, (trial D hp'.pos ψ i j R x t u).raw b p q‖ ≤
        B * envelope x R t u := by
  obtain ⟨A,hA,ha⟩ := stride_bound D hb hp'.pos
  obtain ⟨C,hC,hc⟩ := div_price (by norm_num : (0:ℝ) < 1/16)
  have h₁ := Band.decayCost_nn (1/8)
  have h₂ := Band.decayCost_nn (1/4)
  refine ⟨2*A*C^2*Band.decayCost (1/8)*Band.decayCost (1/4),by positivity,?_⟩
  intro ψ i j R x t u hR
  rw [((trial D hp'.pos ψ i j R x t u).grid b p).tsum_eq]
  refine (grid_major (A:=2*A*C^2*envelope x R t u)
    (F:=fun r h => ∑' c, (trial D hp'.pos ψ i j R x t u).inner b p r h c)
    (inner_bound D hp'.pos ψ i j R x t u hp' hA.le ha hb hR hc)).trans_eq ?_
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
def bell (z : ℝ) := bellReal (Real.exp (2*z))
lemma bell_pos (z : ℝ) : 0 < bell z := by unfold bell bellReal;positivity
lemma bell_cont : Continuous bell := by unfold bell bellReal; fun_prop
lemma bell_le (z : ℝ) : bell z ≤ Outer.cost * Real.exp (-4*|z|) := by
  rcases le_total z 0 with h|h
  · have hc := Outer.cost_one
    rw [bell,bellReal,abs_of_nonpos h,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    have ht : Real.exp (2 * -Real.exp (2*z)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.exp_pos (2*z);linarith)
    rw [show 2*(2*z) = -4*(-z) by ring,mul_comm]
    exact mul_le_mul_of_nonneg_right (ht.trans hc) (by positivity)
  have hb := (Outer.strip_bound (by norm_num : (-10:ℝ) ≤ -2) (by norm_num)).bound
    (z:ℂ) (by simp)
  rw [ofReal_re] at hb
  have he : bell z = ‖Outer.envelope (-2) z‖ * Real.exp (-4*z) := by
    have hu := congrArg norm (Outer.envelope_real (-2) z)
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (Band.bellReal_nn _),norm_mul,norm_exp] at hu
    simpa only [bell,← ofReal_neg,← ofReal_ofNat,← ofReal_mul,ofReal_re,
      show (2:ℝ)* -2*z = -4*z by ring] using hu
  rw [he,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_of_le_one_right Outer.cost_pos.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg z))))) (Real.exp_pos _).le
def W (s : ℝ) := ∫ z : ℝ, bell z * bell (s+z)
def maxWeight := 2 * Outer.cost^2
lemma maxWeight_pos : 0 < maxWeight := by have := Outer.cost_pos;unfold maxWeight; positivity
lemma W_bound_aux (s z : ℝ) : bell z * bell (s+z) ≤
    (Outer.cost^2 * Real.exp (-3*|s|)) * tail z := by
  have hc := Outer.cost_pos
  refine (mul_le_mul (bell_le z) (bell_le (s+z)) (bell_pos _).le (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← sq,← Real.exp_add,mul_assoc,tail,← Real.exp_add]
  have h : |s| ≤ |s+z| + |z| := by simpa using abs_sub (s+z) z
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [abs_nonneg (s+z)])) (sq_nonneg _)
lemma W_integrable (s : ℝ) : Integrable (fun z => bell z * bell (s+z)) := by
  have hc : Continuous (fun z => bell z * bell (s+z)) :=
    bell_cont.mul (bell_cont.comp (continuous_const.add continuous_id))
  refine (Band.tail_int.const_mul (Outer.cost^2 * Real.exp (-3*|s|))).mono'
    hc.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_pos (bell_pos _) (bell_pos _)).le]
  exact W_bound_aux s z
lemma W_nn (s : ℝ) : 0 ≤ W s :=
  integral_nonneg fun z => mul_nonneg (bell_pos _).le (bell_pos _).le
lemma W_bound (s : ℝ) : W s ≤ maxWeight * Real.exp (-3*|s|) := by
  refine (integral_mono (W_integrable s)
    (Band.tail_int.const_mul (Outer.cost^2 * Real.exp (-3*|s|))) (W_bound_aux s)).trans_eq ?_
  rw [integral_const_mul,Band.tail_full,maxWeight]
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
lemma W_pos (s : ℝ) : 0 < W s := by
  have hc : Continuous (fun z => bell z * bell (s+z)) :=
    bell_cont.mul (bell_cont.comp (continuous_const.add continuous_id))
  exact integral_pos_of_integrable_nonneg_ne_zero hc (W_integrable s)
    (fun _ => mul_nonneg (bell_pos _).le (bell_pos _).le)
    (mul_pos (bell_pos 0) (bell_pos (s+0))).ne'
lemma W_cont : Continuous W := by
  unfold W
  refine continuous_of_dominated (bound:=fun z => Outer.cost^2 * tail z) ?_ ?_
    (Band.tail_int.const_mul (Outer.cost^2)) ?_
  · exact fun v => (W_integrable v).aestronglyMeasurable
  · refine fun s => .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (mul_pos (bell_pos _) (bell_pos _)).le]
    exact (W_bound_aux s z).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg s]))) (Band.tail_nn _))
  exact .of_forall fun z => continuous_const.mul (bell_cont.comp (continuous_id.add continuous_const))
theorem W_lower (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, |s| ≤ K → c ≤ W s := by
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (neg_le_self hK)) W_cont.continuousOn
  exact ⟨W u,W_pos u,fun s hs => hu (abs_le.mp hs)⟩
def wtq (T : ℝ) (q : ℕ) := if q=0 then 0 else W (Real.log q - T)
lemma wtq_nonneg (T : ℝ) (q : ℕ) : 0 ≤ wtq T q := by
  rw [wtq]; split
  · exact le_rfl
  exact W_nn _
lemma wtq_bound (T : ℝ) (q : ℕ) :
    wtq T q ≤ maxWeight * Real.exp (3*T) * ((q:ℝ)^3)⁻¹ := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · simp [wtq]
  have hp : 0 < (q:ℝ) := by positivity
  rw [wtq,ite_eq_right hq.ne']
  refine (W_bound _).trans ?_
  conv_rhs => rhs;arg 1;lhs;rw [← Real.exp_log hp]
  rw [← Real.exp_nat_mul,← Real.exp_neg,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ maxWeight_pos.le
  rw [Real.exp_le_exp]
  push_cast
  linarith [le_abs_self (Real.log q-T)]
lemma wtq_sum (T : ℝ) : Summable (wtq T) :=
  Summable.of_nonneg_of_le (wtq_nonneg T) (wtq_bound T)
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).mul_left _)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Off
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
namespace Screen
variable (D : Screen) (b p : ℕ)
abbrev Index := ℕ × (ℕ × ℕ)
def gate (k : Index) :=
  if k.1 = 0 then 0 else
    if allowedModulus b p k.1 then lateral (orth k.1) k.2.1 k.2.2 else 0
lemma gate_le (k : Index) : ‖gate b p k‖ ≤ 1 := by
  rw [gate]
  split
  · simp
  next h =>
    split
    · exact lateral_small (orth_bound (Nat.pos_of_ne_zero h)) _ _
    simp
def block (v : ℕ × ℕ) :=
  product (Band.Vary.direct D.first D.x D.t)
    (Band.Vary.tinted D.second D.mask D.x D.u) v
lemma block_sum : Summable D.block :=
  product_sum (Band.Vary.direct_sum _ _ _) (Band.Vary.tinted_sum _ _ _ _)
def offTerm (T : ℝ) (k : Index) :=
  (wtq T k.1:ℂ) * (gate b p k * D.block k.2)
lemma offTerm_sum (T : ℝ) : Summable (D.offTerm b p T) := by
  refine Summable.of_norm_bounded ((wtq_sum T).mul_of_nonneg D.block_sum.norm
    (wtq_nonneg T) (fun _ => norm_nonneg _)) fun k => ?_
  rw [offTerm,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (wtq_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (gate_le _ _ _)) (wtq_nonneg _ _)
def narrow (k : Index) := gate b p k * D.term k.1 k.2
lemma narrow_sum : Summable (D.narrow b p) := by
  have hc : Summable (fun q : ℕ => 6/D.R^2/(q:ℝ)^2) := by
    simp only [div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  refine Summable.of_norm_bounded (hc.mul_of_nonneg D.normWeight_sum
    (fun _ => by dsimp; positivity) D.normWeight_nonneg) fun k => ?_
  rw [narrow,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gate_le _ _ _)).trans (D.term_norm _ _)
lemma narrow_eq : ∑' k, D.narrow b p k = ∑' q, D.raw b p q := by
  rw [(D.narrow_sum b p).tsum_prod]
  apply tsum_congr
  intro q
  by_cases hq : q=0
  · simp [hq,narrow,gate,raw,chunk_zero]
  by_cases ha : allowedModulus b p q
  · simp [narrow,raw,chunk,against,gate,hq,ha]
  simp [narrow,raw,chunk,gate,hq,ha]
def move (R a v : ℝ) : Screen :=
  ⟨D.first,D.second,D.mask,R,D.x-a,D.t-π*v,D.u+π*v⟩
lemma move_norm (R a v : ℝ) (k : Index) :
    ‖(D.move R a v).narrow b p k‖ = ‖(D.move R a 0).narrow b p k‖ := by
  simp only [narrow,term,move,norm_mul,product,norm_conj,Band.Vary.tinted,Mask.apply,
    Band.Vary.direct_eq,Band.phase_norm]
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
namespace Screen
variable (D : Screen) (b p : ℕ)
def center (k : Index) := ((D.x - Real.log k.2.1) + (D.x - Real.log k.2.2))/2
def massAt (T : ℝ) (k : Index) (z : ℝ) :=
  bell (z+D.center k) * bell ((Real.log k.1-T)+(z+D.center k))
def combined (T : ℝ) (k : Index) (z : ℝ) :=
  (D.massAt T k z:ℂ) * (gate b p k * D.block k.2)
lemma massAt_int (T : ℝ) (k : Index) : Integrable (D.massAt T k) :=
  (W_integrable (Real.log k.1-T)).comp_add_right _
lemma massAt_val (T : ℝ) (k : Index) :
    (∫ z : ℝ, D.massAt T k z) = W (Real.log k.1-T) :=
  integral_add_right_eq_self (fun y => bell y * bell ((Real.log k.1-T)+y)) _
lemma combined_int (T : ℝ) (k : Index) : Integrable (D.combined b p T k) :=
  (D.massAt_int T k).ofReal.mul_const _
lemma combined_val (T : ℝ) (k : Index) :
    (∫ z : ℝ, D.combined b p T k z) = D.offTerm b p T k := by
  unfold combined
  rw [integral_mul_const,integral_complex_ofReal,massAt_val,offTerm]
  by_cases hq : k.1=0
  · simp [gate,hq]
  rw [wtq,ite_eq_right hq]
lemma combined_abs (T : ℝ) (k : Index) :
    (∫ z : ℝ, ‖D.combined b p T k z‖) = ‖D.offTerm b p T k‖ := by
  have hn (z : ℝ) : 0 ≤ D.massAt T k z := mul_nonneg (bell_pos _).le (bell_pos _).le
  simp only [combined,norm_mul,Complex.norm_of_nonneg (hn _),integral_mul_const,massAt_val,
    offTerm,Complex.norm_of_nonneg (wtq_nonneg _ _)]
  by_cases hq : k.1=0
  · simp [gate,hq]
  rw [wtq,ite_eq_right hq]
lemma combined_total (T : ℝ) :
    ∑' k, D.offTerm b p T k = ∫ z : ℝ, ∑' k, D.combined b p T k z := by
  have hs : Summable fun k => ∫ z : ℝ, ‖D.combined b p T k z‖ := by
    simp_rw [combined_abs]
    exact (D.offTerm_sum b p T).norm
  simpa only [combined_val] using
    integral_tsum_of_summable_integral_norm (D.combined_int b p T) hs
def pivot (T x z : ℝ) := Real.exp x / Real.exp (T-z)
lemma pivot_pos (T x z : ℝ) : 0 < pivot T x z := div_pos (Real.exp_pos _) (Real.exp_pos _)
lemma massAt_eq {k : Index} (hq : 0 < k.1) (hm : 0 < k.2.1) (hn : 0 < k.2.2) (T z : ℝ) :
    (D.massAt T k z:ℂ) =
      (bellReal (Real.exp (2*Outer.shifted (Real.exp z) k.2 D.x)):ℂ) *
      bellReal (((k.1:ℝ)*pivot T D.x z)^2/(k.2.1*k.2.2:ℝ)) := by
  rw [massAt,bell,bell,ofReal_mul,← Outer.position hq hm hn (Real.exp_pos (T-z)) (by rfl)]
  simp only [Outer.shifted,Real.log_exp,Real.log_div (by positivity : (k.1:ℝ) ≠ 0)
    (Real.exp_pos _).ne',center]
  rw [show ∀ w : ℝ, Real.log k.1 - T + (z+w) = Real.log k.1 - (T-z) + w from fun _ => by ring]
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Modes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
namespace Screen
variable (D : Screen) (b p : ℕ)
def mode (T z a : ℝ) (k : Index) (v : ℝ) :=
  Outer.transfer a D.t D.u v * Outer.mult a (Real.exp z) v *
    (D.move (pivot T D.x z) a v).narrow b p k
lemma mode_eq (T z a : ℝ) (k : Index) (v : ℝ) :
    D.mode b p T z a k v = Outer.weight a (Real.exp z) k.2 D.x v *
      ((bellReal (((k.1:ℝ)*pivot T D.x z)^2/(k.2.1*k.2.2:ℝ)):ℂ) *
        (gate b p k * D.block k.2)) := by
  simp only [mode,move,narrow,term,block]
  rw [mul_left_comm (Outer.weight _ _ _ _ _),mul_left_comm (Outer.weight _ _ _ _ _),
    Band.Vary.product_translate]
  ring
lemma mode_int (ha : -10 ≤ a) (ha' : a ≤ 1) (T z : ℝ) (k : Index) :
    Integrable (D.mode b p T z a k) := by
  change Integrable (fun v => D.mode b p T z a k v)
  simp_rw [mode_eq]
  exact (Outer.weight_int ha ha' _ _ _).mul_const _
lemma mode_value (ha : -10 ≤ a) (ha' : a ≤ 1) (T z : ℝ) (k : Index) :
    (∫ v : ℝ, D.mode b p T z a k v) = D.combined b p T k z := by
  simp_rw [mode_eq]
  rw [integral_mul_const,Outer.weight_inv ha ha',combined]
  by_cases hq : k.1=0
  · simp [gate,hq]
  rcases Nat.eq_zero_or_pos k.2.1 with he|hm
  · simp [block,product,he,Band.Vary.direct_zero]
  rcases Nat.eq_zero_or_pos k.2.2 with he|hn
  · simp [block,product,he,Band.Vary.tinted,Mask.apply,Band.Vary.direct_zero]
  rw [massAt_eq D (Nat.pos_of_ne_zero hq) hm hn,mul_assoc]
lemma mode_series (T z a : ℝ) : Summable (fun k => ∫ v : ℝ, ‖D.mode b p T z a k v‖) := by
  have he (k : Index) (v : ℝ) :
      ‖D.mode b p T z a k v‖ =
      ‖Outer.transfer a D.t D.u v * Outer.mult a (Real.exp z) v‖ *
        ‖(D.move (pivot T D.x z) a 0).narrow b p k‖ := by
    rw [mode,norm_mul,move_norm]
  simp_rw [he,integral_mul_const]
  exact ((D.move (pivot T D.x z) a 0).narrow_sum b p).norm.mul_left _
lemma mode_total (ha : -10 ≤ a) (ha' : a ≤ 1) (T z : ℝ) :
    ∑' k, D.combined b p T k z = ∫ v : ℝ, Outer.transfer a D.t D.u v *
      Outer.mult a (Real.exp z) v *
        ∑' q, (D.move (pivot T D.x z) a v).raw b p q := by
  have hs := integral_tsum_of_summable_integral_norm (D.mode_int b p ha ha' T z)
    (D.mode_series b p T z a)
  simp only [mode_value _ _ _ ha ha'] at hs
  rw [hs]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [mode,tsum_mul_left,narrow_eq]
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Tariff
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
def baseLine (T x : ℝ) := Real.exp ((1/4+1/3200)*x+21/40*T)
def leanSide (z : ℝ) := if z < 0 then (1:ℝ) else 0
lemma lean_mem (z : ℝ) : -10 ≤ leanSide z ∧ leanSide z ≤ 1 := by
  unfold leanSide
  split <;> norm_num
lemma tilt (T x z : ℝ) :
    Real.exp (leanSide z ^ 2) * Real.exp (2*leanSide z*z) *
      costScale (x-leanSide z) (Screen.pivot T x z) ≤
        Real.exp 1 * baseLine T x * tail (1/2*z) := by
  rw [costScale,Real.rpow_def_of_pos (Screen.pivot_pos _ _ _),Screen.pivot,
    Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,baseLine,
    tail,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  simp only [← Real.exp_add,Real.exp_le_exp,leanSide]
  split
  next h => rw [abs_of_neg h]; linarith
  next h => rw [abs_of_nonneg (le_of_not_gt h)];linarith
lemma pair_wave (v : ℝ) :
    pairHeight (0-π*v) (0+π*v) ≤ 1024 * Band.height v ^ 3 := by
  have h : Band.height (π*v) ≤ 4 * Band.height v := by
    rw [Band.height,Band.height,abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_lt_four,abs_nonneg v]
  have hh := pow_le_pow_left₀ (Band.height_pos _).le h 3
  rw [pairHeight,zero_sub,zero_add,show Band.height (-(π*v))=Band.height (π*v) by
    simp [Band.height],mul_pow]
  linarith
def stream (A T x z : ℝ) :=
  (2*Outer.cost)*A*1024*Real.exp 1*baseLine T x * tail (1/2*z)
lemma stream_bound (hA : 0 ≤ A) (T x z v : ℝ) {w : ℂ} (hw : ‖w‖ ≤
    A * envelope (x-leanSide z) (Screen.pivot T x z) (0-π*v) (0+π*v)) :
    ‖Outer.transfer (leanSide z) 0 0 v * Outer.mult (leanSide z) (Real.exp z) v * w‖ ≤
      stream A T x z * Outer.expense 3 v := by
  have ht := (Outer.strip_bound (lean_mem z).1 (lean_mem z).2).spec_bound v
  have hn := Band.tail_nn v
  have hm := Outer.cost_pos
  have hc := costScale_nn (x-leanSide z) (Screen.pivot_pos T x z)
  rw [norm_mul,norm_mul,Outer.transfer_norm,Outer.mult_norm,Real.log_exp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity))
    (hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair_wave v) hc) hA))
    (norm_nonneg _) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_left (tilt T x z) (by
    have := Band.height_pos v
    positivity : 0 ≤ (2*Outer.cost)*A*1024*tail v*Band.height v^3)
  unfold stream Outer.expense
  exact (le_of_eq (by ring)).trans (he.trans_eq (by ring))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Detached.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
def penalty (A : ℝ) := (2*Outer.cost)*A*1024*Real.exp 1*Outer.tariff 3 *
  ∫ z : ℝ, tail (1/2*z)
lemma penalty_nn (hA : 0 ≤ A) : 0 ≤ penalty A := by
  have ht := Outer.tariff_nn 3
  have hc := Outer.cost_pos
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => Band.tail_nn _)
lemma complete {F : ℝ → ℂ} (hF : ∀ z, ‖F z‖ ≤ stream A T x z * Outer.tariff 3) :
    ‖∫ z : ℝ, F z‖ ≤ penalty A * baseLine T x := by
  have hi := (Band.tail_int.comp_mul_left' (by norm_num : (1/2:ℝ) ≠ 0)).const_mul
    ((2*Outer.cost)*A*1024*Real.exp 1*baseLine T x)
  refine (norm_integral_le_of_norm_le (hi.mul_const (Outer.tariff 3))
    (.of_forall hF)).trans_eq ?_
  rw [integral_mul_const,integral_const_mul,penalty]
  ring
theorem separated (D : Datum) (hp : p.Prime) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : DirichletCharacter ℂ b) (i j : ℕ) (T x : ℝ),
      ‖∑' k, (trial D hp.pos ψ i j 1 x 0 0).offTerm b p T k‖ ≤ C * baseLine T x := by
  obtain ⟨A,hA,ha⟩ := raw_bound D hp hb
  refine ⟨penalty A,penalty_nn hA,fun ψ i j T x => ?_⟩
  rw [Screen.combined_total]
  refine complete fun z => ?_
  rw [Screen.mode_total _ _ _ (lean_mem z).1 (lean_mem z).2]
  refine Outer.integral_bound (k:=3) fun v => ?_
  exact stream_bound hA T x z v
    (ha ψ i j (Screen.pivot T x z) (x-leanSide z) (0-π*v) (0+π*v)
      (Screen.pivot_pos _ _ _))
lemma baseLine_small (hT : 0 ≤ T) (hx : x ≤ (8/5)*T) :
    baseLine T x ≤ Real.exp T * Real.exp (-(1/16)*T) := by
  rw [baseLine,← Real.exp_add,Real.exp_le_exp]
  linarith
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Charge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
def share (q : ℕ) := ((primitive q).card:ℝ)/q.totient
lemma share_nn (q : ℕ) : 0 ≤ share q := by unfold share; positivity
lemma share_le (q : ℕ) : share q ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · simp [share]
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [share,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq),one_mul]
  apply Nat.cast_le.mpr
  apply (card_le_univ _).trans
  rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
lemma unit_at (χ : DirichletCharacter ℂ q) (hn : n.Coprime q) :
    ‖χ n‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hn).unit
lemma conj_at (χ : DirichletCharacter ℂ q) (hn : n.Coprime q) :
    conj (χ n) * χ n = 1 := by
  rw [conj_mul',unit_at χ hn]
  norm_num
lemma orth_same (q n : ℕ) :
    orth q n n = if n.Coprime q then (share q:ℂ) else 0 := by
  by_cases hn : n.Coprime q
  · have h (χ : DirichletCharacter ℂ q) : conj (χ n)*χ n = 1 := conj_at χ hn
    rw [orth,ite_eq_left hn,share]
    simp only [h,sum_const,nsmul_eq_mul,mul_one,ofReal_div,ofReal_natCast]
  have h (χ : DirichletCharacter ℂ q) : χ n = 0 :=
    MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hn)
  simp [orth,hn,h]
def taxQ (b p : ℕ) (T : ℝ) (q : ℕ) :=
  if allowedModulus b p q then wtq T q else 0
lemma taxQ_zero (b p : ℕ) (T : ℝ) : taxQ b p T 0 = 0 := by simp [taxQ,wtq]
lemma taxQ_nonneg (b p : ℕ) (T : ℝ) (q : ℕ) : 0 ≤ taxQ b p T q := by
  rw [taxQ]; split
  · exact wtq_nonneg _ _
  exact le_rfl
lemma taxQ_le (b p : ℕ) (T : ℝ) (q : ℕ) : taxQ b p T q ≤ wtq T q := by
  rw [taxQ]; split
  · exact le_rfl
  exact wtq_nonneg _ _
lemma taxQ_sum (b p : ℕ) (T : ℝ) : Summable (taxQ b p T) :=
  Summable.of_nonneg_of_le (taxQ_nonneg b p T) (taxQ_le b p T) (wtq_sum T)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
namespace Screen
variable (D : Screen)
def twistedPair (q : ℕ) :=
  (∑ χ ∈ primitive q,
    conj (spectrum q χ (Band.Vary.direct D.first D.x D.t)) *
      spectrum q χ (Band.Vary.tinted D.second D.mask D.x D.u)) / (q.totient:ℂ)
def aligned (q : ℕ) (v : ℕ × ℕ) := orth q v.1 v.2 * D.block v
lemma twistedPair_eq (q : ℕ) : D.twistedPair q = ∑' v, D.aligned q v := by
  let f := Band.Vary.direct D.first D.x D.t
  let g := Band.Vary.tinted D.second D.mask D.x D.u
  have hf : Summable f := Band.Vary.direct_sum _ _ _
  have hg : Summable g := Band.Vary.tinted_sum _ _ _ _
  let u := fun χ : DirichletCharacter ℂ q =>
    product (fun n : ℕ => χ n*f n) (fun n : ℕ => χ n*g n)
  have h (χ : DirichletCharacter ℂ q) :
      conj (spectrum q χ f)*spectrum q χ g = ∑' v, u χ v :=
    (product_tsum (marked_sum χ hf) (marked_sum χ hg)).symm
  have hs (χ) (v : ℕ × ℕ) :
      u χ v = conj (χ (v.1:ZMod q)) * χ (v.2:ZMod q) * D.block v := by
    simp only [u,product,map_mul,block,f,g]
    ring
  change (∑ χ ∈ primitive q, conj (spectrum q χ f)*spectrum q χ g)/(q.totient:ℂ) = _
  simp_rw [h]
  rw [← Summable.tsum_finsetSum (f:=u)
    (fun χ _ => product_sum (marked_sum χ hf) (marked_sum χ hg)),div_eq_mul_inv,← tsum_mul_right]
  refine tsum_congr (fun v => ?_)
  simp only [hs,← sum_mul,aligned,orth]
  ring
lemma aligned_sum (hq : 0 < q) : Summable (D.aligned q) := by
  refine Summable.of_norm_bounded D.block_sum.norm fun v => ?_
  rw [aligned,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (orth_bound hq _ _)
def diagonal (q : ℕ) (n : ℕ) := if n.Coprime q then D.block (n,n) else 0
lemma diagonal_sum (q : ℕ) : Summable (D.diagonal q) := by
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun i j h => congrArg Prod.fst h
  apply Summable.of_norm_bounded (D.block_sum.comp_injective hi).norm
  intro n
  rw [diagonal]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _
def bar (q : ℕ) (v : ℕ × ℕ) :=
  if v.1=v.2 then D.aligned q v else 0
lemma bar_sum (hq : 0 < q) : Summable (D.bar q) := by
  refine Summable.of_norm_bounded (D.aligned_sum hq).norm fun v => ?_
  rw [bar];split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _
lemma bar_total (q : ℕ) :
    ∑' v, D.bar q v = share q * ∑' n, D.diagonal q n := by
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun i j h => congrArg Prod.fst h
  have hs : Function.support (D.bar q) ⊆ Set.range (fun n : ℕ => (n,n)) := by
    rintro ⟨i,j⟩ h
    by_cases he : i=j
    · subst j;exact ⟨i,rfl⟩
    exact (h (ite_eq_right he)).elim
  rw [← hi.tsum_eq hs,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [bar,ite_true,aligned,orth_same,diagonal,ite_mul,zero_mul,mul_ite,mul_zero]
variable (b p : ℕ) (T : ℝ)
def flat (q : ℕ) := (taxQ b p T q:ℂ) * (share q * ∑' n, D.diagonal q n)
lemma fixed_level (q : ℕ) :
    taxQ b p T q * D.twistedPair q - D.flat b p T q =
      ∑' v : ℕ × ℕ, D.offTerm b p T (q,v) := by
  by_cases hq : q=0
  · simp [hq,taxQ_zero,flat,offTerm,wtq]
  rw [flat,← mul_sub,twistedPair_eq,← bar_total,
    ← (D.aligned_sum (Nat.pos_of_ne_zero hq)).tsum_sub (D.bar_sum (Nat.pos_of_ne_zero hq)),
    ← tsum_mul_left]
  apply tsum_congr
  intro v
  by_cases ha : allowedModulus b p q <;> by_cases he : v.1=v.2 <;>
    simp [taxQ,ha,he,offTerm,gate,hq,bar,aligned,lateral]
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Total
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
namespace Screen
variable (D : Screen)
variable (b p : ℕ) (T : ℝ)
lemma flat_sum : Summable (D.flat b p T) := by
  let M := ∑' n, ‖D.block (n,n)‖
  have hm : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun i j h => congrArg Prod.fst h
  have h (q : ℕ) : ‖∑' n, D.diagonal q n‖ ≤ M := by
    refine (norm_tsum_le_tsum_norm (D.diagonal_sum q).norm).trans ?_
    refine (D.diagonal_sum q).norm.tsum_le_tsum ?_ (D.block_sum.comp_injective hi).norm
    intro n
    rw [diagonal]
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  refine Summable.of_norm_bounded ((taxQ_sum b p T).mul_right M) ?_
  intro q
  rw [flat,norm_mul,norm_mul,Complex.norm_of_nonneg (taxQ_nonneg _ _ _ _),
    Complex.norm_of_nonneg (share_nn _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
    (share_le _)).trans (h _)) (taxQ_nonneg _ _ _ _)
def weighted (q : ℕ) := (taxQ b p T q:ℂ) * D.twistedPair q
lemma level_diff : Summable (fun q => D.weighted b p T q - D.flat b p T q) := by
  simp only [weighted,fixed_level]
  exact (D.offTerm_sum b p T).prod
lemma weighted_sum : Summable (D.weighted b p T) := by
  simpa only [Pi.add_apply,sub_add_cancel] using (D.level_diff b p T).add (D.flat_sum b p T)
lemma total :
    (∑' q, D.weighted b p T q) - (∑' q, D.flat b p T q) = ∑' k, D.offTerm b p T k := by
  rw [← (D.weighted_sum b p T).tsum_sub (D.flat_sum b p T),(D.offTerm_sum b p T).tsum_prod]
  exact tsum_congr (D.fixed_level b p T)
end Screen
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Dilation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
lemma log_pow (p i : ℕ) : Real.log (↑(p^i:ℕ)) = (i:ℝ)*Real.log p := by
  rw [Nat.cast_pow,Real.log_pow]
lemma raw_pow (p i : ℕ) : raw (p^i) = raw p ^ i := by
  rw [raw,raw,log_pow,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring
lemma raw_conj (p : ℕ) : conj (raw p) = raw p := by
  simp only [raw,← Complex.exp_conj,map_div₀,map_neg,conj_ofReal,map_ofNat]
lemma raw_square (hp : 0 < p) : raw p ^ 2 = (p:ℂ)⁻¹ := by rw [sq,← raw_sq hp,raw_conj]
def shifted (i : ℕ) (x : ℝ) := Band.Vary.direct (strip D hp i Nat.one_pos Nat.one_pos) x 0
lemma shifted_eq (i : ℕ) (x : ℝ) (n : ℕ) :
    shifted D hp i x n =
      if p^i ∣ n then
        if (n/p^i).Coprime p then coeff D (n/p^i)*sample (fun _ => 1) x 0 n else 0
      else 0 := by
  simp only [shifted,Band.Vary.direct,Quartic.Lattice.pulse,strip_at,ite_mul,zero_mul]
lemma at_multiple (i : ℕ) (x : ℝ) (n : ℕ) :
    shifted D hp i x (p^i*n) =
      raw p^i * (if n.Coprime p then direct D (x-i*Real.log p) 0 n else 0) := by
  rw [shifted_eq,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (pow_pos hp i)]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [direct]
  rw [sample_mul (pow_pos hp i) hn,log_pow,raw_pow,direct]
  split <;> ring
lemma shift_zero (i : ℕ) (x : ℝ) {n : ℕ} (h : ¬p^i ∣ n) :
    shifted D hp i x n = 0 := by rw [shifted_eq,ite_eq_right h]
lemma exact_order (hp' : p.Prime) (i : ℕ) (x : ℝ) {n : ℕ}
    (h : shifted D hp i x n ≠ 0) : n.factorization p = i := by
  by_cases hd : p^i ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [at_multiple] at h
    have hm : m.Coprime p := by by_contra he; exact h (by simp [he])
    have hm' : ¬ p ∣ m := (hp'.coprime_iff_not_dvd).mp hm.symm
    have hn : m ≠ 0 := fun he => hm' (by simp [he])
    rw [Nat.factorization_mul (pow_ne_zero i hp'.ne_zero) hn,hp'.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hm',add_zero]
  exact (h (shift_zero D hp i x hd)).elim
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
lemma trial_block (i j : ℕ) (x : ℝ) (n : ℕ) :
    (trial D hp ψ i j 1 x 0 0).block (n,n) =
      conj (shifted D hp i x n) * (ψ n * shifted D hp j x n) := rfl
lemma distinct (hp' : p.Prime) (hd : i ≠ j) (x : ℝ) (q : ℕ) :
    (trial D hp ψ i j 1 x 0 0).diagonal q = 0 := by
  ext n
  by_cases h₁ : shifted D hp i x n = 0
  · simp [Screen.diagonal,trial_block,h₁]
  have h₂ : shifted D hp j x n = 0 := by
    by_contra hn
    exact hd ((exact_order D hp hp' i x h₁).symm.trans (exact_order D hp hp' j x hn))
  simp [Screen.diagonal,trial_block,h₂]
def bead (x : ℝ) (n : ℕ) := Band.pair D (base ψ) x 0 0 n
lemma bead_sum (x : ℝ) : Summable (bead D ψ x) :=
  (product_sum (direct_sum D x 0) (Band.tinted_sum D (base ψ) x 0)).comp_injective
    (show Function.Injective (fun n : ℕ => (n,n)) from fun _ _ h => congrArg Prod.fst h)
def sieve (l : ℕ) (x : ℝ) := ∑' n : ℕ, if n.Coprime l then bead D ψ x n else 0
lemma sieve_sum (l : ℕ) (x : ℝ) :
    Summable (fun n : ℕ => if n.Coprime l then bead D ψ x n else 0) := by
  refine Summable.of_norm_bounded (bead_sum D ψ x).norm fun n => ?_
  split
  · exact le_rfl
  rw [norm_zero]; exact norm_nonneg _
def coin (p : ℕ) := ψ p / (p:ℂ)
lemma at_prime (hq : p.Coprime q) (i : ℕ) (x : ℝ) (n : ℕ) :
    (trial D hp ψ i i 1 x 0 0).diagonal q (p^i*n) =
      coin ψ p ^ i *
        (if n.Coprime (p*q) then bead D ψ (x-i*Real.log p) n else 0) := by
  rw [Screen.diagonal,trial_block,at_multiple,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow]
  have he : (p^i*n).Coprime q ↔ n.Coprime q :=
    Nat.coprime_mul_iff_left.trans (and_iff_right (hq.pow_left _))
  simp only [he,Nat.coprime_mul_iff_right]
  by_cases h₁ : n.Coprime q
  · by_cases h₂ : n.Coprime p
    · rw [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left ⟨h₂,h₁⟩,map_mul,map_pow,raw_conj]
      change _ = coin ψ p ^ i * (conj (direct D _ _ n)*(ψ n*direct D _ _ n))
      rw [coin,div_eq_mul_inv,← raw_square hp]
      ring
    simp [h₂]
  simp [h₁]
lemma same (hq : p.Coprime q) (i : ℕ) (x : ℝ) :
    ∑' n, (trial D hp ψ i i 1 x 0 0).diagonal q n =
      coin ψ p ^ i * sieve D ψ (p*q) (x-i*Real.log p) := by
  have hs : Function.support ((trial D hp ψ i i 1 x 0 0).diagonal q) ⊆
      Set.range (fun n => p^i*n) := by
    intro m hm
    have hd : p^i ∣ m := by
      by_contra hn
      exact hm (by simp [Screen.diagonal,trial_block,shift_zero D hp i x hn])
    obtain ⟨n,rfl⟩ := hd
    exact ⟨n,rfl⟩
  rw [← (Quartic.Lattice.nat_inj (pow_pos hp i)).tsum_eq hs,sieve,← tsum_mul_left]
  exact tsum_congr (at_prime D hp ψ hq i x)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Asymptotic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
def residueAt (p : ℕ) (T x : ℝ) (q : ℕ) :=
  (taxQ b p T q:ℂ) * (share q * sieve D ψ (p*q) x)
def traceAt (p : ℕ) (T x : ℝ) := ∑' q, residueAt D ψ p T x q
lemma scalar_flat (i : ℕ) (T x : ℝ) (q : ℕ) :
    (trial D hp ψ i i 1 x 0 0).flat b p T q =
      coin ψ p ^ i * residueAt D ψ p T (x-i*Real.log p) q := by
  by_cases hq : allowedModulus b p q
  · rw [Screen.flat,same D hp ψ hq.2,residueAt]
    ring
  simp [Screen.flat,residueAt,taxQ,hq]
lemma residueAt_sum (hp : 0 < p) (T x : ℝ) : Summable (residueAt D ψ p T x) := by
  have hf := (trial D hp ψ 0 0 1 x 0 0).flat_sum b p T
  change Summable (fun q => (trial D hp ψ 0 0 1 x 0 0).flat b p T q) at hf
  simpa only [scalar_flat,pow_zero,Nat.cast_zero,zero_mul,sub_zero,one_mul] using hf
def expected (p i j : ℕ) (T x : ℝ) :=
  if i=j then coin ψ p ^ i * traceAt D ψ p T (x-i*Real.log p) else 0
lemma flat_value (hp' : p.Prime) (i j : ℕ) (T x : ℝ) :
    ∑' q, (trial D hp'.pos ψ i j 1 x 0 0).flat b p T q =
      expected D ψ p i j T x := by
  by_cases he : i=j
  · subst j
    simp only [scalar_flat,tsum_mul_left,expected,ite_true,traceAt]
  simp only [Screen.flat,distinct D hp'.pos ψ hp' he,Pi.zero_apply,tsum_zero,mul_zero,
    expected,ite_eq_right he]
def average (i j : ℕ) (T x : ℝ) :=
  ∑' q, (trial D hp ψ i j 1 x 0 0).weighted b p T q
theorem asymptotic (hp' : p.Prime) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : DirichletCharacter ℂ b) (i j : ℕ) (T x : ℝ),
      ‖average D hp'.pos ψ i j T x - expected D ψ p i j T x‖ ≤ C * baseLine T x := by
  obtain ⟨C,hC,h⟩ := separated D hp' hb
  refine ⟨C,hC,fun ψ i j T x => ?_⟩
  rw [average,← flat_value D ψ hp',Screen.total]
  exact h ψ i j T x
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Wave
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
def initial (_ : Bool) (x : ℝ) := (mass:ℂ) * (gauss x:ℂ)
def reverse (s : Bool) (x : ℝ) := conj (kernel (transform (params D.k s)) x 0)
def sound (G : Bool → ℝ → ℂ) (s : Bool) (x : ℝ) (n : ℕ) :=
  coeff D n * (raw n * G s (x-Real.log n))
def free (p : ℕ) (G : Bool → ℝ → ℂ) (s : Bool) (x : ℝ) (n : ℕ) :=
  if n.Coprime p then sound D G s x n else 0
def beam (p : ℕ) (G : Bool → ℝ → ℂ) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  spectrum q χ (free D p G (parity χ) x)
lemma sound_initial (s : Bool) (x : ℝ) :
    sound D initial s x = direct D x 0 := by
  ext n
  rw [direct,sample_one,sound,initial,wave]
  simp
lemma coeff_real (n : ℕ) : conj (coeff D n) = coeff D n := by
  rw [coeff_eq,Adjoint.A,LSeries.convolution_def,map_sum]
  refine sum_congr rfl fun v _ => ?_
  simp [Adjoint.liu,Adjoint.weights]
lemma sound_reverse (s : Bool) (x : ℝ) (n : ℕ) :
    conj (sound D (reverse D) s x n) = Select.dualTerm D s x 0 n := by
  rw [sound,map_mul,map_mul,coeff_real,raw_conj,reverse,starRingEnd_self_apply,
    Select.dualTerm,Delta.dualAt,Delta.terms,sample,coeff_eq]
def Valid (G : Bool → ℝ → ℂ) : Prop := ∀ s x, Summable (sound D G s x)
lemma valid_initial : Valid D initial := by
  intro s x
  rw [sound_initial]
  exact direct_sum _ _ _
lemma valid_reverse : Valid D (reverse D) := by
  intro s x
  apply Summable.of_norm
  have he : (fun n => ‖sound D (reverse D) s x n‖) =
      fun n => ‖Select.dualTerm D s x 0 n‖ := by
    ext1 n
    rw [← sound_reverse,norm_conj]
  rw [he]
  exact (Select.dual_sum D s x 0).norm
lemma free_sum (hv : Valid D G) (p : ℕ) (s : Bool) (x : ℝ) :
    Summable (free D p G s x) := by
  refine Summable.of_norm_bounded (hv s x).norm fun n => ?_
  rw [free]
  split
  · exact le_rfl
  rw [norm_zero];exact norm_nonneg _
lemma spectrum_at (χ : DirichletCharacter ℂ q) (i : ℕ) (x : ℝ) :
    spectrum q χ (shifted D hp i x) =
      χ p ^ i * raw p ^ i * beam D p initial χ (x-i*Real.log p) := by
  have hs : Function.support (fun n : ℕ => χ n * shifted D hp i x n) ⊆
      Set.range (fun n => p^i*n) := by
    intro n he
    have hd : p^i ∣ n := by
      by_contra hn;exact he (by simp only [shift_zero D hp i x hn,mul_zero])
    obtain ⟨m,rfl⟩ := hd
    exact ⟨m,rfl⟩
  rw [spectrum,← (Quartic.Lattice.nat_inj (pow_pos hp i)).tsum_eq hs,beam,spectrum,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,at_multiple,free,sound_initial]
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Remove
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
lemma local_real (p i : ℕ) : conj (localBack D p i) = localBack D p i := by
  match i with
  | 0 => simp [localBack]
  | 1 => simp [localBack,Periodic.a₁,Adjoint.weights]
  | 2 => simp [localBack,Periodic.a₂,Periodic.a₁,Adjoint.weights]; split <;> simp
  | 3 => simp [localBack,Periodic.a₃]
  | _+4 => simp [localBack]
lemma remove_at (hp : p.Prime) (i : ℕ) :
    remove D 1 p (p^i) = localBack D p i := by
  rw [remove,mul_at_pow _ _ hp,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_self i)),
    back_pow D hp,subseq_apply,Nat.sub_self,pow_zero,one_mul,
    ite_eq_left (Nat.coprime_one_left _),coeff_one,mul_one]
  intro j hj he
  have h₀ : 0 < i-j := by have := mem_range.mp hj;omega
  have hn : ¬ (p^(i-j)).Coprime p := by
    intro hc
    exact (hp.coprime_iff_not_dvd.mp hc.symm) (dvd_pow_self p h₀.ne')
  rw [subseq_apply,ite_eq_right hn,mul_zero]
lemma depleted (hp : p.Prime) (n : ℕ) :
    (if n.Coprime p then coeff D n else 0) =
      ∑ i ∈ range 4, localBack D p i * spread (p^i) (coeff D) n := by
  have hf := subseq_finite D (d:=1) (r:=p) (by simpa using hp.ne_zero) n
  rw [subseq_apply,one_mul,support,one_mul,Nat.sum_divisors_prime_pow hp] at hf
  rw [hf]
  refine sum_congr rfl fun i _ => ?_
  rw [remove_at D hp,spread,mul_ite,mul_zero]
def segment (p i : ℕ) (F : Bool → ℝ → ℂ) (s : Bool) (x : ℝ) (n : ℕ) :=
  spread (p^i) (coeff D) n * (raw n * F s (x-Real.log n))
include hp in
lemma segment_at (i : ℕ) (F : Bool → ℝ → ℂ) (s : Bool) (x : ℝ) (n : ℕ) :
    segment D p i F s x (p^i*n) =
      raw p ^ i * sound D F s (x - i*Real.log p) n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [segment,spread,sound]
  rw [segment,Quartic.Lattice.spread_mul (pow_pos hp _),sound,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),log_pow,← sub_sub]
  have hh : raw (p^i*n) = raw p ^ i * raw n := by
    rw [← raw_pow,raw,raw,raw,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      ofReal_add,← Complex.exp_add]
    congr 1
    ring
  rw [hh]
  ring
lemma free_segment (hp : p.Prime) (F : Bool → ℝ → ℂ) (s : Bool) (x : ℝ) (n : ℕ) :
    free D p F s x n =
      ∑ i ∈ range 4, localBack D p i * segment D p i F s x n := by
  have hh := congrArg (· * (raw n * F s (x-Real.log n))) (depleted D hp n)
  simpa only [free,segment,sound,ite_mul,zero_mul,sum_mul,mul_assoc] using hh
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Filter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
def full (F : Bool → ℝ → ℂ) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  spectrum q χ (sound D F (parity χ) x)
def coeffAt (p : ℕ) (χ : DirichletCharacter ℂ q) (i : ℕ) :=
  localBack D p i * (χ p ^ i * raw p ^ i)
lemma term_sum (hp : 0 < p) (hv : Valid D F) (χ : DirichletCharacter ℂ q) (i : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ => χ n * (localBack D p i * segment D p i F (parity χ) x n))
      (coeffAt D p χ i * full D F χ (x-i*Real.log p)) := by
  apply ((Quartic.Lattice.nat_inj (pow_pos hp i)).hasSum_iff _).mp
  · have h := marked_sum χ (hv (parity χ) (x-i*Real.log p))
    refine (h.hasSum.mul_left (coeffAt D p χ i)).congr_fun fun n => ?_
    simp only [Function.comp_apply,segment_at D hp,coeffAt,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow]
    ring
  intro n he
  have hd : ¬p^i ∣ n := by rintro ⟨m,rfl⟩;exact he ⟨m,rfl⟩
  simp [segment,spread,hd]
lemma filter_eq (hp : p.Prime) (hv : Valid D F) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    beam D p F χ x =
      ∑ i ∈ range 4, coeffAt D p χ i * full D F χ (x-i*Real.log p) := by
  have hs := hasSum_sum (s:=range 4) fun i _ => term_sum D hp.pos hv χ i x
  have hfun : (fun n : ℕ => χ n * free D p F (parity χ) x n) =
      (fun n : ℕ => ∑ i ∈ range 4, χ n * (localBack D p i * segment D p i F (parity χ) x n)) := by
    ext1 n
    rw [free_segment D hp,Finset.mul_sum]
  rw [beam,spectrum,hfun]
  exact hs.tsum_eq
def filtered (p : ℕ) (F : Bool → ℝ → ℂ) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑ i ∈ range 4, conj (coeffAt D p χ i) * beam D p F χ (x+i*Real.log p)
theorem expand_filter (hp : p.Prime) (hv : Valid D F)
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    filtered D p F χ x = ∑ i ∈ range 4, ∑ j ∈ range 4,
      conj (coeffAt D p χ i) * (coeffAt D p χ j *
        full D F χ (x+i*Real.log p-j*Real.log p)) := by
  simp only [filtered,filter_eq D hp hv,mul_sum]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

end Ogp01AnglesTypicalProof
