import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPSystem
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPRootOps
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Positive
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates

/-! The integral form and signed root test in the two sets of coordinates.
The root and operator APIs are those of wcwishson and blhqqqqq, respectively
in E8IntegralHistoryDistance and E8IntegralCartanObstruction. -/

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

theorem root_iff (r : D) : IPMX8.root r ↔ EIC.Rt r := by
  change (∑ i, r i * C r i) = 2 ↔ EIC.D r r = 1
  rw [norm_eq]
  omega

theorem b_ip (x y : D) : IPMX8.b x y = EIC.ip x y := by
  rw [EIC.ip_comm]
  change (∑ i, x i * C y i) = _
  simp only [C_ip]
  simp [EIC.ip,EIC.D,IPMX8.sumEight,e]
  ring

theorem sigma_refl (x y : D) : IPAffO.σ x y = EIC.refl x y := by
  rw [IPAffO.σ,EIC.refl,b_ip,EIC.ip_comm]

theorem pos_root {n : ℕ} {r : D} (h : pos n r) : IPMX8.root r := h.2.2

theorem pos_nonzero {n : ℕ} {r : D} (h : pos n r) : r ≠ 0 :=
  EIC.rt_ne_zero (pos_rt h)

theorem pos_height {n : ℕ} {r : D} (h : pos n r) : 0 < EIC.ht r := by
  have hz := EIC.bruhatRoots.ht_ne _ (pos_rt h)
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => h.2.1 i)) hz.symm

theorem pos_sum {n : ℕ} {r s : D} (hr : pos n r) (hs : pos n s)
    (h : IPMX8.root (r+s)) : pos n (r+s) :=
  ⟨fun i hi => by simp [hr.1 i hi,hs.1 i hi],fun i => add_nonneg (hr.2.1 i) (hs.2.1 i),h⟩

theorem sign_pos {n : ℕ} {r : D} (h : supp n r) (hr : IPMX8.root r) :
    pos n r ∨ pos n (-r) := by
  rcases IPMX8.root_sign hr with hm|hp
  · exact Or.inr ⟨fun i hi => by simp [h i hi], neg_nonneg.mpr hm,
      (IPMX8.root_neg_iff _).mpr hr⟩
  exact Or.inl ⟨h,hp,hr⟩

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

variable {K : Type} [Field K]

def cross (S : Finset N) (r : D) : Prop := ∃ i ∈ S, r i ≠ 0

def leviPart (S : Finset N) (w : Word k) : Word k :=
  w.filter fun g => decide (¬ cross S g.1)

def Op (w : List (D × K)) : IPAffO.EndM K :=
  (w.map fun g => IPAffO.T g.1 g.2).prod

def WOp (ι : R k →+* K) (w : Word k) : IPAffO.EndM K :=
  (w.map fun g => IPAffO.T g.1 (ι g.2)).prod

theorem WOp_nil (ι : R k →+* K) : WOp ι [] = 1 := rfl

theorem WOp_cons (ι : R k →+* K) (g : D × R k) (w : Word k) :
    WOp ι (g :: w) = IPAffO.T g.1 (ι g.2) * WOp ι w := by
  simp [WOp]

theorem WOp_append (ι : R k →+* K) (w v : Word k) :
    WOp ι (w ++ v) = WOp ι w * WOp ι v := by
  simp [WOp]

theorem Op_cons (g : D × K) (w : List (D × K)) :
    Op (g :: w) = IPAffO.T g.1 g.2 * Op w := by
  simp [Op]

theorem Op_append (w v : List (D × K)) : Op (w ++ v) = Op w * Op v := by
  simp [Op]

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! Pair each signed row with the opposite root vector. We use the
Chevalley operators from E8IntegralHistoryDistance over two fields,
the fraction field and the residue field. -/

variable {n : ℕ} {K : Type} [Field K] {r s : D}

def signed (n : ℕ) (s : D) : Prop := pos n s ∨ pos n (-s)

theorem signed.supp (hs : signed n s) : IP.supp n s := by
  rcases hs with h|h
  · exact h.1
  intro i hi
  simpa using h.1 i hi

theorem signed.root (hs : signed n s) : IPMX8.root s := by
  rcases hs with h|h
  · exact pos_root h
  exact (IPMX8.root_neg_iff _).mp (pos_root h)

theorem signed.shift (hs : signed n s) (hr : pos n r) :
    (pos n (s-r) ∨ pos n (r-s)) ↔ IPMX8.root (s-r) := by
  rw [← neg_sub s r]
  exact ⟨fun h => signed.root h, sign_pos (fun i hi => by simp [hs.supp i hi,hr.1 i hi])⟩

def torval (A : Rows k) (v : D) := ∑ i, (v i : R k) * A.2 i

theorem torval_act (A : Rows k) (g : D × R k) (v : D) :
    torval (act n A g) v =
      torval A v + ((IPMX8.b g.1 v : ℤ) : R k) * g.2 * A.1 (-g.1) := by
  rw [IPMX8.b_symm]
  change (∑ i, (v i : R k) * (A.2 i + (C g.1 i : R k)*g.2*A.1 (-g.1))) =
    torval A v + ((∑ i, v i * C g.1 i : ℤ) : R k) * g.2 * A.1 (-g.1)
  simp only [torval,mul_add,Finset.sum_add_distrib,Int.cast_sum,Int.cast_mul,
    Finset.sum_mul,mul_assoc]

abbrev Dual (K : Type) [Field K] := IPMX8.M K →ₗ[K] K

variable [CharP K 2]

theorem testH (χ : Dual K) (hr : pos n r) (z : K) (v : D) :
    χ (IPAffO.T r z (IPMX8.H v)) = χ (IPMX8.H v) + (IPMX8.b r v : K) * z * χ (IPMX8.E r) := by
  rw [IPAffO.T_H (pos_root hr),map_sub,map_smul,smul_eq_mul,CharTwo.sub_eq_add,mul_comm z]

theorem testE (χ : Dual K) (hr : pos n r) (hs : signed n s) (z : K) :
    χ (IPAffO.T r z (IPMX8.E (-s))) =
    χ (IPMX8.E (-s)) +
      (if pos n (s-r) ∨ pos n (r-s) then z * χ (IPMX8.E (-(s-r))) else 0) +
      (if s = r then z * χ (IPMX8.H r) + z ^ 2 * χ (IPMX8.E r) else 0) := by
  rw [IPAffO.T_E (pos_root hr) ((IPMX8.root_neg_iff _).mpr hs.root)]
  simp only [neg_inj]
  by_cases he : s = r
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_right (mt (hs.shift hr).mp (by
      rw [he,sub_self]
      exact IPMX8.not_root_zero)),add_zero,map_add,map_sub,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,CharTwo.sub_eq_add,add_assoc]
  rw [ite_eq_right he,ite_eq_right he,add_zero,map_add,map_smul,smul_eq_mul,
    show (IPAffO.sg r (-s) : K) = 1 from by unfold IPAffO.sg; split <;> simp [CharTwo.neg_eq],
    mul_one,show r + -s = -(s-r) from by abel]
  split
  · rfl
  next h =>
    rw [IPMX8.E_nonroot _ (mt (IPMX8.root_neg_iff _).mp (mt (hs.shift hr).mpr h)),
      map_zero,mul_zero]

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! One compatibility argument for evaluation in a field and for taking
initial terms. The toral condition is only used on supported vectors. -/

variable {n : ℕ} {K : Type} [Field K] {A : Rows k}
  {P : ℤ → R k → K → Prop} {χ : Dual K}

structure Scale (P : ℤ → R k → K → Prop) : Prop where
  zero : ∀ m, P m 0 0
  ints : ∀ i : ℤ, P 0 i i
  add : ∀ {m f x g y}, P m f x → P m g y → P m (f+g) (x+y)
  mul : ∀ {m l f x g y}, P m f x → P l g y → P (m+l) (f*g) (x*y)

structure Represents (n : ℕ) (P : ℤ → R k → K → Prop)
    (A : Rows k) (χ : Dual K) : Prop where
  rt : ∀ s, signed n s → P (EIC.ht s + 1) (A.1 s) (χ (IPMX8.E (-s)))
  tor : ∀ v, supp n v → P 1 (torval A v) (χ (IPMX8.H v))

variable [CharP K 2]

theorem Represents.move (h : Represents n P A χ) (hp : Scale P)
    {g : D × R k} (hr : pos n g.1) {z : K} (hz : P (EIC.ht g.1) g.2 z) :
    Represents n P (act n A g) (χ.comp (IPAffO.T g.1 z)) := by
  have hneg : P (-EIC.ht g.1 + 1) (A.1 (-g.1)) (χ (IPMX8.E g.1)) := by
    have hn : signed n (-g.1) := Or.inr (by rwa [neg_neg])
    simpa only [EIC.ht_neg,neg_neg] using h.rt _ hn
  constructor
  · intro s hs
    rw [LinearMap.comp_apply,testE χ hr hs]
    unfold act
    dsimp only
    refine hp.add (hp.add (h.rt _ hs) ?_) ?_
    · by_cases he : pos n (s-g.1) ∨ pos n (g.1-s)
      · rw [ite_eq_left he,ite_eq_left he]
        have hu : signed n (s-g.1) := by simpa only [signed,neg_sub] using he
        have hx := hp.mul hz (h.rt _ hu)
        rwa [show EIC.ht (s-g.1) = EIC.ht s - EIC.ht g.1 from IPMX8.ht_sub s g.1,
          show EIC.ht g.1 + (EIC.ht s - EIC.ht g.1 + 1) = EIC.ht s + 1 by abel] at hx
      rw [ite_eq_right he,ite_eq_right he]
      exact hp.zero _
    · by_cases he : s = g.1
      · rw [ite_eq_left he,ite_eq_left he,he]
        refine hp.add (hp.mul hz (h.tor _ hr.1)) ?_
        have hx := hp.mul (hp.mul hz hz) hneg
        rw [sq,sq]
        rwa [show EIC.ht g.1 + EIC.ht g.1 + (-EIC.ht g.1 + 1) = EIC.ht g.1 + 1 by abel] at hx
      rw [ite_eq_right he,ite_eq_right he]
      exact hp.zero _
  · intro v hv
    rw [LinearMap.comp_apply,testH χ hr,torval_act]
    refine hp.add (h.tor _ hv) ?_
    have hx := hp.mul (hp.mul (hp.ints (IPMX8.b g.1 v)) hz) hneg
    rwa [show 0 + EIC.ht g.1 + (-EIC.ht g.1 + 1) = 1 by abel] at hx

def initialOp (L : D × R k → K) (w : Word k) : IPAffO.EndM K :=
  (w.map fun g => IPAffO.T g.1 (L g)).prod

theorem Represents.run (h : Represents n P A χ) (hp : Scale P)
    {w : Word k} (hw : good n w) (L : D × R k → K)
    (hL : ∀ g ∈ w, P (EIC.ht g.1) g.2 (L g)) :
    Represents n P (w.foldl (act n) A) (χ.comp (initialOp L w)) := by
  induction w generalizing χ A with
  | nil => exact h
  | cons g w ih =>
    have h' := h.move hp (hw _ List.mem_cons_self).1 (hL _ List.mem_cons_self)
    have hh := ih h' (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    simp only [initialOp,List.map_cons,List.prod_cons,List.foldl_cons]
    exact hh

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

variable {K : Type} [Field K]

def form (f : D → K) (a : N → K) : Dual K :=
  let : Fintype IPMX8.R := IPMX8.root_finite.fintype
  (∑ r : IPMX8.R, f r.1 • IPMX8.cf r.1) + ∑ i, a i • IPMX8.hc i

theorem form_E (f : D → K) (a : N → K) {r : D} (hr : IPMX8.root r) :
    form f a (IPMX8.E r) = f r := by
  let : Fintype IPMX8.R := IPMX8.root_finite.fintype
  have hhc (i : N) : IPMX8.hc i (IPMX8.E r : IPMX8.M K) = 0 := rfl
  simp only [form,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    hhc,smul_zero,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single (⟨r, hr⟩ : IPMX8.R)]
  · simp [IPMX8.cf_E _ _ hr]
  · intro b _ hb
    have hne : b.1 ≠ r := fun e => hb (Subtype.ext e)
    simp [IPMX8.cf_E _ _ b.2,hne]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem form_H (f : D → K) (a : N → K) (r : D) :
    form f a (IPMX8.H r) = ∑ i, (r i : K) * a i := by
  have hh (i : N) : IPMX8.hc i (IPMX8.H r : IPMX8.M K) = (r i : K) := rfl
  simp only [form,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    hh,IPMX8.cf_H,mul_zero,Finset.sum_const_zero,zero_add,smul_eq_mul,mul_comm]

def specializes (ι : R k →+* K) (_ : ℤ) (f : R k) (x : K) : Prop := ι f = x

theorem exact_scale (ι : R k →+* K) : Scale (specializes ι) := by
  refine ⟨fun _ => map_zero ι,map_intCast ι,?_,?_⟩
  · rintro _ _ _ _ _ (rfl : _ = _) (rfl : _ = _)
    exact map_add ι _ _
  rintro _ _ _ _ _ _ (rfl : _ = _) (rfl : _ = _)
  exact map_mul ι _ _

def lifted (ι : R k →+* K) (A : Rows k) : Dual K :=
  form (fun r => ι (A.1 (-r))) (fun i => ι (A.2 i))

theorem lifted_rep (ι : R k →+* K) (A : Rows k) (n : ℕ) :
    Represents n (specializes ι) A (lifted ι A) := by
  constructor
  · intro r hr
    simp only [specializes,lifted,form_E _ _ ((IPMX8.root_neg_iff _).mpr hr.root),neg_neg]
  intro v _
  simp only [specializes,lifted,form_H,torval,map_sum,map_mul,map_intCast]

abbrev Fr (k : Type) [Field k] := FractionRing (R k)

def emb (k : Type) [Field k] : R k →+* Fr k := algebraMap _ _

theorem ring_char (k : Type) [Field k] [CharP k 2] : CharP (R k) 2 :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) 2

theorem eq_run [CharP k 2] {n : ℕ} {v w : Word k} (hv : good n v) (hw : good n w)
    (h : WOp (emb k) v = WOp (emb k) w) (A : Rows k) {s : D} (hs : signed n s) :
    (v.foldl (act n) A).1 s = (w.foldl (act n) A).1 s := by
  let := ring_char k
  have he (u : Word k) (hu : good n u) :
      emb k ((u.foldl (act n) A).1 s) = lifted (emb k) A (WOp (emb k) u (IPMX8.E (-s))) :=
    ((lifted_rep (emb k) A n).run (exact_scale (emb k)) hu (fun g => emb k g.2)
      (fun _ _ => rfl)).rt s hs
  apply IsFractionRing.injective (R k) (Fr k)
  change emb k _ = emb k _
  rw [he v hv,he w hw,h]

end IP
end
