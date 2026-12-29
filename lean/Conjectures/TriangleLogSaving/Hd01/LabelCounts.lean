import Conjectures.TriangleLogSaving.Hd01.ThinMass
import Conjectures.TriangleLogSaving.Hd01.SievePoints
import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Conjectures.TriangleLogSaving.Hd01.Admissible

-- ArSieve
section
open Finset Real
noncomputable section
namespace HD01.Ar
open FourSieve

variable {Y Z z m H : ℕ}

def Divides (H Y z m : ℕ) (v : Fin 4 → ℕ × ℕ) (u : ℕ × ℕ) :=
  FP.Fits H (Y^2000) Y z m (val (v 0)) (val (v 1)) (val (v 2)) (val (v 3)) u

def limit (i : Fin 4) : ℕ := if i = 0 ∨ i = 2 then 545 else 625

theorem low_product (hy : 2 ≤ Y) (v : Fin 4 → ℕ × ℕ) (i : Fin 4)
    (he : ∀ j, val (v j) ≤ Y^(limit j)) (hi : val (v i) ≤ Y^151) :
    (∏ j, val (v j)) ≤ Y^1946 := by
  have h0 : val (v 0) ≤ Y^545 := by rw [← show limit 0 = 545 by decide]; exact he 0
  have h1 : val (v 1) ≤ Y^625 := by rw [← show limit 1 = 625 by decide]; exact he 1
  have h2 : val (v 2) ≤ Y^545 := by rw [← show limit 2 = 545 by decide]; exact he 2
  have h3 : val (v 3) ≤ Y^625 := by rw [← show limit 3 = 625 by decide]; exact he 3
  rw [Fin.prod_univ_four]
  fin_cases i
  · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hi h1) h2) h3
    rw [← pow_add,← pow_add,← pow_add] at h
    exact powUp h hy (by decide)
  · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 hi) h2) h3
    rw [← pow_add,← pow_add,← pow_add] at h
    exact powUp h hy (by decide)
  · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) hi) h3
    rw [← pow_add,← pow_add,← pow_add] at h
    exact powUp h hy (by decide)
  · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) hi
    rw [← pow_add,← pow_add,← pow_add] at h
    exact powUp h hy (by decide)

theorem const_ge (hZ : 4 ≤ Z) (hH : 1 ≤ H) : 1 ≤ FP.mainConstant Z H :=
  one_le_C.trans (FP.mainConstant_ge Z H hZ hH)

theorem slots_count (hZ : 4 ≤ Z) (hH : 1 ≤ H) (hy : 2 ≤ Y) (hl : 1 ≤ log Y)
    (hz : Z ≤ z) (hz' : z ≤ 2*Z) (hm : 0 < m)
    (i : Fin 4) (a : Fin 4 → ℕ × ℕ) (b : ℕ × ℕ) (S : Finset (ℕ × ℕ))
    (hv : ∀ j, 0 < val (Function.update a i b j))
    (he : ∀ j, val (Function.update a i b j) ≤ Y^(limit j))
    (hi : val b ≤ Y^151)
    (hs : ∀ x ∈ S, Divides H Y z m (Function.update a i b) x) :
    (S.card:ℝ) ≤ main (FP.mainConstant Z H) Y m *
      (raw b * ∏ j ∈ univ.erase i, raw (a j)) := by
  let v := Function.update a i b
  have hp : 0 < ∏ j, val (v j) := prod_pos fun j _ => hv j
  have hd := low_product hy v i he (by unfold v; rw [Function.update_self]; exact hi)
  have hk := zero_le_one.trans (const_ge hZ hH)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q_insert i a b hv)
    (main_nonneg hk Y m))
  refine normalized hy hl hk hp hd ?_
  have hX := powUp hd hy (by decide : 1946 ≤ 2000)
  rw [Fin.prod_univ_four] at hp hX ⊢
  have h := FP.points_X (S := S) (a := val (v 0)) (b := val (v 1))
    (c := val (v 2)) (e := val (v 3)) hZ hH hy (hZ.trans hz) hz' hm hp hX hs
  rw [Nat.cast_pow] at h
  exact h

end HD01.Ar
end
end

-- ArTracks
section
open Finset Real
noncomputable section
namespace HD01.Ar

def coord (z : ℕ) (x : ℕ × ℕ) : Fin 4 → ℕ :=
  ![x.1,x.2,3*x.1+(z-1)*x.2,2*x.1+z*x.2]

structure Divisor (Y m : ℕ) (i : Fin 4) (a : ℕ × ℕ) : Prop where
  pos : 0 < val a
  bound : val a ≤ Y^(limit i)
  dvd : val a ∣ m
  rough : ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ val a → ¬p ∣ m

/-- The first tag contains all small factors. The second keeps enough to
    account for small primes even on the side where no exact tag is fixed. -/
structure Track (Y m : ℕ) (D : Finset ℕ) (i : Fin 4) (a b : ℕ × ℕ) : Prop where
  head : a.1 ∈ heads D i
  agree : b.1 = a.1
  short : val b ≤ Y^151
  full : Divisor Y m i a
  small : Divisor Y m i b

variable {Y d m z : ℕ} {D : Finset ℕ} {i : Fin 4} {a b : ℕ × ℕ}

theorem limit_le (j : Fin 4) : limit j ≤ 625 := by unfold limit; split <;> decide

theorem limit_ge (j : Fin 4) : 151 ≤ limit j := by unfold limit; split <;> decide

theorem val_snd {r : ℕ} (h : 0 < val a) (he : val a ≤ r) : a.2 ∈ Icc 1 r := by
  have h₁ : 0 < a.1 := Nat.pos_of_ne_zero fun hh => by simp [val,hh] at h
  have h₂ : 0 < a.2 := Nat.pos_of_ne_zero fun hh => by simp [val,hh] at h
  exact mem_Icc.mpr ⟨h₂,(Nat.le_mul_of_pos_left _ h₁).trans he⟩

theorem Divisor.snd (h : Divisor Y m i a) (hy : 2 ≤ Y) : a.2 ∈ Icc 1 (Y^625) :=
  val_snd h.pos (powUp h.bound hy (limit_le i))

theorem Track.top_snd (h : Track Y m D i a b) (hy : 2 ≤ Y)
    (hD : Thin Y d D) (hd : 2*Y^125 ≤ d) (hi : i.val < 2) :
    a.2 ∈ Icc 1 (Y^500) := by
  have h0 : a.1 ∈ D := by simpa only [heads,ite_eq_left hi] using h.head
  have hh := (hD.shape _ h0).1
  have ht : Y^125 ≤ a.1 := by omega
  refine mem_Icc.mpr ⟨(mem_Icc.mp (h.full.snd hy)).1,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Y^125 from Nat.pow_pos (Nat.zero_lt_two.trans_le hy))
  rw [← pow_add]
  exact (Nat.mul_le_mul_right _ ht).trans (powUp h.full.bound hy (limit_le i))

theorem split_divisors {H : ℕ} {x : ℕ × ℕ} (v : Fin 4 → ℕ × ℕ)
    (hx : x.1 ≤ 10*Y^2000) (hm : m = 3*x.1+z*x.2) (hg : Nat.gcd x.1 x.2 ≤ H)
    (h : ∀ j, Divisor Y (coord z x j) j (v j)) : Divides H Y z m v x := by
  refine ⟨hx,hm,hg,(h 0).dvd,(h 1).dvd,(h 2).dvd,(h 3).dvd,?_⟩
  intro p hp hpy hn
  have hu : ¬p ∣ val (v 0) ∧ ¬p ∣ val (v 1) ∧ ¬p ∣ val (v 2) ∧ ¬p ∣ val (v 3) := by
    rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hn
    tauto
  exact ⟨(h 0).rough p hp hpy hu.1,(h 1).rough p hp hpy hu.2.1,
    (h 2).rough p hp hpy hu.2.2.1,(h 3).rough p hp hpy hu.2.2.2⟩

theorem label_cap {X : Type*} (S : Finset X) (l : X → ℕ × ℕ) (w : X → ℕ × ℕ)
    (u : X → ℕ) (hy : 2 ≤ Y) (hD : Thin Y d D) (hd : 2*Y^125 ≤ d)
    (hd' : d ≤ Y^126) (i : Fin 4) (h : ∀ x ∈ S, Track Y (u x) D i (l x) (w x)) :
    (S.image l).card ≤ Y^626 := by
  by_cases hi : i.val < 2
  · have ht : S.image l ⊆ Icc 1 (Y^126) ×ˢ Icc 1 (Y^500) := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have h0 : (l x).1 ∈ D := by simpa only [heads,ite_eq_left hi] using (h x hx).head
      have h1 := hD.shape _ h0
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1.2.2.pos,h1.2.1.trans hd'⟩,
        (h x hx).top_snd hy hD hd hi⟩
    refine (card_le_card ht).trans_eq ?_
    rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel,← pow_add]
  have ht : S.image l ⊆ ({1} : Finset ℕ) ×ˢ Icc 1 (Y^625) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    refine mem_product.mpr ⟨?_,(h x hx).full.snd hy⟩
    simpa only [heads,ite_eq_right hi] using (h x hx).head
  refine (card_le_card ht).trans ?_
  simpa only [card_product,card_singleton,one_mul,Nat.card_Icc,Nat.add_sub_cancel]
    using Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) (by decide : 625 ≤ 626)

end HD01.Ar
end
end

-- ArPair
section
namespace HD01.Ar

variable {Y z u v H p q r s R : ℕ}

private theorem not_both (hg : Nat.gcd u v ≤ H) (hp : H < p)
    (hu : 0 < u) (h₁ : p ∣ u) (h₂ : p ∣ v) : False :=
  hp.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hu) (Nat.dvd_gcd h₁ h₂)).trans hg)

theorem distinct_left (hg : Nat.gcd u v ≤ H) (hH : H ≤ Y)
    (hz : 4 ≤ z) (hz' : z ≤ Y) (hu : 0 < u) (hp : p.Prime)
    (hpy : Y < p) (hpu : p ∣ u) (hr : r ∣ 3*u+(z-1)*v) : p ≠ r := by
  rintro rfl
  have hmul := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpu 3)).mpr hr
  have hn : ¬ p ∣ z-1 := fun h =>
    hpy.not_ge ((Nat.le_of_dvd (by omega : 0 < z-1) h).trans (by omega))
  exact not_both hg (hH.trans_lt hpy) hu hpu ((hp.dvd_mul.mp hmul).resolve_left hn)

theorem distinct_right (hg : Nat.gcd u v ≤ H) (hH : H ≤ Y)
    (hy : 2 ≤ Y) (hu : 0 < u) (hq : q.Prime) (hqy : Y < q)
    (hqv : q ∣ v) (hs : s ∣ 2*u+z*v) : q ≠ s := by
  rintro rfl
  have hmul := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv z)).mpr hs
  have hn : ¬ q ∣ 2 := fun h => hqy.not_ge ((Nat.le_of_dvd (by decide) h).trans hy)
  exact not_both hg (hH.trans_lt hqy) hu ((hq.dvd_mul.mp hmul).resolve_left hn) hqv

theorem pairs_injective (hl : p ≠ r) (hr : q ≠ s) :
    Function.Injective ![(p,q),(p,s),(r,q),(r,s)] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hl,hr,Ne.symm hl,Ne.symm hr] at h ⊢

theorem avoid_top {a b : ℕ} (hp : p.Prime) (hr : z+10 ≤ R) (hr' : R ≤ p)
    (hz : 4 ≤ z) (hu : ¬p ∣ u) (hv : ¬p ∣ v) (ha : a ∣ u) (hb : b ∣ v) :
    ¬p ∣ 9*(z+2)*a ∧ ¬p ∣ 3*z*(z+2)*b := by
  have small (x : ℕ) (hx : 0 < x) (hx' : x < p) : ¬p ∣ x :=
    fun h => hx'.not_ge (Nat.le_of_dvd hx h)
  have n3 := small 3 (by decide) (by omega)
  have n9 := small 9 (by decide) (by omega)
  have nz := small z (by omega) (by omega)
  have nw := small (z+2) (by omega) (by omega)
  have na : ¬p ∣ a := fun h => hu (dvd_trans h ha)
  have nb : ¬p ∣ b := fun h => hv (dvd_trans h hb)
  simp only [hp.dvd_mul]
  tauto

end HD01.Ar
end

-- ArCells
section
open Finset Real
noncomputable section
namespace HD01.Ar

variable {Y Z z d P R H : ℕ} {D : Finset ℕ}

def auxiliary (i : Fin 4) (x : Cell Y Z z D) : ℕ × ℕ :=
  ![(x.A.t,x.A.h), (x.B.t,x.B.h), (x.C.t,x.C.h), (x.E.t,x.E.h)] i

theorem part_track {a b m : ℕ} {F : Finset ℕ} (s : Scale Y Z d P)
    (x : Part Y F a b m) (i : Fin 4) (h : x.t ∈ heads D i)
    (hm : m ≤ 10*Y^2000) (he : limit i + b = 2001) :
    Track Y m D i (x.t,x.r*x.h) (x.t,x.h) := by
  have hm' : x.seed * x.p ≤ Y^2001 := by
    rw [x.seed_mul]
    exact hm.trans (((Nat.mul_le_mul_right _ (by decide : 10 ≤ 100)).trans s.plow.le).trans s.plarge)
  have hh : x.t * x.h ≤ Y^151 := by
    have ht := Nat.mul_le_mul x.pkt.base.hi x.pkt.hhi
    rw [← pow_add] at ht
    exact ht
  have hv : val (x.t,x.r*x.h) = x.seed := (Nat.mul_assoc _ _ _).symm
  have hd : x.t*x.h ∣ val (x.t,x.r*x.h) :=
    ⟨x.r,show x.t*(x.r*x.h) = x.t*x.h*x.r by ring⟩
  refine ⟨h,rfl,hh,⟨?_,?_,?_,?_⟩,⟨Nat.mul_pos x.pkt.base.pos x.pkt.hpos,
    powUp hh s.hy (limit_ge i),x.small_part,?_⟩⟩
  · rw [hv]
    exact x.seed_pos
  · rw [hv]
    exact Cube.factor_high s hm' x.lower he
  · rw [hv]
    exact ⟨x.p,x.seed_mul.symm⟩
  · intro p hp hpy hn
    exact x.rough s.hy hp hpy fun h' => hn (dvd_trans h' hd)
  · intro p hp hpy hn
    exact x.rough s.hy hp hpy hn

theorem cell_tracks (s : Scale Y Z d P) (x : Cell Y Z z D) (i : Fin 4) :
    Track Y (coord z x.pt i) D i (lab i x) (auxiliary i x) := by
  fin_cases i
  · exact part_track (D := D) s x.A 0 x.A.ht
      (x.fr.ub.2.trans (Nat.mul_le_mul_right _ (by decide))) (by decide)
  · exact part_track (D := D) s x.B 1 x.B.ht
      (x.raw.2.2.2.1.trans (Nat.mul_le_mul_right _ (by decide))) (by decide)
  · exact part_track (D := D) s x.C 2 x.C.ht x.fr.thirds.2 (by decide)
  · exact part_track (D := D) s x.E 3 x.E.ht
      (x.fr.fourths.2.trans (Nat.mul_le_mul_right _ (by decide))) (by decide)

theorem cell_avoid (x : Cell Y Z z D) (hR : 2*Z+10 ≤ R) (h : x.Clean H R)
    (p : ℕ) (hp : p.Prime) (hpr : R ≤ p) (hpr' : p ≤ 4*R) :
    ¬p ∣ x.topL ∧ ¬p ∣ x.topR := by
  obtain ⟨hu,hv⟩ := h.2 p hp hpr hpr'
  exact avoid_top hp (le_trans (Nat.add_le_add_right x.fr.zhi _) hR) hpr
    (x.fr.zmin.trans x.fr.zlo) hu hv (dvd_trans (dvd_mul_left _ _) x.A.small_part)
      (dvd_trans (dvd_mul_left _ _) x.B.small_part)

theorem self_sep (s : Scale Y Z d P) (x : Cell Y Z z D) (hH : H ≤ Y) (h : x.Clean H R)
    (ℓ : ℕ) : Function.Injective (edge ℓ x) := by
  have hz : z ≤ Y := x.fr.zhi.trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 10000)).trans s.scaleZ)
  have large {t r p a : ℕ} (u : Packet Y t r p a) : Y < p := by
    simpa only [pow_one] using powBelow u.plo s.hy (by decide : 1 ≤ 1376)
  have hl := distinct_left h.1 hH (s.z.trans x.fr.zlo) hz x.raw.1 x.A.prime
    (large x.A.pkt) x.A.divides x.C.divides
  have hr := distinct_right h.1 hH s.hy x.raw.1 x.B.prime
    (large x.B.pkt) x.B.divides x.E.divides
  have e : ∀ i, (edge ℓ x i).2 =
      ![(x.A.p,x.B.p),(x.A.p,x.E.p),(x.C.p,x.B.p),(x.C.p,x.E.p)] i := by
    intro i
    fin_cases i <;> rfl
  intro i j he
  apply pairs_injective hl hr
  rw [← e,← e,he]

theorem recover_edge {x y : Cell Y Z z D} (hm : x.mid = y.mid) (i : Fin 4)
    (he : edge 1 x i = edge 1 y i) : x.pt = y.pt := by
  refine Cell.recover_site (by decide : 0 < 1) (by rw [Cell.n_eq,Cell.n_eq,hm]) ?_
  fin_cases i
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr he))

def stretch (ℓ : ℕ) (e : Edge) : Edge := ((ℓ*e.1.1,ℓ*e.1.2),e.2)

theorem stretch_inj {ℓ : ℕ} (hl : 0 < ℓ) : Function.Injective (stretch ℓ) := by
  intro x y h
  obtain ⟨he,hp⟩ := Prod.mk.inj h
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  exact Prod.ext (Prod.ext (Nat.eq_of_mul_eq_mul_left hl ha)
    (Nat.eq_of_mul_eq_mul_left hl hb)) hp

theorem stretch_edge (ℓ : ℕ) (x : Cell Y Z z D) (i : Fin 4) :
    stretch ℓ (edge 1 x i) = edge ℓ x i := by
  fin_cases i <;> simp [stretch,edge,Cell.sites,Part.link,Part.tag,Nat.mul_assoc]

end HD01.Ar
end
end

-- ArEstimate
section
open Finset Real
noncomputable section
namespace HD01.Ar
open FourSieve

def spread (K c : ℝ) := 1 + 2*K*den^4 / c

theorem spread_ge {K c : ℝ} (hk : 0 ≤ K) (hc : 0 < c) : 1 ≤ spread K c :=
  le_add_of_nonneg_right (by positivity)

theorem scaled_main {Y m N : ℕ} {K c : ℝ} (hl : 1 ≤ log Y)
    (hk : 0 ≤ K) (hc : 0 < c)
    (hs : c * W m * (Y:ℝ)^2000 ≤ (N:ℝ)*(log Y)^2) :
    main K Y m * (den^4 * (log Y)^2) ≤ spread K c * N := by
  have hl' := zero_lt_one.trans_le hl
  calc
    _ = (2*K*den^4/c) * (c * W m * (Y:ℝ)^2000) / (log Y)^2 := by
      unfold main
      field_simp
    _ ≤ (2*K*den^4/c) * ((N:ℝ)*(log Y)^2) / (log Y)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
    _ = (2*K*den^4/c) * N := by rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- Conditional count for a fixed triple after summing the small divisor of the last side. -/
theorem sum_omitted {X : Type*} (T : Finset X) (f : X → ℕ × ℕ)
    {Y m N : ℕ} {K c ξ : ℝ} (hl : 1 ≤ log Y)
    (hk : 0 ≤ K) (hc : 0 < c) (hξ : 0 ≤ ξ)
    (hs : c * W m * (Y:ℝ)^2000 ≤ (N:ℝ)*(log Y)^2)
    (i : Fin 4) (a : Fin 4 → ℕ × ℕ) (U : Finset ℕ)
    (hu : ∑ t ∈ U, q t ≤ ξ * (256*fac Y i/log Y))
    (hf : ∀ x ∈ T, f x ∈ U ×ˢ Icc 1 (Y^625))
    (hb : ∀ b : ℕ × ℕ, ((T.filter fun x => f x = b).card:ℝ) ≤
      main K Y m * (raw b * ∏ j ∈ univ.erase i, raw (a j))) :
    (T.card:ℝ) ≤ spread K c * ξ * N * ∏ j ∈ univ.erase i, measure Y j (a j) := by
  let V := U ×ˢ Icc 1 (Y^625)
  let P := ∏ j ∈ univ.erase i, raw (a j)
  have hp : 0 ≤ P := prod_nonneg fun _ _ => raw_nonneg _
  have hh := main_nonneg hk Y m
  have hcard : T.card = ∑ b ∈ V, (T.filter fun x => f x = b).card :=
    card_eq_sum_card_fiberwise hf
  calc
    _ = ∑ b ∈ V, ((T.filter fun x => f x = b).card:ℝ) := by rw [hcard,Nat.cast_sum]
    _ ≤ ∑ b ∈ V, main K Y m * (raw b * P) := sum_le_sum fun b _ => hb b
    _ = main K Y m * ((∑ b ∈ V, raw b) * P) := by rw [← mul_sum,← sum_mul]
    _ ≤ main K Y m * ((ξ * budget Y i) * P) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (box_mass hl i hξ hu) hp) hh
    _ = main K Y m * (den^4 * (log Y)^2) *
        (ξ * ∏ j ∈ univ.erase i, measure Y j (a j)) := by
      unfold P
      rw [mul_assoc ξ,erase_product hl]
      ring
    _ ≤ spread K c * N * (ξ * ∏ j ∈ univ.erase i, measure Y j (a j)) :=
      mul_le_mul_of_nonneg_right (scaled_main hl hk hc hs)
        (mul_nonneg hξ (prod_nonneg fun _ _ => measure_nonneg hl _ _))
    _ = _ := by ring

end HD01.Ar
end
end

-- ArJoint
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD01.Ar
open FourSieve

variable {X : Type*}

structure Population (Y Z z H d m : ℕ) (D : Finset ℕ) (S : Finset X)
    (p : X → ℕ × ℕ) (l w : Fin 4 → X → ℕ × ℕ) (c : ℝ) : Prop where
  hy : 2 ≤ Y
  hl : 1 ≤ log Y
  hZ : 4 ≤ Z
  hz : Z ≤ z
  hz' : z ≤ 2*Z
  hH : 1 ≤ H
  hm : 0 < m
  hc : 0 < c
  hd : 0 < d
  hD : Thin Y d D
  hn : (D.card:ℝ) ≤ 4*(d:ℝ)/log Y
  hs : c * W m * (Y:ℝ)^2000 ≤ (S.card:ℝ)*(log Y)^2
  inj : Set.InjOn p (↑S : Set X)
  pt : ∀ x ∈ S, (p x).1 ≤ 10*Y^2000 ∧ m = 3*(p x).1+z*(p x).2 ∧
    Nat.gcd (p x).1 (p x).2 ≤ H
  tracks : ∀ x ∈ S, ∀ i, Track Y (coord z (p x) i) D i (l i x) (w i x)

namespace Population

variable {Y Z z H d m : ℕ} {D : Finset ℕ} {S : Finset X}
    {p : X → ℕ × ℕ} {l w : Fin 4 → X → ℕ × ℕ} {c : ℝ}
    (h : Population Y Z z H d m D S p l w c)

include h

theorem total (i : Fin 4) : ∑ a ∈ S.image (l i), measure Y i a ≤ 1 := by
  apply mass_le_one h.hl h.hd h.hD h.hn
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact mem_product.mpr ⟨(h.tracks x hx i).head,(h.tracks x hx i).full.snd h.hy⟩

theorem fixed (i : Fin 4) (a : Fin 4 → ℕ × ℕ) (b : ℕ × ℕ) (T : Finset X)
    (ht : T ⊆ S) (ha : ∀ x ∈ T, ∀ j ≠ i, l j x = a j) (hb : ∀ x ∈ T, w i x = b) :
    (T.card:ℝ) ≤ main (FP.mainConstant Z H) Y m *
      (raw b * ∏ j ∈ univ.erase i, raw (a j)) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · rw [card_empty,Nat.cast_zero]
    exact mul_nonneg (main_nonneg (zero_le_one.trans (const_ge h.hZ h.hH)) _ _)
      (mul_nonneg (raw_nonneg _) (prod_nonneg fun _ _ => raw_nonneg _))
  have mixed (y : X) (hy : y ∈ T) (j : Fin 4) :
      Divisor Y (coord z (p y) j) j (Function.update a i b j) := by
    by_cases he : j = i
    · subst j
      rw [Function.update_self,← hb y hy]
      exact (h.tracks y (ht hy) i).small
    rw [Function.update_of_ne he,← ha y hy j he]
    exact (h.tracks y (ht hy) j).full
  rw [← card_image_of_injOn (f := p) (h.inj.mono (show (↑T : Set X) ⊆ ↑S from ht))]
  refine slots_count h.hZ h.hH h.hy h.hl h.hz h.hz' h.hm i a b _ (fun j => (mixed x hx j).pos)
    (fun j => (mixed x hx j).bound) ?_ ?_
  · rw [← hb x hx]
    exact (h.tracks x (ht hx) i).short
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨h₁,h₂,h₃⟩ := h.pt u (ht hu)
  exact split_divisors _ h₁ h₂ h₃ (mixed u hu)

theorem partial_count (i : Fin 4) (a : Fin 4 → ℕ × ℕ) (T : Finset X)
    (ht : T ⊆ S) (ha : ∀ x ∈ T, ∀ j ≠ i, l j x = a j)
    (U : Finset ℕ) (hU : ∀ x ∈ T, (l i x).1 ∈ U) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hu : ∑ t ∈ U, q t ≤ ξ * (256*fac Y i/log Y)) :
    (T.card:ℝ) ≤ spread (FP.mainConstant Z H) c * ξ * S.card *
      ∏ j ∈ univ.erase i, measure Y j (a j) := by
  refine sum_omitted T (w i) h.hl (zero_le_one.trans (const_ge h.hZ h.hH))
    h.hc hξ h.hs i a U hu ?_ ?_
  · intro x hx
    have he := h.tracks x (ht hx) i
    exact mem_product.mpr ⟨he.agree.symm ▸ hU x hx,he.small.snd h.hy⟩
  intro b
  exact h.fixed i a b _ (Subset.trans (filter_subset _ _) ht)
    (fun x hx => ha x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)

theorem triple (i : Fin 4) (a : Fin 4 → ℕ × ℕ) :
    ((S.filter fun x => ∀ j ≠ i, l j x = a j).card:ℝ) ≤
      spread (FP.mainConstant Z H) c * S.card * ∏ j ∈ univ.erase i, measure Y j (a j) := by
  simpa only [mul_one] using h.partial_count i a _ (filter_subset (fun x => ∀ j ≠ i, l j x = a j) S)
    (fun _ hx => (mem_filter.mp hx).2) (heads D i)
    (fun x hx => (h.tracks x (mem_filter.mp hx).1 i).head)
    zero_le_one (head_bound h.hd h.hl h.hD h.hn i)

theorem nearby (i : Fin 4) (hi : i.val < 2) (α ε : ℝ) (t : ℕ)
    (hn : ((Grid.close D (ε*d) t).card:ℝ) ≤ (α^2/2)*(4*(d:ℝ)/log Y))
    (a : Fin 4 → ℕ × ℕ) :
    ((S.filter fun x => (∀ j ≠ i, l j x = a j) ∧
      (l i x).1 ∈ Grid.close D (ε*d) t).card:ℝ) ≤
      spread (FP.mainConstant Z H) c * α^2 * S.card * ∏ j ∈ univ.erase i, measure Y j (a j) :=
  h.partial_count i a _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2.1)
    (Grid.close D (ε*d) t) (fun _ hx => (mem_filter.mp hx).2.2) (sq_nonneg α)
    (head_local h.hd h.hl h.hD i hi α ε t hn)

end Population
end HD01.Ar
end
end
