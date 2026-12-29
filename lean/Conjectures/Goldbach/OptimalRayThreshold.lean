import Mathlib
import Conjectures.Goldbach.PrimitiveGainDivisor

/-!
Exact stabilization of integer costs on a ray for three integral balances.

We use the public theorem Conjectures.Goldbach.PrimitiveGainDivisor
(L-goldbach-primitive-gain-divisor), the labelled determinant bound of
Puniru, two equations, Theorem 1. Our block extraction implements the
projection for coordinate multiplicities in Puniru, three equations, §2.
https://github.com/Puniru01/hilbert-bases-few-equations/blob/v1.0/papers/two-equations/paper.tex
https://github.com/Puniru01/hilbert-bases-few-equations/blob/v1.1/papers/three-equations/paper.tex#L117-L153

For weighted exchange see Kerstetter and O'Neill, Lemma 3.6(b),
https://arxiv.org/abs/1909.04281. For the cutoff with the largest other
size see Huang and Morin, Theorem 3.5 (strict profit optimum),
https://optimization-online.org/wp-content/uploads/2008/05/1972.pdf.
Here all ties are allowed and sharpness is uniform in the input.
-/

namespace CostRay

open Finset
open scoped Classical

abbrev Vec := ℤ × ℤ × ℤ

def minor (x y z : Vec) : ℤ :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1) +
    x.2.2*(y.1*z.2.1-y.2.1*z.1)

variable {V : Type} [Fintype V]

def act (A : V → Vec) (y : V → ℕ) : Vec := ∑ i, y i • A i

def cost (w y : V → ℕ) : ℕ := ∑ i, w i * y i

def admissible (B : ℕ) (A : V → Vec) : Prop :=
  (∃ i j k, minor (A i) (A j) (A k) ≠ 0) ∧
    ∃ d : ℤ, 0 < d ∧ ∀ i j k, d ∣ minor (A i) (A j) (A k) ∧
      |minor (A i) (A j) (A k)| ≤ d * B

def optimum (A : V → Vec) (b : Vec) (w : V → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ t, (∃ y, act A y = t • b ∧ cost w y = f t) ∧
    ∀ y, act A y = t • b → f t ≤ cost w y

def best (f : ℕ → ℕ) (h : ℕ) : Prop :=
  0 < h ∧ ∀ t, f h * t ≤ f t * h

def sharp (B : ℕ) : ℕ := (B - 1) * (B - 2)

def additivePieces (B : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → ∃ a : ℕ, 0 < a ∧ a ≤ B ∧ a ≤ t ∧ f t = f a + f (t-a)

end CostRay

namespace CostRay

open Finset
open scoped Classical

def planeDet (u v : ℤ × ℤ) := u.1*v.2-u.2*v.1

def mixed (u v w : ℤ × ℤ) (a b c : ℤ) :=
  planeDet u v * c - planeDet u w * b + planeDet v w * a

/-- Three integral coordinates, one along the ray and two zero on it. -/
structure Frame (V : Type) (A : V → Vec) (b : Vec) (B : ℕ) where
  D : ℤ
  d : ℤ
  pos : 0 < D
  dp : 0 < d
  Q : Vec →+ (ℤ × ℤ)
  g : Vec →+ ℤ
  qb : Q b = 0
  gb : g b = D
  eq_of_zero : ∀ x, Q x = 0 → g x = 0 → x = 0
  spans : ∃ i j, planeDet (Q (A i)) (Q (A j)) ≠ 0
  bound : ∀ i j k,
    let m := mixed (Q (A i)) (Q (A j)) (Q (A k)) (g (A i)) (g (A j)) (g (A k))
    d * D^2 ∣ m ∧ |m| ≤ d * D^2 * B

end CostRay

namespace CostRay

namespace Volume

private theorem cycle (x y z : Vec) : minor x y z = minor y z x := by
  unfold minor
  ring

private theorem flip (x y z : Vec) : minor x y z = -minor x z y := by
  unfold minor
  ring

private theorem repeated (x y : Vec) : minor x x y = 0 := by
  unfold minor
  ring

/-- Integral coordinates in the frame (b,u,v), with determinant left as a factor. -/
private theorem expand (b u v x : Vec) :
    minor b u v • x =
      minor x u v • b + minor x v b • u + minor x b u • v := by
  ext <;> simp [minor, zsmul_eq_mul] <;> ring

private theorem evaluate (F : Vec →+ ℤ) (b u v x : Vec) :
    minor b u v * F x =
      minor x u v * F b + minor x v b * F u + minor x b u * F v := by
  have h := congrArg F (expand b u v x)
  simp only [map_add, map_zsmul] at h
  simpa only [zsmul_eq_mul, Int.cast_id] using h

private theorem orient {V : Type} {A : V → Vec} {b : Vec}
    (full : ∃ i j k, minor (A i) (A j) (A k) ≠ 0) (hb : b ≠ 0) :
    ∃ i j, 0 < minor b (A i) (A j) := by
  by_contra! hn
  have zero (i j : V) : minor b (A i) (A j) = 0 := by
    have h := hn j i
    rw [flip] at h
    exact le_antisymm (hn i j) (neg_nonpos.mp h)
  obtain ⟨i, j, k, h⟩ := full
  have e := expand (A i) (A j) (A k) b
  rw [zero, zero, zero, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at e
  exact hb ((smul_eq_zero.mp e).resolve_left h)

private def g (u v : Vec) : Vec →+ ℤ where
  toFun x := minor x u v
  map_zero' := by simp [minor]
  map_add' := by intro x y; simp [minor]; ring

private def Q (b u v : Vec) : Vec →+ (ℤ × ℤ) := (g v b).prod (g b u)

private theorem plane (b u v x y : Vec) :
    planeDet (Q b u v x) (Q b u v y) = minor b u v * minor b x y := by
  have h := evaluate (g b x) b u v y
  change minor b u v * minor y b x =
    minor y u v * minor b b x + minor y v b * minor u b x + minor y b u * minor v b x at h
  rw [cycle y b x, repeated, cycle u b x, cycle b x u, flip x u b,
    cycle v b x, cycle b x v] at h
  change minor x v b * minor y b u - minor x b u * minor y v b = _
  rw [h]
  ring

/-- The coordinate map multiplies each three-dimensional minor by D². -/
private theorem volume (b u v x y z : Vec) :
    mixed (Q b u v x) (Q b u v y) (Q b u v z) (g u v x) (g u v y) (g u v z) =
      minor b u v ^ 2 * minor x y z := by
  have h := evaluate (g u v) x y z b
  change minor x y z * minor b u v =
    minor b y z * minor x u v + minor b z x * minor y u v + minor b x y * minor z u v at h
  rw [flip b z x] at h
  rw [mixed, plane, plane, plane]
  change minor b u v * minor b x y * minor z u v -
    minor b u v * minor b x z * minor y u v +
    minor b u v * minor b y z * minor x u v = _
  linear_combination -(minor b u v) * h

end Volume

open Volume in
theorem frame {V : Type} [Fintype V] {A : V → Vec} {b : Vec} {B : ℕ}
    (adm : admissible B A) (hb : b ≠ 0) : Nonempty (Frame V A b B) := by
  obtain ⟨full, d, hd, bound⟩ := adm
  obtain ⟨i, j, hp⟩ := orient full hb
  let u := A i
  let v := A j
  have nz : minor b u v ≠ 0 := hp.ne'
  refine ⟨⟨minor b u v, d, hp, hd, Q b u v, g u v, ?_, rfl, ?_, ?_, ?_⟩⟩
  · change (minor b v b, minor b b u) = (0, 0)
    rw [flip b v b, repeated, repeated, neg_zero]
  · intro x hx he
    change (minor x v b, minor x b u) = (0, 0) at hx
    change minor x u v = 0 at he
    have h := expand b u v x
    rw [he, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2, zero_smul, zero_smul,
      zero_smul, add_zero, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left nz
  · refine ⟨i, j, ?_⟩
    rw [plane]
    exact mul_ne_zero nz nz
  · intro p q r
    dsimp only
    rw [volume]
    obtain ⟨div, le⟩ := bound p q r
    constructor
    · rw [mul_comm d]
      exact mul_dvd_mul_left _ div
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left le (sq_nonneg (minor b u v))).trans_eq (by ring)

end CostRay

namespace CostRay

open Finset
open scoped Classical

/-- Divisibility after taking the gcd of a whole family. -/
theorem through_gcd {ι : Type} {s : Finset ι} (f : ι → ℤ) {m w : ℤ}
    (h : ∀ i ∈ s, m ∣ f i * w) : m ∣ (s.gcd (fun i => (f i).natAbs) : ℕ) * w := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have e := Finset.gcd_mul_right (s := s) (f := fun i => (f i).natAbs) (a := w.natAbs)
  simp only [normalize_eq] at e
  rw [← e]
  apply Finset.dvd_gcd
  intro i hi
  simpa only [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (h i hi)

namespace Frame

variable {V : Type} {A : V → Vec} {b : Vec} {B : ℕ} (F : Frame V A b B)

def divisor (F : Frame V A b B) (s : Finset (V × ℕ)) : ℤ :=
  ((s ×ˢ s).gcd fun z => (planeDet (F.Q (A z.1.1)) (F.Q (A z.2.1))).natAbs : ℕ)

theorem integral (s U : Finset (V × ℕ)) (hz : (∑ i ∈ U, F.Q (A i.1)) = 0) :
    F.d * F.D^2 ∣ F.divisor s * (∑ i ∈ U, F.g (A i.1)) := by
  apply through_gcd (fun z : (V × ℕ) × (V × ℕ) => planeDet (F.Q (A z.1.1)) (F.Q (A z.2.1)))
  intro z _
  let u := F.Q (A z.1.1)
  let v := F.Q (A z.2.1)
  have vanish (x : ℤ × ℤ) : (∑ i ∈ U, planeDet x (F.Q (A i.1))) = 0 := by
    have h := congrArg (planeDet x) hz
    simpa only [planeDet, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_sub_distrib,
      Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self] using h
  have hh := Finset.dvd_sum (s := U) (fun i _ => (F.bound z.1.1 z.2.1 i.1).1)
  change _ ∣ ∑ i ∈ U, mixed u v (F.Q (A i.1)) (F.g (A z.1.1))
    (F.g (A z.2.1)) (F.g (A i.1)) at hh
  simp only [mixed, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    vanish, zero_mul, sub_zero, add_zero] at hh
  exact hh

end Frame
end CostRay

namespace CostRay

open Finset
open scoped Classical

theorem copies {V : Type} [Fintype V] (A : V → Vec) (y : V → ℕ) :
    ∃ I : Finset (V × ℕ), (∑ i ∈ I, A i.1) = act A y ∧
      (∀ U ⊆ I, ∃ z : V → ℕ, z ≤ y ∧ act A z = ∑ i ∈ U, A i.1) := by
  let I := univ.biUnion fun v : V => ({v} : Finset V) ×ˢ range (y v)
  let mult (U : Finset (V × ℕ)) (v : V) := (U.filter fun i => i.1 = v).card
  have total (U : Finset (V × ℕ)) : act A (mult U) = ∑ i ∈ U, A i.1 := by
    simpa only [act, mult, sum_const] using sum_fiberwise' U Prod.fst A
  have full (v : V) : mult I v = y v := by
    have fibre : I.filter (fun i => i.1 = v) = ({v} : Finset V) ×ˢ range (y v) := by
      ext ⟨w,k⟩
      by_cases h : w = v
      · simp [I,h]
      · simp [I,h,Ne.symm h]
    simp [mult, fibre]
  refine ⟨I, ?_, fun U hu => ⟨mult U, ?_, total U⟩⟩
  · rw [← total I, funext full]
  intro v
  rw [← full v]
  exact card_le_card (filter_subset_filter _ hu)

end CostRay

namespace CostRay

open Finset
open scoped Classical

namespace Pack

variable {ι G : Type} [AddCommGroup G] {I S : Finset ι} {Q : ι → G} {g : ι → ℤ}
  {m a : ℤ} {B : ℕ}

private theorem minimal {P : Finset ι → Prop} (h : P I) :
    ∃ S ⊆ I, P S ∧ ∀ U ⊆ S, P U → U = S := by
  let F := I.powerset.filter P
  have hi : I ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨S,hs,small⟩ := F.exists_min_image card ⟨I,hi⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  refine ⟨S,sub,hp,fun U hu hU => eq_of_subset_of_card_le hu (small U ?_)⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (hu.trans sub),hU⟩

/-- Choose a positive block, minimal even among blocks with arbitrary sign.
Removing a nonpositive block would leave a smaller positive one. -/
private theorem positive {d : ℤ} (hq : ∑ i ∈ I, Q i = 0)
    (hg : 0 < ∑ i ∈ I, g i) (hd : d ∣ ∑ i ∈ I, g i) :
    ∃ S ⊆ I, (∑ i ∈ S, Q i) = 0 ∧ 0 < ∑ i ∈ S, g i ∧ (d ∣ ∑ i ∈ S, g i) ∧
      ∀ U ⊆ S, U.Nonempty → (∑ i ∈ U, Q i) = 0 → d ∣ ∑ i ∈ U, g i → U = S := by
  let P (T : Finset ι) := (∑ i ∈ T, Q i) = 0 ∧ 0 < ∑ i ∈ T, g i ∧ d ∣ ∑ i ∈ T, g i
  obtain ⟨S,hs,⟨sq,sg,sd⟩,small⟩ := minimal (show P I from ⟨hq,hg,hd⟩)
  refine ⟨S,hs,sq,sg,sd,?_⟩
  intro U hu un uq ud
  by_cases ug : 0 < ∑ i ∈ U, g i
  · exact small U hu ⟨uq,ug,ud⟩
  have e : S \ U = S := by
    apply small _ sdiff_subset
    unfold P
    rw [sum_sdiff_eq_sub hu, sum_sdiff_eq_sub hu, sq, uq, sub_zero]
    exact ⟨rfl,by omega,dvd_sub sd ud⟩
  obtain ⟨x,hx⟩ := un
  exact ((mem_sdiff.mp (show x ∈ S \ U from e.symm ▸ hu hx)).2 hx).elim

private noncomputable def residues (Q : ι → G) (g : ι → ℤ) (m a : ℤ) (T : Finset ι) :=
  (Ico 0 a).filter fun b => ∃ U ⊆ T, U.Nonempty ∧ (∑ i ∈ U, Q i) = 0 ∧
    ∃ p : ℤ, (∑ i ∈ U, g i) = m * p ∧ p % a = b

/-- On peeling an atom, the residue of the entire set disappears. A repeated
residue would give a proper nonempty block divisible by the larger scale. -/
private theorem grow (ha : 0 < a)
    (small : ∀ U ⊆ S, U.Nonempty → (∑ i ∈ U, Q i) = 0 → m*a ∣ ∑ i ∈ U, g i → U = S)
    {T R : Finset ι} (ht : T ⊆ S) (hr : R ⊂ T) (ne : T.Nonempty)
    (hq : (∑ i ∈ T, Q i) = 0) {p : ℤ} (hp : (∑ i ∈ T, g i) = m * p) :
    residues Q g m a R ⊂ residues Q g m a T := by
  constructor
  · intro b hb
    obtain ⟨mem,U,hu,hU⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem,U,hu.trans hr.1,hU⟩
  intro sub
  have he : p % a ∈ residues Q g m a T :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha⟩,
      T,Subset.refl _,ne,hq,p,hp,rfl⟩
  obtain ⟨_,U,hu,un,uq,q,hg,heq⟩ := mem_filter.mp (sub he)
  have ut := hu.trans hr.1
  have hn : (T \ U).Nonempty := by
    by_contra! e
    exact hr.2 ((sdiff_eq_empty_iff_subset.mp e).trans hu)
  have eq : T \ U = S := by
    refine small _ (sdiff_subset.trans ht) hn ?_ ?_
    · rw [sum_sdiff_eq_sub ut, hq, uq, sub_zero]
    · rw [sum_sdiff_eq_sub ut, hp, hg, ← mul_sub]
      exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp (show q ≡ p [ZMOD a] from heq))
  obtain ⟨x,hx⟩ := un
  exact (mem_sdiff.mp (show x ∈ T \ U from eq.symm ▸ ht (ut hx))).2 hx

private theorem bound (ha : 0 < a) (sq : (∑ i ∈ S, Q i) = 0)
    (small : ∀ U ⊆ S, U.Nonempty → (∑ i ∈ U, Q i) = 0 → m*a ∣ ∑ i ∈ U, g i → U = S)
    (atoms : ∀ U ⊆ S, U.Nonempty → (∑ i ∈ U, Q i) = 0 →
      (∀ V ⊆ U, V.Nonempty → (∑ i ∈ V, Q i) = 0 → V = U) →
      ∃ p : ℤ, (∑ i ∈ U, g i) = m*p ∧ p ≤ (B : ℤ)) :
    ∃ p : ℤ, (∑ i ∈ S, g i) = m*p ∧ p ≤ a * B := by
  have est (T : Finset ι) (ht : T ⊆ S) (hq : (∑ i ∈ T, Q i) = 0) :
      ∃ p : ℤ, (∑ i ∈ T, g i) = m*p ∧ p ≤ ((residues Q g m a T).card : ℤ) * B := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with h | ne
      · exact ⟨0,by simp [h],by positivity⟩
      let P (U : Finset ι) := U.Nonempty ∧ (∑ i ∈ U, Q i) = 0
      obtain ⟨U,hu,⟨un,uq⟩,mi⟩ := minimal (show P T from ⟨ne,hq⟩)
      obtain ⟨p,hp,le⟩ := atoms U (hu.trans ht) un uq (fun V v vn vq => mi V v ⟨vn,vq⟩)
      have hr : T \ U ⊂ T := by
        obtain ⟨x,hx⟩ := un
        exact ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub (hu hx))).2 hx⟩
      obtain ⟨q,he,hb⟩ := ih _ hr (hr.1.trans ht) (by rw [sum_sdiff_eq_sub hu,hq,uq,sub_zero])
      have total : (∑ i ∈ T, g i) = m * (q+p) := by
        rw [← sum_sdiff hu, he, hp, mul_add]
      have step := card_lt_card (grow ha small ht hr ne hq total)
      have cs : ((residues Q g m a (T \ U)).card : ℤ) + 1 ≤ (residues Q g m a T).card := by omega
      refine ⟨_,total,le_trans (add_le_add hb le) ?_⟩
      simpa [add_mul] using mul_le_mul_of_nonneg_right cs (Int.natCast_nonneg B)
  obtain ⟨p,hp,le⟩ := est S (Subset.refl _) sq
  refine ⟨p,hp,le.trans (mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg B))⟩
  have l : (residues Q g m a S).card ≤ (Ico 0 a).card := card_le_card (filter_subset _ _)
  rw [Int.card_Ico] at l
  omega

end Pack

theorem extract_block {ι : Type} {G : Type} [AddCommGroup G] {I : Finset ι}
    {Q : ι → G} {g : ι → ℤ} {m a : ℤ} {B t : ℕ}
    (hm : 0 < m) (ha : 0 < a) (ht : 0 < t) (q0 : (∑ i ∈ I, Q i) = 0)
    (gt : (∑ i ∈ I, g i) = (t : ℤ) * (m * a))
    (atoms : ∀ U ⊆ I, U.Nonempty → (∑ i ∈ U, Q i) = 0 →
      (∀ V ⊆ U, V.Nonempty → (∑ i ∈ V, Q i) = 0 → V = U) →
      ∃ p : ℤ, (∑ i ∈ U, g i) = m*p ∧ p ≤ (B : ℤ)) :
    ∃ S ⊆ I, (∑ i ∈ S, Q i) = 0 ∧ ∃ u : ℕ, 0 < u ∧ u ≤ B ∧ u ≤ t ∧
      (∑ i ∈ S, g i) = (u : ℤ) * (m*a) := by
  by_cases h : t ≤ B
  · exact ⟨I,Subset.refl _,q0,t,ht,h,le_rfl,gt⟩
  have hg : 0 < ∑ i ∈ I, g i := by rw [gt]; positivity
  have hd : m * a ∣ ∑ i ∈ I, g i := by rw [gt]; exact dvd_mul_left _ _
  obtain ⟨S,hs,sq,sg,⟨u,hu⟩,small⟩ := Pack.positive q0 hg hd
  obtain ⟨p,hp,le⟩ := Pack.bound ha sq small (fun U v => atoms U (v.trans hs))
  rw [hu] at sg hp
  have pos := pos_of_mul_pos_right sg (mul_nonneg hm.le ha.le)
  have ub : u ≤ (B : ℤ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hm ha)
    rw [hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left le hm.le
  exact ⟨S,hs,sq,u.toNat,by omega,by omega,by omega,by rw [hu,Int.toNat_of_nonneg pos.le,mul_comm]⟩

end CostRay

namespace CostRay

open Finset
open scoped Classical

namespace Opt

variable {V : Type} [Fintype V]

private theorem act_add (A : V → Vec) (x y : V → ℕ) :
    act A (x+y) = act A x + act A y := by
  simp only [act, Pi.add_apply, add_smul, sum_add_distrib]

private theorem cost_add (w x y : V → ℕ) :
    cost w (x+y) = cost w x + cost w y := by
  simp only [cost, Pi.add_apply, mul_add, sum_add_distrib]

end Opt

theorem solve {V : Type} [Fintype V] {A : V → Vec} {b : Vec} {x : V → ℕ}
    (one : act A x = b) (w : V → ℕ) : ∃ f, optimum A b w f := by
  have feasible (t : ℕ) : ∃ n, ∃ y, act A y = t • b ∧ cost w y = n := by
    refine ⟨_, fun i => t * x i, ?_, rfl⟩
    rw [← one]
    simp only [act, mul_smul, Finset.smul_sum]
  refine ⟨fun t => Nat.find (feasible t), fun t => ⟨Nat.find_spec (feasible t), ?_⟩⟩
  intro y hy
  exact Nat.find_min' (feasible t) ⟨y, hy, rfl⟩

theorem pieces {V : Type} [Fintype V] {A : V → Vec} {b : Vec} {B : ℕ}
    {w : V → ℕ} {f : ℕ → ℕ} (opt : optimum A b w f)
    (cut : ∀ (t : ℕ) (y : V → ℕ), 0 < t → act A y = t • b →
      ∃ (a : ℕ) (z : V → ℕ), 0 < a ∧ a ≤ B ∧ a ≤ t ∧ z ≤ y ∧ act A z = a • b) :
    f 0 = 0 ∧ (∀ i j, f (i+j) ≤ f i + f j) ∧ additivePieces B f := by
  have subadd (i j : ℕ) : f (i+j) ≤ f i + f j := by
    obtain ⟨x, hx, cx⟩ := (opt i).1
    obtain ⟨y, hy, cy⟩ := (opt j).1
    have h := (opt (i+j)).2 (x+y) (by rw [Opt.act_add, hx, hy, add_smul])
    rwa [Opt.cost_add, cx, cy] at h
  refine ⟨?_, subadd, ?_⟩
  · simpa [cost] using (opt 0).2 0 (by simp [act])
  · intro t ht
    obtain ⟨y, hy, cy⟩ := (opt t).1
    obtain ⟨a, z, ha, hB, hat, hzy, hz⟩ := cut t y ht hy
    refine ⟨a, ha, hB, hat, le_antisymm ?_ ?_⟩
    · simpa only [Nat.add_sub_of_le hat] using subadd a (t-a)
    · -- Removing a feasible part leaves a feasible remainder at the complementary scale.
      have rest : act A (y-z) = (t-a) • b := by
        apply add_left_cancel (a := a • b)
        rw [← hz, ← Opt.act_add, add_tsub_cancel_of_le hzy, hy, hz, ← add_smul,
          Nat.add_sub_of_le hat]
      have h := Nat.add_le_add ((opt a).2 z hz) ((opt (t-a)).2 (y-z) rest)
      rwa [← Opt.cost_add, add_tsub_cancel_of_le hzy, cy] at h

end CostRay

namespace CostRay

open Finset
open scoped Classical

namespace Transient

variable {B h K : ℕ} {f : ℕ → ℕ}

/-- Minimizing the average cost on the available pieces suffices. -/
theorem exists_best (hB : 0 < B) (split : additivePieces B f) : ∃ h, h ≤ B ∧ best f h := by
  obtain ⟨h, hh, hs⟩ := (Icc 1 B).exists_min_image (fun i => (f i : ℚ) / (i : ℚ))
    ⟨1, mem_Icc.mpr ⟨le_rfl, hB⟩⟩
  obtain ⟨hp, hb⟩ := mem_Icc.mp hh
  refine ⟨h, hb, hp, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t = 0
    · simp [ht]
    obtain ⟨a, ha, hle, hat, eq⟩ := split t (Nat.pos_of_ne_zero ht)
    have low : f h * a ≤ f a * h := by
      have e := (div_le_div_iff₀ (show (0 : ℚ) < h by positivity) (show (0 : ℚ) < a by positivity)).mp
        (hs a (mem_Icc.mpr ⟨ha, hle⟩))
      exact_mod_cast e
    have e := Nat.add_le_add low (ih (t-a) (by omega))
    rwa [← mul_add, ← add_mul, Nat.add_sub_of_le hat, ← eq] at e

/-- Every positive summand of an additive split of a best period is best. -/
theorem best_part (bh : best f h) {a : ℕ} (ha : 0 < a) (le : a ≤ h)
    (eq : f h = f a + f (h-a)) : best f a := by
  have tie : f a * h = f h * a := by
    have x := bh.2 a
    have y := bh.2 (h-a)
    have e : f a * h + f (h-a) * h = f h * a + f h * (h-a) := by
      rw [← add_mul, ← eq, ← mul_add, Nat.add_sub_of_le le]
    omega
  refine ⟨ha, fun t => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ bh.1
  rw [mul_right_comm (f a) t h, tie, mul_right_comm (f h) a t, mul_right_comm (f t) a h]
  exact Nat.mul_le_mul_right a (bh.2 t)

/-- Optimal pieces remain removable through a nested optimal split. -/
private theorem cut (sub : ∀ i j, f (i+j) ≤ f i + f j) {n u a : ℕ}
    (un : u ≤ n) (au : a ≤ u) (hu : f n = f u + f (n-u)) (ha : f u = f a + f (u-a)) :
    f n = f a + f (n-a) := by
  have l := sub a (n-a)
  rw [Nat.add_sub_of_le (au.trans un)] at l
  have r := sub (u-a) (n-u)
  rw [show u-a+(n-u) = n-a by omega] at r
  omega

/-- Failure to extend by h precludes removing any positive multiple of h
from the optimum at t+h. -/
private theorem no_multiple (zero : f 0 = 0) (sub : ∀ i j, f (i+j) ≤ f i + f j)
    (bh : best f h) {t : ℕ} (bad : f (t+h) ≠ f t + f h) :
    ∀ a ≤ t+h, h ∣ a → f (t+h) = f a + f (t+h-a) → a = 0 := by
  have copies (k : ℕ) : f (h*k) ≤ f h * k := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [Nat.mul_succ, Nat.mul_succ (f h)]
      exact (sub _ _).trans (Nat.add_le_add_right ih _)
  intro a ha hd eq
  obtain ⟨k, rfl⟩ := hd
  cases k with
  | zero => simp
  | succ k =>
    have low : f h * (k+1) ≤ f (h*(k+1)) := by
      apply Nat.le_of_mul_le_mul_right _ bh.1
      rw [mul_assoc, mul_comm (k+1) h]
      exact bh.2 _
    rw [Nat.mul_succ, Nat.mul_succ] at low
    rw [Nat.mul_succ] at ha eq
    rw [Nat.add_sub_add_right] at eq
    have cost := sub (h*k) (t-h*k)
    rw [Nat.add_sub_of_le (by omega : h*k ≤ t)] at cost
    have := copies k
    have := sub t h
    omega

/- The modular exchange follows Kerstetter and O'Neill (Lemma 3.6(b), p. 6,
https://arxiv.org/pdf/1909.04281). We count residues of all removable pieces.
Peeling off one optimal piece removes at least one residue on failure of periodicity. -/
private def residues (f : ℕ → ℕ) (h n : ℕ) : Finset ℕ :=
  (range h).filter fun r => ∃ a ≤ n, a % h = r ∧ f n = f a + f (n-a)

private theorem residue_bound (zero : f 0 = 0) (sub : ∀ i j, f (i+j) ≤ f i + f j)
    (split : additivePieces B f) (hp : 0 < h) (hk : ∀ a ≤ B, a ≠ h → a ≤ K)
    (n : ℕ) (safe : ∀ a ≤ n, h ∣ a → f n = f a + f (n-a) → a = 0) :
    n + K ≤ (residues f h n).card * K := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have own : n % h ∈ residues f h n :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hp), n, le_rfl, rfl, by simp [zero]⟩
    by_cases hn : n = 0
    · have bound := Nat.mul_le_mul_right K (card_pos.mpr ⟨_, own⟩)
      simpa [hn] using bound
    obtain ⟨a, ha, ab, an, eq⟩ := split n (Nat.pos_of_ne_zero hn)
    have ak : a ≤ K := hk a ab (by
      intro e
      exact ha.ne' (safe a an (e ▸ dvd_refl _) eq))
    let u := n-a
    have lt : u < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) ha
    have eu : f n = f u + f (n-u) := by
      unfold u
      rw [Nat.sub_sub_self an, add_comm]
      exact eq
    have inherit_cut (i) (hi : i ≤ u) (he : f u = f i + f (u-i)) :
        f n = f i + f (n-i) := cut sub lt.le hi eu he
    have smaller := ih u lt (fun i hi d he => safe i (hi.trans lt.le) d (inherit_cut i hi he))
    have strict : residues f h u ⊂ residues f h n := by
      constructor
      · intro r hr
        obtain ⟨mem, i, hi, e, he⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem, i, hi.trans lt.le, e, inherit_cut i hi he⟩
      · intro rev
        obtain ⟨_, i, hi, e, he⟩ := mem_filter.mp (rev own)
        have le := hi.trans lt.le
        have d : h ∣ n-i := (Nat.modEq_iff_dvd' le).mp e
        have eq' : f n = f (n-i) + f (n-(n-i)) := by
          rw [Nat.sub_sub_self le, add_comm]
          exact inherit_cut i hi he
        have := safe (n-i) (Nat.sub_le _ _) d eq'
        omega
    have count := Nat.mul_le_mul_right K (Nat.succ_le_of_lt (card_lt_card strict))
    rw [Nat.succ_mul] at count
    unfold u at smaller count
    omega

/-- If h = B, avoiding h tightens the bound on each piece to B-1.
For h < B the smaller number of residue classes compensates. -/
private theorem sharp_bound (hB : 0 < B) (hb : h ≤ B) {t : ℕ} (ht : sharp B ≤ t) :
    let K := if h = B then B-1 else B
    h*K < t+h+K := by
  have id : sharp B + B = (B-1)*(B-1) + 1 := by
    unfold sharp
    by_cases one : B = 1
    · simp [one]
    calc
      _ = (B-1)*(B-2+1)+1 := by rw [mul_add, mul_one]; omega
      _ = _ := by rw [show B-2+1 = B-1 by omega]
  dsimp only
  split
  · next eq =>
      subst h
      have e : B * (B-1) = (B-1)*(B-1) + (B-1) := by
        rw [← Nat.succ_mul, show (B-1).succ = B by omega]
      omega
  · next ne =>
      have e : h*B = h*(B-1) + h := by rw [← Nat.mul_succ, show (B-1).succ = B by omega]
      have := Nat.mul_le_mul_right (B-1) (show h ≤ B-1 by omega)
      omega

theorem bounded (hB : 0 < B) (zero : f 0 = 0) (sub : ∀ i j, f (i+j) ≤ f i + f j)
    (split : additivePieces B f) (bh : best f h) (hb : h ≤ B) {t : ℕ} (ht : sharp B ≤ t) :
    f (t+h) = f t + f h := by
  by_contra bad
  let K := if h = B then B-1 else B
  have hk : ∀ a ≤ B, a ≠ h → a ≤ K := by
    intro a le ne
    unfold K
    split <;> omega
  have count := residue_bound zero sub split bh.1 hk (t+h) (no_multiple zero sub bh bad)
  have card : (residues f h (t+h)).card ≤ h := (card_filter_le _ _).trans (card_range h).le
  exact (sharp_bound hB hb ht).not_ge (count.trans (Nat.mul_le_mul_right _ card))

end Transient

/-- Every best period is exact from the same threshold, including periods
larger than the available pieces. -/
theorem transient {B : ℕ} {f : ℕ → ℕ} (hB : 0 < B) (zero : f 0 = 0)
    (sub : ∀ i j, f (i+j) ≤ f i + f j) (split : additivePieces B f) :
    (∃ h, h ≤ B ∧ best f h) ∧ (∀ h, best f h → ∀ t ≥ sharp B, f (t+h) = f t + f h) := by
  refine ⟨Transient.exists_best hB split, ?_⟩
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro bh t ht
    by_cases small : h ≤ B
    · exact Transient.bounded hB zero sub split bh small ht
    obtain ⟨a, ap, ab, ah, eq⟩ := split h bh.1
    have left := Transient.best_part bh ap ah eq
    have right : best f (h-a) := by
      apply Transient.best_part bh (by omega) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self ah, add_comm]
      exact eq
    have e := ih a (by omega) left t ht
    have e' := ih (h-a) (by omega) right (t+a) (by omega)
    rw [show t+h = t+a+(h-a) by omega, e', e, eq, add_assoc]

end CostRay

namespace CostRay

open Finset
open scoped Classical

namespace Sharp

/-- The last two coordinates force the two auxiliary variables to equal t. -/
def columns (B : ℕ) : Fin 5 → Vec :=
  ![(1,0,0), (↑(B-1 : ℕ),0,0), (↑B,0,0), (0,1,0), (0,0,1)]

def target : Vec := (1,1,1)

def prices (B : ℕ) : Fin 5 → ℕ := ![B,1,0,0,0]

lemma axis (B : ℕ) (hB : 3 ≤ B) (i : Fin 5) :
    (∃ a : ℤ, |a| ≤ B ∧ columns B i = (a,0,0)) ∨
      columns B i = (0,1,0) ∨ columns B i = (0,0,1) := by
  fin_cases i
  · exact Or.inl ⟨1, by rw [abs_one]; omega, rfl⟩
  · exact Or.inl ⟨↑(B-1 : ℕ), by rw [abs_of_nonneg (by positivity)]; omega, rfl⟩
  · exact Or.inl ⟨↑B, by rw [abs_of_nonneg (by positivity)], rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma valid (B : ℕ) (hB : 3 ≤ B) : admissible B (columns B) := by
  refine ⟨⟨0,3,4, ?_⟩, 1, by decide, fun i j k => ⟨one_dvd _, ?_⟩⟩
  · change (1 : ℤ) ≠ 0
    exact one_ne_zero
  · rcases axis B hB i with ⟨u,hu,hi⟩ | hi | hi <;>
      rcases axis B hB j with ⟨v,hv,hj⟩ | hj | hj <;>
      rcases axis B hB k with ⟨z,hz,hk⟩ | hk | hk <;>
      simp [hi, hj, hk, minor] <;> assumption

lemma output (B : ℕ) (y : Fin 5 → ℕ) :
    act (columns B) y =
      (↑(y 0 + y 1 * (B-1) + y 2 * B), ↑(y 3), ↑(y 4)) := by
  ext <;> simp [act, Fin.sum_univ_succ, columns, add_assoc, nsmul_eq_mul]

lemma pay (B : ℕ) (y : Fin 5 → ℕ) : cost (prices B) y = B * y 0 + y 1 := by
  simp [cost, prices, Fin.sum_univ_succ]

lemma realize (B a p q t : ℕ) (h : a + p * (B-1) + q * B = t) :
    act (columns B) ![a,p,q,t,t] = t • target := by
  rw [output]
  simp [target, h]

lemma upper {B : ℕ} {f : ℕ → ℕ} (hf : optimum (columns B) target (prices B) f)
    (p q t : ℕ) (h : p * (B-1) + q * B = t) : f t ≤ p := by
  have hu := (hf t).2 _ (realize B 0 p q t (by rw [zero_add, h]))
  simpa [pay] using hu

/-- The number immediately below the threshold is not a sum of the two
large denominations. Count the terms first, then bound their total. -/
lemma gap (B : ℕ) (hB : 3 ≤ B) (p q : ℕ) :
    p * (B-1) + q * B ≠ sharp B - 1 := by
  intro he
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hB
  subst B
  have h1 : 3 + m - 1 = m + 2 := by omega
  have h2 : 3 + m - 2 = m + 1 := by omega
  rw [sharp, h1, h2] at he
  have e : p * (m+2) + q * (3+m) + 1 = (m+2)*(m+1) := by
    have h : 0 < (m+2)*(m+1) := by positivity
    omega
  have hl : p + q < m + 1 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (m+2) hh
    nlinarith
  have := Nat.mul_le_mul_left (m+2) (show p + q + 1 ≤ m+1 by omega)
  nlinarith

lemma bound {B : ℕ} (hB : 3 ≤ B) {f : ℕ → ℕ}
    (hf : optimum (columns B) target (prices B) f) : B ≤ f (sharp B - 1) := by
  obtain ⟨y, hy, hw⟩ := (hf (sharp B - 1)).1
  rw [output] at hy
  have h : y 0 + y 1 * (B-1) + y 2 * B = sharp B - 1 := by
    have he := congrArg Prod.fst hy
    simp [target] at he
    exact_mod_cast he
  have hpos : 0 < y 0 := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_add] at h
    exact gap B hB (y 1) (y 2) h
  rw [← hw, pay]
  exact (Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_right _ _)

end Sharp

open Sharp

theorem sharp_lower (B : ℕ) (hB : 3 ≤ B) :
    ∃ (A : Fin 5 → Vec) (b : Vec) (w : Fin 5 → ℕ) (x : Fin 5 → ℕ),
      admissible B A ∧ act A x = b ∧ ∀ f : ℕ → ℕ, optimum A b w f →
      best f B ∧ f (sharp B - 1 + B) < f (sharp B - 1) + f B := by
  refine ⟨columns B, target, prices B, ![1,0,0,1,1], valid B hB, ?_, ?_⟩
  · simpa using realize B 1 0 0 1 (by simp)
  intro f hf
  have hzero := Nat.eq_zero_of_le_zero (upper hf 0 1 B (by simp))
  have hs : sharp B - 1 + B = (B-1) * (B-1) := by
    have hp : 0 < (B-1)*(B-2) := Nat.mul_pos (by omega) (by omega)
    have e : (B-1)*(B-1) = (B-1)*(B-2) + (B-1) := by
      rw [← Nat.mul_succ, show (B-2).succ = B-1 by omega]
    unfold sharp
    omega
  have hu := upper hf (B-1) 0 (sharp B - 1 + B) (by simp [hs])
  have hl := bound hB hf
  exact ⟨⟨by omega, fun t => by simp [hzero]⟩, by omega⟩

end CostRay

namespace CostRay

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {A : V → Vec} {b : Vec} {B : ℕ}

namespace Frame

/-- Lift a bounded primitive two-row estimate through the ray. The common
divisor of all projected minors serves both to clear denominators of possible
block lengths and to retain the exact bound from the original columns. -/
theorem cut (F : Frame V A b B) {x : V → ℕ} (one : act A x = b)
    (t : ℕ) (y : V → ℕ) (ht : 0 < t) (hy : act A y = t • b) :
    ∃ (u : ℕ) (z : V → ℕ), 0 < u ∧ u ≤ B ∧ u ≤ t ∧ z ≤ y ∧ act A z = u • b := by
  obtain ⟨I,eq,pick⟩ := copies A y
  let s := I ∪ (univ ×ˢ ({0} : Finset ℕ))
  let q := fun i : V × ℕ => F.Q (A i.1)
  let g := fun i : V × ℕ => F.g (A i.1)
  let δ := F.divisor s
  let m := F.d * F.D^2
  have hm : 0 < m := mul_pos F.dp (pow_pos F.pos _)
  have sub : I ⊆ s := subset_union_left
  have span : ∃ i ∈ s, ∃ j ∈ s, planeDet (q i) (q j) ≠ 0 := by
    obtain ⟨i,j,h⟩ := F.spans
    exact ⟨(i,0),by simp [s],(j,0),by simp [s],h⟩
  have pos : 0 < δ := by
    obtain ⟨i,hi,j,hj,ne⟩ := id span
    refine lt_of_le_of_ne (Int.natCast_nonneg _) ?_
    intro h
    have dvd : δ ∣ planeDet (q i) (q j) := by
      apply Int.natAbs_dvd_natAbs.mp
      unfold δ divisor
      rw [Int.natAbs_natCast]
      exact Finset.gcd_dvd (show (i,j) ∈ s ×ˢ s from mem_product.mpr ⟨hi,hj⟩)
    rw [← h,zero_dvd_iff] at dvd
    exact ne dvd
  have nd : m ∣ δ * F.D := by
    obtain ⟨J, hj, _⟩ := copies A x
    have hq : ∑ i ∈ J, F.Q (A i.1) = 0 := by rw [← map_sum, hj, one, F.qb]
    have rd := F.integral s J hq
    rw [← map_sum, hj, one, F.gb] at rd
    exact rd
  obtain ⟨a,ha⟩ := nd
  have ap : 0 < a := pos_of_mul_pos_right ((mul_pos pos F.pos).trans_eq ha) hm.le
  have qz : ∑ i ∈ I, q i = 0 := by
    unfold q
    rw [← map_sum, eq, hy, map_nsmul, F.qb, smul_zero]
  have ge : (∑ i ∈ I, δ * g i) = (t : ℤ) * (m*a) := by
    unfold g
    rw [← mul_sum, ← map_sum, eq, hy, map_nsmul, F.gb, nsmul_eq_mul, ← ha]
    ring
  have atoms (U) (hu : U ⊆ I) (ne : U.Nonempty) (hz : (∑ i ∈ U, q i) = 0)
      (minim : ∀ W ⊆ U, W.Nonempty → (∑ i ∈ W, q i) = 0 → W = U) :
      ∃ p : ℤ, (∑ i ∈ U, δ * g i) = m*p ∧ p ≤ (B : ℤ) := by
    obtain ⟨p,hp⟩ := F.integral s U hz
    have bnd : δ * |∑ i ∈ U, g i| ≤ m * B :=
      Conjectures.Goldbach.PrimitiveGainDivisor (V × ℕ) s U q g (m * B) ne hz minim (hu.trans sub) span
        (fun i _ j _ k _ => (F.bound i.1 j.1 k.1).2)
    rw [← mul_sum]
    refine ⟨p,hp,le_of_mul_le_mul_left ?_ hm⟩
    exact (show m*p = δ * ∑ i ∈ U, g i from hp.symm).trans_le
      ((mul_le_mul_of_nonneg_left (le_abs_self _) pos.le).trans bnd)
  obtain ⟨S,hS,hs,u,pu,ub,ut,vs⟩ := extract_block hm ap ht qz ge atoms
  obtain ⟨z,zle,ez⟩ := pick S hS
  refine ⟨u,z,pu,ub,ut,zle,sub_eq_zero.mp (F.eq_of_zero _ ?_ ?_)⟩
  · rw [map_sub, ez, map_sum, map_nsmul, F.qb, smul_zero, sub_zero]
    exact hs
  · rw [map_sub, ez, map_sum, map_nsmul, F.gb, nsmul_eq_mul, sub_eq_zero]
    apply mul_left_cancel₀ pos.ne'
    rw [← mul_sum, ← ha, mul_left_comm (u : ℤ)] at vs
    exact vs

end Frame
end CostRay

namespace CostRay

/-- The least starting index for all optimal average periods, uniformly in
the right hand side, number of variables and nonnegative costs. -/
theorem threshold (B N : ℕ) (hB : 0 < B) :
    (∀ (V : Type) [Fintype V] (A : V → Vec) (b : Vec) (w x : V → ℕ),
      admissible B A → act A x = b →
        ∃ f, optimum A b w f ∧ (∃ h, h ≤ B ∧ best f h) ∧
          ∀ h, best f h → ∀ t ≥ N, f (t+h) = f t + f h) ↔ sharp B ≤ N := by
  constructor
  · intro univ
    by_contra! h
    have big : 3 ≤ B := by
      by_contra! hb
      have he : B - 2 = 0 := by omega
      simp [sharp, he] at h
    obtain ⟨A,b,w,x,adm,one,bad⟩ := sharp_lower B big
    obtain ⟨f,opt,_,per⟩ := univ (Fin 5) A b w x adm one
    obtain ⟨bestB,lt⟩ := bad f opt
    exact lt.ne (per B bestB _ (Nat.le_sub_one_of_lt h))
  · intro le V _ A b w x adm one
    obtain ⟨f,opt⟩ := solve one w
    have cut : ∀ (t : ℕ) (y : V → ℕ), 0 < t → act A y = t • b →
        ∃ (a : ℕ) (z : V → ℕ), 0 < a ∧ a ≤ B ∧ a ≤ t ∧ z ≤ y ∧ act A z = a • b := by
      by_cases hb : b = 0
      · intro t y ht _
        exact ⟨1, 0, Nat.zero_lt_one, hB, ht, fun i => Nat.zero_le _, by simp [act, hb]⟩
      obtain ⟨F⟩ := frame adm hb
      exact F.cut one
    obtain ⟨hz,sub,spl⟩ := pieces opt cut
    obtain ⟨exist,per⟩ := transient hB hz sub spl
    exact ⟨f,opt,exist,fun h bh t ht => per h bh t (le.trans ht)⟩

end CostRay

theorem Conjectures.Goldbach.OptimalRayThreshold : (by
  classical
  exact ∀ B N : ℕ, 0 < B →
    let det := fun x y z : ℤ × ℤ × ℤ =>
      x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - x.2.1*(y.1*z.2.2-y.2.2*z.1) +
        x.2.2*(y.1*z.2.1-y.2.1*z.1)
    let best := fun (f : ℕ → ℕ) (h : ℕ) =>
      0 < h ∧ ∀ t, f h * t ≤ f t * h
    ((∀ (V : Type) [Fintype V] (A : V → ℤ × ℤ × ℤ) (b : ℤ × ℤ × ℤ) (w x : V → ℕ),
      let act := fun y : V → ℕ => ∑ i, y i • A i
      let cost := fun y : V → ℕ => ∑ i, w i * y i
      (∃ i j k, det (A i) (A j) (A k) ≠ 0) ∧
        (∃ d : ℤ, 0 < d ∧ ∀ i j k, d ∣ det (A i) (A j) (A k) ∧
          |det (A i) (A j) (A k)| ≤ d * B) →
      act x = b →
      ∃ f : ℕ → ℕ,
        (∀ t : ℕ, (∃ y, act y = t • b ∧ cost y = f t) ∧
          ∀ y, act y = t • b → f t ≤ cost y) ∧
        (∃ h, h ≤ B ∧ best f h) ∧
        (∀ h, best f h → ∀ t ≥ N, f (t+h) = f t + f h)) ↔
      (B-1)*(B-2) ≤ N)) := by
  intro B N hB
  exact CostRay.threshold B N hB
