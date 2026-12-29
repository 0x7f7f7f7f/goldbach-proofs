import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Shift35
open Finset

private theorem div_mod_unique {i j d : ℕ} (h : i / d = j / d) (e : i ≡ j [MOD d]) :
    i = j := by
  calc
    i = i % d + d * (i / d) := (Nat.mod_add_div i d).symm
    _ = j % d + d * (j / d) := by rw [show i % d = j % d from e, h]
    _ = j := Nat.mod_add_div j d

private theorem affine_cancel {i j L u o : ℕ} (h : L.Coprime u)
    (e : (i*u+o) % L = (j*u+o) % L) : i ≡ j [MOD L] := by
  apply Nat.ModEq.cancel_right_of_coprime h.gcd_eq_one
  exact Nat.ModEq.add_right_cancel' o e

theorem uniform (q L K u v o t r c : ℕ) (hl : 0 < L) (hk : 0 < K)
    (hlq : L ∣ q) (hkq : K ∣ q) (hu : L.Coprime u) (hv : K.Coprime v)
    (hr : r * Nat.gcd L K ≤ L) (hc : c ≤ K) :
    ((Finset.range q).filter (fun j =>
      (j*u+o) % L < r * Nat.gcd L K ∧ (j*v+t) % K < c)).card =
      q / Nat.lcm L K * r * c := by
  let d := Nat.gcd L K
  let M := Nat.lcm L K
  let F := fun j : ℕ => (j*u+o) % L
  let G := fun j : ℕ => (j*v+t) % K
  have hd : 0 < d := Nat.gcd_pos_of_pos_left K hl
  have hm : 0 < M := Nat.lcm_pos hl hk
  have hdL : d ∣ L := Nat.gcd_dvd_left L K
  have hdK : d ∣ K := Nat.gcd_dvd_right L K
  have hmq : M ∣ q := Nat.lcm_dvd hlq hkq
  have hvol : L / d * K = M := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.mul_assoc, Nat.mul_comm d (L / d), Nat.div_mul_cancel hdL]
    exact (Nat.gcd_mul_lcm L K).symm
  let tag : ℕ → (ℕ × ℕ) × ℕ := fun j => ((j / M, F j / d), G j)
  have inj : Function.Injective tag := by
    intro i j e
    have h₀ : i / M = j / M := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) e
    have h₁ : F i / d = F j / d := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) e
    have h₂ : G i = G j := congrArg Prod.snd e
    have hK : i ≡ j [MOD K] := affine_cancel (o := t) hv h₂
    have hD : i ≡ j [MOD d] := hK.of_dvd hdK
    have hF : F i ≡ F j [MOD d] := by
      change ((i*u+o) % L) % d = ((j*u+o) % L) % d
      rw [Nat.mod_mod_of_dvd _ hdL, Nat.mod_mod_of_dvd _ hdL]
      exact (hD.mul_right u).add_right o
    have hL : i ≡ j [MOD L] := affine_cancel (o := o) hu (div_mod_unique h₁ hF)
    exact div_mod_unique h₀ (Nat.mod_lcm hL hK)
  let rect := fun a b : ℕ => (range (q / M) ×ˢ range a) ×ˢ range b
  have tags (j a b : ℕ) : tag j ∈ rect a b ↔ j < q ∧ F j < a*d ∧ G j < b := by
    simp only [tag, rect, mem_product, mem_range, Nat.div_lt_iff_lt_mul hm,
      Nat.div_mul_cancel hmq, Nat.div_lt_iff_lt_mul hd, and_assoc]
  have size (a b : ℕ) : (rect a b).card = q / M * a * b := by
    simp only [rect, card_product, card_range]
  have full : (range q).image tag = rect (L / d) K := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      rw [tags, Nat.div_mul_cancel hdL]
      exact ⟨mem_range.mp hj, Nat.mod_lt _ hl, Nat.mod_lt _ hk⟩
    · rw [card_image_of_injective _ inj, card_range, size, Nat.mul_assoc, hvol,
        Nat.div_mul_cancel hmq] <;> exact le_rfl
  have sub : rect r c ⊆ rect (L / d) K :=
    product_subset_product (product_subset_product (Finset.Subset.refl _)
      (range_mono ((Nat.le_div_iff_mul_le hd).mpr hr))) (range_mono hc)
  let s := (range q).filter (fun j => F j < r*d ∧ G j < c)
  have im : s.image tag = rect r c := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      obtain ⟨hjq, hjc⟩ := mem_filter.mp hj
      exact (tags _ _ _).mpr ⟨mem_range.mp hjq, hjc⟩
    · intro z hz
      have h := sub hz
      rw [← full] at h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, ((tags _ _ _).mp hz).2⟩, rfl⟩
  change s.card = q / M * r * c
  rw [← card_image_of_injective s inj, im, size]

end Shift35

open Finset
namespace Shift35

/-- Lower-left and upper-right rounding give the two pieces of the sharp bound. -/
theorem corner (X Y : ℕ → Finset ℕ) (mx : Monotone X) (my : Monotone Y)
    (L K d M a b : ℕ) (hd : 0 < d) (hL : d ∣ L) (hK : d ∣ K)
    (ha : a ≤ L) (hb : b ≤ K)
    (hx : ∀ r c, r*d ≤ L → c ≤ K → (X (r*d) ∩ Y c).card = M*r*c)
    (hy : ∀ r c, r*d ≤ K → c ≤ L → (Y (r*d) ∩ X c).card = M*r*c) :
    let A := a/d
    let C := b/d
    let s := a % d
    let t := b % d
    M*(d*A*C + A*t + C*s + (s+t-d)) ≤ (X a ∩ Y b).card := by
  intro A C s t
  have as' : A*d+s = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a d
  have ct : C*d+t = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b d
  have hs : s < d := Nat.mod_lt _ hd
  have ht : t < d := Nat.mod_lt _ hd
  have hlow : A*d ≤ a := by omega
  have klow : C*d ≤ b := by omega
  have recBound (x y : ℕ) (h1 : x*d ≤ L) (h2 : y*d ≤ K)
      (hle : x*d ≤ a ∧ y*d ≤ b ∨ a ≤ x*d ∧ b ≤ y*d) :
      M*x*b + M*y*a ≤ (X a ∩ Y b).card + M*x*(y*d) := by
    rw [← hx x b h1 hb, ← hy y a h2 ha, ← hx x (y*d) h1 h2, ← card_union_add_card_inter]
    rcases hle with h|h
    · refine Nat.add_le_add (card_le_card (union_subset ?_ ?_)) (card_le_card ?_)
      · exact inter_subset_inter (mx h.1) (Finset.Subset.refl _)
      · rw [inter_comm]
        exact inter_subset_inter (Finset.Subset.refl _) (my h.2)
      · exact subset_inter (Subset.trans inter_subset_left inter_subset_left)
          (Subset.trans inter_subset_right inter_subset_left)
    · rw [add_comm (X a ∩ Y b).card]
      refine Nat.add_le_add (card_le_card (union_subset ?_ ?_)) (card_le_card ?_)
      · exact inter_subset_inter (Finset.Subset.refl _) (my h.2)
      · rw [inter_comm]
        exact inter_subset_inter (mx h.1) (Finset.Subset.refl _)
      · exact subset_inter (Subset.trans inter_subset_right inter_subset_right)
          (Subset.trans inter_subset_left inter_subset_right)
  by_cases h : s+t ≤ d
  · rw [Nat.sub_eq_zero_of_le h]
    have hrec := recBound A C (hlow.trans ha) (klow.trans hb) (.inl ⟨hlow,klow⟩)
    rw [← as',← ct] at hrec ⊢
    linarith only [hrec]
  · have hi : (A+1)*d ≤ L := by
      have hl : A+1 ≤ L/d := by
        have hh := Nat.div_mul_cancel hL
        by_contra! hh'
        have := Nat.mul_le_mul_right d (show L/d ≤ A by omega)
        omega
      exact (Nat.le_div_iff_mul_le hd).mp hl
    have hj : (C+1)*d ≤ K := by
      have hl : C+1 ≤ K/d := by
        have hh := Nat.div_mul_cancel hK
        by_contra! hh'
        have := Nat.mul_le_mul_right d (show K/d ≤ C by omega)
        omega
      exact (Nat.le_div_iff_mul_le hd).mp hl
    have hrec := recBound (A+1) (C+1) hi hj
      (.inr ⟨by rw [Nat.add_mul,one_mul];omega,by rw [Nat.add_mul,one_mul];omega⟩)
    have him : M*(s+t-d) + M*d = M*(s+t) := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [← as',← ct] at hrec ⊢
    linarith only [hrec,him]

end Shift35

open Finset

namespace Shift35

private theorem count_columns {n q : ℕ} (T : Finset (Fin n)) (F : Fin n → Finset ℕ)
    (hf : ∀ i ∈ T, F i ⊆ range q) :
    (∑ j ∈ range q, (T.filter (fun i => j ∈ F i)).card) = ∑ i ∈ T, (F i).card := by
  calc
    _ = ∑ j ∈ range q, ∑ i ∈ T, if j ∈ F i then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ i ∈ T, ∑ j ∈ range q, if j ∈ F i then (1 : ℕ) else 0 := sum_comm
    _ = _ := sum_congr rfl (fun i hi => (card_eq_sum_ite (hf i hi)).symm)

/-- Count each shift separately. A shift covered at least once admits a lowest
    covering vertex, whose edge to its parent cannot count as an overlap. -/
theorem forest {n q : ℕ} (S E : Finset (Fin n)) (p : Fin n → Fin n) (h : Fin n → ℕ)
    (he : E ⊆ S) (hp : ∀ i ∈ E, p i ∈ S ∧ h (p i) < h i)
    (D : Fin n → Finset ℕ) (U : Finset ℕ)
    (hd : ∀ i ∈ S, D i ⊆ Finset.range q)
    (hu : ∀ j ∈ Finset.range q, (∀ i ∈ S, j ∉ D i) → j ∈ U) :
    q + (∑ i ∈ E, (D i ∩ D (p i)).card) ≤ U.card + ∑ i ∈ S, (D i).card := by
  let F : Fin n → Finset ℕ := fun i => D i ∩ D (p i)
  have hf : ∀ i ∈ E, F i ⊆ range q := by
    intro i hi j hj
    exact hd i (he hi) (mem_inter.mp hj).1
  have point (j : ℕ) (hj : j ∈ range q) :
      1 + (E.filter (fun i => j ∈ F i)).card ≤
        (if j ∈ U then 1 else 0) + (S.filter (fun i => j ∈ D i)).card := by
    let B := S.filter (fun i => j ∈ D i)
    let C := E.filter (fun i => j ∈ F i)
    have sub : C ⊆ B := by
      intro i hi
      obtain ⟨hi, hf'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨he hi, (mem_inter.mp hf').1⟩
    change 1 + C.card ≤ (if j ∈ U then 1 else 0) + B.card
    by_cases hn : B.Nonempty
    · obtain ⟨i, hi, hmin⟩ := exists_min_image B h hn
      have strict : C.card < B.card := by
        apply card_lt_card
        refine ⟨sub, ?_⟩
        intro hbc
        obtain ⟨hei, hfi⟩ := mem_filter.mp (hbc hi)
        obtain ⟨hps, hlt⟩ := hp i hei
        exact (not_le_of_gt hlt) (hmin (p i) (mem_filter.mpr ⟨hps, (mem_inter.mp hfi).2⟩))
      omega
    · have hju : j ∈ U := hu j hj (fun i hi hji => hn ⟨i, mem_filter.mpr ⟨hi, hji⟩⟩)
      rw [ite_eq_left hju]
      exact Nat.add_le_add_left (card_le_card sub) 1
  have summed := Finset.sum_le_sum point
  have ones : (∑ _j ∈ range q, (1 : ℕ)) = q := by simp
  have paid : (∑ j ∈ range q, if j ∈ U then (1 : ℕ) else 0) ≤ U.card := by
    simp only [sum_boole, Nat.cast_id]
    exact card_le_card (fun _ hj => (mem_filter.mp hj).2)
  rw [sum_add_distrib, sum_add_distrib, ones, count_columns E F hf, count_columns S D hd] at summed
  exact summed.trans (Nat.add_le_add_right paid _)

end Shift35

namespace Shift35

private theorem lower_arc {n L r : ℕ} (h : (2*L+n)/(n+1) ≤ r) :
    2 * (L : ℝ) * (1 / ((n+1 : ℕ) : ℝ)) ≤ (r : ℝ) := by
  have h' : 2*L+n < (r+1)*(n+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mp (Nat.lt_succ_of_le h)
  rw [Nat.add_mul, Nat.one_mul] at h'
  have hh : 2*L ≤ r*(n+1) := by omega
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ hn).mpr
  exact_mod_cast hh

theorem arc (n q v : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) (t : ℝ) :
    let L := q / Nat.gcd q v
    let w := v / Nat.gcd q v
    let a := (2*L+n)/(n+1)
    ∃ o : ℕ, ∀ j : ℕ, a ≤ (j*w+o) % L →
      1 / ((n+1:ℕ):ℝ) ≤ min (Int.fract ((v:ℝ)*(t+(j:ℝ)/(q:ℝ))))
        (1-Int.fract ((v:ℝ)*(t+(j:ℝ)/(q:ℝ)))) := by
  intro L w a
  have hq' : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq'
  have hN : 0 < ((n+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n + 1 by omega)
  have hl : 0 < L := Nat.div_pos (Nat.le_of_dvd hq' (Nat.gcd_dvd_left q v))
    (Nat.gcd_pos_of_pos_left _ hq')
  have hlR : 0 < (L : ℝ) := by exact_mod_cast hl
  have hqg : L * Nat.gcd q v = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q v)
  have hvg : w * Nat.gcd q v = v := Nat.div_mul_cancel (Nat.gcd_dvd_right q v)
  have hfac : L * v = q * w := calc
    L * v = L * (w * Nat.gcd q v) := congrArg (L * ·) hvg.symm
    _ = (L * Nat.gcd q v) * w := by ac_rfl
    _ = q * w := congrArg (· * w) hqg
  have hfacR : (L:ℝ) * v = (q:ℝ) * w := by exact_mod_cast hfac
  let δ : ℝ := 1 / ((n+1 : ℕ) : ℝ)
  let X : ℝ := (v:ℝ) * t + δ
  let o := ⌊(L:ℝ) * Int.fract X⌋₊
  have hδ : 0 < δ := div_pos one_pos hN
  have ho : (o:ℝ) ≤ (L:ℝ) * Int.fract X :=
    Nat.floor_le (mul_nonneg hlR.le (Int.fract_nonneg X))
  have ho' : (L:ℝ) * Int.fract X < (o:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨o, ?_⟩
  intro j hj
  let r := (j*w+o) % L
  let k := (j*w+o) / L
  let z : ℤ := ⌊X⌋ + k
  let y : ℝ := (v:ℝ)*(t+(j:ℝ)/(q:ℝ))
  have hr : 2 * (L:ℝ) * δ ≤ (r:ℝ) := lower_arc (n := n) (L := L) hj
  have hr' : (r:ℝ) + 1 ≤ (L:ℝ) := by
    exact_mod_cast (show r + 1 ≤ L from Nat.mod_lt _ hl)
  have hde : (r:ℝ) + (L:ℝ)*k = (j:ℝ)*w + o := by
    exact_mod_cast (show r + L*k = j*w+o from Nat.mod_add_div _ _)
  have hv : (L:ℝ) * ((v:ℝ) * ((j:ℝ) / (q:ℝ))) = (j:ℝ) * w := by
    calc
      _ = ((j:ℝ)/(q:ℝ))*((L:ℝ)*v) := by ring
      _ = _ := by rw [hfacR, ← mul_assoc, div_mul_cancel₀ _ hqR.ne']
  have hz : (z:ℝ) = (⌊X⌋:ℝ) + (k:ℝ) := by
    unfold z
    push_cast
    rfl
  have ident : (L:ℝ) * (y - (z:ℝ) + δ) =
      (L:ℝ) * Int.fract X - (o:ℝ) + (r:ℝ) := by
    rw [hz, Int.fract]
    dsimp only [X,y]
    linarith only [hv,hde]
  have lo : δ ≤ y - (z:ℝ) := by
    apply (mul_le_mul_iff_right₀ hlR).mp
    linarith only [ident,hr,ho]
  have hi : y - (z:ℝ) + δ < 1 := by
    apply (mul_lt_mul_iff_right₀ hlR).mp
    linarith only [ident,hr',ho']
  have hf : Int.fract y = y - (z:ℝ) :=
    Int.fract_eq_iff.mpr ⟨hδ.le.trans lo, by linarith only [hi,hδ], z, sub_sub_cancel _ _⟩
  change δ ≤ min (Int.fract y) (1-Int.fract y)
  rw [hf]
  exact le_min lo (by linarith only [hi])

end Shift35

namespace Shift35
open Finset

def block (q L u o c : ℕ) : Finset ℕ :=
  (range q).filter (fun j => (j*u+o) % L<c)

theorem width_le (n L : ℕ) (hn : 2 ≤ n) (hl : 0 < L) :
    (2*L+n)/(n+1) ≤ L := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)]
  nlinarith

theorem unchanged (q v : ℕ) (hq : 2 ≤ q) (h : q ∣ v) (t : ℝ) (j : ℕ) :
    Int.fract ((v:ℝ) * (t+(j:ℝ)/(q:ℝ))) = Int.fract ((v:ℝ)*t) := by
  obtain ⟨m,rfl⟩ := h
  have h0 : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [mul_add,show ((↑(q*m):ℝ)*((j:ℝ)/(q:ℝ))) = ↑(m*j) by
    push_cast
    field_simp]
  exact Int.fract_add_natCast _ _

theorem full (q L K u v o t r c : ℕ) (hl : 0 < L) (hk : 0 < K)
    (hlq : L ∣ q) (hkq : K ∣ q) (hu : L.Coprime u) (hv : K.Coprime v)
    (hr : r * Nat.gcd L K ≤ L) (hc : c ≤ K) :
    (block q L u o (r*Nat.gcd L K) ∩ block q K v t c).card = q/Nat.lcm L K*r*c := by
  have ht : block q L u o (r*Nat.gcd L K) ∩ block q K v t c =
      ((range q).filter fun j => (j*u+o) % L < r*Nat.gcd L K ∧ (j*v+t) % K < c) := by
    ext j
    simp only [block,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩⟩
  rw [ht]
  exact uniform q L K u v o t r c hl hk hlq hkq hu hv hr hc

theorem one_count (q L u o a : ℕ) (hl : 0 < L) (hlq : L ∣ q) (hu : L.Coprime u)
    (ha : a ≤ L) : (block q L u o a).card = q/L*a := by
  have h := full q L 1 u 0 o 0 a 1 hl (by decide) hlq (one_dvd _) hu
    (by decide) (by simpa using ha) (by decide)
  simpa [block] using h

theorem both_count (q L K u v o t a b : ℕ) (hl : 0 < L) (hk : 0 < K)
    (hlq : L ∣ q) (hkq : K ∣ q) (hu : L.Coprime u) (hv : K.Coprime v)
    (ha : a ≤ L) (hb : b ≤ K) :
    let d := Nat.gcd L K
    let A := a/d
    let C := b/d
    let s := a % d
    let r := b % d
    q/Nat.lcm L K*(d*A*C + A*r + C*s + (s+r-d)) ≤
      (block q L u o a ∩ block q K v t b).card := by
  have hm (l w z : ℕ) : Monotone (block q l w z) := by
    intro x y h j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩
  refine corner _ _ (hm L u o) (hm K v t) _ _ _ _ _ _
    (Nat.gcd_pos_of_pos_left K hl) (Nat.gcd_dvd_left L K) (Nat.gcd_dvd_right L K)
    ha hb (fun r c => full q L K u v o t r c hl hk hlq hkq hu hv) ?_
  intro r c hr hc
  rw [Nat.gcd_comm L K] at hr ⊢
  rw [Nat.lcm_comm L K]
  exact full q K L v u t o r c hk hl hkq hlq hv hu hr hc

end Shift35

open Shift35 Finset

theorem Conjectures.LonelyRunner.CompositeShiftForestCount : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∀ (n q : ℕ), 2 ≤ n → 2 ≤ q →
    ∀ v : Fin n → ℕ, (∀ i : Fin n, 0 < v i) →
    let N : ℕ := n + 1
    let S := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ q ∣ v i)
    let L : Fin n → ℕ := fun i => q / Nat.gcd q (v i)
    let a : Fin n → ℕ := fun i => (2 * L i + n) / N
    let b : Fin n → ℕ := fun i => (q / L i) * a i
    let c : Fin n → Fin n → ℕ := fun i k =>
      let d := Nat.gcd (L i) (L k)
      let A := a i / d
      let C := a k / d
      let r := a i % d
      let s := a k % d
      (q / Nat.lcm (L i) (L k)) * (d * A * C + A * s + C * r + (r + s - d))
    ∀ t : ℝ, 0 < t →
      (∀ i : Fin n, q ∣ v i → 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)) →
      ∀ (E : Finset (Fin n)) (p : Fin n → Fin n) (h : Fin n → ℕ),
      E ⊆ S → (∀ i ∈ E, p i ∈ S ∧ h (p i) < h i) →
      let U := (Finset.range q).filter (fun j : ℕ => ∀ i : Fin n,
        1 / (N : ℝ) ≤ ρ ((v i : ℝ) * (t + (j : ℝ) / (q : ℝ))))
      q + (∑ i ∈ E, c i (p i)) ≤ U.card + (∑ i ∈ S, b i)) := by
  classical
  intro ρ n q hn hq v _ N S L a b c t _ hbase E p h he hp U
  let u (i : Fin n) := v i / Nat.gcd q (v i)
  choose o ho using fun i : Fin n => arc n q (v i) hn hq t
  let D (i : Fin n) := block q (L i) (u i) (o i) (a i)
  have hq0 : 0 < q := by omega
  have hl (i) : 0 < L i := Nat.div_pos (Nat.le_of_dvd hq0 (Nat.gcd_dvd_left q (v i)))
    (Nat.gcd_pos_of_pos_left _ hq0)
  have hlq (i) : L i ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q (v i))
  have hcop (i) : (L i).Coprime (u i) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (v i) hq0)
  have ha (i) : a i ≤ L i := width_le n (L i) hn (hl i)
  have hd : ∀ i ∈ S, D i ⊆ range q := fun _ _ => filter_subset _ _
  have hu : ∀ j ∈ range q, (∀ i ∈ S, j ∉ D i) → j ∈ U := by
    intro j hj hj'
    refine mem_filter.mpr ⟨hj,?_⟩
    intro i
    by_cases hh : q ∣ v i
    · dsimp only [ρ]
      rw [unchanged q (v i) hq hh t j]
      exact hbase i hh
    · have his : i ∈ S := mem_filter.mpr ⟨mem_univ _,hh⟩
      exact ho i j (le_of_not_gt fun hlt => hj' i his (mem_filter.mpr ⟨hj,hlt⟩))
  have hcard (i) : (D i).card = b i :=
    one_count q (L i) (u i) (o i) (a i) (hl i) (hlq i) (hcop i) (ha i)
  have hpair (i k) : c i k ≤ (D i ∩ D k).card :=
    both_count q (L i) (L k) (u i) (u k) (o i) (o k) (a i) (a k)
      (hl i) (hl k) (hlq i) (hlq k) (hcop i) (hcop k) (ha i) (ha k)
  have H := forest S E p h he hp D U hd hu
  simp_rw [hcard] at H
  exact le_trans (Nat.add_le_add_left (sum_le_sum (fun i _ => hpair i (p i))) q) H
