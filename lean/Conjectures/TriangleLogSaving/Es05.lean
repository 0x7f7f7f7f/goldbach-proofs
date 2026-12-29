import Mathlib
namespace TwoLayer
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]
def ok (S : Finset V) (p : V → Prop) (T : Finset V) :=
  ∃ b : Bool, ∀ v ∈ S, (v ∈ T ↔ (p v ↔ b = true))

lemma many (S U : Finset V) (p : V → Prop) (h : S ⊆ U) (hn : S.card ≤ 96)
    [DecidablePred (ok S p)] :
    U.powerset.card ≤ 2^95 * (U.powerset.filter (ok S p)).card := by
  classical
  by_cases he : S = ∅
  · have hh : U.powerset.filter (ok S p) = U.powerset :=
      filter_true_of_mem fun _ _ => ⟨false,by simp [he]⟩
    rw [hh]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  let Z := (univ : Finset Bool) ×ˢ (U \ S).powerset
  let f := fun w : Bool × Finset V => w.2 ∪ S.filter (fun v => p v ↔ w.1 = true)
  have sub {w} (hw : w ∈ Z) : w.2 ⊆ U \ S :=
    mem_powerset.mp (mem_product.mp hw).2
  have mem {w} (hw : w ∈ Z) (v : V) (hv : v ∈ S) :
      v ∈ f w ↔ (p v ↔ w.1 = true) := by
    have nv : v ∉ w.2 := fun h => (mem_sdiff.mp (sub hw h)).2 hv
    simp [f,nv,hv]
  have away {w} (hw : w ∈ Z) (v : V) (hv : v ∉ S) : v ∈ f w ↔ v ∈ w.2 := by
    simp [f,hv]
  have inj : Set.InjOn f (↑Z : Set (Bool × Finset V)) := by
    intro w hw x hx hfx
    apply Prod.ext
    · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr he
      have iff := mem hw v hv
      rw [hfx,mem hx v hv] at iff
      cases ew : w.1 <;> cases ex : x.1 <;> simp [ew,ex] at iff ⊢ <;> tauto
    · ext v
      by_cases hv : v ∈ S
      · exact iff_of_false (fun h => (mem_sdiff.mp (sub hw h)).2 hv)
          (fun h => (mem_sdiff.mp (sub hx h)).2 hv)
      · rw [← away hw v hv,← away hx v hv,hfx]
  have maps : Set.MapsTo f (↑Z : Set (Bool × Finset V)) ↑(U.powerset.filter (ok S p)) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset ((sub hw).trans sdiff_subset)
      ((filter_subset _ _).trans h)),w.1,mem hw⟩
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card_of_injOn f maps inj))
  unfold Z
  rw [card_product,card_univ,Fintype.card_bool,card_powerset,card_powerset,card_sdiff_of_subset h]
  rw [← mul_assoc,← pow_succ,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma select (F : Finset I) (s : I → Finset V) (p : I → V → Prop)
    (hs : ∀ i ∈ F, (s i).card ≤ 96) :
    ∃ (G : Finset I) (T : Finset V), G ⊆ F ∧ F.card ≤ 2^95 * G.card ∧
      ∀ i ∈ G, ok (s i) (p i) T := by
  classical
  let U := F.biUnion s
  let good := fun (T : Finset V) => F.filter fun i => ok (s i) (p i) T
  obtain ⟨T,_,hm⟩ := exists_max_image U.powerset (fun T => (good T).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨good T,T,filter_subset _ _,?_,fun i h => (mem_filter.mp h).2⟩
  have hp : 0 < U.powerset.card := card_pos.mpr ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _i ∈ F, U.powerset.card := by simp
    _ ≤ ∑ i ∈ F, 2^95 * (U.powerset.filter (ok (s i) (p i))).card := by
      apply sum_le_sum
      intro i hi
      exact many _ _ _ (fun v hv => mem_biUnion.mpr ⟨i,hi,hv⟩) (hs i hi)
    _ = 2^95 * ∑ Z ∈ U.powerset, (good Z).card := by
      rw [← mul_sum]
      unfold good
      simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ ≤ 2^95 * ∑ _Z ∈ U.powerset, (good T).card := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ = _ := by simp [mul_left_comm,mul_comm,mul_assoc]

def next (a b : Fin 8) :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
def hue (a x : Fin 8) (k : Bool) := @ite (Fin 8)
    (((x-a).val < 4) ↔ k = true) (by infer_instance) a (a+4)
lemma liftEdge {a b : Fin 8} (h : next a b) (x : Fin 8) (k : Bool) :
    hue b (x+1) k = hue a x k + 1 := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> revert x k <;> decide
lemma cycle (f : Fin 12 → Fin 8) (h : ∀ i, f (i+1) = f i + 1) : False := by
  have g : (∑ i : Fin 12, f (i+1)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin] at g
  have t : (12:ℕ) • (1 : Fin 8) = 0 := add_left_cancel (g.trans (add_zero _).symm)
  exact (by decide : (12:ℕ) • (1 : Fin 8) ≠ 0) t
end TwoLayer

open TwoLayer in

set_option maxHeartbeats 1700000 in
theorem Conjectures.TriangleLogSaving.Es05 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let tailV := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => if c e.1.1 * c e.1.2 = 1 then (true, sr e) else (false, sc e)
let headV := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => if c e.1.1 * c e.1.2 = 1 then (false, sc e) else (true, sr e)
let graded := fun A : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => ∃ h : (Bool × ℕ × Finset ℕ) → Fin 8, ∀ e ∈ A, h (headV e) = h (tailV e) + 1
∀ F : Finset (Finset ((ℕ × ℕ) × (ℕ × ℕ))),
 (∀ A ∈ F, (∀ e ∈ A, allowed e) ∧ (A.image sr).card + (A.image sc).card ≤ 96 ∧ graded A) →
 ∃ G, G ⊆ F ∧ F.card ≤ 2^95 * G.card ∧ graded (G.biUnion id) ∧
  ∀ r, ring12 r → ¬ (edges12 r ⊆ G.biUnion id)) := by
  classical
  intro n _ _ L m J E c sig sr sc pos neg allowed walk12 ring12 edges12 tailV headV graded F hf
  let V := Bool × ℕ × Finset ℕ
  let base := fun v : V => if v.1 then
      (if v.2.2 = {1} then (2 : Fin 8) else 0)
    else (if v.2.2 = {1} then 3 else 1)
  have posSig (x) (hx : pos x) : sig x ≠ {1} := by
    obtain ⟨_,u,v,hu,_,_,hs⟩ := hx
    have hh : u ∈ sig x := by rw [hs]; simp
    intro h
    rw [h,Finset.mem_singleton] at hh
    exact hu.ne_one hh
  have rule (e) (he : allowed e) : TwoLayer.next (base (tailV e)) (base (headV e)) := by
    obtain ⟨_,_,_,a,b⟩ := he
    rcases a with a|a <;> rcases b with b|b
    · simp [tailV,headV,a.1,b.1,base,sr,sc,posSig _ a,posSig _ b,TwoLayer.next]
    · norm_num [tailV,headV,a.1,b.1,base,sr,sc,posSig _ a,b.2,TwoLayer.next]
    · norm_num [tailV,headV,a.1,b.1,base,sr,sc,a.2,posSig _ b,TwoLayer.next]
    · simp [tailV,headV,a.1,b.1,base,sr,sc,a.2,b.2,TwoLayer.next]
  let U := fun A : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
    (A.image sr).image (fun x => (true,x)) ∪ (A.image sc).image (fun x => (false,x))
  have hU : ∀ A ∈ F, (U A).card ≤ 96 := by
    intro A hA
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (hf A hA).2.1)
  have uv (A) (e) (he : e ∈ A) : tailV e ∈ U A ∧ headV e ∈ U A := by
    have ht : (true,sr e) ∈ U A := Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun x => (true,x)) (Finset.mem_image_of_mem sr he))
    have hh : (false,sc e) ∈ U A := Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun x => (false,x)) (Finset.mem_image_of_mem sc he))
    unfold tailV headV
    split
    · exact ⟨ht,hh⟩
    · exact ⟨hh,ht⟩
  have hG : ∀ A ∈ F, ∃ g : V → Fin 8, ∀ e ∈ A, g (headV e) = g (tailV e) + 1 :=
    fun A hA => (hf A hA).2.2
  choose! g hg using hG
  let p := fun A v => (g A v - base v).val < 4
  obtain ⟨G,T,hsub,hsize,hfit⟩ := TwoLayer.select F U p hU
  let h := fun v : V => if v ∈ T then base v else base v + 4
  have grad : ∀ e ∈ G.biUnion id, h (headV e) = h (tailV e) + 1 := by
    intro e he
    obtain ⟨A,hA,heA⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b,hb⟩ := hfit A hA
    have ht (v) (hv : v ∈ U A) : h v = hue (base v) (g A v) b := by
      unfold h hue
      simp only [hb _ hv,p]
    obtain ⟨u,v⟩ := uv A e heA
    rw [ht _ v,ht _ u,hg A (hsub hA) e heA]
    exact liftEdge (rule e ((hf A (hsub hA)).1 e heA)) _ _
  refine ⟨G,hsub,hsize,⟨h,grad⟩,?_⟩
  intro r hr hsub'
  have sign (i : Fin 12) : c (r i).1.1 * c (r i).1.2 = 1 ↔ HMod.hMod i.val 2 = 0 := by
    obtain ⟨_,a,b,_⟩ := hr.1 i
    change _ ↔ HMod.hMod i.val 2 = 0
    split at a <;> split at b <;> rw [a.1,b.1] <;> norm_num <;> omega
  apply TwoLayer.cycle (fun i => h (tailV (r i)))
  intro i
  have he : headV (r i) = tailV (r (i+1)) := by
    have mode := (hr.1 i).2.2.2
    have turn : HMod.hMod (i+1).val 2 = 0 ↔ HMod.hMod i.val 2 ≠ 0 := by
      exact (by decide : ∀ j : Fin 12, HMod.hMod (j+1).val 2 = 0 ↔ HMod.hMod j.val 2 ≠ 0) i
    unfold headV tailV
    simp only [sign,turn]
    by_cases hi : HMod.hMod i.val 2 = 0
    · rw [if_pos hi] at mode
      simp [show HMod.hMod i.val 2 = 0 from hi,mode]
    · rw [if_neg hi] at mode
      simp [show HMod.hMod i.val 2 ≠ 0 from hi,mode]
  rw [← he]
  exact grad _ (hsub' (Finset.mem_image_of_mem r (Finset.mem_univ i)))
