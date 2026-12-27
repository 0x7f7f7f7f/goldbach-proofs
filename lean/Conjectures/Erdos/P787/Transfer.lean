import Conjectures.Erdos.P787.Interface
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
The ordered midpoint reduction follows §2 of Samuel Korsky,
Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1). This file deals with largest elements in each
2-adic class. It is convenient to use integers for the odd parts.
-/
namespace AV787.Reduction
open Finset
noncomputable section

def Avoid {α : Type} [Add α] (A B : Finset α) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x+y ∉ A

def Cap (Y : Finset ℤ) (x : ℝ) : Prop :=
  ∀ S ⊆ Y, Avoid Y S → (S.card:ℝ) ≤ x

private theorem decomp :
    ∃ tag : ℤ → ℕ, ∃ part : ℤ → ℤ,
      ∀ y : ℤ, 0 < y → Odd (part y) ∧ y = 2^tag y * part y := by
  have ex : ∀ y : ℤ, ∃ e : ℕ, ∃ u : ℤ, 0 < y → Odd u ∧ y = 2^e * u := by
    intro y
    by_cases h : 0 < y
    · obtain ⟨e,m,hodd,he⟩ :=
        Nat.exists_eq_two_pow_mul_odd (show y.toNat ≠ 0 by omega)
      refine ⟨e,m,fun _ => ⟨?_,?_⟩⟩
      · obtain ⟨b,hb⟩ := hodd
        refine ⟨b,?_⟩
        exact_mod_cast hb
      · have hy : (y.toNat:ℤ) = (2:ℤ)^e * m := by exact_mod_cast he
        exact (Int.toNat_of_nonneg h.le).symm.trans hy
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose tag part h using ex
  exact ⟨tag,part,h⟩

def tag : ℤ → ℕ := decomp.choose
def part : ℤ → ℤ := decomp.choose_spec.choose

theorem parts {y : ℤ} (h : 0 < y) : Odd (part y) ∧ y = 2^tag y * part y :=
  decomp.choose_spec.choose_spec y h

theorem split_higher {i j : ℕ} (h : i < j) (u : ℤ) :
    ∃ v : ℤ, 2^j * u = 2^i * (2*v) := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, j = i+1+r := ⟨j-(i+1),by omega⟩
  refine ⟨2^r*u,?_⟩
  rw [hr,pow_add,pow_succ]
  ring

theorem odd_scale {i j : ℕ} {u v : ℤ} (hu : Odd u) (hv : Odd v)
    (h : 2^i * u = 2^j * v) : i = j ∧ u = v := by
  have no {i j : ℕ} {u v : ℤ} (hij : i < j) (ho : Odd u)
      (he : 2^i * u = 2^j * v) : False := by
    obtain ⟨w,hw⟩ := split_higher hij v
    have hh := mul_left_cancel₀ (by positivity : (2:ℤ)^i ≠ 0) (he.trans hw)
    obtain ⟨z,hz⟩ := ho
    omega
  have he : i = j := le_antisymm
    (le_of_not_gt (fun hj => no hj hv h.symm))
    (le_of_not_gt (fun hi => no hi hu h))
  subst j
  exact ⟨rfl,mul_left_cancel₀ (by positivity : (2:ℤ)^i ≠ 0) h⟩

theorem tag_sum {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (h : tag x < tag y) :
    tag (x+y) = tag x := by
  obtain ⟨v,hv⟩ := split_higher h (part y)
  have odd : Odd (part x + 2*v) := by
    obtain ⟨z,hz⟩ := (parts hx).1
    exact ⟨z+v,by omega⟩
  refine (odd_scale (parts (add_pos hx hy)).1 odd ?_).1
  rw [← (parts (add_pos hx hy)).2, mul_add, ← hv, ← (parts hx).2, ← (parts hy).2]

theorem cap_tags {Y : Finset ℤ} {x : ℝ}
    (hpos : ∀ y ∈ Y, 0 < y) (hc : Cap Y x) : ((Y.image tag).card:ℝ) ≤ x := by
  classical
  let M := Y.filter (fun y => ∀ z ∈ Y, tag z = tag y → z ≤ y)
  have hM : M ⊆ Y := filter_subset _ _
  have tags : Y.image tag ⊆ M.image tag := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,hmax⟩ := exists_max_image (Y.filter (fun u => tag u = tag y)) id
      ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    obtain ⟨hwY,hwtag⟩ := mem_filter.mp hw
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hwY,
      fun z hz he => hmax z (mem_filter.mpr ⟨hz,he.trans hwtag⟩)⟩,hwtag⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card tags).trans card_image_le)) (hc M hM ?_)
  intro a ha b hb hab hsum
  have pa := hpos a (hM ha)
  have pb := hpos b (hM hb)
  have ma := (mem_filter.mp ha).2
  have mb := (mem_filter.mp hb).2
  rcases lt_trichotomy (tag a) (tag b) with h|h|h
  · exact (not_le_of_gt (by omega : a < a+b)) (ma _ hsum (tag_sum pa pb h))
  · exact hab (le_antisymm (mb _ (hM ha) h) (ma _ (hM hb) h.symm))
  · have ht : tag (a+b) = tag b := by rw [add_comm]; exact tag_sum pb pa h
    exact (not_le_of_gt (by omega : b < a+b)) (mb _ hsum ht)

theorem split_size {Y : Finset ℤ} (hpos : ∀ y ∈ Y, 0 < y) :
    Y.card ≤ (Y.image tag).card * (Y.image part).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun y => (tag y,part y))
  · exact fun y hy => mem_product.mpr ⟨mem_image_of_mem tag hy,mem_image_of_mem part hy⟩
  · intro a ha b hb hab
    have he := congrArg (fun p : ℕ × ℤ => (2:ℤ)^p.1*p.2) hab
    exact (parts (hpos a ha)).2.trans (he.trans (parts (hpos b hb)).2.symm)

end
end AV787.Reduction


/-!
Adapted from the Apache-2.0 Open Math Agents references for Erdős 787,
Erdos787.erdos_787.variants.integers (integer model and pullback)
and the opening positive-integer reduction of the Beker formalization.
Here the restricted sum condition is expanded to match the target statement.
-/

namespace AV787.Reduction
open Finset
noncomputable section

private lemma linear_integer_model (A : Finset ℝ) :
    ∃ F : ℝ → ℤ, Set.InjOn F (A : Set ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, F a + F b = F c ↔ a + b = c := by
  classical
  let P : Finset ℝ := (A.product A).image fun ab => ab.1 - ab.2
  let Q : Finset ℝ := (A.product (A.product A)).image fun abc => abc.1 + abc.2.1 - abc.2.2
  let D := (P ∪ Q).erase 0
  have hD (v : D) : (v : ℝ) ≠ 0 := (Finset.mem_erase.mp v.property).1
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun v : D => (v : ℝ)) hD
  let d : ℕ := ∏ a ∈ A, (f a).den
  have hdn : 0 < d := Finset.prod_pos fun a _ => Rat.pos (f a)
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hdn.ne'
  let F (a : ℝ) : ℤ := ((d / (f a).den : ℕ) : ℤ) * (f a).num
  have hF (a : ℝ) (ha : a ∈ A) : (F a : ℚ) = (d : ℚ) * f a := by
    have hdvd : (f a).den ∣ d := Finset.dvd_prod_of_mem (fun x => (f x).den) ha
    have hmul : ((d / (f a).den : ℕ) : ℚ) * ((f a).den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have ha₀ : ((f a).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz (f a)
    have hnum : ((f a).den : ℚ) * f a = ((f a).num : ℚ) := by
      calc
        ((f a).den : ℚ) * f a = (((f a).num : ℚ) / ((f a).den : ℚ)) * ((f a).den : ℚ) := by
          rw [Rat.num_div_den, mul_comm]
        _ = _ := div_mul_cancel₀ _ ha₀
    calc
      (F a : ℚ) = ((d / (f a).den : ℕ) : ℚ) * ((f a).num : ℚ) := by
        simp only [F, Int.cast_mul, Int.cast_natCast]
      _ = ((d / (f a).den : ℕ) : ℚ) * (((f a).den : ℚ) * f a) := by rw [hnum]
      _ = (d : ℚ) * f a := by rw [← mul_assoc, hmul]
  refine ⟨F, ?_, ?_⟩
  · intro a ha b hb heq
    by_contra hab
    have hmemP : a - b ∈ P := Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    have hmem : a - b ∈ D := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hab, Finset.mem_union_left _ hmemP⟩
    have hq := congrArg (fun z : ℤ => (z : ℚ)) heq
    rw [hF a ha, hF b hb] at hq
    have hfab : f a = f b := mul_left_cancel₀ hd hq
    have hnot : f (a - b) ≠ 0 := hf ⟨a - b, hmem⟩
    exact hnot (by rw [map_sub, hfab, sub_self])
  · intro a ha b hb c hc
    have he : ((F a + F b : ℤ) : ℚ) = (d : ℚ) * f (a + b) := by
      rw [Int.cast_add, hF a ha, hF b hb, map_add, mul_add]
    constructor
    · intro h
      by_contra hABC
      have hmemQ : a + b - c ∈ Q := Finset.mem_image.mpr
        ⟨(a, b, c), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩
      have hmem : a + b - c ∈ D :=
        Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hABC, Finset.mem_union_right _ hmemQ⟩
      have hq := congrArg (fun z : ℤ => (z : ℚ)) h
      rw [he, hF c hc] at hq
      have hfc : f (a + b) = f c := mul_left_cancel₀ hd hq
      have hnot : f (a + b - c) ≠ 0 := hf ⟨_, hmem⟩
      exact hnot (by rw [map_sub, hfc, sub_self])
    · intro h
      apply Rat.intCast_injective
      rw [he, hF c hc, h]

private lemma pullback {G H : Type} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (A : Finset G) (f : G → H) (hf : Set.InjOn f (A : Set G))
    (hadd : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, f a + f b = f c ↔ a + b = c)
    (C : Finset H) (hC : C ⊆ A.image f) (hfree : Avoid (A.image f) C) :
    ∃ B ⊆ A, C.card = B.card ∧ Avoid A B := by
  let B := A.filter (fun a => f a ∈ C)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hBC : B.image f = C := by
    ext c
    constructor
    · intro hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hb).2
    · intro hc
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hC hc)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, he.symm ▸ hc⟩, he⟩
  refine ⟨B, hBA, ?_, ?_⟩
  · rw [← hBC]
    exact Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.mpr hBA))
  · intro a ha b hb hne hsum
    obtain ⟨haA, haC⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbC⟩ := Finset.mem_filter.mp hb
    have hne' : f a ≠ f b := fun h => hne (hf haA hbA h)
    have hsum' : f a + f b ∈ A.image f := Finset.mem_image.mpr
      ⟨a + b, hsum, ((hadd a haA b hbA (a + b) hsum).mpr rfl).symm⟩
    exact hfree (f a) haC (f b) hbC hne' hsum'


theorem transfer_to_real {n : ℕ} {x : ℝ}
   (h:∀ Y : Finset ℤ, (∀ y∈Y,0<y) → n ≤ 2*Y.card+1 →
     ∃ C ⊆ Y, x ≤ (C.card:ℝ) ∧ Avoid Y C) :
   ∀ A_R : Finset ℝ, A_R.card = n → ∃ B ⊆ A_R, x ≤ (B.card:ℝ) ∧ Avoid A_R B := by
 intro A_R hA_R
 obtain ⟨F,hFinj,hFadd⟩:=linear_integer_model A_R
 let A:Finset ℤ:=A_R.image F
 have hAcard:A.card=n:=(Finset.card_image_of_injOn hFinj).trans hA_R
 let P:=A.filter (fun x:ℤ => 0<x)
 let N:=A.filter (fun x:ℤ => x<0)
 let Z:=A.filter (fun x:ℤ => x=0)
 have hpart:A.card≤P.card+N.card+1:=by
   have hu:P∪N∪Z=A:=by
     ext x
     simp only [P,N,Z,Finset.mem_union,Finset.mem_filter]
     constructor
     · rintro ((hx | hx) | hx) <;> exact hx.1
     · intro hx
       rcases lt_trichotomy x 0 with hlt | heq | hgt
       · exact Or.inl (Or.inr ⟨hx,hlt⟩)
       · exact Or.inr ⟨hx,heq⟩
       · exact Or.inl (Or.inl ⟨hx,hgt⟩)
   have hZ:Z.card≤1:=by
     have:Z ⊆ {0}:=fun x hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
     simpa using Finset.card_le_card this
   rw [← hu]
   have h1:=Finset.card_union_le P N
   have h2:=Finset.card_union_le (P∪N) Z
   omega
 have hC_exists:∃ C⊆A,x≤(C.card:ℝ)∧Avoid A C:=by
   by_cases hPN:N.card≤P.card
   · have hPcard:n≤2*P.card+1:=by omega
     obtain ⟨C,hCP,hmC,hCfree⟩:=h P (fun _ hx => (Finset.mem_filter.mp hx).2) hPcard
     refine ⟨C,hCP.trans (Finset.filter_subset _ _),hmC,?_⟩
     intro a ha b hb hne hsum
     have hap:0<a:=(Finset.mem_filter.mp (hCP ha)).2
     have hbp:0<b:=(Finset.mem_filter.mp (hCP hb)).2
     exact hCfree a ha b hb hne
       (Finset.mem_filter.mpr ⟨hsum,by omega⟩)
   · let neg:ℤ ↪ ℤ:=⟨fun x => -x,neg_injective⟩
     let M:=N.map neg
     have hMcard:n≤2*M.card+1:=by rw [Finset.card_map]; omega
     have hMpos:∀ x∈M,0<x:=by
       intro x hx
       obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
       have:=(Finset.mem_filter.mp hy).2
       change 0 < -y; omega
     obtain ⟨C0,hC0M,hmC0,hC0free⟩:=h M hMpos hMcard
     let C:=C0.map neg
     refine ⟨C,?_,?_,?_⟩
     · intro x hx
       obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
       obtain ⟨z,hz,hzy⟩:=Finset.mem_map.mp (hC0M hy)
       change -z=y at hzy
       have hxz:neg y=z:=by change -y=z; omega
       rw [hxz]
       exact (Finset.mem_filter.mp hz).1
     · rw [Finset.card_map]
       exact hmC0
     · intro a ha b hb hne hsum
       obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
       obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
       have huv:u ≠ v:=fun he => hne (congrArg neg he)
       have hu_pos:0<u:=hMpos u (hC0M hu)
       have hv_pos:0<v:=hMpos v (hC0M hv)
       change -u + -v∈A at hsum
       have hmemN:-(u+v)∈N:=by
         refine Finset.mem_filter.mpr ⟨?_,by omega⟩
         rwa [neg_add]
       have hmemM:u+v∈M:=Finset.mem_map.mpr ⟨-(u+v),hmemN,by change -(-(u+v))=u+v; omega⟩
       exact hC0free u hu v hv huv hmemM
 obtain ⟨C,hCA,hmC,hCfree⟩:=hC_exists
 obtain ⟨B,hBA,hCB,hBfree⟩:=pullback A_R F hFinj hFadd C hCA hCfree
 exact ⟨B,hBA,hmC.trans_eq (by rw [hCB]),hBfree⟩

theorem to_sup {n : ℕ} {x : ℝ}
    (h : ∀ A_R : Finset ℝ, A_R.card = n → ∃ B ⊆ A_R, x ≤ (B.card:ℝ) ∧ Avoid A_R B) :
    x ≤ ((sSup {m : ℕ | ∀ A : Finset ℝ, A.card = n →
      ∃ B : Finset ℝ, B ⊆ A ∧ m ≤ B.card ∧ Avoid A B} : ℕ) : ℝ) := by
  let G := {m : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B : Finset ℝ, B ⊆ A ∧ m ≤ B.card ∧ Avoid A B}
  have hb : BddAbove G := by
    refine ⟨n,?_⟩
    intro m hm
    obtain ⟨A,hA⟩ := Infinite.exists_subset_card_eq ℝ n
    obtain ⟨B,hB,hmB,_⟩ := hm A hA
    exact hmB.trans ((card_le_card hB).trans_eq hA)
  have ht : ⌈x⌉₊ ∈ G := by
    intro A hA
    obtain ⟨B,hB,hmB,hf⟩ := h A hA
    exact ⟨B,hB,Nat.ceil_le.mpr hmB,hf⟩
  exact (Nat.le_ceil x).trans (Nat.cast_le.mpr (le_csSup hb ht))

end
end AV787.Reduction


/-!
Ordered midpoint reduction, after Samuel Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §2.
The four residue classes mod 4 and the two projection colours give a factor
of eight. The representatives are selected directly in Y, before taking odd
parts, so that the two maximizations in the paper require one choice only.
-/

namespace AV787.Reduction
open Finset
noncomputable section

def rem4 (y : ℤ) : Fin 4 := ⟨(y % 4).toNat, by omega⟩

def label (c : ℤ → Fin 2) (y : ℤ) : ℕ × Fin 2 × Fin 4 :=
  (tag y,c (part y),rem4 (part y))

theorem tag_mid {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (ht : tag a = tag b)
    (hr : rem4 (part a) = rem4 (part b)) :
    part a + part b = part (a+b) + part (a+b) ∧ tag (a+b) = tag a + 1 := by
  let w := (part a + part b)/2
  have hh := congrArg Fin.val hr
  change (part a % 4).toNat = (part b % 4).toNat at hh
  obtain ⟨x,hx⟩ := (parts ha).1
  obtain ⟨y,hy⟩ := (parts hb).1
  have odd : Odd w := ⟨w/2,by unfold w;omega⟩
  have hw : part a + part b = w+w := by unfold w; omega
  have he : (2:ℤ)^tag (a+b) * part (a+b) = (2:ℤ)^(tag a+1)*w :=
    calc
      _ = a+b := (parts (add_pos ha hb)).2.symm
      _ = (2:ℤ)^tag a * part a + (2:ℤ)^tag b * part b :=
        congrArg₂ (·+·) (parts ha).2 (parts hb).2
      _ = _ := by rw [← ht, ← mul_add, hw,pow_succ]; ring
  obtain ⟨h₁,h₂⟩ := odd_scale (parts (add_pos ha hb)).1 odd he
  exact ⟨by rw [h₂,hw],h₁⟩

variable {m : ℕ} {Y : Finset ℤ} {π : ℤ → ZMod m} {c : ℤ → Fin 2}

def residues (Y : Finset ℤ) (π : ℤ → ZMod m) : Finset (ZMod m) :=
  (Y.image part).image π

def Represents (Y : Finset ℤ) (π : ℤ → ZMod m) (r : ZMod m → ℤ) : Prop :=
  ∀ t ∈ residues Y π, r t ∈ Y ∧ π (part (r t)) = t ∧
    ∀ y ∈ Y, π (part y) = t → tag y ≤ tag (r t)

theorem select_reps (Y : Finset ℤ) (π : ℤ → ZMod m) : ∃ r, Represents Y π r := by
  classical
  have aux : ∀ t, ∃ w : ℤ, t ∈ residues Y π → w ∈ Y ∧ π (part w) = t ∧
      ∀ y ∈ Y, π (part y) = t → tag y ≤ tag w := by
    intro t
    by_cases ht : t ∈ residues Y π
    · obtain ⟨u,hu,he⟩ := mem_image.mp ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨w,hw,hmax⟩ := exists_max_image (Y.filter fun y => π (part y) = t) tag
        ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
      exact ⟨w,fun _ => ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2,
        fun y hy ht' => hmax y (mem_filter.mpr ⟨hy,ht'⟩)⟩⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose r hr using aux
  exact ⟨r,hr⟩

def Preserves (T : Finset ℤ) (π : ℤ → ZMod m) (c : ℤ → Fin 2) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, c u = c v →
    u+v = w+w → π u + π v = π w + π w

theorem same_label {r : ZMod m → ℤ} {B : Finset (ZMod m)}
    (hpos : ∀ y ∈ Y, 0 < y) (hr : Represents Y π r)
    (hp : Preserves (Y.image part) π c)
    (hB : Free (residues Y π) ∅ (fun t => tag (r t)) B)
    {u v : ZMod m} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v)
    (he : label c (r u) = label c (r v)) :
    r u + r v ∉ Y := by
  intro hsum
  obtain ⟨huY,pu,_⟩ := hr u (hB.1 hu)
  obtain ⟨hvY,pv,_⟩ := hr v (hB.1 hv)
  simp only [label,Prod.mk.injEq] at he
  obtain ⟨hw,ht⟩ := tag_mid (hpos _ huY) (hpos _ hvY) he.1 he.2.2
  have pe := hp _ (mem_image_of_mem part huY) _ (mem_image_of_mem part hvY)
    _ (mem_image_of_mem part hsum) he.2.1 hw
  rw [pu,pv] at pe
  have hwH : π (part (r u + r v)) ∈ residues Y π :=
    mem_image_of_mem π (mem_image_of_mem part hsum)
  have h₁ := (hB.2 u hu v hv hne he.1 _ pe).2 hwH
  have h₂ := (hr _ hwH).2.2 _ hsum rfl
  rw [ht] at h₂
  exact Nat.not_succ_le_self _ (h₂.trans h₁)

theorem price {x : ℝ} {r : ZMod m → ℤ} {B : Finset (ZMod m)}
    (hpos : ∀ y ∈ Y, 0 < y) (hr : Represents Y π r)
    (hp : Preserves (Y.image part) π c)
    (hB : Free (residues Y π) ∅ (fun t => tag (r t)) B)
    (hc : Cap Y x) (hx : 0 ≤ x) : (B.card:ℝ) ≤ 8*x^2 := by
  classical
  let s := (Y.image tag) ×ˢ (univ : Finset (Fin 2 × Fin 4))
  let p := fun t => label c (r t)
  have hmaps : (B:Set (ZMod m)).MapsTo p s := fun t ht =>
    mem_product.mpr ⟨mem_image_of_mem tag (hr t (hB.1 ht)).1,mem_univ _⟩
  have hi : ∀ z ∈ s, ((B.filter (fun t => p t = z)).card:ℝ) ≤ x := by
    intro z _
    let C := B.filter (fun t => p t = z)
    have hC : C ⊆ B := filter_subset _ _
    have hCY : C.image r ⊆ Y := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      exact (hr _ (hB.1 (hC ht))).1
    have hi : Set.InjOn r (C:Set (ZMod m)) := by
      intro a ha b hb he
      exact (hr a (hB.1 (hC ha))).2.1.symm.trans
        ((congrArg (fun v => π (part v)) he).trans (hr b (hB.1 (hC hb))).2.1)
    change (C.card:ℝ) ≤ x
    rw [← card_image_of_injOn hi]
    apply hc _ hCY
    intro a ha b hb hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact same_label hpos hr hp hB (hC hu) (hC hv)
      (fun h => hne (congrArg r h)) ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  calc
    _ = ∑ z ∈ s, ((B.filter (fun t => p t = z)).card:ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _z ∈ s, x := sum_le_sum hi
    _ = (Y.image tag).card * 8 * x := by
      simp [s,card_product,Fintype.card_prod]
    _ ≤ x * 8 * x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cap_tags hpos hc) (by norm_num)) hx
    _ = _ := by ring

end
end AV787.Reduction


/-!
Final reduction of Erdős 787 from the two midpoint lemmas.
Samuel Korsky, Hexagon Math 2612.09193v1 (https://hexagonmath.org/abs/2612.09193v1), §2, uses a stronger quantitative
conclusion. We only need the fixed exponent 100.
-/
namespace AV787
open Filter Finset

namespace Reduction
noncomputable section

set_option maxRecDepth 4096 in
private theorem log_small (n : ℕ) (hn : 0 < n)
    (hL : 16*(Nat.factorial 201 : ℝ) ≤ Real.log n) :
    16 * (Real.log n ^ 100)^2 ≤ (n:ℝ) := by
  have hp : (0:ℝ) < n := by positivity
  have hf : (0:ℝ) < Nat.factorial 201 := by exact_mod_cast Nat.factorial_pos 201
  have hl : 0 ≤ Real.log n := le_trans (by positivity) hL
  have h := Real.pow_div_factorial_le_exp _ hl 201
  rw [Real.exp_log hp] at h
  apply le_of_mul_le_mul_right _ hf
  calc
    _ = Real.log n ^ 200 * (16 * (Nat.factorial 201 : ℝ)) := by
      rw [←pow_mul]; ring
    _ ≤ Real.log n ^ 200 * Real.log n :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = Real.log n ^ 201 := (pow_succ _ 200).symm
    _ ≤ _ := (div_le_iff₀ hf).mp h

set_option maxRecDepth 4096 in
private theorem log_gap {a b : ℝ} (ha : (8:ℝ)*(2:ℝ)^210 < a) (hb : a ≤ 2*b) :
    8*(a^100)^2 < b^210 := by
  have h1 : 1 ≤ a := le_trans (by norm_num) ha.le
  have h0 : 0 < a := by linarith
  have hh : (8:ℝ)*(2:ℝ)^210 < a^10 := ha.trans_le (show a ≤ a^10 by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ (10:ℕ) by decide))
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^210)
  calc
    _ = ((8:ℝ)*(2:ℝ)^210)*(a^200) := by rw [←pow_mul]; ring
    _ < (a^10)*(a^200) := mul_lt_mul_of_pos_right hh (by positivity)
    _ = a^210 := by rw [←pow_add]
    _ ≤ (2*b)^210 := pow_le_pow_left₀ h0.le hb _
    _ = b^210 * 2^210 := by rw [mul_pow,mul_comm]

theorem modulus_large {n m : ℕ} {Y : Finset ℤ} {x : ℝ}
    (hn : 2 ≤ n) (hcard : n ≤ 2*Y.card + 1)
    (hpos : ∀ y ∈ Y, 0 < y) (hc : Cap Y x)
    (hx : 0 ≤ x) (hs : 16*x^2 ≤ n) (hm : (Y.image part).card ≤ m) :
    n ≤ m^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h4 : (n:ℝ) ≤ 4 * Y.card := by exact_mod_cast (show n ≤ 4 * Y.card by omega)
  have hy : (Y.card:ℝ) ≤ (Y.image tag).card * ((Y.image part).card:ℝ) :=
    by exact_mod_cast split_size hpos
  have hu : (n:ℝ) ≤ 4*(x*m) := h4.trans <| mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_mul (cap_tags hpos hc) (by exact_mod_cast hm) (by positivity) hx)) (by norm_num)
  have ht : (n:ℝ) ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hn'
    calc
      _ = (n:ℝ)^2 := by rw [sq]
      _ ≤ (4*(x*m))^2 := pow_le_pow_left₀ hn'.le hu _
      _ = 16*x^2*(m:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  exact_mod_cast ht

set_option maxRecDepth 4096 in
theorem positive (project : Projection) (ordered : OrderedBound) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : Finset ℤ, (∀ y ∈ Y, 0 < y) → n ≤ 2*Y.card+1 →
      ∃ S ⊆ Y, Real.log n ^ 100 ≤ (S.card:ℝ) ∧ Avoid Y S := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ordered
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (M^2),
    ht.eventually_ge_atTop (16*(Nat.factorial 201:ℝ)),
    ht.eventually_gt_atTop ((8:ℝ)*(2:ℝ)^210)] with n hn hnM hl hg
  intro Y hpos hsize
  by_contra hbad
  have hc : Cap Y (Real.log n^100) :=
    fun S hS hf => le_of_not_gt (fun h => hbad ⟨S,hS,h.le,hf⟩)
  have hY : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨m,hm,ho,hmT,π,c,hH,hπ⟩ := project (Y.image part) (hY.image part)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsq := modulus_large hn hsize hpos hc (pow_nonneg hlog _)
    (log_small n (by omega) hl) hmT
  have hmM : M ≤ m := by nlinarith only [hnM.trans hsq]
  obtain ⟨r,hr⟩ := select_reps Y π
  obtain ⟨B,hB,hBl⟩ :=
    hM m hmM hm ho (residues Y π) (fun t => tag (r t)) hH
  have hu := price hpos hr hπ hB hc (pow_nonneg hlog _)
  have hh := Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)
    (by exact_mod_cast hsq : (n:ℝ) ≤ (m:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hh
  exact (log_gap hg hh).not_ge (hBl.trans hu)

end
end Reduction

theorem finish (project : Projection) (ordered : OrderedBound) :
(
letI := Classical.propDecidable;
let g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B : Finset ℝ, B ⊆ A ∧ m ≤ B.card ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ A};
∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ 100 ≤ (g n : ℝ)
) := by
  dsimp only
  filter_upwards [Reduction.positive project ordered] with n hn
  exact Reduction.to_sup (Reduction.transfer_to_real hn)


end AV787
