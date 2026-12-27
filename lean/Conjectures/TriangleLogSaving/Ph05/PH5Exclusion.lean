import Conjectures.TriangleLogSaving.Ow05.Table
import Mathlib
import Conjectures.TriangleLogSaving.Ph05.PH5Layout
import Conjectures.TriangleLogSaving.Ph05.PH5Weights

/- PH5Exclude -/
section
/- SPDX-License-Identifier: Apache-2.0
   PH05. A nonzero integral perturbation z gives a collision about an
   integral centre u if all surviving rows annihilate z or bisect u. -/
namespace F.Collision
open Finset
open F.Run (sum_lin sub_lin)

def realVec (v : ℕ → ℤ) (x : ℕ) : ℝ := v x
def rd (m : ℕ) (v : ℕ → ℤ) : ℤ :=
  ∑ x ∈ D, if m.testBit x then -v x else v x

theorem cast_rd (m : ℕ) (v : ℕ → ℤ) :
    lin (paint m) (realVec v) = (rd m v : ℝ) := by
  rw [rd,Int.cast_sum]
  unfold lin
  apply sum_congr rfl
  intro x hx
  by_cases e : m.testBit x <;> simp [realVec,paint,e,hx]

abbrev separated (u z : ℕ → ℤ) :=
  (∀ x ∈ D, -(u x) < z x ∧ z x < u x) ∧ (∃ x ∈ D, z x ≠ 0)

def hides (u z : ℕ → ℤ) (C : Finset ℕ) : Prop :=
  lin C (realVec z) = 0 ∨ lin C (realVec u) = 0

theorem clash {u z : ℕ → ℤ} {M : Finset (Finset ℕ)}
    (hp : separated u z) (hx : ∀ C ∈ M, hides u z C) : ¬ inj pos M := by
  let f := fun x => realVec u x + realVec z x
  let g := fun x => realVec u x - realVec z x
  have pf : pos f := by
    intro x hx'
    have h : -realVec u x < realVec z x := by
      unfold realVec
      exact_mod_cast (hp.1 x hx').1
    dsimp [f]
    linarith
  have pg : pos g := by
    intro x hx'
    apply sub_pos.mpr
    unfold realVec
    exact_mod_cast (hp.1 x hx').2
  have hs : same M f g := by
    intro C hC
    dsimp [f,g]
    rw [sum_lin,sub_lin]
    rcases hx C hC with h|h <;> rw [h] <;> ring
  intro h
  obtain ⟨x,hx',hne⟩ := hp.2
  have e := h f g pf pg hs x hx'
  dsimp [f,g] at e
  have t : realVec z x = 0 := by linarith
  apply hne
  unfold realVec at t
  exact_mod_cast t

theorem deleted {u z : ℕ → ℤ} {M : Finset (Finset ℕ)} {C : Finset ℕ}
    (hC : C ∈ M) (hp : separated u z) (hx : ∀ U ∈ M, U ≠ C → hides u z U) :
    ¬ safe pos M := by
  intro h
  exact clash hp (fun U hu => hx U (mem_erase.mp hu).2 (mem_erase.mp hu).1) (h C hC)

theorem rejected {u z : ℕ → ℤ} {M : Finset (Finset ℕ)} (V : Finset ℕ)
    (hp : separated u z) (hx : ∀ U ∈ M, hides u z U) :
    ¬ safe pos (insert V M) := by
  refine deleted (mem_insert_self _ _) hp ?_
  intro U hu ne
  exact hx U ((mem_insert.mp hu).resolve_left ne)

abbrev good (u z : ℕ → ℤ) (m : ℕ) := rd m z = 0 ∨ rd m u = 0
abbrev check (u z : ℕ → ℤ) (ms : List ℕ) :=
  separated u z ∧ (∀ i ∈ I \ L, good u z (code i)) ∧ (∀ m ∈ ms, good u z m)

theorem zero_of_good {u z : ℕ → ℤ} {m : ℕ} (h : good u z m) :
    hides u z (paint m) := by
  unfold hides
  rw [cast_rd,cast_rd]
  rcases h with h|h
  · exact Or.inl (by rw [h,Int.cast_zero])
  exact Or.inr (by rw [h,Int.cast_zero])

def rows (ms : List ℕ) := (ms.map paint).toFinset

theorem no_repair {u z : ℕ → ℤ} {ms : List ℕ} (h : check u z ms) (V : Finset ℕ) :
    ¬ safe pos (B ∪ insert V (rows ms)) := by
  rw [union_insert]
  refine rejected V h.1 ?_
  intro U hu
  rcases mem_union.mp hu with hb|ha
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact zero_of_good (h.2.1 i hi)
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact zero_of_good (h.2.2 m hm)

end F.Collision


namespace F.PH5Exclude
open Finset
open F.Collision (separated good deleted zero_of_good)

inductive Case where
  | first
  | second
  | third

def common : List ℕ :=
  [4117, 849, 1848, 1852, 1856, 1860, 4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226, 2215, 3090, 3091, 3092, 3093, 3096, 3097, 3098, 3099, 3419, 3516, 3517, 3518, 3519, 3522, 3523, 3524, 4470, 4471, 4472, 4473, 4474, 4475, 4476, 4477, 4478, 4482, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323, 2324, 2733, 3085, 3095, 2639, 2640, 2643, 2644, 2647, 2648, 2651, 2652, 44, 664, 408]
def extraRows : Case → List ℕ
  | .first => [11, 4692, 4, 8, 54, 111, 255]
  | .second => [11, 4692, 19, 32, 109, 157, 312]
  | .third => [12, 4693, 19, 32, 109, 157, 312]

def labels (k : Case) := common ++ extraRows k

/- Codes in I are the original row numbers before the six omissions. -/

def u_first (i : ℕ) : ℤ := Int.ofNat ((0xf5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f549b32800f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f5400f54 >>> (20*i)) % (2^20))
def z_first (i : ℕ) : ℤ := Int.ofNat ((0x4b1aa50d3a53eab61c591d492fb926b070f58d03c2db6cfeb7303686482a1c80055ea000f0179744b1da924a8dbac56db90d26f5b686e7b3ddba9d3beb06ffc986e502000e6092f91a649566f53ec055c59000785b4ea58d000a94475242b0f5af2368550d25f80ab6fd6231a0ac1b6d91870ff716434a0eaa7d3603925248f0b9853cb99e6c237f5b9824beda1456b4e95b15e476a44b2a5100092553adb431d48d04b1a4bedb680240563a89915433fadb7e8c3611c5094949246083b5115a1d68693da2001000a0133ce2593f26d6d60e9d6f2e8dbb9264a6cf39b9cc5e00921592fd5ea130b114ccc751b431ae3a3c9c608531b40d5648d814c39edb7e57439c56ba7d4f125000646e9ea36f632a77a646f1ab11 >>> (13*i)) % (2^13)) - 2^12

def u_second (i : ℕ) : ℤ := Int.ofNat ((0x48012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048b640048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048012004801200480120048 >>> (14*i)) % (2^14))
def z_second (i : ℕ) : ℤ := Int.ofNat ((0x93886d7878758b747996808480857f7c8c7f6c808c80817887797b876f8588808c7c8cbb94887d93ba807c746c7b8c6a817580806d9380888b8080868c747481816c848885847f7588876a46797b8080786d747f7c748c456d7894798788807b918c8b8493748583818b74747f818474906e7b6b794549887b8080936d879a8f7891788779816d9f958380748c8d6c698b8c8554a378b143914679865d78c771c084805aa387aa7e74b67a >>> (8*i)) % (2^8)) - 2^7

def u_third (i : ℕ) : ℤ := Int.ofNat ((0x22c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022ebfb008b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b0116022c045808b >>> (15*i)) % (2^15))
def z_third (i : ℕ) : ℤ := Int.ofNat ((0x2f9eb429442e34e6acc1a0d00a1c01cee85ea9e0b2a803fa00fba2c5dd3197d38642bb6329deee143b59b1495f31a00bdacc3632fe7d4623500805097d007ab9a75005429e05598c3ee55436c39e13058d2edf4fa9d419bf009d516851f742f6b2a7bcd0a16d674c5deb008cc7d4ee6a1afab2e75bc61cd02813a1f7098f9d992df97ba6f32b5dc6601005f50a2ed577ca23f457d4198342413b96f3aacb117f2ab9b994eca88b16169cb34f2755d71561a285b43fe870088471f4dc93c090758 >>> (9*i)) % (2^9)) - 2^8

abbrev certificate (k : Case) (e : ℕ) (u z : ℕ → ℤ) :=
  e ∈ I \ L ∧ separated u z ∧
  (∀ i ∈ I \ L, i ≠ e → good u z (code i)) ∧
  (∀ i ∈ labels k, good u z (Choices.mask i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem checked_first : certificate .first 90 u_first z_first := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem checked_second : certificate .second 108 u_second z_second := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem checked_third : certificate .third 108 u_third z_third := by
  decide +kernel

theorem covered (k : Case) :
    ∃ e u z, certificate k e u z := by
  cases k with
  | first => exact ⟨_,_,_,checked_first⟩
  | second => exact ⟨_,_,_,checked_second⟩
  | third => exact ⟨_,_,_,checked_third⟩

theorem impossible (k : Case) {H : Finset (Finset ℕ)}
    (hc : ∀ C ∈ H, ∃ i ∈ labels k, Choices.row i = C) :
    ¬ safe pos (B ∪ H) := by
  obtain ⟨e,u,z,he,hp,hb,hh⟩ := covered k
  have her : r e ∈ B := mem_image_of_mem _ he
  refine deleted (mem_union_left H her) hp ?_
  intro C hC ne
  rcases mem_union.mp hC with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact zero_of_good (hb i hi (fun h => ne (congrArg r h)))
  obtain ⟨i,hi,rfl⟩ := hc C h
  exact zero_of_good (hh i hi)

/- Explicit lists of the five non-common labels in the twelve families. -/
def rejected : List (List ℕ) :=
  [[4, 8, 11, 54, 4692],
   [4, 8, 11, 255, 4692],
   [4, 11, 54, 111, 4692],
   [4, 11, 111, 255, 4692],
   [11, 19, 32, 157, 4692],
   [11, 19, 32, 312, 4692],
   [11, 32, 109, 157, 4692],
   [11, 32, 109, 312, 4692],
   [12, 19, 32, 157, 4693],
   [12, 19, 32, 312, 4693],
   [12, 32, 109, 157, 4693],
   [12, 32, 109, 312, 4693]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem dispatch :
    ∀ t ∈ rejected, (∀ i ∈ t, i ∈ extraRows .first) ∨
      (∀ i ∈ t, i ∈ extraRows .second) ∨ (∀ i ∈ t, i ∈ extraRows .third) := by
  decide +kernel

theorem twelve {t : List ℕ} (ht : t ∈ rejected) {H : Finset (Finset ℕ)}
    (hc : ∀ C ∈ H, ∃ i ∈ common ++ t, Choices.row i = C) :
    ¬ safe pos (B ∪ H) := by
  have h : ∃ k, ∀ i ∈ t, i ∈ extraRows k := by
    rcases dispatch t ht with a|b|c
    · exact ⟨.first,a⟩
    · exact ⟨.second,b⟩
    exact ⟨.third,c⟩
  obtain ⟨k,hk⟩ := h
  apply impossible k
  intro C hC
  obtain ⟨i,hi,hrow⟩ := hc C hC
  exact ⟨i,List.mem_append.mpr ((List.mem_append.mp hi).imp_right (hk i)),hrow⟩

end F.PH5Exclude
end

/- PH5Exclusion -/
section
/- PH05. The twelve exceptional original families have the same anchor
   [44, 664]. Dispatch their remaining five non-common labels to the three
   collision certificates, uniformly in all passive ports. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows optimum)
open F.PH5Clean (p3 p4 p5 p6 js)
open F.PH5Exclude (common rejected twelve)

def badTail : List (ℕ × List ℕ) :=
  [(11,[4,8,54]),(11,[4,8,255]),(11,[4,54,111]),(11,[4,111,255]),
   (11,[19,32,157]),(12,[19,32,157]),(11,[19,32,312]),(12,[19,32,312]),
   (11,[32,109,157]),(12,[32,109,157]),(11,[32,109,312]),(12,[32,109,312])]

def badCases (i k h : ℕ) (Z : List ℕ) : Bool :=
  decide (i = 44 ∧ k = 664 ∧ (h,Z) ∈ badTail)

namespace Exceptions
def baseIds := [4117,849,408,44,664] ++ p3 ++ p4 ++ p5 ++ p6 ++ js

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem checked :
    (∀ x ∈ baseIds, x ∈ common) ∧
    (∀ u ∈ badTail, ∃ t ∈ rejected, ∀ x ∈ u.1 :: (u.1+4681) :: u.2, x ∈ t) := by
  decide +kernel

theorem commonIds (p : Port) {j : ℕ} (hj : j ∈ js) {x : ℕ}
    (hx : x ∈ p.ids ∨ x ∈ [408,j,44,664]) : x ∈ common := by
  apply checked.1 x
  simp only [Port.ids,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;>
    simp [baseIds,p.ha,p.hb,p.hc,p.hd,hj]

theorem cover (p : Port) {j h : ℕ} {Z t : List ℕ} (hj : j ∈ js)
    (ht : ∀ x ∈ h :: (h+4681) :: Z, x ∈ t) {x : ℕ}
    (hx : x ∈ (p.ids ++ [h,h+4681,408,j]) ++ ([44,664] ++ Z)) : x ∈ common ++ t := by
  apply List.mem_append.mpr
  rcases List.mem_append.mp hx with left|right
  · rcases List.mem_append.mp left with hp|h0
    · exact .inl (commonIds p hj (.inl hp))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
    rcases h0 with rfl|rfl|rfl|rfl
    · exact .inr (ht _ (by simp))
    · exact .inr (ht _ (by simp))
    · exact .inl (commonIds p hj (.inr (by simp)))
    exact .inl (commonIds p hj (.inr (by simp)))
  rcases List.mem_append.mp right with hk|hz
  · exact .inl (commonIds p hj (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))))
  exact .inr (ht x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))

end Exceptions

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem exclusion {H : Rows} {p : Port} {h j i k : ℕ} {Z : List ℕ}
    (ho : H ∈ optimum) (sp : Split H p h 408 j) (gr : Groups H [i,k] Z)
    (hexcl : badCases i k h Z = true) : False := by
  classical
  unfold badCases at hexcl
  obtain ⟨rfl,rfl,hz⟩ := of_decide_eq_true hexcl
  obtain ⟨t,ht,htail⟩ := Exceptions.checked.2 (h,Z) hz
  refine twelve (H := H) ht ?_ (mem_filter.mp ho).2.2.2.2
  intro C hc
  rw [sp.form,gr.form,← rows_append] at hc
  obtain ⟨x,hx,rfl⟩ := mem_rows.mp hc
  exact ⟨x,Exceptions.cover p sp.hj htail hx,rfl⟩

end F.PH5Layout
end
