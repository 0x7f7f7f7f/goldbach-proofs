import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Integral

/-! The positive Levi roots of height divisible by four form two copies of
the upper triangular radical in type A₂ and a commuting root subgroup. -/
noncomputable section
open scoped Classical
namespace Flag8
open EIC Matrix

def u0 : L := ![1,0,1,0,1,1,0,0]
def u1 : L := ![1,0,1,1,1,0,0,0]
def u2 : L := ![1,1,0,0,1,1,0,0]
def u3 : L := ![1,1,1,0,1,0,0,0]
def u4 : L := ![1,1,1,1,0,0,0,0]
def u5 : L := ![2,1,1,1,2,1,0,0]
def u6 : L := ![2,1,2,1,1,1,0,0]

def us : List L := [u0,u2,u3,u6,u5,u4,u1]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem us_table : ∀ i : Fin 240, 0 < ht (EHist.roots i) →
    EHist.roots i 6 = 0 → EHist.roots i 7 = 0 →
    ht (EHist.roots i) % 4 = 0 → EHist.roots i ∈ us := by
  decide +kernel

namespace Lab
variable {K : Type} [Field K] {l : Lab} {M : Mat K} {a : L} {s : List L}

def eligible {k : Type} [Field k] (a : L) (t : F k) : Prop :=
  0 < ht a ∧ a 6 = 0 ∧ a 7 = 0 ∧ ∃ m : ℕ, ht a = 4 * (m : ℤ) ∧ ∃ z : k,
    t = HahnSeries.single (m : ℤ) z

theorem to_us {k : Type} [Field k] {B : Mat (F k)} (h : l.Wd eligible B) :
    l.Roots (· ∈ us) B := by
  apply h.mono
  intro a t ha he
  obtain ⟨i,rfl⟩ := l.table ha
  obtain ⟨hp,h6,h7,m,hm,_⟩ := he
  exact us_table i hp h6 h7 (by omega)

variable [CharP K 3]

theorem peel (h : l.Roots (· ∈ a::s) M) (ha : Rt a)
    (hs : ∀ b ∈ s, b ≠ -a ∧ (Rt (a+b) → a+b ∈ s)) :
    ∃ (N : Mat K) (t : K), l.Roots (· ∈ s) N ∧ M = N * l.X a t :=
  extract h ha (fun _ _ hb => List.mem_cons.mp hb) (fun _ _ hb => hs _ hb)

def norm (l : Lab) (a b c d e f g : K) :=
  l.X u1 b * l.X u4 e * l.X u5 f * l.X u6 g * l.X u3 d * l.X u2 c * l.X u0 a

set_option maxHeartbeats 1000000 in
theorem normalize (h : l.Roots (· ∈ us) M) :
    ∃ a b c d e f g : K, M = l.norm a b c d e f g := by
  unfold us at h
  obtain ⟨M0,a,h0,e0⟩ := peel h (by decide +kernel) (by decide +kernel)
  obtain ⟨M1,c,h1,e1⟩ := peel h0 (by decide +kernel) (by decide +kernel)
  obtain ⟨M2,d,h2,e2⟩ := peel h1 (by decide +kernel) (by decide +kernel)
  obtain ⟨M3,g,h3,e3⟩ := peel h2 (by decide +kernel) (by decide +kernel)
  obtain ⟨M4,f,h4,e4⟩ := peel h3 (by decide +kernel) (by decide +kernel)
  obtain ⟨M5,e,h5,e5⟩ := peel h4 (by decide +kernel) (by decide +kernel)
  obtain ⟨M6,b,h6,e6⟩ := peel h5 (by decide +kernel) (by decide +kernel)
  have he : M6 = 1 := by
    cases h6 with
    | one => rfl
    | step _ ht _ => exact False.elim (List.not_mem_nil ht)
  exact ⟨a,b,c,d,e,f,g,by rw [e0,e1,e2,e3,e4,e5,e6,he,one_mul]; rfl⟩

end Lab
end Flag8
