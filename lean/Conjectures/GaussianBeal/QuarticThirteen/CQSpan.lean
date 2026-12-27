import Conjectures.GaussianBeal.QuarticThirteen.CQFast
namespace QuarticOdd.Code
open Candidates

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Span (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∀ x∈chunk i, Closed x

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem batch (word len a b bits : ℕ) (h : check word len
    ((List.range' a (b-a)).flatMap chunk) bits = true) :
    Smaller word len → Span a b := by
  intro s i hl hu x hx
  exact sound s _ _ h x (List.mem_flatMap.mpr ⟨i,List.mem_range'_1.mpr (by omega),hx⟩)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem join {a b d : ℕ} (u : Span a b) (v : Span b d) : Span a d := by
  intro i hl hu
  rcases Nat.lt_or_ge i b with h|h
  · exact u i hl h
  · exact v i h hu

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem combine {word len a b d : ℕ} (u : Smaller word len → Span a b)
    (v : Smaller word len → Span b d) : Smaller word len → Span a d :=
  fun h => join (u h) (v h)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem exclude {c p q : G} {f : Form} (h0 : 2≤N c) (hc : N c^13 <2^194)
    (hr : 0≤c.re) (hi : 0≤c.im) (ha : Reg f.a) (hb : Rep f.b f.a)
    (he : side (U2 f*orient f.a)=true) (h : Tight 6 c f p q) (all : Span 0 297000) : False := by
  have hm : N c≤31066 := by
    by_contra! e
    have b := Nat.pow_le_pow_left (show 31067≤N c from e) 13
    omega
  obtain ⟨i,lt,mem⟩ := complete c f p q h0 hm hr hi ha hb he h
  exact all i (Nat.zero_le _) lt _ mem p q h h0 hc
end QuarticOdd.Code
