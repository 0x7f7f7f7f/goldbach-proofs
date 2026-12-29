import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.AlphabetList

noncomputable section
open scoped Classical
open EIC
namespace ACG

private abbrev Form := I × I × ℤ

-- Expanded formulas keep the finite verification inexpensive.
private def height (x : L) := x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7

private def norm (x : L) := x 0 * (x 0 - x 1 - x 2 - x 4) + x 1 * x 1 +
  x 2 * (x 2 - x 3) + x 3 * x 3 + x 4 * (x 4 - x 5) +
  x 5 * (x 5 - x 6) + x 6 * (x 6 - x 7) + x 7 * x 7

private theorem height_eq (a : L) : height a = ht a := by
  simp [height, ht, Fin.sum_univ_succ]
  ring

private theorem norm_eq (a : L) : norm a = D a a := by
  simp [norm, D, Fin.sum_univ_succ]
  ring

-- For a fixed total root r, retain the shorter member of each splitting,
-- including both orders when the heights agree.
private def candidates (r : L) := posList.filter fun c =>
  decide (2 * height c ≤ height r) && decide (norm (r - c) = 1)

private def mu (r a : L) (v : Form) :=
  (a v.1 - (r - a) v.1) + v.2.2 * (a v.2.1 - (r - a) v.2.1)

-- A valid form detects the chosen pair and vanishes on every other
-- splitting whose shorter member has at least the chosen height.
private def witness (r a : L) (p : List L) (v : Form) : Bool :=
  decide (mu r a v ≠ 0) && p.all fun c =>
    decide (height c < height a) || decide (mu r c v = 0) ||
      decide (c = a) || decide (c = r - a)

private def check (r : L) (ws : List Form) : Bool :=
  let p := candidates r
  p.all fun a => decide (∀ i, a i ≤ (r - a) i) || ws.any (witness r a p)

-- Each triple represents the linear form x ↦ x i + w * x j.
private def forms : List Form := [
  (0,4,-1),(4,5,-1),(1,5,1),(3,6,1),(5,6,-1),(1,3,1),
  (0,2,-1),(2,2,-2),(6,7,-1),(4,7,1),(0,1,-1),(2,3,-1),
  (3,4,1),(1,6,1),(2,7,1),(7,7,1),(2,5,1),(1,1,-2),
  (3,3,-2),(5,5,-2),(1,4,1),(1,2,1),(0,7,1),(4,6,1),
  (0,3,1),(1,7,1),(3,7,1),(3,5,1),(5,7,1),(0,5,1),
  (2,4,1),(6,0,2),(4,4,-2),(2,6,1),(0,5,2),(2,5,2),
  (0,6,1),(6,6,-2)]

set_option maxHeartbeats 50000000 in
private theorem checked : posList.all (fun r => check r forms) = true := by
  decide +kernel

private theorem mem_candidates {r c : L} (hc : Rt c) (hp : Positive c)
    (hd : Rt (r - c)) (hs : 2 * ht c ≤ ht r) : c ∈ candidates r := by
  refine List.mem_filter.mpr ⟨mem_posList.mpr ⟨hc, hp⟩, ?_⟩
  simp only [height_eq, norm_eq, hs, hd, decide_true, Bool.and_self]

theorem mu_cert {a b : L} (ha : Rt a) (hb : Rt b) (hp : Positive a) (hq : Positive b)
    (hr : Rt (a+b)) (hl : ht a ≤ ht b) (hn : ¬ a ≤ b) :
    ∃ (i j : I) (w : ℤ), (a i - b i) + w * (a j - b j) ≠ 0 ∧
      ∀ c, Rt c → Positive c → Rt (a+b-c) → ht a ≤ ht c → 2*ht c ≤ ht (a+b) →
        c ≠ a → c ≠ b → (c i - (a+b-c) i) + w * (c j - (a+b-c) j) = 0 := by
  have hrp : Positive (a + b) := ⟨fun i => add_nonneg (hp.1 i) (hq.1 i), rt_ne_zero hr⟩
  have hcheck : check (a + b) forms = true :=
    List.all_eq_true.mp checked _ (mem_posList.mpr ⟨hr, hrp⟩)
  have hba : a + b - a = b := add_sub_cancel_left a b
  have hin : a ∈ candidates (a + b) :=
    mem_candidates ha hp (by rwa [hba]) (by rw [ht_add]; omega)
  have hex := List.all_eq_true.mp hcheck a hin
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, hba] at hex
  rcases hex with hle | ⟨v, _, hv⟩
  · exact (hn hle).elim
  rw [witness, Bool.and_eq_true] at hv
  obtain ⟨hnz, hz⟩ := hv
  refine ⟨v.1, v.2.1, v.2.2, ?_, ?_⟩
  · simpa only [mu, hba] using of_decide_eq_true hnz
  · intro c hc hpc hrc hac hcr hca hcb
    have he := List.all_eq_true.mp hz c (mem_candidates hc hpc hrc hcr)
    simp only [Bool.or_eq_true, decide_eq_true_eq, height_eq, hba, hca, hcb,
      not_lt.mpr hac, false_or, or_false] at he
    exact he

end ACG
