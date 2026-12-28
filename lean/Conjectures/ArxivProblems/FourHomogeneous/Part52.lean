import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part36
import Conjectures.ArxivProblems.FourHomogeneous.Part41
import Conjectures.ArxivProblems.FourHomogeneous.Part43
import Conjectures.ArxivProblems.FourHomogeneous.Part46
import Conjectures.ArxivProblems.FourHomogeneous.Part49

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- FarArcAudit -/
section
namespace Chroma.Ten.FarArc
open Survey AuxArc

/-- A card records one path per chosen parity of an unordered pair of tips.
The low nibble counts the vertices of the main path. They are followed,
optionally, by the vertices of a short ear and a sentinel 1. -/
abbrev Cards := List (List ℕ)

def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => (n % 16) :: digits k (n/16)

def tailDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n ≤ 1 then [] else (n % 16) :: tailDigits k (n/16)

def routes (cards : Cards) (i j : ℕ) : List (List ℕ × List ℕ) :=
  let k := max i j
  (cards.getD (k*(k-1)/2+min i j) []).map fun n =>
    let p := digits (n % 16) (n/16)
    let d := tailDigits 4 (n >>> (4+4*(n % 16)))
    if i < j then (p,d) else (p.reverse,d.reverse)

def clean (P : Core) (s i j t : ℕ) (tri : Bool) (z : List ℕ × List ℕ) : Bool :=
  let p := z.1
  let d := z.2
  let q := t + (p.length-1)
  decide ((q = 3 → 10 ≤ i ∧ 10 ≤ j) ∧
    (4 ≤ q → q < 10 → q % 2 ≠ 0) ∧
    (4 ≤ q → q ≤ 10 → tri = false ∧ touched P p = false) ∧
    (q = 10 → bypass P (minEar s) p (p.idxOf (d.getD 0 0))
      (p.idxOf (d.getD (d.length-1) 0)) d = false))

def pass (P : Core) (s i j : ℕ) (ps : List (List ℕ × List ℕ))
    (t : ℕ) (tri : Bool) : Bool :=
  decide (i < 10 → j < 10 → (arcGap 10 i j,t) ∉ banList.take s) &&
    ps.all (clean P s i j t tri)

variable {P : Core} {s i j t r : ℕ} {tri : Bool} {a b : Name}
    {ps : List (List ℕ × List ℕ)} {cards : Cards}

theorem Law.permits (h : Law P s i j t tri)
    (hp : (ps.all fun z => pathOK P i j z.1) = true) :
    pass P s i j ps t tri = true := by
  rw [pass,Bool.and_eq_true]
  refine ⟨decide_eq_true h.ban,List.all_eq_true.mpr ?_⟩
  intro z hz
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h.rule z.1 (List.all_eq_true.mp hp _ hz)
  exact decide_eq_true ⟨h₃,h₄,h₅,fun e => h₆ e _ _ _⟩

private instance : Decidable (Remains P i j t) := by unfold Remains; infer_instance
private instance : Decidable (Same P a b r tri) := by
  unfold Same
  by_cases h : a = b
  · rw [ite_eq_left h]; infer_instance
  rw [ite_eq_right h]; infer_instance
private instance : Decidable (skip P a) := by unfold skip; infer_instance

def guard (P : Core) (a b : Name) (r : ℕ) (tri : Bool) : Bool :=
  decide (tri = true → r ≤ 4 ∧ ¬ skip P a ∧ ¬ skip P b)

def audit (P : Core) (s : ℕ) (cards : Cards) (i j : ℕ) : Bool :=
  let T := (book P).T
  let a := T.read i
  let b := T.read j
  let x := a.root
  let y := b.root
  if x = y then
    (List.range 9).all fun r =>
      if decide (Same P a b r false) then (T.row i r false).testBit j else true
  else
    let ps := routes cards i j
    let d := P.depth x + P.depth y + 2
    let ok := pass P s x y ps
    (ps.all fun z => pathOK P x y z.1) &&
    ((List.range d).all fun t =>
      if decide (0 < t ∧ (t = 1 → edge P x y = false)) && ok t false then
        decide (Remains P (min x y) (max x y) t)
      else true) &&
    ((List.range 9).all fun r =>
      [false,true].all fun tri =>
        (T.row i r tri).testBit j || !(guard P a b r tri && ok (d+r) tri))

def review (P : Core) (s : ℕ) (cards : Cards) : Bool :=
  let idx := List.range (book P).T.n
  idx.all fun i => idx.all fun j => audit P s cards i j

end Chroma.Ten.FarArc
end

/- FarCards -/
section
namespace Chroma.Ten.FarArc

def certF1 : Cards :=
  [[0x122,0x104325],[0x10434,0x1233],[0x232,0x210435],[0x10454,0x123455],
   [0x23454,0x210455],[0x3210456,0x3453],[0x1234566,0x104565],[0x2104566,0x234565],
   [0x34564,0x32104567],[0x562,0x54098767],[0x1045676,0x109875],[0x2109876,0x23409877],
   [0x3409876,0x345675],[0x5409876,0x5673],[0x672,0x65409877],[0x10984,0x12340987],
   [0x2340986,0x210985],[0x3210986,0x340985],[0x56784,0x540985],[0x6540986,0x6783],
   [0x782,0x76540987],[0x1234096,0x1093],[0x21094,0x234095],[0x34094,0x321095],
   [0x54094,0x567895],[0x67894,0x654095],[0x7654096,0x7893],[0x892,0x87654097]]

theorem verifiedF1 : review F1 0 certF1 = true := by decide +kernel

def certF2 : Cards :=
  [[0x122,0x11210a325],[0x12344,0x10a345],[0x123210a346,0x2343],[0x10a3456,0x123455],
   [0x23454,0x123210a3457],[0x452,0x14543a0987659],[0x1234566,0x10a34567],[0x123210a34568,0x234565],
   [0x43a098768,0x4563],[0x562,0x156543a098769],[0x110123a09878,0x109875],[0x2109876,0x23a09877],
   [0x45674,0x43a09877],[0x543a09878,0x5673],[0x672,0x1676543a09879],[0x10984,0x110123a0987],
   [0x23a0986,0x210985],[0x43a0986,0x456785],[0x56784,0x543a0987],[0x6543a0988,0x6783],
   [0x782,0x17876543a0989],[0x110123a096,0x1093],[0x21094,0x23a095],[0x4321096,0x43a095],
   [0x543a096,0x567895],[0x67894,0x6543a097],[0x76543a098,0x7893],[0x892,0x189876543a099],
   [0x123a4,0x10a3],[0x210a4,0x23a3],[0x13a43210a6,0x43a3],[0x543a4,0x13a543210a7],
   [0x67890a6,0x6543a5],[0x76543a6,0x7890a5],[0x890a4,0x10a890123a7],[0x10a90123a6,0x90a3]]

theorem verifiedF2 : review F2 1 certF2 = true := by decide +kernel

def certF3 : Cards :=
  [[0x122,0x11210a54327],[0x10a5436,0x1233],[0x232,0x123210a5437],[0x12344,0x10a545],
   [0x210a546,0x2343],[0x342,0x1343210a547],[0x1098766,0x10a565],[0x210a566,0x234565],
   [0x34564,0x3210a567],[0x14543210a568,0x4563],[0x10a5676,0x109875],[0x2109876,0x210a5677],
   [0x3210a5678,0x345675],[0x45674,0x45a09877],[0x672,0x16765a09877],[0x10984,0x10a56787],
   [0x210a56788,0x210985],[0x3210986,0x345a0987],[0x45a0986,0x456785],[0x65a0986,0x6783],
   [0x782,0x178765a0987],[0x10910a567898,0x1093],[0x21094,0x2345a097],[0x345a096,0x321095],
   [0x4321096,0x45a095],[0x67894,0x65a095],[0x765a096,0x7893],[0x892,0x1898765a097],
   [0x12345a6,0x10a3],[0x210a4,0x2345a5],[0x345a4,0x3210a5],[0x43210a6,0x45a3],
   [0x67890a6,0x65a3],[0x765a4,0x7890a5],[0x890a4,0x8765a5],[0x98765a6,0x90a3]]

theorem verifiedF3 : review F3 2 certF3 = true := by decide +kernel

def certF4 : Cards :=
  [[0x232,0x123210ab437],[0x23454,0x1234210ab457],[0x1343210ab458,0x3453],[0x21cd766,0x234565],
   [0x34564,0x321cd767],[0x562,0x15654321cd769],[0x21cd786,0x210985],[0x3210986,0x321cd787],
   [0x56784,0x54ba0987],[0x17867dc10988,0x6783],[0x21094,0x110921cd7897],[0x34ba096,0x321095],
   [0x54ba096,0x567895],[0x67894,0x178967dc1097],[0x892,0x18987dc1097],[0x210a4,0x234ba5],
   [0x34ba4,0x3210a5],[0x54ba4,0x14ba543210a7],[0x67890a6,0x654ba5],[0x890a4,0x189087dc10a7],
   [0x10a901234ba8,0x90a3],[0x234b4,0x210ab5],[0x134b3210ab6,0x34b3],[0x14b543210ab8,0x54b3],
   [0x654b4,0x67890ab7],[0x87654b6,0x890ab5],[0x90ab4,0x10ab901234b7],[0xab2,0x1aba01234b7],
   [0x11c210987dc8,0x21c3],[0x321c4,0x132134ba01c7],[0x54321c6,0x567dc5],[0x67dc4,0x17dc678901c7],
   [0x87dc4,0x8901c5],[0x901c4,0x987dc5],[0xa01c4,0x101ca0987dc7],[0xb4321c6,0xba01c5],
   [0x21cd4,0x11cd210987d7],[0x34567d6,0x321cd5],[0x567d4,0x54321cd7],[0x17d678901cd8,0x67d3],
   [0x187d8901cd6,0x87d3],[0x987d4,0x901cd5],[0xa0987d6,0xa01cd5],[0xba01cd6,0xb4321cd7],
   [0xcd2,0x1cdc10987d7]]

theorem verifiedF4 : review F4 3 certF4 = true := by decide +kernel

def certF5 : Cards :=
  [[0x122,0x11210ab4327],[0x112310ab436,0x1233],[0x232,0x123210ab437],[0x10ab456,0x123455],
   [0x23454,0x1234210ab457],[0x1343210ab458,0x3453],[0x1234566,0x10ab4567],[0x1234210ab4568,0x234565],
   [0x34564,0x1343210ab4569],[0x562,0x15654ba098769],[0x10ab45678,0x109875],[0x2109876,0x1210234ba09879],
   [0x34ba09878,0x345675],[0x156754ba09878,0x5673],[0x672,0x167654ba09879],[0x10984,0x1101234ba0989],
   [0x1210234ba0988,0x210985],[0x3210986,0x34ba0987],[0x56784,0x54ba0987],[0x1678654ba0988,0x6783],
   [0x782,0x1787654ba0989],[0x1101234ba098,0x1093],[0x21094,0x1210234ba097],[0x34ba096,0x321095],
   [0x54ba096,0x567895],[0x67894,0x654ba097],[0x17897654ba098,0x7893],[0x892,0x18987654ba099],
   [0x110a1234ba6,0x10a3],[0x210a4,0x234ba5],[0x34ba4,0x3210a5],[0x54ba4,0x14ba543210a7],
   [0x67890a6,0x654ba5],[0x7654ba6,0x7890a5],[0x890a4,0x87654ba7],[0x10a901234ba8,0x90a3],
   [0x10ab4,0x1234b5],[0x234b4,0x210ab5],[0x134b3210ab6,0x34b3],[0x14b543210ab8,0x54b3],
   [0x654b4,0x67890ab7],[0x7890ab6,0x7654b5],[0x87654b6,0x890ab5],[0x90ab4,0x10ab901234b7],
   [0xab2,0x1aba01234b7]]

theorem verifiedF5 : review F5 3 certF5 = true := by decide +kernel

def certF6 : Cards :=
  [[0x11210ab236,0x1233],[0x12344,0x11210ab2347],[0x342],[0x1098766,0x17610987dc569],
   [0x34564,0x156345cd767],[0x15645cd766,0x4563],[0x10984,0x11012ba0987],[0x3210986,0x121032ba0987],
   [0x156745cd786,0x456785],[0x16765cd786,0x6783],[0x11012ba096,0x1093],[0x121032ba096,0x321095],
   [0x4321096,0x1210432ba097],[0x67894,0x16765cd7897],[0x892],[0x110a12ba4,0x10a3],
   [0x32ba4,0x12ba3210a5],[0x12ba43210a6,0x432ba5],[0x67890a6,0x65432ba7],[0x890a4,0x10a89012ba7],
   [0x10a9012ba6,0x90a3],[0x112b10ab4,0x12b3],[0x12b3210ab6,0x32b3],[0x432b4,0x12b43210ab7],
   [0x65432b6,0x67890ab7],[0x10ab89012b6,0x890ab5],[0x90ab4,0x10ab9012b5],[0xab2,0x1aba012b5],
   [0x12345c6,0x10987dc7],[0x345c4,0x15c34567dc7],[0x15c4567dc6,0x45c3],[0x165c67dc4,0x65c3],
   [0x87dc4,0x17dc8765c5],[0x17dc98765c6,0x987dc5],[0x1ab2a012345c8,0xab2345c7],[0xb2345c6,0x15cb234567dc9],
   [0x10987d6,0x12345cd7],[0x15cd34567d6,0x345cd5],[0x45cd4,0x15cd4567d5],[0x167d65cd4,0x67d3],
   [0x17d8765cd6,0x87d3],[0x987d4,0x17d98765cd7],[0xa0987d6,0x17da098765cd9],[0x1ba0b210987d8,0xba0987d7],
   [0xcd2,0x1cdc567d5]]

theorem verifiedF6 : review F6 4 certF6 = true := by decide +kernel

def certF7 : Cards :=
  [[0x11210ab236,0x1233],[0x12344,0x11210ab2347],[0x342],[0x11210ab23458,0x123455],
   [0x134532ba098765a,0x3453],[0x452],[0x1098766,0x11012ba098769],[0x34564,0x32ba098769],
   [0x1456432ba09876a,0x4563],[0x562],[0x11012ba09878,0x109875],[0x32ba09878,0x345675],
   [0x45674,0x432ba09879],[0x15675432ba0987a,0x5673],[0x672],[0x11012ba09878,0x109875],
   [0x32ba09878,0x345675],[0x45674,0x432ba09879],[0x15675432ba0987a,0x5673],[0x672],
   [],[0x10984,0x11012ba0987],[0x3210986,0x121032ba0987],[0x432ba0988,0x456785],
   [0x56784,0x5432ba0989],[0x167865432ba098a,0x6783],[0x782],[0x782],
   [0x11012ba096,0x1093],[0x121032ba096,0x321095],[0x4321096,0x1210432ba097],[0x5432ba098,0x567895],
   [0x67894,0x65432ba099],[0x1789765432ba09a,0x7893],[0x1789765432ba09a,0x7893],[0x892],
   [0x110a12ba4,0x10a3],[0x32ba4,0x12ba3210a5],[0x12ba43210a6,0x432ba5],[0x5432ba6,0x12ba543210a7],
   [0x67890a6,0x65432ba7],[0x10a789012ba8,0x7890a5],[0x10a789012ba8,0x7890a5],[0x890a4,0x10a89012ba7],
   [0x10a9012ba6,0x90a3],[0x112b10ab4,0x12b3],[0x12b3210ab6,0x32b3],[0x432b4,0x12b43210ab7],
   [0x12b543210ab8,0x5432b5],[0x65432b6,0x67890ab7],[0x7890ab6,0x10ab789012b7],[0x7890ab6,0x10ab789012b7],
   [0x10ab89012b6,0x890ab5],[0x90ab4,0x10ab9012b5],[0xab2,0x1aba012b5]]

theorem verifiedF7 : review F7 4 certF7 = true := by decide +kernel

def certF7plus : Cards :=
  [[0x11210ab236,0x1233],[0x12344,0x11210ab2347],[0x342],[0x11210ab23458,0x123455],
   [0x134532ba098765a,0x3453],[0x452],[0x1098766,0x11012ba098769],[0x34564,0x32ba098769],
   [0x1456432ba09876a,0x4563],[0x562],[0x10984,0x11012ba0987],[0x3210986,0x121032ba0987],
   [0x432ba0988,0x456785],[0x56784,0x5432ba0989],[0x167865432ba098a,0x6783],[0x11012ba096,0x1093],
   [0x121032ba096,0x321095],[0x4321096,0x1210432ba097],[0x5432ba098,0x567895],[0x67894,0x65432ba099],
   [0x892],[0x110a12ba4,0x10a3],[0x32ba4,0x12ba3210a5],[0x12ba43210a6,0x432ba5],
   [0x5432ba6,0x12ba543210a7],[0x67890a6,0x65432ba7],[0x890a4,0x10a89012ba7],[0x10a9012ba6,0x90a3],
   [0x112b10ab4,0x12b3],[0x12b3210ab6,0x32b3],[0x432b4,0x12b43210ab7],[0x12b543210ab8,0x5432b5],
   [0x65432b6,0x67890ab7],[0x10ab89012b6,0x890ab5],[0x90ab4,0x10ab9012b5],[0xab2,0x1aba012b5],
   [0x1cd10987ced8,0x1ced10987cd7],[0x1cd34567ced8,0x1ced34567cd7],[0x1ced4567cd6,0x1cd4567ced7],[0x1cd567ced6,0x1ced567cd5],
   [0x1ced67cd4,0x1cd67ced5],[0x1ced87cd4,0x1cd87ced5],[0x1cd987ced6,0x1ced987cd5],[0x1cda0987ced8,0x1ceda0987cd7],
   [0x1cedba0987cd8,0x1cdba0987ced9],[0x1ce10987cde8,0x1cde10987ce7],[0x1ce34567cde8,0x1cde34567ce7],[0x1cde4567ce6,0x1ce4567cde7],
   [0x1ce567cde6,0x1cde567ce5],[0x1cde67ce4,0x1ce67cde5],[0x1cde87ce4,0x1ce87cde5],[0x1ce987cde6,0x1cde987ce5],
   [0x1cea0987cde8,0x1cdea0987ce7],[0x1cdeba0987ce8,0x1ceba0987cde9],[0x1dcede2,0x1dedce3]]

theorem verifiedF7plus : review F7plus 4 certF7plus = true := by decide +kernel

def certF8 : Cards :=
  [[0x122,0x11210abc327],[0x12344,0x112310abc347],[0x123210abc348,0x2343],[0x112310abc3458,0x123455],
   [0x23454,0x123210abc3459],[0x452],[0x1234566,0x112310abc34569],[0x123210abc3456a,0x234565],
   [0x145643cba09876a,0x4563],[0x562],[0x110123cba0987a,0x109875],[0x2109876,0x121023cba09879],
   [0x45674,0x1456743cba09879],[0x1567543cba0987a,0x5673],[0x672],[0x10984,0x110123cba0989],
   [0x121023cba0988,0x210985],[0x43cba0988,0x456785],[0x56784,0x15678543cba0989],[0x16786543cba098a,0x6783],
   [0x782],[0x110123cba098,0x1093],[0x21094,0x121023cba097],[0x4321096,0x1321043cba097],
   [0x543cba098,0x567895],[0x67894,0x167896543cba099],[0x178976543cba09a,0x7893],[0x892],
   [0x110a123cba6,0x10a3],[0x210a4,0x1210a23cba5],[0x13cba43210a6,0x43cba5],[0x543cba6,0x13cba543210a7],
   [0x67890a6,0x6543cba7],[0x76543cba8,0x7890a5],[0x890a4,0x10a890123cba9],[0x10a90123cba8,0x90a3],
   [0x10ab4,0x110ab123cb5],[0x23cb4,0x123cb210ab5],[0x43cb4,0x13cb43210ab7],[0x13cb543210ab8,0x543cb5],
   [0x6543cb6,0x67890ab7],[0x7890ab6,0x76543cb7],[0x10ab890123cb8,0x890ab5],[0x90ab4,0x10ab90123cb7],
   [0xab2,0x1aba0123cb7],[0x123c4,0x1123c10abc5],[0x123c210abc6,0x23c3],[0x13c43210abc8,0x43c3],
   [0x543c4,0x13c543210abc9],[0x67890abc8,0x6543c5],[0x76543c6,0x7890abc7],[0x890abc6,0x10abc890123c7],
   [0x10abc90123c6,0x90abc5],[0x1abca0123c6,0xabc3],[0xbc2,0x1bcba0123c7]]

theorem verifiedF8 : review F8 5 certF8 = true := by decide +kernel

def certF9 : Cards :=
  [[0x232],[0x2343],[0x342],[0x23454],
   [0x3453],[0x452],[0x21cba09876a,0x234565],[0x34564],
   [0x4563],[0x562],[0x2109876,0x11021cba09879],[0x321cba0987a,0x345675],
   [0x45674],[0x5673],[0x672],[0x11021cba0988,0x210985],
   [0x3210986,0x110321cba0989],[0x4321cba098a,0x456785],[0x56784],[0x6783],
   [0x782],[0x21094,0x11021cba097],[0x110321cba098,0x321095],[0x4321096,0x1104321cba099],
   [0x54321cba09a,0x567895],[0x67894],[0x7893],[0x892],
   [0x11cba210a4,0x110a21cba5],[0x110a321cba6,0x11cba3210a5],[0x11cba43210a6,0x110a4321cba7],[0x110a54321cba8,0x11cba543210a7],
   [0x67890a6,0x10a678901cba9],[0x10a78901cba8,0x7890a5],[0x890a4,0x10a8901cba7],[0x10a901cba6,0x90a3],
   [0x110ab21cb4,0x11cb210ab5],[0x11cb3210ab6,0x110ab321cb5],[0x110ab4321cb6,0x11cb43210ab7],[0x11cb543210ab8,0x110ab54321cb7],
   [0x10ab678901cb8,0x101cb67890ab7],[0x101cb7890ab6,0x10ab78901cb7],[0x10ab8901cb6,0x101cb890ab5],[0x101cb90ab4,0x10ab901cb5],
   [0xab2,0x1aba01cb5],[0x11c210abc6,0x21c3],[0x321c4,0x11c3210abc7],[0x11c43210abc8,0x4321c5],
   [0x54321c6,0x11c543210abc9],[0x101c67890abc8,0x10abc678901c7],[0x10abc78901c6,0x101c7890abc7],[0x101c890abc6,0x10abc8901c5],
   [0x10abc901c4,0x101c90abc5],[0x1abca01c4,0x1a01cabc3],[0xbc2,0x1bcba01c5]]

theorem verifiedF9 : review F9 6 certF9 = true := by decide +kernel

def certF10 : Cards :=
  [[0x12],[0x123],[0x122],[0x1234],
   [0x1233],[0x232],[0x12345],[0x12344],
   [0x2343],[0x342],[0x123456],[0x123455],
   [0x23454],[0x3453],[0x452],[0x98765],
   [0x1098766],[0x234565],[0x34564],[0x4563],
   [0x562],[0x9874],[0x109875],[0x2109876],
   [0x345675],[0x45674],[0x5673],[0x672],
   [0x983],[0x10984],[0x210985],[0x3210986],
   [0x456785],[0x56784],[0x6783],[0x782],
   [0x983],[0x10984],[0x210985],[0x3210986],
   [0x456785],[0x56784],[0x6783],[0x782],
   [],[0x92],[0x1093],[0x21094],
   [0x321095],[0x4321096],[0x567895],[0x67894],
   [0x7893],[0x892],[0x892]]

theorem verifiedF10 : review F10 7 certF10 = true := by decide +kernel

def certF10plus : Cards :=
  [[0x123],[0x12345],[0x2343],[0x123456],
   [0x23454],[0x452],[0x98765],[0x234565],
   [0x4563],[0x562],[0x9874],[0x2109876],
   [0x45674],[0x5673],[0x672],[0x983],
   [0x210985],[0x456785],[0x56784],[0x6783],
   [0x782],[0x92],[0x21094],[0x4321096],
   [0x567895],[0x67894],[0x7893],[0x892],
   [0x1acb01ab4,0x1ab01acb5],[0x1acb21ab4,0x1ab21acb5],[0x1acb4321ab6,0x1ab4321acb7],[0x1ab54321acb8,0x1acb54321ab7],
   [0x1acb654321ab8,0x1ab654321acb9],[0x1ab78901acb8,0x1acb78901ab7],[0x1acb8901ab6,0x1ab8901acb7],[0x1ab901acb6,0x1acb901ab5],
   [0x1abc01ac4,0x1ac01abc5],[0x1abc21ac4,0x1ac21abc5],[0x1abc4321ac6,0x1ac4321abc7],[0x1ac54321abc8,0x1abc54321ac7],
   [0x1abc654321ac8,0x1ac654321abc9],[0x1ac78901abc8,0x1abc78901ac7],[0x1abc8901ac6,0x1ac8901abc7],[0x1ac901abc6,0x1abc901ac5],
   [0x1bacbc2,0x1bcbac3],[0x1dfe0123de6,0x1de0123dfe7],[0x1dfe23de4,0x1de23dfe5],[0x1dfe43de4,0x1de43dfe5],
   [0x1de543dfe6,0x1dfe543de5],[0x1dfe6543de6,0x1de6543dfe7],[0x1de76543dfe8,0x1dfe76543de7],[0x1dfe876543de8,0x1de876543dfe9],
   [0x1de90123dfe8,0x1dfe90123de7],[0x1deba123dfe8,0x1dfeba123de7],[0x1deca123dfe8,0x1dfeca123de7],[0x1def0123df6,0x1df0123def7],
   [0x1def23df4,0x1df23def5],[0x1def43df4,0x1df43def5],[0x1df543def6,0x1def543df5],[0x1def6543df6,0x1df6543def7],
   [0x1df76543def8,0x1def76543df7],[0x1def876543df8,0x1df876543def9],[0x1df90123def8,0x1def90123df7],[0x1dfba123def8,0x1defba123df7],
   [0x1dfca123def8,0x1defca123df7],[0x1edfef2,0x1efedf3]]

theorem verifiedF10plus : review F10plus 7 certF10plus = true := by decide +kernel

end Chroma.Ten.FarArc
end

/- FarArcSound -/
section
namespace Chroma.Ten.FarArc
open Survey AuxArc

variable {P : Core} {s i j t r : ℕ} {cards : Cards}

theorem audited (h : review P s cards = true)
    (hi : i < (book P).T.n) (hj : j < (book P).T.n) :
    audit P s cards i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)

theorem review_extra (h : (P,s) ∈ stageList) (hc : review P s cards = true)
    (hi : P.Port i) (hj : P.Port j) (ne : i ≠ j) (pos : 0 < t)
    (fresh : t = 1 → j ∉ typed P.rows i) (lt : t < P.depth i + P.depth j + 2)
    (law : Law P s i j t false) : Remains P (min i j) (max i j) t := by
  have find {x : ℕ} (hx : P.Port x) : ∃ k < (book P).T.n, ((book P).T.read k).root = x := by
    have hd := hx.2
    have tip : Tip (P.depth x) (P.depth x) := by unfold Tip; omega
    obtain ⟨k,hk,e⟩ := book_legal h ⟨x,code (P.depth x)⟩ ⟨hx,_,tip,rfl⟩
    exact ⟨k,hk,congrArg Name.root e⟩
  obtain ⟨k,hk,ek⟩ := find hi
  obtain ⟨l,hl,el⟩ := find hj
  have ha := audited hc hk hl
  dsimp only [audit] at ha
  rw [ek,el,ite_eq_right ne,Bool.and_eq_true,Bool.and_eq_true] at ha
  have bits := List.all_eq_true.mp ha.1.2 t (List.mem_range.mpr lt)
  have guard : 0 < t ∧ (t = 1 → edge P i j = false) :=
    ⟨pos,fun e => Bool.eq_false_iff.mpr fun he => fresh e (edge_iff.mp he)⟩
  rw [decide_eq_true guard,law.permits ha.1.1] at bits
  exact of_decide_eq_true bits

def Steps (P : Core) (s : ℕ) : Prop :=
  ∀ i < (book P).T.n, ∀ j < (book P).T.n, ∀ r ≤ 8, ∀ tri,
    let a := (book P).T.read i
    let b := (book P).T.read j
    (tri = true → r ≤ 4 ∧ ¬ skip P a ∧ ¬ skip P b) →
    (a.root = b.root → Same P a b r tri) →
    (a.root ≠ b.root → Law P s a.root b.root (P.depth a.root + P.depth b.root + 2 + r) tri) →
    ((book P).T.row i r tri).testBit j = true

theorem review_step (hc : review P s cards = true) : Steps P s := by
  intro i hi j hj r hr tri a b bound same distinct
  have ha := audited hc hi hj
  dsimp only [audit] at ha
  have mem := List.mem_range.mpr (show r < 9 by omega)
  by_cases he : a.root = b.root
  · rw [ite_eq_left he] at ha
    have ok := same he
    have e := ok.1
    subst tri
    have bits := List.all_eq_true.mp ha r mem
    rwa [ite_eq_left (decide_eq_true ok)] at bits
  rw [ite_eq_right he,Bool.and_eq_true,Bool.and_eq_true] at ha
  have ht : tri ∈ [false,true] := by cases tri <;> decide
  have bits := List.all_eq_true.mp (List.all_eq_true.mp ha.2 r mem) tri ht
  have hg : guard P a b r tri = true := decide_eq_true bound
  rw [hg,(distinct he).permits ha.1.1,Bool.true_and,Bool.not_true,Bool.or_false] at bits
  exact bits

end Chroma.Ten.FarArc
end

/- FarCheck -/
section
namespace Chroma.Ten.FarArc
open Survey

variable {P : Core} {s i j t : ℕ}

theorem reviewed (h : (P,s) ∈ stageList) : ∃ cards, review P s cards = true := by
  simp only [stageList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,verifiedF1⟩
  · exact ⟨_,verifiedF2⟩
  · exact ⟨_,verifiedF3⟩
  · exact ⟨_,verifiedF4⟩
  · exact ⟨_,verifiedF5⟩
  · exact ⟨_,verifiedF6⟩
  · exact ⟨_,verifiedF7⟩
  · exact ⟨_,verifiedF7plus⟩
  · exact ⟨_,verifiedF8⟩
  · exact ⟨_,verifiedF9⟩
  · exact ⟨_,verifiedF10⟩
  exact ⟨_,verifiedF10plus⟩

theorem extra (h : (P,s) ∈ stageList) (hi : P.Port i) (hj : P.Port j) (ne : i ≠ j)
    (pos : 0 < t) (fresh : t = 1 → j ∉ typed P.rows i)
    (lt : t < P.depth i + P.depth j + 2) (law : Law P s i j t false) :
    Remains P (min i j) (max i j) t := by
  obtain ⟨_,hc⟩ := reviewed h
  exact review_extra h hc hi hj ne pos fresh lt law

theorem step (h : (P,s) ∈ stageList) : Steps P s := by
  obtain ⟨_,hc⟩ := reviewed h
  exact review_step hc

end Chroma.Ten.FarArc
end

/- FarGeometry -/
section
namespace Chroma.Ten.FarArc
open Finset AuxArc
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {v w : ℕ → V} {i j t s : ℕ} {p : List ℕ} {tri : Bool}

private def rim (P : Core) : Bool :=
  decide (10 ≤ P.rows.length) && (List.range 10).all fun a =>
    edge P a (OS.roll 10 a) && edge P (OS.roll 10 a) a

private theorem rims : (stageList.all fun ps => rim ps.1) = true := by decide +kernel

/-- The first ten vertices of every listed core form the initial cycle.
An excursion on this rim is also an ear there, including the one-edge case. -/
private theorem main_cycle (stage : (P,s) ∈ stageList) (cp : G.Copy P.rows v)
    (e : Extra G P v i j t w) :
    G.Circuit 10 v ∧ (i < 10 → j < 10 → G.HasEar 10 v i j t) := by
  have h : rim P = true := List.all_eq_true.mp rims (P,s) stage
  simp only [rim,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨len,adj⟩ := h
  refine ⟨⟨by decide,cp.inj.mono (range_mono len),fun a ha =>
    follow cp (ha.trans_le len) (adj a ha).1⟩,?_⟩
  intro hi hj
  refine ⟨w,hi,hj,e.ne,e.pos,e.first,e.last,e.inj,e.edge,
    fun k hk hkt a ha => e.outside k hk hkt a (ha.trans_le len),?_⟩
  intro ht
  constructor
  · intro he
    exact e.fresh ht (by rw [he]; exact edge_iff.mp (adj i hi).1)
  intro he
  exact e.fresh ht (by rw [he]; exact edge_iff.mp (adj j hj).2)

private theorem triangle (nt : NoTouch G) (cp : G.Copy P.rows v) (c : G.Circuit 10 v)
    (e : Extra G P v i j t w) (hp : pathOK P i j p = true)
    (hq : t + (p.length-1) = 3) : 10 ≤ i ∧ 10 ≤ j := by
  obtain ⟨u,hu,_,outer⟩ := close cp e hp hq.ge
  rw [hq] at hu outer
  have away (a : ℕ) (ha : a ≤ t) (b : ℕ) (hb : w a = v b) : 10 ≤ b := by
    by_contra! h
    obtain ⟨r,hr,he⟩ := outer a ha
    exact nt 10 (by decide) le_rfl v c ⟨b,h,by rw [← hb,← he]; exact hu.tri_at hr⟩
  exact ⟨away 0 (Nat.zero_le _) i e.first,away t le_rfl j e.last⟩

private theorem untouched (nt : NoTouch G) (cp : G.Copy P.rows v)
    (vis : Visit G P v i j t tri) (hp : pathOK P i j p = true)
    (lo : 4 ≤ t + (p.length-1)) (hi : t + (p.length-1) ≤ 10) :
    tri = false ∧ touched P p = false := by
  obtain ⟨w,e,hit⟩ := vis
  obtain ⟨u,hu,core,outer⟩ := close cp e hp (le_trans (by decide : 3 ≤ 4) lo)
  have none := nt _ lo hi u hu
  constructor
  · by_contra! no
    obtain ⟨a,ha,_,b,hb,d,hd,bd⟩ := hit (Bool.eq_true_of_not_eq_false no)
    obtain ⟨r,hr,he⟩ := outer a ha
    exact none ⟨r,hr,by rw [he]; exact ⟨_,(mem_inter.mp hb).1,_,(mem_inter.mp hd).1,bd⟩⟩
  by_contra! no
  obtain ⟨a,ha,ht⟩ := touch cp (Bool.eq_true_of_not_eq_false no)
  obtain ⟨r,hr,he⟩ := core a ha
  exact none ⟨r,hr,he.symm ▸ ht⟩

/-- Keep the positions of a core path when interpreting it in the frame. -/
private theorem track (cp : G.Copy P.rows v) (hp : pathOK P i j p = true) :
    1 < p.length ∧ v (p.getD 0 0) = v j ∧ v (p.getD (p.length-1) 0) = v i ∧
    (∀ a < p.length, p.getD a 0 < P.rows.length) ∧
    (∀ a < p.length, ∀ b < p.length, v (p.getD a 0) = v (p.getD b 0) → a = b) ∧
    (∀ a < p.length-1, v (p.getD (a+1) 0) ∈ G.nb (v (p.getD a 0))) := by
  simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.mem_range] at hp
  obtain ⟨⟨⟨⟨⟨len,nd⟩,first⟩,last⟩,mem⟩,step⟩ := hp
  have bound (a : ℕ) (ha : a < p.length) : p.getD a 0 < P.rows.length := by
    rw [List.getD_eq_getElem _ _ ha]
    exact mem _ (List.getElem_mem ha)
  refine ⟨len,congrArg v first,congrArg v last,bound,?_,
    fun a ha => follow cp (bound a (by omega)) (step _ ha)⟩
  intro a ha b hb eq
  have he := cp.inj (mem_range.mpr (bound a ha)) (mem_range.mpr (bound b hb)) eq
  rw [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb] at he
  exact nd.getElem_inj_iff.mp he

private theorem joined (cp : G.Copy P.rows v) (e : Extra G P v i j t w)
    (hp : pathOK P i j p = true) (hq : t + (p.length-1) = 10) :
    ∃ u, G.Circuit 10 u ∧ (∀ a < p.length, u a = v (p.getD a 0)) ∧
      ∀ a, u (p.length-1+a) = w a := by
  obtain ⟨len,first,last,bound,inj,adj⟩ := track cp hp
  have left : G.HalfStep (p.length-1) (fun a => v (p.getD a 0)) :=
    ⟨fun a ha b hb => inj a (by omega) b (by omega),adj⟩
  have right : G.HalfStep t w :=
    ⟨fun a ha b hb => e.inj (mem_range.mpr (Nat.lt_succ_of_lt ha))
      (mem_range.mpr (Nat.lt_succ_of_lt hb)),e.edge⟩
  have sep : ∀ a < p.length-1, ∀ b < t, v (p.getD a 0) ≠ w b := by
    intro a ha b hb eq
    rcases Nat.eq_zero_or_pos b with rfl|pos
    · rw [e.first,← last] at eq
      exact ha.ne (inj a (by omega) (p.length-1) (by omega) eq)
    exact e.outside _ pos hb _ (bound _ (by omega)) eq.symm
  obtain ⟨u,h,uold,unew⟩ := left.join right (last.trans e.first.symm) sep
  have endeq : u (p.length-1+t) = u 0 :=
    (unew t).trans (e.last.trans (first.symm.trans (uold _ (Nat.zero_le _)).symm))
  have c := h.close (by omega) endeq
  rw [Nat.add_comm,hq] at c
  exact ⟨u,c,fun a ha => uold a (by omega),unew⟩

/-- The path between positions x and y of an equal-length alternative cycle
would give a shorter ear on that cycle. -/
private theorem blocked (sl : Slow G (minEar s)) (cp : G.Copy P.rows v)
    (e : Extra G P v i j t w) (hp : pathOK P i j p = true)
    (hq : t + (p.length-1) = 10) (x y : ℕ) (d : List ℕ) :
    bypass P (minEar s) p x y d = false := by
  by_contra! bad
  have hb := Bool.eq_true_of_not_eq_false bad
  simp only [bypass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hb
  obtain ⟨⟨⟨xy,hy,short,chord⟩,hd⟩,outside⟩ := hb
  obtain ⟨u,c,old,new⟩ := joined cp e hp hq
  obtain ⟨len,first,last,bound,inj,adj⟩ := track cp hd
  have positive := e.pos
  have hx := xy.trans hy
  have avoid : ∀ a, 0 < a → a < d.length-1 → ∀ b < 10, v (d.getD a 0) ≠ u b := by
    intro a ha hal b hb eq
    have la := bound a (by omega)
    by_cases lb : b < p.length
    · rw [old b lb] at eq
      have pb : p.getD b 0 ∈ p := by
        rw [List.getD_eq_getElem _ _ lb]
        exact List.getElem_mem lb
      have he := cp.inj (mem_range.mpr la) (mem_range.mpr ((track cp hp).2.2.2.1 b lb)) eq
      exact outside a hal ha (he.symm ▸ pb)
    have he := new (b-(p.length-1))
    rw [Nat.add_sub_of_le (by omega : p.length-1 ≤ b)] at he
    exact e.outside (b-(p.length-1)) (by omega) (by omega) _ la (he.symm.trans eq.symm)
  have ear : G.HasEar 10 u x y (d.length-1) := by
    refine ⟨fun a => v (d.getD a 0),by omega,by omega,xy.ne,by omega,
      first.trans (old x hx).symm,last.trans (old y hy).symm,?_,adj,avoid,?_⟩
    · intro a ha b hb
      have := mem_range.mp ha
      have := mem_range.mp hb
      exact inj a (by omega) b (by omega)
    intro h
    obtain ⟨gap,wrap⟩ := chord (by omega)
    unfold OS.roll
    split_ifs <;> omega
  have := sl u c x y _ ear
  omega

theorem law (stage : (P,s) ∈ stageList) (_gl : G.LongStage) (ev : G.NoEvenBelow 10)
    (nt : NoTouch G) (sl : Slow G (minEar s)) (ba : Bans G s) (cp : G.Copy P.rows v)
    (vis : Visit G P v i j t tri) : Law P s i j t tri := by
  obtain ⟨w,e,hit⟩ := vis
  obtain ⟨c,ear⟩ := main_cycle stage cp e
  refine ⟨fun hi hj => ba v c i j t (ear hi hj),?_⟩
  intro p hp
  refine ⟨triangle nt cp c e hp,?_,untouched nt cp ⟨w,e,hit⟩ hp,blocked sl cp e hp⟩
  intro lo hi even
  obtain ⟨u,hu,_⟩ := close cp e hp (le_trans (by decide : 3 ≤ 4) lo)
  exact ev _ hi even ⟨u,hu⟩

end Chroma.Ten.FarArc
end

/- FarCoverage -/
section
namespace Chroma.Ten.FarArc
open Finset AuxArc
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core}
  {v w : ℕ → V} {i j t s : ℕ} {p : List ℕ}

/-- Realize a core triangle with all three vertices explicitly bounded. -/
private def knownTri (P : Core) (i : ℕ) : Bool :=
  let row := P.rows[i]?.getD []
  row.any fun a => decide (a < P.rows.length) &&
    row.any fun b => decide (b < P.rows.length) && edge P a b

private def shortLoop (P : Core) (p : List ℕ) : Bool :=
  decide (4 ≤ p.length ∧ p.length ≤ 10 ∧ p.Nodup) &&
    p.all (· < P.rows.length) &&
    (List.range p.length).all fun a => edge P (p.getD a 0) (p.getD (OS.roll p.length a) 0)

private def loops : List (List ℕ) :=
  [[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,10],[0,1,2,3,4,5,10],
   [0,1,2,3,4,11,10],[1,0,9,8,7,13,12],[0,1,2,11,10],[5,6,7,13,12],
   [0,1,2,3,12,11,10],[0,1,12,11,10]]

private def covered (P : Core) : Bool :=
  let cs := loops.filter (shortLoop P)
  (List.range P.rows.length).all fun a => knownTri P a || cs.any (·.contains a)

private theorem covers : (stageList.all fun x => covered x.1) = true := by decide +kernel

private theorem clear_loop (nt : NoTouch G) (cp : G.Copy P.rows v)
    (loop : shortLoop P p = true) (mem : i ∈ p) : ¬ G.HasTri (v i) := by
  simp only [shortLoop,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at loop
  obtain ⟨⟨⟨lo,hi,nd⟩,bound⟩,adj⟩ := loop
  have valid (a : ℕ) (ha : a < p.length) : p.getD a 0 < P.rows.length := by
    rw [List.getD_eq_getElem _ _ ha]
    exact bound _ (List.getElem_mem ha)
  have c : G.Circuit p.length (fun a => v (p.getD a 0)) := by
    refine ⟨by omega,?_,fun a ha => follow cp (valid a ha) (adj a ha)⟩
    intro a ha b hb eq
    have a' := mem_range.mp ha
    have b' := mem_range.mp hb
    have he := cp.inj (mem_range.mpr (valid a a')) (mem_range.mpr (valid b b')) eq
    rw [List.getD_eq_getElem _ _ a',List.getD_eq_getElem _ _ b'] at he
    exact nd.getElem_inj_iff.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp mem
  intro h
  refine nt _ lo hi _ c ⟨a,ha,?_⟩
  dsimp only
  rwa [List.getD_eq_getElem _ _ ha]

private theorem inside (stage : (P,s) ∈ stageList) (nt : NoTouch G) (cp : G.Copy P.rows v)
    (hi : i < P.rows.length) (tri : G.HasTri (v i)) : knownTri P i = true := by
  have h : covered P = true := List.all_eq_true.mp covers (P,s) stage
  have key := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true] at key
  rcases key with yes|no
  · exact yes
  obtain ⟨p,hp,mem⟩ := List.any_eq_true.mp no
  exact (clear_loop nt cp (List.mem_filter.mp hp).2 (List.contains_iff_mem.mp mem) tri).elim

/-- In each of the ten unaugmented cores all vertices are on short cycles
of length at least four. -/
theorem bare (stage : (P,s) ∈ stageList) (a : P ≠ F7plus) (b : P ≠ F10plus)
    (nt : NoTouch G) (cp : G.Copy P.rows v) (hi : i < P.rows.length) :
    ¬ G.HasTri (v i) := by
  have check : (stageList.all fun ps => decide (ps.1 = F7plus ∨ ps.1 = F10plus) ||
      (List.range ps.1.rows.length).all (fun r => !knownTri ps.1 r)) = true := by decide +kernel
  have h := List.all_eq_true.mp check (P,s) stage
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
  intro tri
  exact Bool.false_ne_true ((h.resolve_left (not_or_intro a b) i hi).symm.trans
    (inside stage nt cp hi tri))

/-- No fresh path of positive length can close to a triangle, even away
from the first ten vertices. -/
theorem no_three (stage : (P,s) ∈ stageList) (H : G.LongStage) (nt : NoTouch G)
    (cp : G.Copy P.rows v) (e : Extra G P v i j t w) (hp : pathOK P i j p = true) :
    t + (p.length-1) ≠ 3 := by
  intro hq
  obtain ⟨u,hu,_,outer⟩ := close cp e hp hq.ge
  rw [hq] at hu outer
  have tri (k : ℕ) (hk : k ≤ t) : G.HasTri (w k) := by
    obtain ⟨r,hr,eq⟩ := outer k hk
    rw [← eq]
    exact hu.tri_at hr
  have t0 := tri 0 (Nat.zero_le _)
  rw [e.first] at t0
  have known := inside stage nt cp e.left.1 t0
  simp only [knownTri,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at known
  obtain ⟨a,am,ha,b,bm,hb,ab⟩ := known
  have ia : a ∈ typed P.rows i := List.mem_toFinset.mpr am
  have ib : b ∈ typed P.rows i := List.mem_toFinset.mpr bm
  have anchor : G.InTriangle {v i,v a,v b} (v i) :=
    ⟨by simp,v a,mem_inter.mpr ⟨cp.nb i e.left.1 (mem_image_of_mem v ia),by simp⟩,
     v b,mem_inter.mpr ⟨cp.nb i e.left.1 (mem_image_of_mem v ib),by simp⟩,follow cp ha ab⟩
  have next : w 1 ∈ G.nb (v i) := by rw [← e.first]; exact e.edge _ e.pos
  have diff (k : ℕ) (hk : k < P.rows.length) (adj : k ∈ typed P.rows i) : w 1 ≠ v k := by
    rcases (show 1 ≤ t from e.pos).eq_or_lt with eq|lt
    · rw [eq,e.last]
      intro he
      have id := cp.inj (mem_range.mpr e.right.1) (mem_range.mpr hk) he
      exact e.fresh eq.symm (id.symm ▸ adj)
    exact e.outside 1 (by decide) lt k hk
  have outside : w 1 ∉ ({v i,v a,v b} : Finset V) := by
    simp [diff a ha ia,diff b hb ib,(G.ne next).symm]
  exact Frame.GuestCut.away H anchor (tri 1 e.pos) outside next

end Chroma.Ten.FarArc
end

/- CloudUp -/
section
namespace Chroma.Ten
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {v : ℕ → V}

namespace CloudUp
variable {x y z : V} {s t : Table} {r : ℕ}

/-- The only new edges allowed in the target table attach a triangle at r. -/
private def adds (s t : Table) (r : ℕ) : Prop :=
  t.length = s.length + 3 ∧ r < s.length ∧
  ∀ i < t.length, ∀ j ∈ typed t i, j < t.length ∧
    ((i < s.length ∧ j < s.length ∧ j ∈ typed s i) ∨
      (i = r ∧ j = s.length) ∨ (i = s.length ∧ j = r) ∨
      (s.length ≤ i ∧ s.length ≤ j ∧ i ≠ j))

private def firstTen : Table :=
  [[1,9],[0,2,10],[1,3],[2,4],[3,5],[4,6],[5,7],[6,8],[7,9],[0,8],
   [1,11,12],[10,12],[10,11]]

private theorem steps :
    adds F7.rows F7plus.rows 7 ∧ adds F10.rows firstTen 1 ∧ adds firstTen F10plus.rows 3 := by
  unfold adds
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem corner {u : V} (xy : y ∈ G.nb x) (xz : z ∈ G.nb x) (yz : z ∈ G.nb y)
    (hu : u ∈ ({x,y,z} : Finset V)) : G.HasTri u := by
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨_,xy,_,xz,yz⟩
  · exact ⟨_,G.symm xy,_,yz,xz⟩
  exact ⟨_,G.symm xz,_,G.symm yz,xy⟩

private theorem grow (cp : G.Copy s v) (step : adds s t r)
    (rx : x ∈ G.nb (v r)) (xy : y ∈ G.nb x) (xz : z ∈ G.nb x) (yz : z ∈ G.nb y)
    (avoid : ∀ i < s.length, v i ∉ ({x,y,z} : Finset V)) :
    ∃ b, G.Copy t b ∧ (∀ i < s.length, b i = v i) ∧
      ∀ i < t.length, s.length ≤ i → b i ∈ ({x,y,z} : Finset V) := by
  obtain ⟨len,hr,edges⟩ := step
  let f (a : ℕ) := if a = 0 then x else if a = 1 then y else z
  have small (a) (ha : a < 3) : f a ∈ ({x,y,z} : Finset V) := by
    interval_cases a <;> simp [f]
  have adj (a) (ha : a < 3) (b) (hb : b < 3) (ne : a ≠ b) : f b ∈ G.nb (f a) := by
    interval_cases a <;> interval_cases b <;>
      first | exact (ne rfl).elim | exact xy | exact xz | exact yz |
        exact G.symm xy | exact G.symm xz | exact G.symm yz
  let w (i : ℕ) := if i < s.length then v i else f (i - s.length)
  have old (i) (hi : i < s.length) : w i = v i := ite_eq_left hi
  have new (i) (hi : s.length ≤ i) : w i = f (i - s.length) := ite_eq_right (not_lt.mpr hi)
  have first : w s.length = x := by rw [new _ le_rfl,Nat.sub_self]; rfl
  have back (i) (hi : i < t.length) (le : s.length ≤ i) : w i ∈ ({x,y,z} : Finset V) :=
    by rw [new _ le]; exact small _ (by omega)
  have join (i) (hi : i < t.length) (j) (hj : j < t.length)
      (li : s.length ≤ i) (lj : s.length ≤ j) (ne : i ≠ j) : w j ∈ G.nb (w i) := by
    rw [new _ li,new _ lj]
    exact adj _ (by omega) _ (by omega) (by omega)
  refine ⟨w,⟨?_,?_,?_⟩,old,back⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    by_cases h : i < s.length
    · rw [old _ h]
      exact cp.verts (mem_image_of_mem v (mem_range.mpr h))
    obtain ⟨_,hw,_⟩ := corner xy xz yz (back _ (mem_range.mp hi) (le_of_not_gt h))
    exact G.src hw
  · intro i hi j hj eq
    have ui := mem_range.mp hi
    have uj := mem_range.mp hj
    rcases lt_or_ge i s.length with li|li <;> rcases lt_or_ge j s.length with lj|lj
    · rw [old _ li,old _ lj] at eq
      exact cp.inj (mem_range.mpr li) (mem_range.mpr lj) eq
    · exact (avoid i li (by rw [← old _ li,eq]; exact back j uj lj)).elim
    · exact (avoid j lj (by rw [← old _ lj,← eq]; exact back i ui li)).elim
    by_contra ne
    exact G.ne (join _ ui _ uj li lj ne) eq
  intro i hi u hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨uj,cases⟩ := edges i hi j hj
  rcases cases with ⟨li,lj,e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨li,lj,ne⟩
  · rw [old _ li,old _ lj]
    exact cp.nb i li (mem_image_of_mem v e)
  · rw [old _ hr,first]
    exact rx
  · rw [old _ hr,first]
    exact G.symm rx
  exact join _ hi _ uj li lj ne

end CloudUp

open CloudUp in
theorem straight7 (_H : G.LongStage) (_hf : G.NoEvenBelow 10) (nt : NoTouch G)
    (c : G.Copy F7.rows v) (a : Absent G F7plus) : Straight G F7 v := by
  rintro i hi dep x hx _ ⟨y,xy,z,xz,yz⟩
  have only : ∀ j < F7.rows.length, F7.depth j = 2 → j = 7 := by decide +kernel
  obtain rfl := only i hi dep
  have free (j) (hj : j < F7.rows.length) : v j ∉ ({x,y,z} : Finset V) := by
    intro hm
    exact FarArc.bare (P := F7) (s := 4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) nt c hj (corner xy xz yz hm)
  obtain ⟨b,cp,_⟩ := grow c steps.1 hx xy xz yz free
  exact a b cp

namespace CloudUp

private theorem ring (c : G.Circuit 10 v) : G.Copy F10.rows v := by
  have adj : ∀ i < 10, ∀ j ∈ typed F10.rows i,
      j < 10 ∧ (j = roll 10 i ∨ i = roll 10 j) := by decide +kernel
  refine ⟨?_,c.inj,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact G.src (c.edge i (mem_range.mp hi))
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨lt,eq|eq⟩ := adj i hi j hj
  · rw [eq]
    exact c.edge i hi
  rw [eq]
  exact G.symm (c.edge j lt)

/-- Place the unique depth-two position at any given point of the rim. -/
private theorem hit (c : G.Circuit 10 v)
    (a : ∀ b, G.Copy F10.rows b → Straight G F10 b → False) (k : ℕ) (hk : k < 10) :
    ∃ x ∈ G.nb (v k), G.HasTri x := by
  let r (i : ℕ) := (k+2+i) % 10
  have small (i) : r i < 10 := Nat.mod_lt _ (by decide)
  have step (i) (hi : i < 10) : r (roll 10 i) = roll 10 (r i) := by
    unfold r roll
    split_ifs <;> omega
  have turned : G.Circuit 10 (fun i => v (r i)) := by
    refine ⟨c.size,?_,?_⟩
    · intro i hi j hj eq
      have := mem_range.mp hi
      have := mem_range.mp hj
      have he := c.inj (mem_range.mpr (small i)) (mem_range.mpr (small j)) eq
      unfold r at he
      omega
    intro i hi
    rw [step i hi]
    exact c.edge _ (small _)
  by_contra none
  apply a _ (ring turned)
  intro i hi dep x hx _ tx
  have only : ∀ j < F10.rows.length, F10.depth j = 2 → j = 8 := by decide +kernel
  have atK : r i = k := by rw [only i hi dep]; unfold r; omega
  exact none ⟨x,by rwa [← atK],tx⟩

private theorem outside (nt : NoTouch G) (c : G.Circuit 10 v)
    (a : ∀ b, G.Copy F10.rows b → Straight G F10 b → False) : OuterTri G v := by
  intro i hi y hy hout
  obtain ⟨x,hx,tx⟩ := hit c a i hi
  have off (j) (hj : j < 10) : x ≠ v j :=
    fun he => nt 10 (by decide) le_rfl v c ⟨j,hj,he ▸ tx⟩
  obtain ⟨j,hj,eq⟩ := roll_prev hi
  have hnext := roll_lt c.pos i
  have back := c.edge _ hj
  rw [eq] at back
  have full := Board.SmallCore.full hx (c.edge i hi) (G.symm back)
    (off _ hnext) (off _ hj) (c.no_reverse hj hi (congrArg v eq))
  rw [full,mem_insert,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact tx
  · exact (hout (mem_image_of_mem v (mem_range.mpr hnext))).elim
  exact (hout (mem_image_of_mem v (mem_range.mpr hj))).elim

/-- If the attached triangles share a vertex, then either their centres
coincide, or there is a common neighbour in a triangle. The two-edge arc
on the rim would then complete a four-cycle or a six-cycle. -/
private theorem apart (hf : G.NoEvenBelow 10) (nt : NoTouch G) (c : G.Circuit 10 v)
    {x y z u p q : V} (hx : x ∈ G.nb (v 1)) (xy : y ∈ G.nb x) (xz : z ∈ G.nb x)
    (yz : z ∈ G.nb y) (hu : u ∈ G.nb (v 3)) (up : p ∈ G.nb u) (uq : q ∈ G.nb u)
    (pq : q ∈ G.nb p) : Disjoint ({x,y,z} : Finset V) {u,p,q} := by
  have e12 : v 2 ∈ G.nb (v 1) := c.edge 1 (by decide)
  have e23 : v 3 ∈ G.nb (v 2) := c.edge 2 (by decide)
  have n13 : v 1 ≠ v 3 := fun he =>
    (by decide : 1 ≠ (3 : ℕ)) (c.inj (by simp) (by simp) he)
  have off (i : ℕ) (hi : i < 10) {a : V} (ha : G.HasTri a) : v i ≠ a :=
    fun he => nt 10 (by decide) le_rfl v c ⟨i,hi,he.symm ▸ ha⟩
  have tx : G.HasTri x := ⟨_,xy,_,xz,yz⟩
  have tu : G.HasTri u := ⟨_,up,_,uq,pq⟩
  have ty : G.HasTri y := corner xy xz yz (by simp)
  have tz : G.HasTri z := corner xy xz yz (by simp)
  have tp : G.HasTri p := corner up uq pq (by simp)
  have tq : G.HasTri q := corner up uq pq (by simp)
  have diff : x ≠ u := by
    rintro rfl
    exact hf 4 (by decide) rfl (Frame.Moore.four e12 e23 hu (G.symm hx) n13 (off 2 (by decide) tx))
  have common {w : V} (tw : G.HasTri w) (xw : w ∈ G.nb x) (uw : w ∈ G.nb u) : False := by
    refine hf 6 (by decide) rfl
      (Frame.Moore.six e12 e23 hu uw (G.symm xw) (G.symm hx) ?_)
    simp [G.ne e12,n13,G.ne e23,G.ne uw,diff.symm,(G.ne xw).symm,
      off 1 (by decide) tx,off 2 (by decide) tx,off 3 (by decide) tx,
      off 1 (by decide) tu,off 2 (by decide) tu,off 3 (by decide) tu,
      off 1 (by decide) tw,off 2 (by decide) tw,off 3 (by decide) tw]
  refine disjoint_left.mpr ?_
  intro w hw hw'
  have tw := corner xy xz yz hw
  simp only [mem_insert,mem_singleton] at hw hw'
  rcases hw with rfl|rfl|rfl <;> rcases hw' with e|e|e
  · exact diff e
  · exact common tq (by rw [e]; exact pq) uq
  · exact common tp (by rw [e]; exact G.symm pq) up
  · exact common tz xz (by rw [← e]; exact yz)
  · exact common tw xy (by rw [e]; exact up)
  · exact common tw xy (by rw [e]; exact uq)
  · exact common ty xy (by rw [← e]; exact G.symm yz)
  · exact common tw xz (by rw [e]; exact up)
  exact common tw xz (by rw [e]; exact uq)

end CloudUp

open CloudUp in
theorem final10 (_H : G.LongStage) (hf : G.NoEvenBelow 10) (nt : NoTouch G)
    (c : G.Circuit 10 v) (a : ∀ b, G.Copy F10.rows b → Straight G F10 b → False) :
    ∃ b, G.Copy F10plus.rows b ∧ OuterTri G b := by
  obtain ⟨x,hx,y,xy,z,xz,yz⟩ := hit c a 1 (by decide)
  obtain ⟨u,hu,p,up,q,uq,pq⟩ := hit c a 3 (by decide)
  have sep := apart hf nt c hx xy xz yz hu up uq pq
  have first (i) (hi : i < F10.rows.length) : v i ∉ ({x,y,z} : Finset V) :=
    fun h => nt 10 (by decide) le_rfl v c ⟨i,hi,corner xy xz yz h⟩
  obtain ⟨m,cm,old,new⟩ := grow (ring c) steps.2.1 hx xy xz yz first
  have second (i) (hi : i < firstTen.length) : m i ∉ ({u,p,q} : Finset V) := by
    intro h
    rcases lt_or_ge i F10.rows.length with lt|ge
    · rw [old _ lt] at h
      exact nt 10 (by decide) le_rfl v c ⟨i,lt,corner up uq pq h⟩
    exact disjoint_left.mp sep (new i hi ge) h
  have mu : u ∈ G.nb (m 3) := by rw [old _ (by decide)]; exact hu
  obtain ⟨b,cp,prev,_⟩ := grow cm steps.2.2 mu up uq pq second
  have same (i) (hi : i < 10) : b i = v i :=
    (prev i (hi.trans_le (by decide))).trans (old _ hi)
  have im : (range 10).image b = (range 10).image v :=
    image_congr fun i hi => same _ (mem_range.mp hi)
  refine ⟨b,cp,?_⟩
  intro i hi w hw ho
  rw [same i hi] at hw
  rw [im] at ho
  exact outside nt c a i hi w hw ho

end Chroma.Ten
end

/- DuoFinish -/
section
namespace Chroma.Survey.Mini
open TriWord

/-- Two disjoint triangular leaves in an ordinary nine- or ten-layout.
All residual pairs are checked, including two leaves of the same key. -/
theorem duo_finish {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
    {v : ℕ → V} {s : Script} {S : Finset V} {f : ℕ × ℕ → V}
    (_H : G.LongStage) (he : G.NoEvenBelow 10) (_hn : 9 ≤ n) (_hu : n ≤ 10)
    (P : Placed G n v s S f) (hs : MiniFixed s) (h : Shown G s S f) :
    n = 9 ∧ ((s = [.yy,.yy,.apex] ∧
      ∃ b, G.Copy Ten.E9.rows b ∧ G.Near 9 b ∧ (G.turns 9 b).card = 1) ∨
    ((s = [.yy,.tip,.bend] ∨ s = [.bend,.yy,.tip]) ∧
      ∃ w, G.Near 9 w ∧ G.turns 9 w = {4,7})) := by
  obtain ⟨x,R,p,hp,q,hq,u,y,B⟩ := h
  have ha := List.all_eq_true.mp Duo.checked s (mem_rows.mpr hs)
  have hb := List.all_eq_true.mp (List.all_eq_true.mp ha p hp) q hq
  exact Duo.sound (Duo.model P.toArea R B) P.plan he hb

end Chroma.Survey.Mini
end

/- SurveyTail -/
section
namespace Chroma
open Finset Survey TriWord

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
    {S B : Finset V} {v : ℕ → V} {s : Script} {f : ℕ × ℕ → V} {a : V → Name}

namespace Frame

def TriDuo (G : Frame V) (S B : Finset V) : Prop :=
  ∃ u w g u' w' g', (G.restrict B).Circuit 3 u ∧ (G.restrict B).Circuit 3 u' ∧
    G.Tickets S B 2 u w g ∧ G.Tickets S B 2 u' w' g' ∧
    Disjoint ((range 3).image u) ((range 3).image u')

theorem EndShore.duo {K : Name → Prop} {P : Accept}
    (hb : G.EndShore S B 5) (hc : G.Cubic) (d : G.Detailed S B a K P 5)
    (hx : ∀ i j k, ¬ Single K P i j k)
    (hp : ∀ e f, ¬ Scan K P 4 5 e f)
    (ht : ∀ e f, ¬ Scan K P 3 3 e f)
    (he : ∀ e f, Scan K P 5 0 e f → Echo e f)
    (ho : ∀ u w g, G.Tickets S B 5 u w g → ¬ Echo (Pane.extra u w) (capture a g)) :
    G.TriDuo S B := by
  have short {q : ℕ} {u w : ℕ → V} (c : (G.restrict B).Circuit q u) (odd : Odd q)
      (hl : q < 5+1) (p : (G.restrict B).Pane (q-1) u w) : q = 3 := by
    have hs := c.size
    have hon := Nat.odd_iff.mp odd
    by_contra hne
    have eq : q = 5 := by omega
    subst q
    obtain ⟨g,t⟩ := hb.tickets hc p
    exact hp _ _ (t.scan d (by decide) (.inr ⟨by decide,by decide,c⟩))
  rcases hb.shape with h|⟨u,w,p⟩|⟨_,q,u,w,o,lt,c,_,p⟩|
    ⟨T,U,⟨q,u,w,o,lt,c,ht',p⟩,⟨r,u',w',o',lt',c',hu,p'⟩,sep⟩
  · obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hb.single hc d h
    exact (hx _ _ _ hh).elim
  · obtain ⟨g,t⟩ := hb.tickets hc p
    exact (ho u w g t (he _ _ (t.scan d le_rfl (.inl rfl)))).elim
  · have := c.size
    have := Nat.odd_iff.mp o
    have eq : q = 3 := by omega
    subst q
    obtain ⟨g,t⟩ := hb.tickets hc p
    exact (ht _ _ (t.scan d (by decide) (.inr ⟨by decide,by decide,c⟩))).elim
  have e := short c o lt p
  have e' := short c' o' lt' p'
  subst q r
  obtain ⟨g,t⟩ := hb.tickets hc p
  obtain ⟨g',t'⟩ := hb.tickets hc p'
  rw [ht',hu] at sep
  exact ⟨_,_,_,_,_,_,c,c',t,t',sep⟩

end Frame

theorem TriWord.Placed.fixed_out (z : Placed G n v s S f) (H : G.LongStage)
    (hn : 11 ≤ n) (hf : G.NoEvenBelow 12) (hs : FixedCheck.SmallFixed s) : False := by
  obtain ⟨B,hb⟩ := z.end_attached H hf (by decide : 5 ≤ 12-2)
  obtain ⟨a,tags⟩ := z.tags
  have p := z.fixed H hn hf tags hb.sub
  obtain ⟨u,w,g,u',w',g',c,c',t,t',hd⟩ := hb.duo H.cubic p
    (fun _ _ _ => FixedCheck.noSingle hs) (fun _ _ => FixedCheck.noFive hs)
    (fun _ _ => FixedCheck.noTriple hs) (fun _ _ => FixedCheck.echo hs)
    (fun _ _ _ => z.no_echo H tags hb.sub)
  have s₁ := t.scan p (by decide) (q := 3) (.inr ⟨by decide,by decide,c⟩)
  have s₂ := t'.scan p (by decide) (q := 3) (.inr ⟨by decide,by decide,c'⟩)
  exact z.no_patch_pair H hf hn tags hb.sub c c' t t' hd (FixedCheck.common hs s₁ s₂)

end Chroma
end

/- DuoSee -/
section
namespace Chroma.TriWord
open Finset Survey Survey.Mini

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
  {S B : Finset V} {s : Script} {f : ℕ × ℕ → V} {a : V → Name}
  {x u w : ℕ → V} {g : ℕ → ℕ → V}

namespace DuoSee

private theorem single_root (p : Part) : p.ordinary → ∀ i ∈ p.tops, ∀ j ∈ p.tops,
    (p.routes i).getLastD 0 = (p.routes j).getLastD 0 → i = j := by
  unfold Part.ordinary
  cases p <;> decide +kernel

omit [DecidableEq V] in
/-- In a regular script the port at a given root is unique. -/
private theorem roots (reg : Regular s) (f : ℕ × ℕ → V) : ∃ x, AtRoots s f x := by
  let r (p : ℕ × ℕ) := (tag s p.1 p.2).root
  let T : Set (ℕ × ℕ) := {p | Port s p.1 p.2}
  have inj : Set.InjOn r T := by
    rintro ⟨k,i⟩ (p : Port s k i) ⟨l,j⟩ (q : Port s l j) he
    change (tag s k i).root = (tag s l j).root at he
    obtain rfl := p.same_block q he
    have mem : partAt s k ∈ s := by
      rw [partAt,List.getD_eq_getElem _ _ p.blk]
      exact List.getElem_mem _
    have t := (partAt s k).row_spec
    exact congrArg (Prod.mk k) (single_root _ (reg _ mem) _ ((t _ p.bound).2 p.hole)
      _ ((t _ q.bound).2 q.hole) (Nat.add_left_cancel he))
  exact ⟨f ∘ Function.invFunOn r T,fun k i p =>
    congrArg f (inj.leftInvOn_invFunOn (show (k,i) ∈ T from p))⟩

/-- The smaller first entry determines which of the two contacts is read first. -/
private theorem order (e : ℕ → ℕ) (F : Columns) :
    ∃ σ : Equiv.Perm ℕ, (∀ i < 2, σ i < 2) ∧ (∀ i < 3, σ i < 3) ∧
    ∀ i < 2, arm (edgeKey e F) i = col (F (σ i) 0) (F (σ i) (e (σ i))) := by
  unfold edgeKey key
  dsimp only
  split
  · refine ⟨Equiv.refl _,by decide,by decide,?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl
  refine ⟨Equiv.swap 0 1,by decide,by decide,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl

/-- Sorting a column preserves both neighbours. The roots coincide exactly
when the ticket is direct, since a leaf has two different exits. -/
private theorem column (z : Placed G n v s S f) (H : G.LongStage)
    (tags : Tags s f a) (hx : AtRoots s f x) (hb : B ⊆ G.verts \ S)
    (t : G.Tickets S B 2 u w g) (i : ℕ) (hi : i < 2) :
    let c := col (a (g i 0)) (a (g i (Frame.Pane.extra u w i)))
    (c.1 = c.2 ↔ w i = u i) ∧ x c.1 ∈ G.nb (w i) ∧ x c.2 ∈ G.nb (w i) := by
  have read (j : ℕ) (hj : j ≤ Frame.Pane.extra u w i) :
      x (a (g i j)).root = g i j ∧ x (a (g i j)).root ∈ G.nb (w i) := by
    have hit := t.hit i hi j hj
    obtain ⟨k,b,p,eq,tagged⟩ := z.port_of_exit H tags (hb (mem_inter.mp (t.pane.w_mem hi)).2) hit
    rw [tagged,hx _ _ p,eq]
    exact ⟨rfl,(mem_inter.mp hit).1⟩
  have l := read 0 (Nat.zero_le _)
  have r := read _ le_rfl
  have eq : (a (g i 0)).root = (a (g i (Frame.Pane.extra u w i))).root ↔ w i = u i := by
    constructor
    · intro h
      by_contra ne
      have ex : Frame.Pane.extra u w i = 1 := ite_eq_right ne
      rw [ex] at h
      exact t.ne i hi ex (l.1.symm.trans ((congrArg x h).trans (read 1 ex.ge).1))
    intro h
    rw [Frame.Pane.extra,ite_eq_left h]
  dsimp only [col]
  split
  · exact ⟨eq,l.2,r.2⟩
  exact ⟨eq_comm.trans eq,r.2,l.2⟩

private theorem triangle (c : (G.restrict B).Circuit 3 u) (i j : ℕ)
    (hi : i < 3) (hj : j < 3) (h : i ≠ j) : u j ∈ G.nb (u i) := by
  rcases show j = OS.roll 3 i ∨ i = OS.roll 3 j by unfold OS.roll; split_ifs <;> omega with e|e
  · rw [e]
    exact G.restrict_sub B _ (c.edge i hi)
  rw [e]
  exact G.symm (G.restrict_sub B _ (c.edge j hj))

/-- Relabel the triangle by the same permutation as the two contacts.
Only actual leaves take additional positions in the panel. -/
private theorem relabel (c : (G.restrict B).Circuit 3 u) (t : G.Tickets S B 2 u w g)
    (p : Key) (σ : Equiv.Perm ℕ) (small : ∀ i < 2, σ i < 2) (big : ∀ i < 3, σ i < 3)
    (cols : ∀ i < 2, ((arm p i).1 = (arm p i).2 ↔ w (σ i) = u (σ i)) ∧
      x (arm p i).1 ∈ G.nb (w (σ i)) ∧ x (arm p i).2 ∈ G.nb (w (σ i))) :
    ∃ y, Panel G x p y ∧ (points p).image y ⊆ (range 3).image u ∪ (range 2).image w := by
  let y (i : ℕ) := if i < 3 then u (σ i) else w (σ (i-3))
  have core (i : ℕ) (hi : i < 3) : y i = u (σ i) := ite_eq_left hi
  have tip (i : ℕ) : y (i+3) = w (σ i) := by
    dsimp only [y]
    rw [ite_eq_right (by omega),Nat.add_sub_cancel]
  have last (i : ℕ) (hi : i < 2) : y (ends p i) = w (σ i) := by
    unfold ends
    split
    next e => exact (core i (by omega)).trans ((cols i hi).1.mp e).symm
    exact tip i
  have locate (j : ℕ) (hj : j ∈ points p) :
      (j < 3 ∧ y j = u (σ j)) ∨
        ∃ i < 2, j = i+3 ∧ y j = w (σ i) ∧ w (σ i) ≠ u (σ i) := by
    by_cases h : j < 3
    · exact .inl ⟨h,core j h⟩
    have pick : ∃ i < 2, j = ends p i := by
      rcases mem_insert.mp hj with e|e
      · exact ⟨0,by decide,e⟩
      exact ⟨1,by decide,(mem_insert.mp e).resolve_right (fun m => h (mem_range.mp m))⟩
    obtain ⟨i,hi,rfl⟩ := pick
    have ne : (arm p i).1 ≠ (arm p i).2 := by
      intro e
      rw [ends,ite_eq_left e] at h
      omega
    exact .inr ⟨i,hi,ite_eq_right ne,last i hi,fun e => ne ((cols i hi).1.mpr e)⟩
  refine ⟨y,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi j hj e
    rcases locate i hi with ⟨li,ei⟩|⟨k,hk,rfl,ei,ni⟩ <;>
      rcases locate j hj with ⟨lj,ej⟩|⟨l,hl,rfl,ej,nj⟩ <;> rw [ei,ej] at e
    · exact σ.injective (c.inj (mem_range.mpr (big i li)) (mem_range.mpr (big j lj)) e)
    · exact ((t.pane.contact _ (small l hl)).off_circuit nj c (big i li) e.symm).elim
    · exact ((t.pane.contact _ (small k hk)).off_circuit ni c (big j lj) e).elim
    exact congrArg (· + 3) (σ.injective (t.pane.w_inj
      (mem_range.mpr (small k hk)) (mem_range.mpr (small l hl)) e))
  · intro i hi j hj ne
    rw [core _ hi,core _ hj]
    exact triangle c _ _ (big i hi) (big j hj) (σ.injective.ne ne)
  · intro i hi ne
    rw [core i (by omega),tip]
    exact G.restrict_sub B _ ((t.pane.contact _ (small i hi)).leaf
      (fun e => ne ((cols i hi).1.mpr e))).1
  · intro i hi
    rw [last _ hi]
    exact (cols i hi).2.1
  · intro i hi
    rw [last _ hi]
    exact (cols i hi).2.2
  intro b h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rcases locate i hi with ⟨li,ei⟩|⟨k,hk,_,ei,_⟩ <;> rw [ei]
  · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (big i li)))
  exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (small k hk)))

private theorem display (z : Placed G n v s S f) (H : G.LongStage)
    (tags : Tags s f a) (hx : AtRoots s f x) (hb : B ⊆ G.verts \ S)
    (hs : MiniFixed s) (d : G.Detailed S B a (Fixed s) (NearFit s) 7)
    (c : (G.restrict B).Circuit 3 u) (t : G.Tickets S B 2 u w g) :
    ∃ p ∈ residual s, ∃ y, Panel G x p y ∧ Disjoint ((points p).image y) S ∧
      (points p).image y ⊆ (range 3).image u ∪ (range 2).image w := by
  have scan := t.scan d (by decide) (q := 3) (.inr ⟨by decide,by decide,c⟩)
  have mem := Mini.classified hs scan
  obtain ⟨σ,small,big,code⟩ := order (Frame.Pane.extra u w) (Frame.capture a g)
  obtain ⟨y,panel,sub⟩ := relabel (x := x) c t _ σ small big (by
    intro i hi
    rw [code i hi]
    exact column z H tags hx hb t _ (small i hi))
  refine ⟨_,mem,y,panel,?_,sub⟩
  apply disjoint_left.mpr
  intro b h
  suffices b ∈ B from (mem_sdiff.mp (hb this)).2
  rcases mem_union.mp (sub h) with r|r
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    exact (G.restrict_mem.mp (c.edge i (mem_range.mp hi))).1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp r
  exact (mem_inter.mp (t.pane.w_mem (mem_range.mp hi))).2

end DuoSee

theorem Placed.shown (z : Placed G n v s S f) (H : G.LongStage)
    (hn : 9 ≤ n) (hf : G.NoEvenBelow 10) (reg : Regular s) (hs : MiniFixed s)
    (hb : B ⊆ G.verts \ S) (h : G.TriDuo S B) : Survey.Mini.Shown G s S f := by
  obtain ⟨u,w,g,u',w',g',c,c',t,t',hd⟩ := h
  obtain ⟨a,tags⟩ := z.tags
  obtain ⟨x,hx⟩ := DuoSee.roots reg f
  have d := z.mini H hn hf reg tags hb
  obtain ⟨p,hp,y,one,left,sub⟩ := DuoSee.display z H tags hx hb hs d c t
  obtain ⟨q,hq,y',two,right,sub'⟩ := DuoSee.display z H tags hx hb hs d c' t'
  have sep := c.extended_disjoint c' hd t.pane t'.pane (by decide) (by decide)
  exact ⟨x,hx,p,hp,q,hq,y,y',one,two,left,right,sep.mono sub sub'⟩

end Chroma.TriWord
end

/- SevenDuo -/
section
namespace Chroma
open Finset Survey TriWord

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
    {S B : Finset V} {v : ℕ → V} {s : Script} {f : ℕ × ℕ → V} {a : V → Name}

theorem Frame.EndShore.duo_seven {K : Name → Prop} {P : Accept}
    (hb : G.EndShore S B 7) (hc : G.Cubic) (d : G.Detailed S B a K P 7)
    (hx : ∀ i j k, ¬ Single K P i j k)
    (ht : ∀ e f, ¬ Scan K P 3 3 e f)
    (hp : ∀ e f, Scan K P 4 5 e f → Fleck 4 e f)
    (hq : ∀ e f, Scan K P 6 7 e f → Fleck 6 e f)
    (hr : ∀ e f, Scan K P 7 0 e f → Fleck 7 e f)
    (ho : ∀ k u w g, G.Tickets S B k u w g → ¬ Fleck k (Frame.Pane.extra u w) (Frame.capture a g)) :
    G.TriDuo S B := by
  have short {q : ℕ} {u w : ℕ → V} (c : (G.restrict B).Circuit q u) (odd : Odd q)
      (hl : q < 7+1) (p : (G.restrict B).Pane (q-1) u w) : q = 3 := by
    have hs := c.size
    have hon := Nat.odd_iff.mp odd
    rcases show q = 3 ∨ q = 5 ∨ q = 7 by omega with rfl|rfl|rfl
    · rfl
    · obtain ⟨g,t⟩ := hb.tickets hc p
      exact (ho _ _ _ _ t (hp _ _ (t.scan d (by decide) (.inr ⟨by decide,by decide,c⟩)))).elim
    obtain ⟨g,t⟩ := hb.tickets hc p
    exact (ho _ _ _ _ t (hq _ _ (t.scan d (by decide) (.inr ⟨by decide,by decide,c⟩)))).elim
  rcases hb.shape with h|⟨u,w,p⟩|⟨_,q,u,w,o,lt,c,_,p⟩|
    ⟨T,U,⟨q,u,w,o,lt,c,ht',p⟩,⟨r,u',w',o',lt',c',hu,p'⟩,sep⟩
  · obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hb.single hc d h
    exact (hx _ _ _ hh).elim
  · obtain ⟨g,t⟩ := hb.tickets hc p
    exact (ho _ _ _ _ t (hr _ _ (t.scan d le_rfl (.inl rfl)))).elim
  · have := c.size
    have := Nat.odd_iff.mp o
    rcases show q = 3 ∨ q = 5 by omega with rfl|rfl
    · obtain ⟨g,t⟩ := hb.tickets hc p
      exact (ht _ _ (t.scan d (by decide) (.inr ⟨by decide,by decide,c⟩))).elim
    obtain ⟨g,t⟩ := hb.tickets hc (p.trim (by decide : 4 ≤ 5))
    exact (ho _ _ _ _ t (hp _ _ (t.scan d (by decide) (.inr ⟨by decide,by decide,c⟩)))).elim
  have e := short c o lt p
  have e' := short c' o' lt' p'
  subst q r
  obtain ⟨g,t⟩ := hb.tickets hc p
  obtain ⟨g',t'⟩ := hb.tickets hc p'
  rw [ht',hu] at sep
  exact ⟨_,_,_,_,_,_,c,c',t,t',sep⟩

theorem TriWord.Placed.seven (z : Placed G n v s S f) (H : G.LongStage)
    (hn : 9 ≤ n) (hf : G.NoEvenBelow 10) (reg : Regular s) (hs : MiniFixed s) :
    Mini.Shown G s S f := by
  obtain ⟨B,hb⟩ := z.end_attached H hf (by decide : 7 ≤ 10-2)
  obtain ⟨a,tags⟩ := z.tags
  have p := z.mini H hn hf reg tags hb.sub
  refine z.shown H hn hf reg hs hb.sub (hb.duo_seven H.cubic p
    (fun _ _ _ => Mini.single hs) (fun _ _ => Mini.triple hs)
    (fun _ _ => Mini.four hs) (fun _ _ => Mini.six hs) (fun _ _ => Mini.seven hs) ?_)
  rintro k u w g t ⟨i,hi,di,ou,inn⟩
  exact z.no_echo_at H tags hb.sub t i hi di ou inn (.inr reg)

end Chroma
end

/- CageCases -/
section
namespace Chroma.Ten
open Finset Survey
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
    {P : Core} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name}

def Aware (G : Frame V) (S B : Finset V) (a : V → Name) : Accept :=
  fun i j r tri => G.PortsAt S B a i j r tri ∧ r ≤ 8 ∧ (tri = true → r ≤ 4)

theorem Cage.aware (z : Cage G P S f) (hc : G.Cubic)
    (tags : Labeled P f a) (hb : B ⊆ G.verts \ S) :
    G.Detailed S B a P.Known (Aware G S B a) 7 :=
  ⟨fun _ hu _ hx => (z.portname hc tags hb hu hx).1,fun p hr ht => ⟨p,hr,ht⟩⟩

theorem Cage.visit_base (z : Cage G P S f) (hc : G.Cubic)
    (base : ∀ i < P.rows.length, f (i,0) = v i)
    (tags : Labeled P f a) (hb : B ⊆ G.verts \ S) {i j : Name} {r : ℕ} {tri : Bool}
    (p : G.PortsAt S B a i j r tri) (he : i.root ≠ j.root) :
    Visit G P v i.root j.root (P.depth i.root + P.depth j.root + 2 + r) tri := by
  obtain ⟨w,h,d⟩ := z.visit hc tags hb p he
  refine ⟨w,⟨h.left,h.right,h.ne,h.pos,h.first.trans (base _ h.left.1),
    h.last.trans (base _ h.right.1),h.inj,h.edge,?_,h.fresh⟩,?_⟩
  · intro k hk hu j hj heq
    exact h.outside k hk hu j hj (heq.trans (base j hj).symm)
  rw [show (range P.rows.length).image v =
      (range P.rows.length).image (fun i => f (i,0)) from
    image_congr (fun k hk => (base k (mem_range.mp hk)).symm)]
  exact d

def Window (k q : ℕ) : Prop :=
  (k = 3 ∧ q = 3) ∨ (k = 4 ∧ q = 5) ∨ (k = 6 ∧ q = 7) ∨ (k = 7 ∧ q = 0)

theorem duo_of_windows (hb : G.EndShore S B 7) (hc : G.Cubic)
    (hx : (G.restrict B).verts.card ≠ 1)
    (ex : ∀ {k q : ℕ} {u w : ℕ → V} {g : ℕ → ℕ → V}, Window k q →
      (q = 0 ∨ (G.restrict B).Circuit q u) → G.Tickets S B k u w g → False) :
    G.TriDuo S B := by
  have short {q : ℕ} {u w : ℕ → V} (c : (G.restrict B).Circuit q u) (odd : Odd q)
      (hl : q < 7+1) (p : (G.restrict B).Pane (q-1) u w) : q = 3 := by
    have hs := c.size
    have hon := Nat.odd_iff.mp odd
    rcases show q = 3 ∨ q = 5 ∨ q = 7 by omega with rfl|rfl|rfl
    · rfl
    · obtain ⟨g,t⟩ := hb.tickets hc p
      exact (ex (.inr (.inl ⟨rfl,rfl⟩)) (.inr c) t).elim
    obtain ⟨g,t⟩ := hb.tickets hc p
    exact (ex (.inr (.inr (.inl ⟨rfl,rfl⟩))) (.inr c) t).elim
  rcases hb.shape with h|⟨u,w,p⟩|⟨_,q,u,w,o,lt,c,_,p⟩|
    ⟨T,U,⟨q,u,w,o,lt,c,ht',p⟩,⟨r,u',w',o',lt',c',hu,p'⟩,sep⟩
  · exact (hx h).elim
  · obtain ⟨g,t⟩ := hb.tickets hc p
    exact (ex (.inr (.inr (.inr ⟨rfl,rfl⟩))) (.inl rfl) t).elim
  · have := c.size
    have := Nat.odd_iff.mp o
    rcases show q = 3 ∨ q = 5 by omega with rfl|rfl
    · obtain ⟨g,t⟩ := hb.tickets hc p
      exact (ex (.inl ⟨rfl,rfl⟩) (.inr c) t).elim
    obtain ⟨g,t⟩ := hb.tickets hc (p.trim (by decide : 4 ≤ 5))
    exact (ex (.inr (.inl ⟨rfl,rfl⟩)) (.inr c) t).elim
  have e := short c o lt p
  have e' := short c' o' lt' p'
  subst q r
  obtain ⟨g,t⟩ := hb.tickets hc p
  obtain ⟨g',t'⟩ := hb.tickets hc p'
  rw [ht',hu] at sep
  exact ⟨_,_,_,_,_,_,c,c',t,t',sep⟩

end Chroma.Ten
end

/- WideTransfer -/
section
namespace Chroma
open Finset Survey TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {n r : ℕ} {v : ℕ → V}
    {s : Script} {b tri : Bool} {x y : Name} {S B : Finset V}
    {f : ℕ × ℕ → V} {a : V → Name}

theorem Survey.wide_result (p : Plan G n v s) (F : Family G n v s b)
    (hn : limit b ≤ n) (hf : G.NoEvenBelow 12) (hx : Fixed s x) (hy : Fixed s y)
    (h : x.root ≠ y.root) (u : G.Outlines n v x y r tri) (w : G.Outlines n v y x r tri) :
    Fit b (wide n b x) (wide n b y) r tri := by
  rw [Fit,ite_eq_right (wide_root_ne p hx hy h)]
  have hw := wide_alt p F hn hf w hy hx h.symm
  rw [Nat.add_comm (wide n b y).height (wide n b x).height,flag_swap] at hw
  exact ⟨wide_sites p F hn hx hy h,wide_base p F hn hf u h,wide_alt p F hn hf u hx hy h,hw⟩

theorem Survey.wide_self (_p : Plan G n v s) (_F : Family G n v s b) (_hx : Fixed s x)
    (hc : x.kind ≠ .low) (ht : tri = false) (hr : r % 2 = 1) :
    Fit b (wide n b x) (wide n b x) r tri := by
  rw [Fit,ite_eq_left rfl]
  have ht' : 2 ≤ x.height := by
    unfold Name.height
    cases e : x.kind <;> first | decide | exact (hc e).elim
  refine ⟨ht,rfl,?_,hr⟩
  intro hl
  rw [← wide_height n b x,Name.height,hl] at ht'
  exact (by decide : ¬2 ≤ Role.height .low) ht'

namespace TriWord.Placed

theorem wide_detail (z : Placed G n v s S f) (H : G.LongStage)
    (F : Family G n v s b) (hn : limit b ≤ n) (hf : G.NoEvenBelow 12)
    (tags : Tags s f a) (hb : B ⊆ G.verts \ S) :
    G.Detailed S B (Origin n b a) (Uniform b) (Fit b) 5 := by
  have hh := z.test_legal H tags hb
  refine ⟨fun _ hu _ hi => wide_uniform F (hh _ hu _ hi),?_⟩
  intro i j r tri q hr _
  obtain ⟨u,hu,x,hx,y,hy,t,ht,ne,rfl,rfl,q⟩ := q
  have hp : G.PortsAt S B a (a x) (a t) r tri :=
    ⟨u,hu,x,hx,y,hy,t,ht,ne,rfl,rfl,q⟩
  by_cases hc : (a x).root = (a t).root
  · have hm : 11 ≤ n := by unfold limit at hn;split at hn <;> omega
    obtain ⟨h0,h1,h2,h3⟩ := z.same_root H hf hm tags hb hp hc hr
    have eh : a x = a t := by cases hx' : a x; cases ht' : a t; rw [hx',ht'] at hc h1; congr
    unfold Origin
    rw [← eh]
    exact wide_self z.plan F (hh _ hu _ hx) h2 h0 h3
  obtain ⟨u',v'⟩ := z.both_outlines H tags hb hp hc
  exact wide_result z.plan F hn hf (hh _ hu _ hx) (hh _ hy _ ht) hc u' v'

end TriWord.Placed
end Chroma
end

/- FarSame -/
section
namespace Chroma.Ten
open Finset Survey AuxArc
variable {V : Type} [DecidableEq V] {G : Frame V} {P : Core} {S B : Finset V}
  {f : ℕ × ℕ → V} {b : V → Name} {s k r : ℕ} {i j : Name} {tri : Bool}

/-- In the twelve listed stages, the root of a fork lies on no core triangle. -/
private theorem fork_untouched (a : (P,s) ∈ stageList) (h : k < P.rows.length)
    (t : touched P [k] = true) : P.depth k ≠ 2 := by
  have check : (stageList.all fun x => (List.range x.1.rows.length).all fun l =>
      !(touched x.1 [l]) || decide (x.1.depth l ≠ 2)) = true := by decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp check (P,s) a) k (List.mem_range.mpr h)
  simpa only [t,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ok

theorem Cage.far_same (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (a : (P,s) ∈ stageList) (nt : NoTouch G)
    (lab : Labeled P f b) (hb : B ⊆ G.verts \ S) (p : G.PortsAt S B b i j r tri)
    (he : i.root = j.root) (hr : r ≤ 8) (ht : tri = true → r ≤ 4) :
    FarArc.Same P i j r tri := by
  obtain ⟨port,off,h⟩ := z.same_bounds H hf (fun k hl hu => nt k hl (by omega))
    lab hb p he hr ht
  refine ⟨off,?_⟩
  rcases h with ⟨e,low,odd,no⟩|⟨ne,_,odd⟩
  · rw [ite_eq_left e]
    refine ⟨low,odd,?_⟩
    intro one
    by_contra! neg
    have ht := Bool.eq_true_of_not_eq_false neg
    obtain ⟨l,hl,tl⟩ := touch z.root_copy ht
    rw [List.mem_singleton] at hl
    subst l
    exact no one (fork_untouched a port.1 ht) tl
  rw [ite_eq_right ne]
  exact odd

end Chroma.Ten
end
