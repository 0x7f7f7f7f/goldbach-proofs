import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential

section
noncomputable section
namespace Arbor

namespace Entry

def x (v : Entry) (z : ℝ) : ℝ := Jet.line v.b z
def d (v : Entry) : ℝ := Jet.slope v.b
def e (v : Entry) (z : ℝ) : ℝ := v.b z - v.x z
def F (v : Entry) (z : ℝ) : ℝ := v.a z - Jet.line v.a z
def sigma (v : Entry) (z : ℝ) : ℝ := Fund.sigma z (v.b 0) v.d (v.e z) v.j
def G (v : Entry) (z : ℝ) : ℝ := Fund.G z (v.b 0) (v.e z)
def M (v : Entry) (z : ℝ) : ℝ := Fund.M z (v.b 0) (v.x z) (v.e z)
def U (v : Entry) : ℝ := Fund.demand v.d v.j
def J (v : Entry) (z : ℝ) : ℝ := (v.a z - v.a 0) ^ 2

end Entry

namespace Chart

open Classical

def act (p : Chart) : ℝ := if p.shape.Active then 1 else 0

def childSigma : Chart → ℝ → ℝ
  | .node _ _ _ c _ => fun z => ∑ i, (c i).entry.sigma z

def fund (p : Chart) (ω z : ℝ) : ℝ :=
  Fund.H z (p.entry.b 0) p.entry.d (p.entry.e z) p.entry.j p.entry.g ω 0 p.act
    (p.childSigma z)

def charge : Chart → ℝ → ℝ → ℝ → ℝ
  | .node n d t c v, χ, ω, z =>
    v.M z + Fund.K z * (χ * v.e z ^ 2 + ω * v.F z ^ 2) +
      (∑ i, (c i).entry.G z) +
      Fund.C z * ((∑ i, (c i).act) - (Chart.node n d t c v).act)

end Chart

namespace GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop}

def Pay (sp : SpeSplit A (bias A)) (m l cap θ : ℝ) (f : ℝ → ℝ) : Prop :=
  m - θ * l + sp.moment f ≤ cap

structure Menu where
  tier : ℝ → (ℝ → ℝ) → Prop
  keep : ℝ → ℝ → Prop

def Offers (sp : SpeSplit A (bias A)) (p : Chart) (cap : ℝ) (menu : Menu) : Prop :=
  ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧ menu.keep m l ∧
    ∀ θ f, menu.tier θ f → Pay sp m l cap θ f

abbrev Request := Chart → ℝ → ((ℝ → ℝ) → ℝ) → Menu → Prop

def Serves (r : Request) (sp : SpeSplit A (bias A)) (p : Chart) (ω cap : ℝ) : Prop :=
  ∀ menu, r p ω sp.moment menu → Offers sp p cap menu

def rootMenu : Menu :=
  ⟨fun θ f => θ = 1 ∧ f = (fun _ => 0), fun _ _ => True⟩

theorem Offers.mono {sp : SpeSplit A (bias A)} {p : Chart} {K K' : ℝ} {menu : Menu}
    (h : Offers sp p K menu) (hKK : K ≤ K') : Offers sp p K' menu := by
  obtain ⟨m,l,hm,hl,hk,hp⟩ := h
  exact ⟨m,l,hm,hl,hk,fun θ f ht => le_trans (hp θ f ht) hKK⟩

theorem Serves.mono {r : Request} {sp : SpeSplit A (bias A)} {p : Chart} {ω K K' : ℝ}
    (h : Serves r sp p ω K) (hKK : K ≤ K') : Serves r sp p ω K' :=
  fun menu hr => (h menu hr).mono hKK

theorem Offers.root [Nonempty W] {sp : SpeSplit A (bias A)} {p : Chart} {cap : ℝ}
    (h : Offers sp p cap rootMenu) (hc : cap ≤ 0) : avg (msg (skew A) p.signed) ≤ 1 := by
  obtain ⟨m,l,hm,_,_,hp⟩ := h
  have h0 := hp 1 (fun _ => 0) ⟨rfl,rfl⟩
  simp only [Pay, sp.moment_const, zero_mul, one_mul, add_zero] at h0
  exact hm.mean (sub_nonpos.mp (h0.trans hc))

end GlobalTree
end Arbor
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {k : ℕ}

def Point (x : ℝ) (w : Jet.Vec (k+1)) (T : ℝ) : Prop :=
  (∃ b : ℝ, Fund.Range b (w 0) ∧ x = b + Fund.q * w 0) ∧
  ‖w‖^2 ≤ (w 0)^2 + T - 3/2 * |w 0|

def Useful {J : Type*} [Fintype J] (B : J → ℝ) (s : J → Bool) : Prop :=
  Odd (Fintype.card J) → ∃ j, s j = true ∧ ∀ m, B m ≤ B j

def fee (n : ℕ) : ℝ :=
  if n = 1 then 5 else if Odd n then 20 / 9 else 10 / 3

structure Group {J : Type*} [Fintype J] (B : J → ℝ) (w : J → Jet.Vec (k+1)) (T : J → ℝ) where
  x : ℝ
  r : Jet.Vec (k+1)
  R : ℝ
  g : ℝ
  u : Jet.Vec (k+1)
  S : ℝ
  point : Point x r R
  range : 0 ≤ x ∧ x ≤ 1
  span : 0 ≤ g ∧ g ≤ 1
  bound : Odd (Fintype.card J) → g ≤ x
  cost : R + S = ∑ j, T j
  folded : ‖u‖^2 ≤ 2 * S
  small : Fintype.card J ≤ 1 → g = 0 ∧ u = 0
  even_zero : ¬Odd (Fintype.card J) → x = 0 ∧ r = 0 ∧ R = 0
  uniform : ∀ a : Bool, ‖r + bandSign a • u‖^2 ≤ 3 * (R + S)
  flags : Bool → Bool → J → Bool
  turn : Bool → Bool → Bool
  count : ∀ a b, (∑ j, bandSign (flags a b j)) = grandBit (Fintype.card J)
  turn_odd : ∀ a b, Odd (Fintype.card J) → turn a b = b
  anchor : ∀ a b, Useful B (flags a b)
  inside : ∀ a b, (∑ j, bandSign (flags a b j) * B j) ∈
    Set.Icc (grandBit (Fintype.card J)-1) (2*grandBit (Fintype.card J))
  value : ∀ a b, bandSign (turn a b) * (∑ j, bandSign (flags a b j) * B j) =
    bandSign b * x + bandSign a * g
  vector : ∀ a b, bandSign (turn a b) • (∑ j, bandSign (flags a b j) • w j) =
    bandSign b • r + bandSign a • u

structure SignedRow {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (B : ∀ i, J i → ℝ) (w : ∀ i, J i → Jet.Vec (k+1)) (T : ∀ i, J i → ℝ)
    (χ : ℝ) (ω : I → ℝ) (s : ∀ i, J i → Bool) (t : I → Bool) : Prop where
  count : ∀ i, (∑ j, bandSign (s i j)) = grandBit (Fintype.card (J i))
  parity : (∑ i, bandSign (t i) * grandBit (Fintype.card (J i))) =
    grandBit (∑ i, Fintype.card (J i))
  anchor : ∀ i, Useful (B i) (s i)
  inside : ∀ i, (∑ j, bandSign (s i j) * B i j) ∈
    Set.Icc (grandBit (Fintype.card (J i))-1) (2*grandBit (Fintype.card (J i)))
  outer : (∑ i, bandSign (t i) * (∑ j, bandSign (s i j) * B i j)) ∈
    Set.Icc (grandBit (∑ i, Fintype.card (J i))-1) (2*grandBit (∑ i, Fintype.card (J i)))
  energy :
    (χ + Fund.rate*Fund.q^2) * ‖∑ i, bandSign (t i) • (∑ j, bandSign (s i j) • w i j)‖^2 +
    (∑ i, ω i * ‖∑ j, bandSign (s i j) • w i j‖^2) ≤ Fund.rate * ∑ i, ∑ j, T i j

end Arbor.OrientSign
end
end

section
noncomputable section
namespace Arbor.GlobalTree

open Chart Jet Finset

structure Seed (x : Stage) : Prop where
  pruned : x.shape.Pruned
  tree : ∀ i, (x.kid i).ValidTree
  zero : ∀ i, ¬(x.kid i).shape.Active →
    (x.kid i).entry.b = (fun _ => 0) ∧ (x.kid i).entry.j = 0
  inside : Inside x.b (x.b 0) x.j
  col : x.b = Chart.col x.kid x.e
  dead : ¬x.shape.Active → x.b = (fun _ => 0) ∧ x.j = 0

theorem Seed.close_valid {x : Stage} (h : Seed x) {d : Fin x.n → Bool} {g : ℝ}
    (ha : Inside (Chart.row x.kid d) (grandBit x.n) g) :
    (x.close d g).ValidTree := by
  have ha' := ha
  rw [← ha.1] at ha'
  exact ⟨h.tree,⟨ha',h.inside⟩,rfl,h.col⟩

theorem range_of_inside {b : ℝ → ℝ} {j : ℝ} (h : Inside b (b 0) j) :
    Fund.Range (b 0) (Jet.slope b) := by
  obtain ⟨_,hb,_,_,hl,hu,_⟩ := h
  unfold Fund.Range Jet.slope
  rcases hb with h0|h1
  · left
    refine ⟨h0,?_,?_⟩ <;> norm_num [Jet.q] at * <;> linarith
  · right
    refine ⟨h1,?_,?_⟩ <;> norm_num [Jet.q] at * <;> linarith

theorem slope_coord {k : ℕ} {b : ℝ → ℝ} {w : Vec (k+1)} (h : Fit b w) :
    Jet.slope b = w 0 := by
  have hh := h 0
  simp [value, Fin.sum_univ_succ] at hh
  rw [Jet.slope, div_eq_iff Jet.q_pos.ne']
  linarith only [hh]

theorem endpoint_slope (b : ℝ → ℝ) : b q = b 0 + Fund.q * Jet.slope b := by
  norm_num [Jet.slope, q, Fund.q]
  ring

variable {n k : ℕ}

abbrev Grands (x : Fin n → Stage) (T : Type) := ∀ i, Fin (x i).n → T

def entryAt (x : Fin n → Stage) : Grands x Entry :=
  fun i j => ((x i).kid j).entry

def shapeAt (x : Fin n → Stage) : Grands x Shape :=
  fun i j => ((x i).kid j).shape

def endpoint (x : Fin n → Stage) : Grands x ℝ := fun i j => (entryAt x i j).b q

def fees (x : Fin n → Stage) : Grands x ℝ := fun i j => (entryAt x i j).U

structure Inputs (x : Fin n → Stage) (w : Grands x (Vec (k+1))) : Prop where
  fit : ∀ i j, Fit (entryAt x i j).b (w i j)
  point : ∀ i j, OrientSign.Point (endpoint x i j) (w i j) (fees x i j)
  zero : ∀ i j, ¬(shapeAt x i j).Active →
    endpoint x i j = 0 ∧ w i j = 0 ∧ fees x i j = 0

theorem all_inputs (x : Fin n → Stage) (h : ∀ i, Seed (x i)) :
    ∃ (k : ℕ) (w : Grands x (Vec (k+1))), Inputs x w := by
  classical
  have H (i : Fin n) (j : Fin (x i).n) :
      Inside (entryAt x i j).b ((entryAt x i j).b 0) (entryAt x i j).j :=
    ((h i).tree j).cond_at.2
  have h1 : ∀ᶠ k : ℕ in Filter.atTop, ∀ i j, ∃ w : Vec k,
      Fit (entryAt x i j).b w ∧ ‖w‖^2 ≤ cap (entryAt x i j).b (entryAt x i j).j := by
    apply Filter.eventually_all.2
    intro i
    apply Filter.eventually_all.2
    intro j
    exact (H i j).2.2.2.2.2.2.2
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp h1
  choose w hw hb using hk (k+1) (Nat.le_succ k)
  refine ⟨k,w,hw,?_,?_⟩
  · intro i j
    have hs := slope_coord (hw i j)
    refine ⟨⟨(entryAt x i j).b 0,?_,?_⟩,?_⟩
    · rw [← hs]
      exact range_of_inside (H i j)
    · rw [← hs]
      exact endpoint_slope _
    · rw [← hs]
      unfold fees Entry.U Entry.d Fund.demand
      rw [show Fund.q = Jet.q from rfl]
      exact (hb i j).trans (le_of_eq (by unfold cap; ring))
  · intro i j h0
    obtain ⟨hB,hj⟩ := (h i).zero j h0
    change (entryAt x i j).b = _ at hB
    change (entryAt x i j).j = _ at hj
    have hz := hb i j
    simp [cap, Jet.slope, hB, hj] at hz
    refine ⟨?_,?_,?_⟩
    · exact congrFun hB _
    · exact hz
    · simp [fees, Entry.U, Entry.d, Fund.demand, Jet.slope, hB, hj]

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree
open Chart Jet Finset

variable {n k : ℕ}

structure Frame (n : ℕ) where
  x : Fin n → Stage
  s : Grands x Bool
  t : Fin n → Bool
  g : Fin n → ℝ
  j : ℝ
  χ : ℝ
  ω : Fin n → ℝ

structure Seal (x : Stage) (d : Fin x.n → Bool) (g ω : ℝ) : Prop where
  fee : 0 ≤ ω
  count : (∑ i, bandSign (d i)) = grandBit (Fintype.card (Fin x.n))
  inside : Inside (Chart.row x.kid d) (grandBit x.n) g
  anchor : OrientSign.Useful (fun i => (x.kid i).entry.b q) d
  dead : ¬x.shape.Active → g = 0

def aVec (x : Fin n → Stage) (w : Grands x (Vec (k+1))) (s : Grands x Bool)
    (i : Fin n) : Vec (k+1) :=
  ∑ j, bandSign (s i j) • w i j

def bVec (x : Fin n → Stage) (w : Grands x (Vec (k+1))) (s : Grands x Bool)
    (t : Fin n → Bool) : Vec (k+1) :=
  ∑ i, bandSign (t i) • aVec x w s i

def pack (x : Fin n → Stage) (w : Grands x (Vec (k+1)))
    (s : Grands x Bool) (t : Fin n → Bool) (χ : ℝ) (ω : Fin n → ℝ) : Frame n :=
  ⟨x,s,t,fun i => ‖aVec x w s i‖^2,‖bVec x w s t‖^2,χ,ω⟩

namespace Frame

def kids (r : Frame n) (i : Fin n) := (r.x i).close (r.s i) (r.g i)
def stage (r : Frame n) : Stage := ⟨n,r.t,r.kids,Chart.col r.kids r.t,r.j⟩
def tree (r : Frame n) (d : Fin n → Bool) (g : ℝ) : Chart := r.stage.close d g

def tag (r : Frame n) : ℝ := grandBit (∑ i, Fintype.card (Fin (r.x i).n))

theorem shape (r : Frame n) :
    r.stage.shape = Shape.node n (fun i => (r.x i).shape) := rfl

structure Legal (r : Frame n) : Prop where
  children : ∀ i, Seed (r.x i)
  pruned : r.stage.shape.Pruned
  seals : ∀ i, Seal (r.x i) (r.s i) (r.g i) (r.ω i)
  parity : (∑ i, bandSign (r.t i) * grandBit (Fintype.card (Fin (r.x i).n))) = r.tag
  inside : Inside r.stage.b r.tag r.j
  dead : ¬r.stage.shape.Active → r.stage.b = (fun _ => 0) ∧ r.j = 0
  weight : 0 ≤ r.χ
  energy : (r.χ + Fund.rate*Fund.q^2) * r.j + (∑ i, r.ω i * r.g i) ≤
    Fund.rate * ∑ i, ∑ j, fees r.x i j

theorem Legal.seed {r : Frame n} (h : Legal r) : Seed r.stage := by
  refine ⟨h.pruned, fun i => (h.children i).close_valid (h.seals i).inside,
    fun i => (h.children i).dead, ?_,rfl,h.dead⟩
  change Inside r.stage.b (r.stage.b 0) r.j
  rw [h.inside.1]
  exact h.inside

theorem Legal.col_eq {r : Frame n} (h : Legal r) :
    r.stage.b = fun z => r.tag - z * Stage.sums r.x r.s r.t z :=
  Stage.col_raw r.x r.s r.t r.g (fun i => (h.seals i).count) h.parity

theorem Legal.tag_eq {r : Frame n} (h : Legal r) : r.stage.b 0 = r.tag :=
  h.inside.1

end Frame

theorem Inputs.aVec_zero {x : Fin n → Stage} {w : Grands x (Vec (k+1))}
    (h : Inputs x w) (s : Grands x Bool) (i : Fin n) (hi : ¬ (x i).shape.Active) :
    aVec x w s i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have hn : ¬(shapeAt x i j).Active :=
    fun ha => hi (Shape.active_node.mpr (.inr ⟨j,ha⟩))
  rw [(h.zero i j hn).2.1,smul_zero]

theorem shape_tag_zero {x : Fin n → Stage}
    (h : ¬(Shape.node n (fun i => (x i).shape)).Active) :
    grandBit (∑ i, Fintype.card (Fin (x i).n)) = 0 := by
  have h0 : ¬Odd (∑ i, (x i).shape.arity) :=
    fun ho => h (Shape.active_node.mpr (.inl ho))
  simp only [Stage.shape,Shape.arity_node] at h0
  simp only [Fintype.card_fin,grandBit, ite_eq_right h0]

theorem pack_legal {x : Fin n → Stage} (hx : ∀ i, Seed (x i))
    (hp : (Shape.node n (fun i => (x i).shape)).Pruned)
    {w : Grands x (Vec (k+1))} (hi : Inputs x w)
    {s : Grands x Bool} {t : Fin n → Bool} {χ : ℝ} {ω : Fin n → ℝ}
    (hr : OrientSign.SignedRow (endpoint x) w (fees x) χ ω s t)
    (hχ : 0 ≤ χ) (hω : ∀ i, 0 ≤ ω i) : Frame.Legal (pack x w s t χ ω) := by
  let r := pack x w s t χ ω
  have hs (i : Fin n) : Seal (x i) (s i) (‖aVec x w s i‖^2) (ω i) := by
    refine ⟨hω i,hr.count i,?_,hr.anchor i,?_⟩
    · exact Stage.row_input (x i) (s i) (w i) (hi.fit i) (hr.count i) (hr.inside i)
    · intro hn
      rw [hi.aVec_zero s i hn, norm_zero]
      norm_num
  have hc : r.stage.b = fun z => r.tag - z * Stage.sums x s t z :=
    Stage.col_raw x s t r.g hr.count hr.parity
  refine ⟨hx,hp,hs,hr.parity,?_,?_,hχ,hr.energy⟩
  · change Inside r.stage.b r.tag (‖bVec x w s t‖^2)
    rw [hc]
    have hA (i : Fin n) : Fit ((x i).raw (s i)) (aVec x w s i) :=
      Fit.weighted (hi.fit i) (s i)
    exact inside_step (Fit.weighted hA t) _ hr.outer
  · intro hn
    have hn' (i : Fin n) : ¬(x i).shape.Active :=
      fun ha => hn (Shape.active_node.mpr (.inr ⟨i,ha⟩))
    constructor
    · change r.stage.b = _
      rw [hc, show r.tag = 0 from shape_tag_zero (x := x) hn]
      funext z
      have hr0 (i : Fin n) : (x i).raw (s i) z = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have hn0 : ¬((x i).kid j).shape.Active :=
          fun ha => hn' i (Shape.active_node.mpr (.inr ⟨j,ha⟩))
        rw [((hx i).zero j hn0).1,mul_zero]
      simp only [Stage.sums,hr0,mul_zero,sum_const_zero,sub_zero]
    · change ‖bVec x w s t‖^2 = 0
      have hb : bVec x w s t = 0 :=
        sum_eq_zero fun i _ => by rw [hi.aVec_zero s i (hn' i),smul_zero]
      rw [hb,norm_zero]
      norm_num

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree
open Jet Chart Finset

variable {n : ℕ}

namespace Frame

def us (r : Frame n) : Grands r.x ℝ :=
  fun i j => bandSign (r.t i) * bandSign (r.s i j)

theorem sign_cases (r : Frame n) (i : Fin n) (j : Fin (r.x i).n) :
    r.us i j = 1 ∨ r.us i j = -1 := by
  unfold us
  cases r.t i <;> cases r.s i j <;> norm_num [bandSign]

theorem gr_eq (r : Frame n) (z : ℝ) :
    Stage.sums r.x r.s r.t z = ∑ i, ∑ j, r.us i j * (entryAt r.x i j).b z := by
  simp only [Stage.sums,Stage.raw,us,entryAt,Finset.mul_sum,mul_assoc]

variable {r : Frame n}

theorem Legal.d_eq (h : r.Legal) :
    Jet.slope r.stage.b =
      -(∑ i, ∑ j, r.us i j * ((entryAt r.x i j).b 0 + Fund.q * (entryAt r.x i j).d)) := by
  rw [h.col_eq,Jet.slope_step,gr_eq]
  simp only [Entry.d,← endpoint_slope]

theorem diff_eq (v : Entry) (z : ℝ) :
    v.b z - v.b q = (z - Fund.q) * v.d + v.e z := by
  rw [endpoint_slope v.b]
  change v.b z - (v.b 0 + Fund.q * v.d) =
    (z - Fund.q) * v.d + (v.b z - (v.b 0 + z * v.d))
  ring

theorem Legal.e_eq (h : r.Legal) (z : ℝ) :
    r.stage.b z - Jet.line r.stage.b z =
      -z * (∑ i, ∑ j, r.us i j * ((z - Fund.q) * (entryAt r.x i j).d +
        (entryAt r.x i j).e z)) := by
  rw [h.col_eq, Jet.line, Jet.slope_step]
  simp only [zero_mul, sub_zero, gr_eq r z, gr_eq r q]
  simp only [← diff_eq, mul_sub, sum_sub_distrib]
  ring

theorem Legal.total (h : r.Legal) {d : Fin n → Bool} {g ω z : ℝ}
    (hs : Seal r.stage d g ω) (hz : 0 < z) (hu : z ≤ Fund.q) :
    (r.tree d g).fund ω z + (r.tree d g).charge r.χ ω z ≤
      ∑ i, (r.kids i).fund (r.ω i) z := by
  have hc : Chart.cond (r.tree d g).entry :=
    (h.seed.close_valid hs.inside).cond_at
  have hv (i : Fin n) (w : Fin (r.x i).n) :
      Fund.Range ((entryAt r.x i w).b 0) (entryAt r.x i w).d :=
    range_of_inside ((h.children i).tree w).cond_at.2
  have he := h.energy
  have he' : (r.χ + Fund.rate * Fund.q ^ 2) * r.j +
        (∑ i, (r.ω i * r.g i + 0)) ≤ Fund.rate * (∑ i, ∑ w,
          Fund.demand (entryAt r.x i w).d (entryAt r.x i w).j) + 0 := by
    simpa only [add_zero, fees, Entry.U] using he
  have hj := hc.2.2.2.2.2.2.2.bound ⟨hz.le,hu⟩
  have hf := hc.1.2.2.2.2.2.2.bound ⟨hz.le,hu⟩
  exact Fund.telescoping (z := z) (act := (r.tree d g).act)
    (fun i => (r.kids i).entry.b 0) (fun i => (r.kids i).entry.d)
    (fun i => (r.kids i).entry.e z) (fun i => (r.kids i).entry.j)
    r.g r.ω (fun _ => 0) (fun i => (r.kids i).act)
    (fun i w => (entryAt r.x i w).b 0) (fun i w => (entryAt r.x i w).d)
    (fun i w => (entryAt r.x i w).e z) (fun i w => (entryAt r.x i w).j) r.us
    hz hu (range_of_inside hc.2) hv r.sign_cases h.d_eq (h.e_eq z) hj hf
    h.weight hs.fee he'

variable {W : Type*} [Fintype W] {A : W → W → Prop}

theorem Legal.budget (h : r.Legal) {d : Fin n → Bool} {g ω : ℝ}
    (hs : Seal r.stage d g ω) (sp : SpeSplit A (bias A)) :
    (∑ i, -sp.moment ((r.kids i).fund (r.ω i))) +
      sp.moment ((r.tree d g).charge r.χ ω) ≤ -sp.moment ((r.tree d g).fund ω) := by
  have hh := Fund.moment_mono_pos sp (f := fun z =>
    (r.tree d g).fund ω z + (r.tree d g).charge r.χ ω z)
    (g := fun z => ∑ i, (r.kids i).fund (r.ω i) z)
    (fun z hz hu => h.total hs hz hu)
  rw [sp.moment_add,sp.moment_sum] at hh
  rw [sum_neg_distrib]
  linarith only [hh]

theorem Legal.root_fee {r : Frame 1} (h : r.Legal) :
    r.ω 0 * r.g 0 ≤ Fund.rate * ∑ j, fees r.x 0 j := by
  have he := h.energy
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at he
  have hj : 0 ≤ r.j := h.inside.2.2.2.2.2.2.1
  have hr := Fund.rate_pos
  have hc := h.weight
  exact (le_add_of_nonneg_left (by positivity)).trans he

theorem Legal.root_nonneg {r : Frame 1} (h : r.Legal) (sp : SpeSplit A (bias A)) :
    0 ≤ sp.moment ((r.kids 0).fund (r.ω 0)) := by
  apply Fund.moment_nonneg_pos
  intro z hz hu
  let x := r.x 0
  have hc := h.children 0
  have ha : 0 ≤ (r.kids 0).act := by
    unfold Chart.act
    split <;> norm_num
  have he := h.root_fee
  rw [← add_zero (r.ω 0 * r.g 0)] at he
  exact Fund.H_root_nonneg (e := (r.kids 0).entry.e z)
    (fun i => (x.kid i).entry.b 0) (fun i => (x.kid i).entry.d)
    (fun i => (x.kid i).entry.e z) (fun i => (x.kid i).entry.j)
    hz hu (range_of_inside hc.inside) (fun i => range_of_inside (hc.tree i).cond_at.2)
    hc.inside.2.2.2.2.2.2.1 ha he

end Frame
end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree

def centerMenu (p : Chart) : Menu :=
  ⟨fun θ f => θ = 1 ∧ f = (fun z => 3/10 * p.entry.x z), fun _ _ => True⟩

def exactMenu (m l : ℝ) : Menu :=
  ⟨fun _ _ => False, fun a b => a = m ∧ b = l⟩

def rates (v : Entry) (θ j z : ℝ) : ℝ :=
  3/10 * θ * v.x z + j * v.J z + 7/25 * v.e z ^ 2

def standardMenu (v : Entry) (tiers : ℝ → ℝ → Prop) (extra : ℝ → ℝ) : Menu :=
  ⟨fun θ f => ∃ j, tiers θ j ∧ f = fun z => rates v θ j z + extra z,
    fun _ _ => True⟩

def plainTiers (θ j : ℝ) : Prop :=
  (θ = 3/4 ∨ θ = 33/20) ∧ j = 0

def turnTiers (θ j : ℝ) : Prop :=
  (θ = 1/2 ∨ θ = 33/20) ∧ j = 0

def strongTiers (θ j : ℝ) : Prop :=
  turnTiers θ j ∨ ((θ = 3/4 ∨ θ = 1) ∧ j = 9/20)

def negativeTiers (θ j : ℝ) : Prop := (θ = 3/4 ∨ θ = 1) ∧ j = 9/20

def outNeg (v : Entry) (z : ℝ) : ℝ := 49/200 * max 0 (v.e z) + 2/5 * v.F z ^ 2

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {p : Chart} {m l cap θ : ℝ} {f g : ℝ → ℝ}

theorem Pay.weaken (h : Pay sp m l cap θ f) (hfg : ∀ z, 0 < z → z ≤ Fund.q → g z ≤ f z) :
    Pay sp m l cap θ g :=
  (add_le_add_right (Fund.moment_mono_pos sp hfg) _).trans h

theorem Pay.interp {θ₁ θ₂ a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : Pay sp m l cap θ₁ f₁) (h₂ : Pay sp m l cap θ₂ f₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Pay sp m l cap (a * θ₁ + b * θ₂) (fun z => a * f₁ z + b * f₂ z) := by
  unfold Pay at *
  rw [sp.moment_add,sp.moment_smul,sp.moment_smul]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun t => t * m) hab, congrArg (fun t => t * cap) hab]

theorem Offers.center (h : Offers sp p cap (centerMenu p)) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      m - l + sp.moment (fun z => 3/10 * p.entry.x z) ≤ cap := by
  obtain ⟨a,b,hd,hb,_,hp⟩ := h
  exact ⟨a,b,hd,hb,by simpa only [Pay,one_mul] using hp 1 _ ⟨rfl,rfl⟩⟩

theorem Offers.fixed (h : Offers sp p cap (exactMenu m l)) :
    Duo sp p m l ∧ l ≤ sp.moment p.entry.b := by
  obtain ⟨a,b,hd,hl,hk,_⟩ := h
  change a = m ∧ b = l at hk
  rw [← hk.1, ← hk.2]
  exact ⟨hd,hl⟩

theorem Offers.of_rates {tiers : ℝ → ℝ → Prop}
    (hd : Duo sp p m l) (hl : l ≤ sp.moment p.entry.b)
    (h : ∀ t j, tiers t j → Pay sp m l cap t (fun z => rates p.entry t j z + g z)) :
    Offers sp p cap (standardMenu p.entry tiers g) := by
  refine ⟨m,l,hd,hl,True.intro,?_⟩
  rintro t _ ⟨j,hj,rfl⟩
  exact h t j hj

theorem Offers.to_rates {tiers : ℝ → ℝ → Prop}
    (h : Offers sp p cap (standardMenu p.entry tiers g)) :
    ∃ a b, Duo sp p a b ∧ b ≤ sp.moment p.entry.b ∧
      ∀ t j, tiers t j → Pay sp a b cap t (fun z => rates p.entry t j z + g z) := by
  obtain ⟨a,b,hd,hl,_,hp⟩ := h
  exact ⟨a,b,hd,hl,fun t j ht => hp t _ ⟨j,ht,rfl⟩⟩

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree

open Chart Jet

universe u v

structure Plan where
  before : Stage → Prop
  permit : (x : Stage) → (Fin x.n → Bool) → ℝ → Prop
  row : ∀ {n : ℕ}, Frame n → Prop
  request : Request

structure Fits (P : Plan) {n : ℕ} (r : Frame n) : Prop where
  ready : ∀ i, P.before (r.x i)
  row : P.row r
  next : P.before r.stage
  permit : ∀ i, P.permit (r.x i) (r.s i) (r.ω i)

def Select (P : Plan) : Prop :=
  ∀ {n k : ℕ} (x : Fin n → Stage), (∀ i, Seed (x i)) →
    (Shape.node n (fun i => (x i).shape)).Pruned → (∀ i, P.before (x i)) →
    ∀ (w : Grands x (Vec (k+1))), Inputs x w →
      ∃ (s : Grands x Bool) (t : Fin n → Bool) (χ : ℝ) (ω : Fin n → ℝ),
        OrientSign.SignedRow (endpoint x) w (fees x) χ ω s t ∧ 0 ≤ χ ∧
        (∀ i, 0 ≤ ω i) ∧ P.row (pack x w s t χ ω) ∧ P.before (pack x w s t χ ω).stage ∧
        ∀ i, P.permit (x i) (s i) (ω i)

def Prices (P : Plan) : Prop :=
  ∀ {n : ℕ} (r : Frame n), r.Legal → Fits P r →
    ∀ (d : Fin n → Bool) (g ω : ℝ), Seal r.stage d g ω → P.permit r.stage d ω →
    ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
      (sp : SpeSplit A (bias A)) (cap : Fin n → ℝ),
    (∀ i, Serves P.request sp (r.kids i) (r.ω i) (cap i)) →
    Serves P.request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω))

def AtRoot (P : Plan) : Prop :=
  ∀ (r : Frame 1), r.Legal → Fits P r → (r.kids 0).shape.Active →
    ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
      (sp : SpeSplit A (bias A)) (cap : ℝ), Serves P.request sp (r.kids 0) (r.ω 0) cap →
      Offers sp (r.kids 0) cap rootMenu

theorem atRoot_of_menu (P : Plan)
    (h : ∀ (r : Frame 1), r.Legal → Fits P r → (r.kids 0).shape.Active →
      ∀ I, P.request (r.kids 0) (r.ω 0) I rootMenu) : AtRoot.{v} P :=
  fun r hl hf ha _ _ _ _ sp _ hp => hp rootMenu (h r hl hf ha sp.moment)

theorem select_frame {P : Plan} (hs : Select P) {n : ℕ} (x : Fin n → Stage)
    (hx : ∀ i, Seed (x i)) (hp : (Shape.node n (fun i => (x i).shape)).Pruned)
    (hb : ∀ i, P.before (x i)) :
    ∃ r : Frame n, r.x = x ∧ r.Legal ∧ Fits P r := by
  obtain ⟨k,w,hw⟩ := all_inputs x hx
  obtain ⟨s,t,χ,ω,hr,hχ,hω,ho,hn,hp'⟩ := hs x hx hp hb w hw
  exact ⟨pack x w s t χ ω,rfl,pack_legal hx hp hw hr hχ hω,⟨hb,ho,hn,hp'⟩⟩

structure Ready (P : Plan) (x : Stage) : Prop where
  data : Seed x
  tag : P.before x
  serve : ∀ (d : Fin x.n → Bool) (g ω : ℝ), Seal x d g ω → P.permit x d ω →
    ∀ {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
      (sp : SpeSplit A (bias A)), Serves P.request sp (x.close d g) ω
        (-sp.moment ((x.close d g).fund ω))

theorem Ready.combine {P : Plan} (hP : Prices.{v} P) {n : ℕ} (r : Frame n)
    (hr : r.Legal) (hf : Fits P r) (h : ∀ i, Ready.{v} P (r.x i)) :
    Ready.{v} P r.stage := by
  refine ⟨hr.seed,hf.next,?_⟩
  intro d g ω hs hp W _ _ A sp
  have hh (i : Fin n) : Serves P.request sp (r.kids i) (r.ω i)
      (-sp.moment ((r.kids i).fund (r.ω i))) :=
    (h i).serve (r.s i) (r.g i) (r.ω i) (hr.seals i) (hf.permit i) sp
  exact (hP r hr hf d g ω hs hp sp _ hh).mono (hr.budget hs sp)

theorem choose_stage {P : Plan} (hs : Select P) (hP : Prices.{v} P) (t : Shape)
    (ht : t.Pruned) : ∃ x : Stage, x.shape = t ∧ Ready.{v} P x := by
  induction t with
  | node n c ih =>
    choose x hshape hready using fun i => ih i (ht.child i)
    have hnode : Shape.node n (fun i => (x i).shape) = Shape.node n c :=
      congrArg (Shape.node n) (funext hshape)
    obtain ⟨r,he,hr,hf⟩ := select_frame hs x (fun i => (hready i).data)
      (by rwa [hnode]) (fun i => (hready i).tag)
    subst x
    exact ⟨r.stage,r.shape.trans hnode,Ready.combine hP r hr hf hready⟩

theorem orient_pruned {P : Plan} (hs : Select P) (hP : Prices.{v} P) (ho : AtRoot.{v} P)
    (t : Shape) (ht : t.Pruned) (ha : t.Active) :
    ∃ s : Signed, s.shape = t ∧ Good.{v} s := by
  obtain ⟨x,hx,h⟩ := choose_stage hs hP t ht
  obtain ⟨r,hr,hl,hf⟩ := select_frame hs (n := 1) (fun _ => x) (fun _ => h.data)
    (Shape.pruned_node.mpr ⟨fun _ => h.data.pruned,fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ => Subsingleton.elim _ _⟩) (fun _ => h.tag)
  have h0 : r.x 0 = x := congrFun hr 0
  subst x
  have ht0 : (r.kids 0).shape = t := hx
  refine ⟨(r.kids 0).signed,(r.kids 0).signed_shape.trans ht0,?_⟩
  intro W _ _ _ A _ _
  let sp := speSplit A (bias A)
  have hh := h.serve (r.s 0) _ _ (hl.seals 0) (hf.permit 0) sp
  have hr0 := ho r hl hf (ht0.symm ▸ ha) sp _ hh
  exact hr0.root (neg_nonpos.mpr (hl.root_nonneg sp))

theorem goal {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    {P : Plan} (hs : Select P) (hP : Prices.{v} P) (ho : AtRoot.{v} P) :
    Goal.{u,v} T :=
  goal_of_pruned T ht (orient_pruned hs hP ho)

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree

open BridgeLemmas

def leafCap (z : ℝ) : ℝ := -muStar z + 9/20 * z^2

def liveMenu (l : ℝ) : Menu :=
  ⟨fun θ f => θ = 0 ∧ f = leafCap, fun a b => a = 0 ∧ b = l⟩

def deadMenu : Menu := ⟨rootMenu.tier, fun m l => m = 0 ∧ l = 0⟩

def highLeaf (I : (ℝ → ℝ) → ℝ) : Menu := liveMenu (I (fun _ => 1))

def evenLeaf (I : (ℝ → ℝ) → ℝ) : Menu :=
  liveMenu ((2 - Real.sqrt (5/4)) * I (fun _ => 1))

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {p : Chart} {l cap : ℝ}

theorem Offers.live (h : Offers sp p cap (liveMenu l)) :
    Duo sp p 0 l ∧ sp.moment leafCap ≤ cap := by
  obtain ⟨a,b,hd,_,hk,hp⟩ := h
  change a = 0 ∧ b = l at hk
  rw [hk.1,hk.2] at hd hp
  exact ⟨hd, by simpa only [Pay, zero_mul, sub_zero, zero_add] using hp 0 leafCap ⟨rfl,rfl⟩⟩

theorem Offers.of_live (hd : Duo sp p 0 l) (hl : l ≤ sp.moment p.entry.b)
    (hc : sp.moment leafCap ≤ cap) : Offers sp p cap (liveMenu l) := by
  refine ⟨0,l,hd,hl,⟨rfl,rfl⟩,?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  simpa only [Pay, zero_mul, sub_zero, zero_add] using hc

theorem Offers.dead (h : Offers sp p cap deadMenu) :
    Duo sp p 0 0 ∧ 0 ≤ cap := by
  obtain ⟨a,b,hd,_,hk,hp⟩ := h
  change a = 0 ∧ b = 0 at hk
  rw [hk.1,hk.2] at hd hp
  exact ⟨hd, by simpa [Pay, sp.moment_const] using hp 1 (fun _ => 0) ⟨rfl,rfl⟩⟩

theorem Offers.of_dead (hd : Duo sp p 0 0) (hl : 0 ≤ sp.moment p.entry.b)
    (hc : 0 ≤ cap) : Offers sp p cap deadMenu := by
  refine ⟨0,0,hd,hl,⟨rfl,rfl⟩,?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  simpa [Pay, sp.moment_const] using hc

theorem Offers.dead_center (h : Offers sp p cap deadMenu)
    (hb : p.entry.b = (fun _ => 0)) : Offers sp p cap (centerMenu p) := by
  have hv : sp.moment p.entry.b = 0 := by rw [hb,sp.moment_const,zero_mul]
  refine ⟨0,0,h.dead.1,hv.ge,True.intro,?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  simpa [Pay,Entry.x,Jet.line,Jet.slope,hb,sp.moment_const] using h.dead.2

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.GlobalTree

def wStar (z : ℝ) : ℝ :=
  min (max 0 (Fund.bval z - max 0 (Fund.aval z) / 4)) ((1-2*z)/10)

open Classical in
def extraPay (v : Entry) (z : ℝ) : ℝ :=
  outNeg v z + if v.b 0 = 1 then wStar z * |v.d| else 0

def plusMenu (v : Entry) := standardMenu v strongTiers (fun _ => 0)
def minusMenu (v : Entry) := standardMenu v negativeTiers (outNeg v)
def extraMenu (v : Entry) :=
  standardMenu v (fun θ j => θ = 1 ∧ j = 9/20) (extraPay v)

def OddMenus (v : Entry) (menu : Menu) : Prop :=
  menu = plusMenu v ∨ menu = minusMenu v ∨ menu = extraMenu v

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {p : Chart} {m l cap θ : ℝ}

theorem Offers.restrict {Q R : Menu} (h : Offers sp p cap Q)
    (hk : ∀ a b, Q.keep a b → R.keep a b)
    (ht : ∀ t f, R.tier t f → ∃ g, Q.tier t g ∧ ∀ z, 0 < z → z ≤ Fund.q → f z ≤ g z) :
    Offers sp p cap R := by
  obtain ⟨a,b,hd,hl,hq,hp⟩ := h
  refine ⟨a,b,hd,hl,hk _ _ hq,?_⟩
  intro t f hf
  obtain ⟨g,hg,hfg⟩ := ht t f hf
  exact (hp t g hg).weaken hfg

theorem Offers.plus_center (h : Offers sp p cap (plusMenu p.entry)) :
    Offers sp p cap (centerMenu p) := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨_, ⟨9/20,Or.inr ⟨Or.inr rfl,rfl⟩,rfl⟩, ?_⟩
  intro z _ _
  unfold rates Entry.J
  linarith only [sq_nonneg (p.entry.a z - p.entry.a 0), sq_nonneg (p.entry.e z)]

theorem Offers.plus_turn (h : Offers sp p cap (plusMenu p.entry)) :
    Offers sp p cap (standardMenu p.entry turnTiers (fun _ => 0)) := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro t _ ⟨j,hj,rfl⟩
  exact ⟨_,⟨j,Or.inl hj,rfl⟩,fun _ _ _ => le_rfl⟩

theorem Offers.plus_plain (h : Offers sp p cap (plusMenu p.entry)) :
    Offers sp p cap (standardMenu p.entry plainTiers (fun _ => 0)) := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro _ _ ⟨_,⟨rfl|rfl,rfl⟩,rfl⟩
  · refine ⟨_,⟨9/20,Or.inr ⟨Or.inl rfl,rfl⟩,rfl⟩,?_⟩
    intro z _ _
    unfold rates Entry.J
    linarith only [sq_nonneg (p.entry.a z - p.entry.a 0)]
  · exact ⟨_,⟨0,Or.inl ⟨Or.inr rfl,rfl⟩,rfl⟩,fun _ _ _ => le_rfl⟩

theorem Offers.minus_low (h : Offers sp p cap (minusMenu p.entry)) (hb : p.entry.b 0 = 0) :
    Offers sp p cap (extraMenu p.entry) := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro _ _ ⟨_,⟨rfl,rfl⟩,rfl⟩
  refine ⟨_,⟨9/20,⟨Or.inr rfl,rfl⟩,rfl⟩,?_⟩
  intro z _ _
  simp [extraPay,hb]

theorem Offers.center_root (h : Offers sp p cap (centerMenu p)) (hp : p.ValidTree) :
    Offers sp p cap rootMenu := by
  refine h.restrict (fun _ _ _ => True.intro) ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨_,⟨rfl,rfl⟩,?_⟩
  intro z hz hu
  have hr := range_of_inside hp.cond_at.2
  change (0:ℝ) ≤ 3/10 * (p.entry.b 0 + z * Jet.slope p.entry.b)
  apply mul_nonneg (by norm_num)
  rcases hr with ⟨hb,h1,_⟩|⟨hb,h1,_⟩
  · rw [hb]
    positivity
  rw [hb]
  unfold Fund.q at hu
  nlinarith only [mul_le_mul_of_nonneg_left h1 hz.le,hu]

end Arbor.GlobalTree
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {n k : ℕ} {c : Fin n → Shape}

def Together (c : Fin n → Shape) : Prop := (Shape.tips c).card = 1 ∧ (Shape.ones c).card = 1

def slots (c : Fin n → Shape) : Finset (Fin n) :=
  if Together c then Shape.live c else univ

def restore (c : Fin n → Shape) (s : ↥(slots c) → Bool) (j : Fin n) : Bool :=
  if h : j ∈ slots c then s ⟨j,h⟩ else decide (Odd (c j).arity)

theorem live_slot {j : Fin n} (hj : (c j).Active) : j ∈ slots c := by
  unfold slots
  split
  · exact Shape.mem_live.mpr hj
  exact mem_univ _

@[simp] theorem restore_kept (s : ↥(slots c) → Bool) (j : ↥(slots c)) :
    restore c s j.val = s j := by simp [restore,j.property]

theorem together_of_pair (hp : (Shape.node n c).Pruned) {i j : Fin n}
    (hi : c i = Shape.tip) (hj : c j = Shape.tip.single) : Together c := by
  have ha := card_pos.mpr ⟨i, Shape.mem_tips.mpr hi⟩
  have hb := card_pos.mpr ⟨j, Shape.mem_ones.mpr hj⟩
  exact ⟨le_antisymm hp.tips_le ha, le_antisymm hp.ones_le hb⟩

def PairFlags (c : Fin n → Shape) (s : Fin n → Bool) : Prop :=
  ∀ i j, c i = Shape.tip → c j = Shape.tip.single → s i = false ∧ s j = true

theorem restore_pair (hp : (Shape.node n c).Pruned) (s : ↥(slots c) → Bool) :
    PairFlags c (restore c s) := by
  intro i j hi hj
  have ht : slots c = Shape.live c := ite_eq_left (together_of_pair hp hi hj)
  have hai : i ∉ slots c := by rw [ht,Shape.mem_live,hi]; simp
  have haj : j ∉ slots c := by rw [ht,Shape.mem_live,hj]; simp
  simp [restore,hai,haj,hi,hj,Shape.single,Shape.tip]

theorem slots_card (hp : (Shape.node n c).Pruned) :
    Fintype.card ↥(slots c) = if Together c then n - 2 else n := by
  rw [Fintype.card_coe, slots]
  by_cases ht : Together c
  · rw [ite_eq_left ht,ite_eq_left ht]
    obtain ⟨ht,ho⟩ := ht
    have := hp.count
    omega
  rw [ite_eq_right ht,ite_eq_right ht,card_univ,Fintype.card_fin]

theorem slots_card_odd (hp : (Shape.node n c).Pruned) :
    Odd (Fintype.card ↥(slots c)) ↔ Odd (Fintype.card (Fin n)) := by
  rw [Fintype.card_coe,slots,Fintype.card_fin]
  split
  · rename_i ht
    obtain ⟨ht,ho⟩ := ht
    have := hp.count
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  simp

theorem slots_bit (hp : (Shape.node n c).Pruned) :
    grandBit (Fintype.card ↥(slots c)) = grandBit (Fintype.card (Fin n)) := by
  simp only [grandBit,slots_card_odd hp]

theorem slots_restore_count (hp : (Shape.node n c).Pruned) (s : ↥(slots c) → Bool) :
    (∑ j, bandSign (restore c s j)) = ∑ j, bandSign (s j) := by
  have hc : (∑ j ∈ (slots c)ᶜ, bandSign (restore c s j)) = 0 := by
    by_cases h : Together c
    · have hc : (slots c)ᶜ = Shape.tips c ∪ Shape.ones c := by
        rw [slots,ite_eq_left h,hp.inactive_kids]
      obtain ⟨i,hi⟩ := card_eq_one.mp h.1
      obtain ⟨j,hj⟩ := card_eq_one.mp h.2
      have hi' : c i = Shape.tip := Shape.mem_tips.mp (by rw [hi]; simp)
      have hj' : c j = Shape.tip.single := Shape.mem_ones.mp (by rw [hj]; simp)
      obtain ⟨hl,ho⟩ := restore_pair hp s i j hi' hj'
      rw [hc,sum_union (Shape.disjoint_tips_ones c),hi,hj,sum_singleton,sum_singleton,hl,ho]
      simp
    have hu : (slots c)ᶜ = ∅ := by simp [slots,h]
    rw [hu,sum_empty]
  rw [← sum_add_sum_compl (slots c) (fun j => bandSign (restore c s j)),hc,add_zero,
    ← sum_attach (slots c) (fun j => bandSign (restore c s j))]
  exact sum_congr rfl fun j _ => congrArg bandSign (restore_kept s j)

theorem slots_sum {E : Type*} [AddCommMonoid E] (e : Fin n → E)
    (he : ∀ j, ¬(c j).Active → e j = 0) :
    (∑ j, e j) = ∑ j : ↥(slots c), e j.val := by
  rw [← sum_subset (subset_univ (slots c))
    (fun j _ hj => he j (fun ha => hj (live_slot ha)))]
  exact (sum_attach _ _).symm

theorem restore_value (s : ↥(slots c) → Bool) {B : Fin n → ℝ}
    (hB : ∀ j, ¬(c j).Active → B j = 0) :
    (∑ j, bandSign (restore c s j) * B j) = ∑ j, bandSign (s j) * B j.val := by
  rw [slots_sum (c := c) (fun j => bandSign (restore c s j) * B j)
    (fun j ha => by rw [hB j ha, mul_zero])]
  exact sum_congr rfl fun j _ => by rw [restore_kept]

theorem restore_vector {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ↥(slots c) → Bool) {w : Fin n → E}
    (hw : ∀ j, ¬(c j).Active → w j = 0) :
    (∑ j, bandSign (restore c s j) • w j) = ∑ j, bandSign (s j) • w j.val := by
  rw [slots_sum (c := c) (fun j => bandSign (restore c s j) • w j)
    (fun j ha => by rw [hw j ha, smul_zero])]
  exact sum_congr rfl fun j _ => by rw [restore_kept]

theorem restore_useful {s : ↥(slots c) → Bool} {B : Fin n → ℝ}
    (hp : (Shape.node n c).Pruned) (hB0 : ∀ j, 0 ≤ B j)
    (hB : ∀ j, ¬(c j).Active → B j = 0)
    (h : Useful (fun j : ↥(slots c) => B j.val) s) : Useful B (restore c s) := by
  intro ho
  obtain ⟨j,hj,hm⟩ := h ((slots_card_odd hp).mpr ho)
  refine ⟨j.val,(restore_kept s j).trans hj,?_⟩
  intro i
  by_cases hi : i ∈ slots c
  · exact hm ⟨i,hi⟩
  rw [hB i (fun ha => hi (live_slot ha))]
  exact hB0 _

section
variable {I : Type*} [Fintype I] {m : I → ℕ} {a : ∀ i, Fin (m i) → Shape}

theorem slots_bit_sum (hp : ∀ i, (Shape.node (m i) (a i)).Pruned) :
    grandBit (∑ i, Fintype.card ↥(slots (a i))) =
      grandBit (∑ i, Fintype.card (Fin (m i))) := by
  have ho : Odd (∑ i, Fintype.card ↥(slots (a i))) ↔ Odd (∑ i, Fintype.card (Fin (m i))) := by
    rw [odd_sum_iff_odd_card_odd,odd_sum_iff_odd_card_odd]
    simp_rw [fun i => slots_card_odd (hp i)]
  simp only [grandBit,ho]

theorem SignedRow.restore_slots
    {B : ∀ i, Fin (m i) → ℝ} {w : ∀ i, Fin (m i) → Jet.Vec (k+1)}
    {T : ∀ i, Fin (m i) → ℝ} {χ : ℝ} {ω : I → ℝ}
    {s : ∀ i, ↥(slots (a i)) → Bool} {t : I → Bool}
    (h : SignedRow (fun i j => B i j.val) (fun i j => w i j.val) (fun i j => T i j.val)
      χ ω s t)
    (hp : ∀ i, (Shape.node (m i) (a i)).Pruned)
    (hB0 : ∀ i j, 0 ≤ B i j)
    (hzero : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0) :
    SignedRow B w T χ ω (fun i => restore (a i) (s i)) t := by
  have hB i j ha := (hzero i j ha).1
  have hw i j ha := (hzero i j ha).2.1
  have hT i j ha := (hzero i j ha).2.2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [slots_restore_count (hp i),h.count i,slots_bit (hp i)]
  · have hh := h.parity
    simp_rw [fun i => slots_bit (hp i),slots_bit_sum hp] at hh
    exact hh
  · exact fun i => restore_useful (hp i) (hB0 i) (hB i) (h.anchor i)
  · intro i
    rw [restore_value (s i) (hB i)]
    rw [← slots_bit (hp i)]
    exact h.inside i
  · simp_rw [fun i => restore_value (s i) (hB i),← slots_bit_sum hp]
    exact h.outer
  simp_rw [fun i => restore_vector (s i) (hw i), fun i => slots_sum (T i) (hT i)]
  exact h.energy

end
end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {k : ℕ}
variable {x y z T S : ℝ} {v w : Jet.Vec (k+1)}

def tail (w : Jet.Vec (k+1)) : ℝ := ∑ i : Fin k, (w i.succ)^2

theorem tail_nn (w : Jet.Vec (k+1)) : 0 ≤ tail w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem norm_split (w : Jet.Vec (k+1)) : ‖w‖^2 = (w 0)^2 + tail w := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, tail]

theorem Point.basic (h : Point x v T) :
    0 ≤ x ∧ x ≤ 1 ∧ -2 ≤ v 0 ∧ v 0 ≤ 1 ∧ x - 1 ≤ Fund.q*(v 0) ∧ Fund.q*(v 0) ≤ x := by
  obtain ⟨b,hb,hx⟩ := h.1
  rcases hb with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩ <;>
    norm_num [Fund.q] at hx ⊢ <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hx,h₁,h₂]

theorem Point.pay (h : Point x v T) : 3/2*|v 0| + tail v ≤ T := by
  linarith only [h.2, norm_split v]

theorem Point.nn (h : Point x v T) : 0 ≤ T :=
  le_trans (add_nonneg (by positivity) (tail_nn v)) h.pay

theorem Point.norm_le (h : Point x v T) : ‖v‖^2 ≤ 4/3*T := by
  obtain ⟨_,_,h₁,h₂,_⟩ := h.basic
  have ha : |v 0| ≤ 2 := abs_le.mpr ⟨h₁, h₂.trans (by norm_num)⟩
  have he := mul_le_mul_of_nonneg_right ha (abs_nonneg (v 0))
  rw [← sq, sq_abs] at he
  linarith only [he, norm_split v, h.pay, tail_nn v]

theorem tail_diff_le (v w : Jet.Vec (k+1)) : tail (v-w) ≤ 2*(tail v+tail w) := by
  unfold tail
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [PiLp.sub_apply]
  linarith only [sq_nonneg (v i.succ + w i.succ)]

theorem tail_add_le (v w : Jet.Vec (k+1)) : tail (v+w) ≤ 3*tail v + 3/2*tail w := by
  unfold tail
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [PiLp.add_apply]
  linarith only [sq_nonneg (2*v i.succ - w i.succ)]

theorem tail_sign (a : Bool) (w : Jet.Vec (k+1)) : tail (bandSign a • w) = tail w := by
  cases a <;> simp [tail]

def tilt (x : ℝ) : ℝ := 3 - max 1 (2/3*((1-x)/Fund.q))

theorem tilt_bounds (hx : 0 ≤ x) : 0 < tilt x ∧ tilt x ≤ 2 := by
  unfold tilt
  rw [max_def]
  split_ifs with hi
  · constructor <;> norm_num [Fund.q] at * <;> linarith
  · norm_num

theorem tilt_head (h : Point x v T) (hxx : z = x ∨ v = 0) :
    (v 0)^2 ≤ (3 - tilt z) * (3/2 * |v 0|) := by
  obtain ⟨_,_,_,hu,hl,_⟩ := h.basic
  rcases hxx with rfl|rfl
  · have hm : |v 0| ≤ 3/2 * max 1 (2/3*((1-z)/Fund.q)) := by
      apply abs_le.mpr
      obtain h₁ := le_max_left (1:ℝ) (2/3*((1-z)/Fund.q))
      obtain h₂ := le_max_right (1:ℝ) (2/3*((1-z)/Fund.q))
      unfold Fund.q at hl h₁ h₂ ⊢
      constructor <;> linarith only [hl,hu,h₁,h₂]
    have he := mul_le_mul_of_nonneg_right hm (abs_nonneg (v 0))
    rw [← sq,sq_abs] at he
    unfold tilt
    linarith only [he]
  · simp

theorem tilt_diff (hv : Point x v T) (hw : Point y w S) (hx : x ≤ z) (hy : y ≤ z) :
    (v 0 - w 0)^2 ≤ 3/2 * tilt z * (|v 0|+|w 0|) := by
  obtain ⟨_,_,hvl,hvu,_,hvx⟩ := hv.basic
  obtain ⟨_,_,hwl,hwu,_,hwy⟩ := hw.basic
  have h : |v 0 - w 0| ≤ 3/2*tilt z := by
    unfold tilt
    rw [max_def]
    norm_num [Fund.q] at hvx hwy ⊢
    split <;> rw [abs_le] <;> constructor <;> linarith
  have g := mul_le_mul h (abs_sub (v 0) (w 0)) (abs_nonneg _) ((abs_nonneg _).trans h)
  rwa [← sq, sq_abs] at g

def metric (d : ℝ) (w : Jet.Vec (k+1)) := d * tail w + 2 * (w 0)^2

theorem metric_pair (hv : Point x v T) (hw : Point y w S) (hx : x ≤ z) (hy : y ≤ z) :
    metric (tilt z) (v-w) ≤ 2*tilt z*(T+S) := by
  have hd := (tilt_bounds (hv.basic.1.trans hx)).1.le
  unfold metric
  rw [PiLp.sub_apply]
  linarith only [tilt_diff hv hw hx hy, mul_le_mul_of_nonneg_left (tail_diff_le v w) hd,
    mul_le_mul_of_nonneg_left hv.pay hd, mul_le_mul_of_nonneg_left hw.pay hd]

theorem metric_norm {d : ℝ} (hd : 0 < d) (hu : d ≤ 2) (h : metric d w ≤ 2*d*S) :
    ‖w‖^2 ≤ 2*S := by
  rw [norm_split]
  unfold metric at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h, mul_le_mul_of_nonneg_right hu (sq_nonneg (w 0))]

theorem metric_sign (d : ℝ) (a : Bool) (w : Jet.Vec (k+1)) :
    metric d (bandSign a • w) = metric d w := by
  unfold metric
  rw [tail_sign]
  cases a <;> simp

theorem metric_sum {d : ℝ} (hd : 0 < d) (hu : d ≤ 2) (h : metric d w ≤ 2*d*S)
    (hv : (v 0)^2 ≤ (3-d)*(3/2*|v 0|)) (hr : 3/2*|v 0| + tail v ≤ T) :
    ‖v+w‖^2 ≤ 3*(T+S) := by
  have hi : 0 < 3-d := by linarith
  have hm : d * (v 0+w 0)^2 ≤ 3*d*(3/2*|v 0|) + 3*(w 0)^2 := by
    apply le_of_mul_le_mul_left _ hi
    linarith only [sq_nonneg (d*(v 0) - (3-d)*(w 0)),
      mul_le_mul_of_nonneg_left hv hd.le]
  rw [norm_split,PiLp.add_apply]
  unfold metric at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [hm, h, mul_le_mul_of_nonneg_left (tail_add_le v w) hd.le,
    mul_le_mul_of_nonneg_left hr hd.le]

theorem Point.diff (hv : Point x v T) (hw : Point y w S) :
    ‖v-w‖^2 ≤ 2*(T+S) := by
  apply metric_norm (tilt_bounds (show (0:ℝ) ≤ 1 by norm_num)).1
    (tilt_bounds (show (0:ℝ) ≤ 1 by norm_num)).2
  exact metric_pair hv hw hv.basic.2.1 hw.basic.2.1

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {n k : ℕ} {c : Fin n → Shape} {B : Fin n → ℝ} {s : Fin n → Bool}

structure Flags (c : Fin n → Shape) (B : Fin n → ℝ) (s : Fin n → Bool) : Prop where
  pair : PairFlags c s
  anchor : Odd n → 0 < (Shape.live c).card →
    ∃ i, (c i).Active ∧ s i = true ∧ ∀ j, B j ≤ B i

theorem Flags.main (h : Flags c B s) (ho : Odd n) (hl : (Shape.live c).card = 1)
    {i : Fin n} (ha : (c i).Active) : s i = true := by
  obtain ⟨j,hj,hj',_⟩ := h.anchor ho (by omega)
  rw [card_le_one.mp hl.le i (Shape.mem_live.mpr ha) j (Shape.mem_live.mpr hj)]
  exact hj'

theorem Flags.three (h : Flags c B s) (hn : n = 3)
    (hl : (Shape.live c).card = 2) :
    ∃ i, (c i).Active ∧ s i = true ∧ ∀ j, B j ≤ B i :=
  h.anchor (by rw [hn]; decide) (by omega)

theorem inactive_sum_le_one (hp : (Shape.node n c).Pruned) (hf : PairFlags c s) :
    (∑ j ∈ (Shape.live c)ᶜ, bandSign (s j)) ≤ 1 := by
  by_cases ht : Together c
  · obtain ⟨i,hi⟩ := card_eq_one.mp ht.1
    obtain ⟨j,hj⟩ := card_eq_one.mp ht.2
    have hi' : c i = Shape.tip := Shape.mem_tips.mp (by rw [hi]; simp)
    have hj' : c j = Shape.tip.single := Shape.mem_ones.mp (by rw [hj]; simp)
    obtain ⟨hl,ho⟩ := hf i j hi' hj'
    rw [hp.inactive_kids, sum_union (Shape.disjoint_tips_ones c),hi,hj,
      sum_singleton,sum_singleton,hl,ho]
    simp
  have hle : (Shape.live c)ᶜ.card ≤ 1 := by
    rw [hp.inactive_kids, card_union_of_disjoint (Shape.disjoint_tips_ones c)]
    have h1 := hp.ones_le
    have h2 := hp.tips_le
    unfold Together at ht
    omega
  calc
    _ ≤ ∑ _j ∈ (Shape.live c)ᶜ, (1:ℝ) :=
      sum_le_sum fun j _ => (le_abs_self _).trans (abs_bandSign (s j)).le
    _ = ((Shape.live c)ᶜ.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hle

theorem active_positive (hp : (Shape.node n c).Pruned) (hf : PairFlags c s)
    (hcount : (∑ j, bandSign (s j)) = grandBit (Fintype.card (Fin n)))
    (ho : Odd n) (hl : 0 < (Shape.live c).card) :
    ∃ i, (c i).Active ∧ s i = true := by
  by_contra hx
  have hneg (i : Fin n) (hi : i ∈ Shape.live c) : bandSign (s i) = -1 := by
    cases h : s i
    · exact bandSign_false
    exact (hx ⟨i,Shape.mem_live.mp hi,h⟩).elim
  have hn : (∑ i ∈ Shape.live c, bandSign (s i)) = - ((Shape.live c).card : ℝ) := by
    rw [sum_congr rfl hneg]
    simp
  have hp' : 0 < ((Shape.live c).card : ℝ) := by exact_mod_cast hl
  rw [← sum_add_sum_compl (Shape.live c),hn,Fintype.card_fin,grandBit,ite_eq_left ho] at hcount
  linarith only [inactive_sum_le_one hp hf,hcount,hp']

theorem toFlags (hp : (Shape.node n c).Pruned)
    (hB0 : ∀ j, 0 ≤ B j) (hB : ∀ j, ¬(c j).Active → B j = 0)
    (hf : PairFlags c s)
    (hcount : (∑ j, bandSign (s j)) = grandBit (Fintype.card (Fin n)))
    (hu : Useful B s) : Flags c B s := by
  refine ⟨hf,?_⟩
  intro ho hl
  obtain ⟨i,hs,hb⟩ := hu (by simpa only [Fintype.card_fin] using ho)
  by_cases hi : (c i).Active
  · exact ⟨i,hi,hs,hb⟩
  obtain ⟨j,ha,hj⟩ := active_positive hp hf hcount ho hl
  exact ⟨j,ha,hj,fun l => (hb l).trans ((hB i hi).le.trans (hB0 j))⟩

theorem slots_one_of_main (hp : (Shape.node n c).Pruned) (ho : Odd n)
    (hl : (Shape.live c).card = 1) : (slots c).card = 1 := by
  by_cases ht : Together c
  · rw [slots,ite_eq_left ht,hl]
  have hc := hp.count
  have h1 := hp.tips_le
  have h2 := hp.ones_le
  unfold Together at ht
  rw [slots,ite_eq_right (show ¬Together c from ht), card_univ,Fintype.card_fin]
  rw [Nat.odd_iff] at ho
  omega

theorem fee_main (hp : (Shape.node n c).Pruned) (ho : Odd n)
    (hl : (Shape.live c).card = 1) : fee (slots c).card = 5 := by
  rw [slots_one_of_main hp ho hl,fee,ite_eq_left rfl]

theorem fee_branch (hp : (Shape.node n c).Pruned) (ho : Odd n)
    (hl : 2 ≤ (Shape.live c).card) : fee (slots c).card = 20 / 9 := by
  have hm : 2 ≤ (slots c).card := le_trans hl <|
    card_le_card fun _ hi => live_slot (Shape.mem_live.mp hi)
  have hodd : Odd (slots c).card := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using
      (slots_card_odd hp).mpr (by simpa only [Fintype.card_fin] using ho)
  rw [fee,ite_eq_right (by omega : (slots c).card ≠ 1),ite_eq_left hodd]

theorem fee_even (hp : (Shape.node n c).Pruned) (he : Even n) :
    fee (slots c).card = 10 / 3 := by
  have h : ¬Odd (slots c).card := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using
      mt (slots_card_odd hp).mp (by simpa only [Fintype.card_fin] using Nat.not_odd_iff_even.mpr he)
  have hne : (slots c).card ≠ 1 := fun hh => h (hh.symm ▸ odd_one)
  rw [fee,ite_eq_right hne,ite_eq_right h]

section
variable {I : Type*} [Fintype I] {m : I → ℕ} {a : ∀ i, Fin (m i) → Shape}
  {B : ∀ i, Fin (m i) → ℝ} {w : ∀ i, Fin (m i) → Jet.Vec (k+1)}
  {T : ∀ i, Fin (m i) → ℝ} {χ : ℝ} {ω : I → ℝ}

theorem lift_signed_row (hp : ∀ i, (Shape.node (m i) (a i)).Pruned)
    (hpt : ∀ i j, Point (B i j) (w i j) (T i j))
    (hzero : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0)
    (h : ∃ (s : ∀ i, ↥(slots (a i)) → Bool) (t : I → Bool),
      SignedRow (fun i j => B i j.val) (fun i j => w i j.val) (fun i j => T i j.val)
        χ ω s t) :
    ∃ s t, SignedRow B w T χ ω s t ∧ ∀ i, Flags (a i) (B i) (s i) := by
  obtain ⟨s,t,hr⟩ := h
  have hb i j := (hpt i j).basic.1
  have hz := SignedRow.restore_slots (B := B) (w := w) (T := T) hr hp hb hzero
  refine ⟨_,_,hz,?_⟩
  exact fun i => toFlags (hp i) (hb i) (fun j ha => (hzero i j ha).1)
    (restore_pair (hp i) (s i)) (hz.count i) (hz.anchor i)

end
end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {k n : ℕ}

def mirrorCap (m : ℕ) : ℝ :=
  if m = 1 then 18 else if Odd m then 16 / 3 else 10

theorem mirrorCap_pos (m : ℕ) : 0 < mirrorCap m := by
  unfold mirrorCap
  split_ifs <;> norm_num

theorem mirrorCap_main {c : Fin n → Shape} (hp : (Shape.node n c).Pruned)
    (ho : Odd n) (hl : (Shape.live c).card = 1) : mirrorCap (slots c).card = 18 := by
  rw [slots_one_of_main hp ho hl, mirrorCap, ite_eq_left rfl]

theorem mirrorCap_branch {c : Fin n → Shape} (hp : (Shape.node n c).Pruned)
    (ho : Odd n) (hl : 2 ≤ (Shape.live c).card) : mirrorCap (slots c).card = 16 / 3 := by
  have hm : 2 ≤ (slots c).card := le_trans hl <|
    card_le_card fun _ hi => live_slot (Shape.mem_live.mp hi)
  have hodd : Odd (slots c).card := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using
      (slots_card_odd hp).mpr (by simpa only [Fintype.card_fin] using ho)
  rw [mirrorCap,ite_eq_right (by omega : (slots c).card ≠ 1),ite_eq_left hodd]

theorem mirrorCap_even {c : Fin n → Shape} (hp : (Shape.node n c).Pruned)
    (he : Even n) : mirrorCap (slots c).card = 10 := by
  have h : ¬Odd (slots c).card := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using
      mt (slots_card_odd hp).mp (by simpa only [Fintype.card_fin] using Nat.not_odd_iff_even.mpr he)
  have hne : (slots c).card ≠ 1 := fun hh => h (hh.symm ▸ odd_one)
  rw [mirrorCap,ite_eq_right hne,ite_eq_right h]

structure MirrorRow (c : Fin n → Shape) (B : Fin n → ℝ)
    (w : Fin n → Jet.Vec (k+1)) (T : Fin n → ℝ) (s : Fin n → Bool) : Prop where
  count : (∑ j, bandSign (s j)) = grandBit (Fintype.card (Fin n))
  anchor : Useful B s
  flags : Flags c B s
  near : (∑ j, bandSign (s j) * B j) ∈
    Set.Icc (grandBit (Fintype.card (Fin n)) - 1) (grandBit (Fintype.card (Fin n)))
  energy : (mirrorCap (slots c).card + Fund.rate * Fund.q^2) *
    ‖∑ j, bandSign (s j) • w j‖^2 ≤ Fund.rate * ∑ j, T j

section
variable {J : Type*} [Fintype J] {B : J → ℝ} {w : J → Jet.Vec (k+1)} {T : J → ℝ}

theorem Group.mirror (p : Group B w T) :
    ∃ s, (∑ j, bandSign (s j)) = grandBit (Fintype.card J) ∧ Useful B s ∧
      (∑ j, bandSign (s j) * B j) ∈
        Set.Icc (grandBit (Fintype.card J)-1) (grandBit (Fintype.card J)) ∧
      (mirrorCap (Fintype.card J) + Fund.rate * Fund.q^2) *
        ‖∑ j, bandSign (s j) • w j‖^2 ≤ Fund.rate * ∑ j, T j := by
  refine ⟨p.flags false true,p.count _ _,p.anchor _ _,?_,?_⟩
  · by_cases ho : Odd (Fintype.card J)
    · have hv := p.value false true
      rw [p.turn_odd _ _ ho,bandSign_true,bandSign_false,one_mul,one_mul,neg_one_mul] at hv
      rw [hv,Set.mem_Icc,grandBit,ite_eq_left ho]
      constructor <;> linarith only [p.bound ho,p.range.2,p.span.1]
    have h := p.inside false true
    simpa only [grandBit,ite_eq_right ho,mul_zero] using h
  have hv := congrArg (fun x => ‖x‖^2) (p.vector false true)
  simp only [norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul,bandSign_true,one_smul] at hv
  have hS : 0 ≤ p.S := by linarith only [p.folded,sq_nonneg ‖p.u‖]
  rw [hv,← p.cost]
  unfold mirrorCap
  by_cases hn : Fintype.card J = 1
  · rw [ite_eq_left hn,(p.small hn.le).2,smul_zero,add_zero]
    have hu := p.point.norm_le
    norm_num [Fund.rate,Fund.q]
    linarith only [hu,hS,p.point.nn]
  rw [ite_eq_right hn]
  by_cases ho : Odd (Fintype.card J)
  · rw [ite_eq_left ho]
    have hu := p.uniform false
    rw [bandSign_false,neg_one_smul] at hu
    norm_num [Fund.rate,Fund.q]
    linarith only [hu,hS,p.point.nn]
  obtain ⟨_,hr,hR⟩ := p.even_zero ho
  rw [ite_eq_right ho,hr,hR,zero_add,zero_add,norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul]
  norm_num [Fund.rate,Fund.q]
  linarith only [p.folded,hS]

end

section
variable {c : Fin n → Shape} {B : Fin n → ℝ} {w : Fin n → Jet.Vec (k+1)} {T : Fin n → ℝ}

theorem mirror_slots (hp : (Shape.node n c).Pruned)
    (hpt : ∀ j, Point (B j) (w j) (T j))
    (hz : ∀ j, ¬(c j).Active → B j = 0 ∧ w j = 0 ∧ T j = 0)
    (p : Group (fun j : ↥(slots c) => B j.val) (fun j => w j.val) (fun j => T j.val)) :
    ∃ s, MirrorRow c B w T s := by
  obtain ⟨s,hc,hu,hv,he⟩ := p.mirror
  have hB j hj := (hz j hj).1
  have hw j hj := (hz j hj).2.1
  have hT j hj := (hz j hj).2.2
  have hb j := (hpt j).basic.1
  have h1 := (slots_restore_count hp s).trans (hc.trans (slots_bit hp))
  have h2 := restore_useful hp hb hB hu
  refine ⟨_,h1,h2,toFlags hp hb hB (restore_pair hp s) h1 h2,?_,?_⟩
  · rw [restore_value s hB,← slots_bit hp]
    exact hv
  rw [restore_vector s hw,slots_sum T hT]
  rw [Fintype.card_coe] at he
  exact he

theorem ordered_pair {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 2) (f : α → ℝ) :
    ∃ i j, i ≠ j ∧ S = {i,j} ∧ f j ≤ f i := by
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp h
  rcases le_total (f j) (f i) with he|he
  · exact ⟨i,j,hne,rfl,he⟩
  exact ⟨j,i,hne.symm,pair_comm _ _,he⟩

theorem mirror_pair (hp : (Shape.node n c).Pruned)
    (hn : n = 3) (hl : (Shape.live c).card = 2)
    (hpt : ∀ j, Point (B j) (w j) (T j))
    (hz : ∀ j, ¬(c j).Active → B j = 0 ∧ w j = 0 ∧ T j = 0) :
    ∃ s, MirrorRow c B w T s ∧ ∀ j, ¬(c j).Active → s j = true := by
  obtain ⟨i,j,hne,hs,hle⟩ := ordered_pair hl B
  let s : Fin n → Bool := fun a => decide (a ≠ j)
  have ha : (c i).Active := Shape.mem_live.mp (by rw [hs]; simp)
  have hb : (c j).Active := Shape.mem_live.mp (by rw [hs]; simp)
  have hi : s i = true := decide_eq_true hne
  have hj : s j = false := by simp [s]
  have hbit : grandBit (Fintype.card (Fin n)) = 1 := by rw [Fintype.card_fin,hn]; norm_num [grandBit]
  have hcount : (∑ l, bandSign (s l)) = grandBit (Fintype.card (Fin n)) := by
    have hh : (∑ l ∈ univ.erase j, bandSign (s l)) = ∑ _l ∈ univ.erase j, (1:ℝ) := by
      exact sum_congr rfl fun l hl => by rw [show s l = true from decide_eq_true (mem_erase.mp hl).1,bandSign_true]
    rw [← sum_erase_add _ _ (mem_univ j),hh,hj,hbit]
    simp [hn]
    norm_num
  have hm (l : Fin n) : B l ≤ B i := by
    by_cases ht : (c l).Active
    · have hh := Shape.mem_live.mpr ht
      rw [hs,mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact le_rfl
      exact hle
    rw [(hz l ht).1]
    exact (hpt i).basic.1
  have hu : Useful B s := fun _ => ⟨i,hi,hm⟩
  have hf : Flags c B s := by
    refine ⟨?_,fun _ _ => ⟨i,ha,hi,hm⟩⟩
    intro l m hl' hm'
    obtain ⟨h1,h2⟩ := together_of_pair hp hl' hm'
    have := hp.count
    omega
  have hsum {E : Type} [AddCommGroup E] (f : Fin n → E)
      (hf : ∀ l, ¬(c l).Active → f l = 0) : ∑ l, f l = f i + f j := by
    rw [← sum_subset (subset_univ (Shape.live c)) (fun l _ hl' => hf l (mt Shape.mem_live.mpr hl')),
      hs,sum_pair hne]
  have hT := hsum T (fun l h => (hz l h).2.2)
  refine ⟨s,⟨hcount,hu,hf,?_,?_⟩,?_⟩
  · rw [hsum (fun l => bandSign (s l) * B l) (fun l h => by rw [(hz l h).1,mul_zero]),
      hi,hj,bandSign_true,bandSign_false,hbit,Set.mem_Icc]
    constructor <;> linarith only [hle,(hpt i).basic.2.1,(hpt j).basic.1]
  · rw [hsum (fun l => bandSign (s l) • w l) (fun l h => by rw [(hz l h).2.1,smul_zero]),
      hi,hj,bandSign_true,bandSign_false,one_smul,neg_one_smul,← sub_eq_add_neg,hT,
      mirrorCap_branch hp (by rw [hn]; decide) hl.ge]
    norm_num [Fund.rate,Fund.q]
    linarith only [(hpt i).diff (hpt j),(hpt i).nn,(hpt j).nn]
  intro l h
  exact decide_eq_true (fun he => h (he.symm ▸ hb))

end
end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
variable {k : ℕ} {J : Type*} [Fintype J] {B : J → ℝ}
    {w : J → Jet.Vec (k+1)} {T : J → ℝ}

theorem metric_pair_sum (d : ℝ) (v w : Jet.Vec (k+1)) :
    metric d (v+w) + metric d (v-w) = 2*metric d v + 2*metric d w := by
  have ht : tail (v+w) + tail (v-w) = 2*tail v + 2*tail w := by
    unfold tail
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [PiLp.add_apply, PiLp.sub_apply]
    ring
  unfold metric
  rw [PiLp.add_apply, PiLp.sub_apply]
  linarith only [congrArg (fun a : ℝ => d*a) ht]

theorem metric_select (d : ℝ) (v w : Jet.Vec (k+1)) :
    ∃ a : Bool, metric d (bandSign a • v + w) ≤ metric d v + metric d w := by
  by_cases h : metric d (w+v) ≤ metric d v + metric d w
  · exact ⟨true, by simpa [add_comm w v] using h⟩
  · refine ⟨false, ?_⟩
    rw [bandSign_false,neg_one_smul,add_comm,← sub_eq_add_neg]
    linarith only [h, metric_pair_sum d w v]

omit [Fintype J] in
theorem choose_metric (d : ℝ) (w : J → Jet.Vec (k+1)) (s : Finset J) :
    ∃ ε : J → Bool, metric d (∑ j ∈ s, bandSign (ε j) • w j) ≤
      ∑ j ∈ s, metric d (w j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => true, by simp [metric, tail]⟩
  | @insert i s hi ih =>
    obtain ⟨ε,h⟩ := ih
    obtain ⟨a,ha⟩ := metric_select d (w i) (∑ j ∈ s, bandSign (ε j) • w j)
    refine ⟨Function.update ε i a,?_⟩
    rw [sum_insert hi,sum_insert hi,Function.update_self]
    have he : (∑ j ∈ s, bandSign (Function.update ε i a j) • w j) =
        ∑ j ∈ s, bandSign (ε j) • w j := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [he]
    exact ha.trans (add_le_add le_rfl h)

theorem choose_metric_pos (d : ℝ) (w : J → Jet.Vec (k+1)) (B : J → ℝ) :
    ∃ ε : J → Bool, 0 ≤ (∑ j, bandSign (ε j)*B j) ∧
    metric d (∑ j, bandSign (ε j) • w j) ≤ ∑ j, metric d (w j) := by
  obtain ⟨ε,h⟩ := choose_metric d w univ
  by_cases he : 0 ≤ ∑ j, bandSign (ε j)*B j
  · exact ⟨ε,he,h⟩
  refine ⟨fun i => !ε i, ?_,?_⟩
  · simp only [bandSign_not,neg_mul,sum_neg_distrib]
    exact neg_nonneg.mpr (le_of_not_ge he)
  · simp only [bandSign_not,neg_smul,sum_neg_distrib]
    rw [← neg_one_smul ℝ, ← bandSign_false, metric_sign]
    exact h

theorem point_zero : Point 0 (0 : Jet.Vec (k+1)) 0 := by
  exact ⟨⟨0, Or.inl ⟨rfl, by simp, by simp⟩, by simp⟩, by simp⟩

theorem rep_point (p : GrandOrder B) (h : ∀ j, Point (B j) (w j) (T j)) :
    Point (p.rep B) (p.rep w) (p.rep T) := by
  unfold GrandOrder.rep
  cases p.last with
  | some i => exact h i
  | none => exact point_zero

def limit (p : GrandOrder B) := p.last.elim 1 B

theorem limit_ge (p : GrandOrder B) (i : J) : B i ≤ limit p := by
  unfold limit
  cases hl : p.last with
  | some j => exact p.largest hl i
  | none => exact (p.hB i).2

theorem limit_nonneg (p : GrandOrder B) : 0 ≤ limit p := by
  unfold limit
  cases p.last with
  | some j => exact (p.hB j).1
  | none => exact zero_le_one

theorem folded_signs (p : GrandOrder B) (h : ∀ j, Point (B j) (w j) (T j)) :
    ∃ ε : Fin p.k → Bool, 0 ≤ (∑ i, bandSign (ε i)*p.gap i) ∧
      metric (tilt (limit p)) (∑ i, bandSign (ε i) • p.diff w i) ≤
        2 * tilt (limit p) * ((∑ j, T j) - p.rep T) := by
  obtain ⟨ε,h₁,h₂⟩ := choose_metric_pos (tilt (limit p)) (p.diff w) p.gap
  refine ⟨ε,h₁,h₂.trans ?_⟩
  rw [p.total T, add_sub_cancel_right, mul_sum]
  apply sum_le_sum
  intro i _
  exact metric_pair (h (p.hi i)) (h (p.lo i)) (limit_ge p _) (limit_ge p _)

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {k : ℕ} {J : Type*} [Fintype J] {B : J → ℝ}
    {w : J → Jet.Vec (k+1)} {T : J → ℝ}

theorem recover_max (p : GrandOrder B) (ε : Fin p.k → Bool) (b : Bool) :
    Useful B (p.recover ε b) := by
  intro ho
  have hsome := p.odd.mpr ho
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨j,?_,p.largest hj⟩
  rw [GrandOrder.recover,p.turn_odd ε b ho, p.lift_last _ _ hj]
  simp

theorem small_group (p : GrandOrder B) (ε : Fin p.k → Bool)
    (w : J → Jet.Vec (k+1)) (hc : Fintype.card J ≤ 1) :
    (∑ j, bandSign (ε j)*p.gap j) = 0 ∧ (∑ j, bandSign (ε j) • p.diff w j) = 0 := by
  have hk : p.k = 0 := by have := p.count; omega
  have : IsEmpty (Fin p.k) := ⟨fun i => by have := i.isLt; omega⟩
  simp

theorem mk_group (B : J → ℝ) (w : J → Jet.Vec (k+1)) (T : J → ℝ)
    (h : ∀ j, Point (B j) (w j) (T j)) :
    Nonempty (Group B w T) := by
  have hb (j : J) : 0 ≤ B j ∧ B j ≤ 1 := ⟨(h j).basic.1,(h j).basic.2.1⟩
  let p := Classical.choice (GrandOrder.exists_order B hb)
  have hd := tilt_bounds (limit_nonneg p)
  obtain ⟨ε,h₁,h₂⟩ := folded_signs p h
  have hm := rep_point p h
  let f := fun (a : Bool) (j : Fin p.k) => a == ε j
  refine ⟨⟨p.rep B,p.rep w,p.rep T,∑ i, bandSign (ε i)*p.gap i,
    ∑ i, bandSign (ε i) • p.diff w i,(∑ j, T j)-p.rep T,
    hm,p.rep_bound,⟨h₁,?_⟩,?_,by ring,metric_norm hd.1 hd.2 h₂,small_group p ε w,?_,?_,
    (fun a b => p.recover (f a) b),(fun a b => p.turn (f a) b),
    (fun a b => p.recover_count (f a) b), (fun a b => p.turn_odd (f a) b),
    (fun a b => recover_max p (f a) b), (fun a b => p.recover_interval (f a) b),?_,?_⟩⟩
  · exact (le_abs_self _).trans ((p.sum_gap_abs ε).trans p.gap_sum_le_one)
  · exact fun ho => (le_abs_self _).trans ((p.sum_gap_abs ε).trans (p.gap_sum_le_rep ho))
  · intro he
    exact ⟨p.rep_zero B he,p.rep_zero w he,p.rep_zero T he⟩
  · intro a
    have hz : limit p = p.rep B ∨ p.rep w = 0 := by
      unfold limit GrandOrder.rep
      cases p.last <;> simp
    apply metric_sum hd.1 hd.2 _ (tilt_head hm hz) hm.pay
    rwa [metric_sign]
  · intro a b
    rw [p.turn_value]
    exact congrArg (_ + ·) (GrandJoint.sign_flip_real a ε p.gap)
  · intro a b
    rw [p.turn_sum,smul_sum]
    simp only [f,bandSign_mul,mul_smul]

def group (B : J → ℝ) (w : J → Jet.Vec (k+1)) (T : J → ℝ)
    (h : ∀ j, Point (B j) (w j) (T j)) : Group B w T :=
  Classical.choice (mk_group B w T h)

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {n k : ℕ}

def TrivialPlus {l : ℕ} (c : Fin l → Shape) (s : Fin l → Bool) : Prop :=
  l = 3 → (Shape.live c).card = 2 → ∀ j, ¬(c j).Active → s j = true

theorem choose_mirror {c : Fin n → Shape} {B : Fin n → ℝ}
    {w : Fin n → Jet.Vec (k+1)} {T : Fin n → ℝ}
    (hp : (Shape.node n c).Pruned)
    (hpt : ∀ j, Point (B j) (w j) (T j))
    (hz : ∀ j, ¬(c j).Active → B j = 0 ∧ w j = 0 ∧ T j = 0) :
    ∃ s, MirrorRow c B w T s ∧ TrivialPlus c s := by
  by_cases h : n = 3 ∧ (Shape.live c).card = 2
  · obtain ⟨s,hs,ht⟩ := mirror_pair hp h.1 h.2 hpt hz
    exact ⟨s,hs,fun _ _ => ht⟩
  let p := group (fun j : ↥(slots c) => B j.val) (fun j => w j.val) (fun j => T j.val)
    (fun j => hpt j.val)
  obtain ⟨s,hs⟩ := mirror_slots hp hpt hz p
  exact ⟨s,hs, fun hn hl => (h ⟨hn,hl⟩).elim⟩

def mirrorTurns (u i : Fin n) := decide (i ≠ u ∨ n = 1)

theorem mirror_turn_other {u i : Fin n} (h : i ≠ u) :
    mirrorTurns u i = true := decide_eq_true (Or.inl h)

theorem mirror_turn_main (u : Fin n) :
    mirrorTurns u u = decide (n = 1) := by simp [mirrorTurns]

variable {m : Fin n → ℕ} {a : ∀ i, Fin (m i) → Shape}

private theorem mirror_erase {c : Fin n → Shape} (u : Fin n)
    (hp : (Shape.node n c).Pruned) (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (c i).Active ↔ i = u) :
    (∑ i ∈ univ.erase u, (c i).arity) = if n = 1 then 0 else 1 := by
  have hl : Shape.live c = {u} := by
    ext i
    rw [Shape.mem_live,mem_singleton,hu]
  have h1 := hp.count
  have h2 := hp.tips_le
  have h3 := hp.ones_le
  rw [hl,card_singleton] at h1
  have hc : (Shape.ones c).card = if n = 1 then 0 else 1 := by split <;> omega
  have he : (univ.erase u).filter (fun i => c i = Shape.tip.single) = Shape.ones c := by
    ext i
    rw [mem_filter,Shape.mem_ones,mem_erase]
    exact ⟨And.right,fun hi => ⟨⟨fun h => Shape.single_tip_not_active (hi ▸ (hu i).mpr h),
      mem_univ _⟩,hi⟩⟩
  calc
    _ = ∑ i ∈ univ.erase u, if c i = Shape.tip.single then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro i hi
      have hai := mt (hu i).mp (mem_erase.mp hi).1
      rcases (hp.child i).inactive hai with hi|hi
      · rw [hi,ite_eq_right Shape.tip_ne_one]
        rfl
      rw [hi,ite_eq_left rfl]
      rfl
    _ = _ := by rw [← sum_filter,he]; simp [hc]

private theorem mirror_sums (u : Fin n)
    (hp : (Shape.node n fun i => Shape.node (m i) (a i)).Pruned)
    (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u) :
    (∑ i, Fintype.card (Fin (m i))) = (if n = 1 then 0 else 1) + m u ∧
    (∑ i, bandSign (mirrorTurns u i) * grandBit (Fintype.card (Fin (m i)))) =
      (if n = 1 then (0:ℝ) else 1) + bandSign (mirrorTurns u u) * grandBit (m u) := by
  have he : (∑ i ∈ univ.erase u, m i) = if n = 1 then 0 else 1 := by
    simpa only [Shape.arity_node] using mirror_erase u hp hn hu
  have h : (∑ i ∈ univ.erase u, bandSign (mirrorTurns u i) * grandBit (m i)) =
      ∑ i ∈ univ.erase u, (m i : ℝ) := by
    apply sum_congr rfl
    intro i hi
    have hne := (mem_erase.mp hi).1
    rw [mirror_turn_other hne,bandSign_true,one_mul]
    have hc : m i = 0 ∨ m i = 1 := by
      rcases (hp.child i).inactive (mt (hu i).mp hne) with h|h
      · exact .inl (congrArg Shape.arity h)
      exact .inr (congrArg Shape.arity h)
    rcases hc with hc|hc <;> norm_num [hc,grandBit]
  simp only [Fintype.card_fin]
  constructor
  · rw [← sum_erase_add _ _ (mem_univ u),he]
  rw [← sum_erase_add _ _ (mem_univ u),h,← Nat.cast_sum,he]
  split <;> simp

theorem mirror_parity (u : Fin n)
    (hp : (Shape.node n fun i => Shape.node (m i) (a i)).Pruned)
    (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u) :
    (∑ i, bandSign (mirrorTurns u i) * grandBit (Fintype.card (Fin (m i)))) =
      grandBit (∑ i, Fintype.card (Fin (m i))) := by
  obtain ⟨hd,hb⟩ := mirror_sums u hp hn hu
  rw [hb,hd,mirror_turn_main]
  by_cases he : n = 1
  · simp [he]
  rw [ite_eq_right he,ite_eq_right he,decide_eq_false he,bandSign_false,add_comm 1 (m u)]
  unfold grandBit
  by_cases ho : Odd (m u) <;> simp [ho,Nat.odd_add_one]

theorem mirror_outer (u : Fin n)
    (hp : (Shape.node n fun i => Shape.node (m i) (a i)).Pruned)
    (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u) (D : Fin n → ℝ)
    (hD : D u ∈ Set.Icc (grandBit (Fintype.card (Fin (m u))) - 1)
      (grandBit (Fintype.card (Fin (m u)))))
    (hz : ∀ i, i ≠ u → D i = 0) :
    (∑ i, bandSign (mirrorTurns u i) * D i) ∈
      Set.Icc (grandBit (∑ i, Fintype.card (Fin (m i))) - 1)
        (2 * grandBit (∑ i, Fintype.card (Fin (m i)))) := by
  have hc := mirror_parity u hp hn hu
  rw [(mirror_sums u hp hn hu).2] at hc
  rw [← hc,sum_eq_single u,Set.mem_Icc, mirror_turn_main]
  rw [Fintype.card_fin,Set.mem_Icc] at hD
  · by_cases he : n = 1
    · simp only [ite_eq_left he,decide_eq_true he,bandSign_true,one_mul,zero_add]
      exact ⟨hD.1,hD.2.trans (by unfold grandBit; split <;> norm_num)⟩
    simp only [ite_eq_right he,decide_eq_false he,bandSign_false,neg_one_mul]
    have hle : grandBit (m u) ≤ 1 := by unfold grandBit; split <;> norm_num
    constructor <;> linarith only [hD.1,hD.2,hle]
  · intro i _ hi
    rw [hz i hi,mul_zero]
  simp

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
open Chart GlobalTree

variable {n : ℕ}

def limbs (x : Stage) : Fin x.n → Shape := fun i => (x.kid i).shape

def nodes (x : Fin n → Stage) : Fin n → Shape := fun i => (x i).shape

def Before (_x : Stage) : Prop := True

structure Permit (x : Stage) (s : Fin x.n → Bool) (ω : ℝ) : Prop where
  flags : Flags (limbs x) (fun j => (x.kid j).entry.b Jet.q) s
  even : Even x.n → 5/2 ≤ ω
  odd : Odd x.n → 20/9 ≤ ω
  single : Odd x.n → (Shape.live (limbs x)).card ≤ 1 → 27/10 ≤ ω

theorem Permit.nonneg {x : Stage} {s : Fin x.n → Bool} {ω : ℝ} (h : Permit x s ω) :
    0 ≤ ω := by
  rcases Nat.even_or_odd x.n with he|ho
  · linarith only [h.even he]
  · linarith only [h.odd ho]

structure RuleData (x : Fin n → Stage) (s : Grands x Bool) (t : Fin n → Bool)
    (χ : ℝ) (ω : Fin n → ℝ) : Prop where
  basic : 1 ≤ χ
  mirror : (n = 1 ∨ n = 3) → (Shape.live (nodes x)).card = 1 →
    3 ≤ χ ∧ (∀ i, t i = decide (¬(x i).shape.Active ∨ n = 1)) ∧
      (∀ i, (x i).raw (s i) Jet.q ≤ 1) ∧ ∀ i, TrivialPlus (limbs (x i)) (s i)
  one : n = 3 → (Shape.high (nodes x)).card = 1 → 67/50 ≤ χ
  both : n = 3 → (Shape.live (nodes x)).card = 2 → (Shape.high (nodes x)).card = 3 →
    ∀ i, t i = decide (x i).shape.Active
  pair : n = 3 → (Shape.live (nodes x)).card = 2 → (Shape.high (nodes x)).card = 2 →
    6/5 ≤ χ
  active : n = 3 → (Shape.live (nodes x)).card = 2 → (Shape.high (nodes x)).card = 2 →
    (Shape.ones (nodes x)).card = 1 →
    2 ≤ χ ∧ ∀ i, Even (x i).n → 10/3 ≤ ω i ∧
      ((Shape.live (limbs (x i))).card = 1 → 5 ≤ ω i)

def Rule (r : Frame n) : Prop := RuleData r.x r.s r.t r.χ r.ω

def managed (request : Request) : Plan :=
  ⟨Before,Permit,fun {_} => Rule,request⟩

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

variable {n : ℕ} {c : Fin n → Shape}

theorem trio_place (hn : n = 3) (l : Fin 3) (i : Fin n) :
    ∃ e : Fin 3 ≃ Fin n, e l = i := by
  let f : Fin 3 ≃ Fin n := finCongr hn.symm
  exact ⟨f.trans (Equiv.swap (f l) i), Equiv.swap_apply_left _ _⟩

theorem trio_place₂ (hn : n = 3) (i j : Fin n) (hne : i ≠ j) :
    ∃ e : Fin 3 ≃ Fin n, e 1 = i ∧ e 2 = j := by
  obtain ⟨f,hf⟩ := trio_place hn 1 i
  refine ⟨f.trans (Equiv.swap (f 2) j),?_,Equiv.swap_apply_left _ _⟩
  have h : f 1 ≠ f 2 := f.injective.ne (by decide)
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h (hf ▸ hne)]
  exact hf

theorem trio_missing (hn : n = 3) {S : Finset (Fin n)} (h : S.card = 2) :
    ∃ i, ∀ j, j ∈ S ↔ j ≠ i := by
  have hc : Sᶜ.card = 1 := by simp [card_compl, hn, h]
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  refine ⟨i,fun j => ?_⟩
  rw [← not_not (a := j ∈ S),← mem_compl,hi,mem_singleton]

theorem trio_one (_hp : (Shape.node n c).Pruned) (hn : n = 3)
    (hh : (Shape.high c).card = 1) :
    ∃ e : Fin 3 ≃ Fin n, Odd (c (e 0)).arity ∧ ¬Odd (c (e 1)).arity ∧ ¬Odd (c (e 2)).arity := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hh
  obtain ⟨e,rfl⟩ := trio_place hn 0 i
  refine ⟨e, ?_⟩
  simp [← Shape.mem_high,hi,e.injective.eq_iff]

theorem trio_both (_hp : (Shape.node n c).Pruned) (hn : n = 3)
    (hl : (Shape.live c).card = 2) (hh : (Shape.high c).card = 3) :
    ∃ e : Fin 3 ≃ Fin n, Odd (c (e 0)).arity ∧ Odd (c (e 1)).arity ∧
      Odd (c (e 2)).arity ∧ (c (e 0)).Active ∧ (c (e 1)).Active ∧ ¬(c (e 2)).Active := by
  have ha : Shape.high c = univ := eq_univ_of_card _ (by simpa only [Fintype.card_fin,hn] using hh)
  obtain ⟨i,hi⟩ := trio_missing hn hl
  obtain ⟨e,rfl⟩ := trio_place hn 2 i
  refine ⟨e, ?_⟩
  simp [← Shape.mem_high,← Shape.mem_live,ha,hi,e.injective.eq_iff]

theorem trio_pair (hp : (Shape.node n c).Pruned) (hn : n = 3)
    (hl : (Shape.live c).card = 2) (hh : (Shape.high c).card = 2)
    (ho : (Shape.ones c).card ≠ 1) :
    ∃ e : Fin 3 ≃ Fin n, Odd (c (e 0)).arity ∧ Odd (c (e 1)).arity ∧
      ¬Odd (c (e 2)).arity ∧ ¬(c (e 2)).Active := by
  have h0 := hp.count
  have ht : (Shape.tips c).card = 1 := by omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Shape.tips c).card by omega)
  have hj' := Shape.mem_tips.mp hj
  obtain ⟨i,hi⟩ := trio_missing hn hh
  have he : j = i := not_not.mp (mt (hi j).mpr (by simp [hj',Shape.tip]))
  subst i
  obtain ⟨e,rfl⟩ := trio_place hn 2 j
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact Shape.mem_high.mp ((hi _).mpr (e.injective.ne (by decide)))
  · exact Shape.mem_high.mp ((hi _).mpr (e.injective.ne (by decide)))
  · simp [hj',Shape.tip]
  simp [hj']

theorem trio_active (_hp : (Shape.node n c).Pruned) (hn : n = 3)
    (_hl : (Shape.live c).card = 2) (hh : (Shape.high c).card = 2)
    (ho : (Shape.ones c).card = 1) :
    ∃ e : Fin 3 ≃ Fin n, Odd (c (e 0)).arity ∧ Odd (c (e 1)).arity ∧
      ¬Odd (c (e 2)).arity ∧ ¬(c (e 1)).Active := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Shape.ones c).card by omega)
  have hj' := Shape.mem_ones.mp hj
  obtain ⟨i,hi⟩ := trio_missing hn hh
  have hne : j ≠ i := (hi j).mp (by simp [hj',Shape.single])
  obtain ⟨e,rfl,rfl⟩ := trio_place₂ hn j i hne
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact Shape.mem_high.mp ((hi _).mpr (e.injective.ne (by decide)))
  · exact Shape.mem_high.mp ((hi _).mpr (e.injective.ne (by decide)))
  · exact mt Shape.mem_high.mpr (fun h => (hi _).mp h rfl)
  simp [hj']

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
variable {k : ℕ} {J : Type*} [Fintype J] {B : J → ℝ}
    {w : J → Jet.Vec (k+1)} {T : J → ℝ}

theorem group_energy (p : Group B w T) (a b : Bool) :
    fee (Fintype.card J) * ‖∑ j, bandSign (p.flags a b j) • w j‖^2 ≤
      (20/3)*(∑ j, T j) := by
  have hn : 0 ≤ p.S := by linarith only [p.folded,sq_nonneg ‖p.u‖]
  have hv := congrArg (fun v : Jet.Vec (k+1) => ‖v‖^2) (p.vector a b)
  rw [norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul] at hv
  rw [hv,← p.cost,fee]
  by_cases h : Fintype.card J = 1
  · rw [ite_eq_left h,(p.small h.le).2,smul_zero,add_zero,norm_smul,
      Real.norm_eq_abs,abs_bandSign,one_mul]
    linarith only [hn,p.point.norm_le]
  rw [ite_eq_right h]
  by_cases h₁ : Odd (Fintype.card J)
  · rw [ite_eq_left h₁]
    have he : ‖bandSign b • p.r + bandSign a • p.u‖ =
        ‖p.r + bandSign (b == a) • p.u‖ := by
      cases b
      · rw [← norm_neg (p.r + bandSign (false == a) • p.u)]
        rw [bandSign_mul,bandSign_false,neg_one_smul,neg_add,neg_one_mul,neg_smul,neg_neg]
      · simp
    rw [he]
    linarith only [p.uniform (b == a)]
  · obtain ⟨_,hr,hR⟩ := p.even_zero h₁
    rw [ite_eq_right h₁,hr,hR,smul_zero,zero_add,zero_add,norm_smul,
      Real.norm_eq_abs,abs_bandSign,one_mul]
    linarith only [p.folded]

theorem rep_groups_energy (p : GrandOrder B) (h : ∀ i, Point (B i) (w i) (T i)) :
    ‖p.rep w‖^2 + (∑ i, ‖p.diff w i‖^2) ≤ 2*∑ j, T j := by
  have hp : ‖p.rep w‖^2 ≤ 2*p.rep T := by
    linarith only [(rep_point p h).norm_le, (rep_point p h).nn]
  rw [p.total T,mul_add,mul_sum,add_comm]
  exact add_le_add (sum_le_sum fun i _ => (h (p.hi i)).diff (h (p.lo i))) hp

theorem choose_band_extra {I : Type*} [Fintype I] (p : GrandOrder B)
    (w : J → Jet.Vec (k+1)) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (u : I → Jet.Vec (k+1)) (l : ℝ) (hl : l ≤ 0) (hr : 0 ≤ l+2) :
    ∃ (b : Fin p.k → Bool) (a : I → Bool),
    (∑ j, bandSign (b j) * p.gap j) + (∑ i, bandSign (a i) * g i) ∈ Set.Icc l (l+2) ∧
    ‖p.rep w + ((∑ j, bandSign (b j) • p.diff w j) + ∑ i, bandSign (a i) • u i)‖^2 ≤
      2*‖p.rep w‖^2 + 2*((∑ j, ‖p.diff w j‖^2) + ∑ i, ‖u i‖^2) := by
  let v : Fin p.k ⊕ I → ℝ := Sum.elim p.gap g
  let y : Fin p.k ⊕ I → Jet.Vec (k+1) := Sum.elim (p.diff w) u
  have hv (j : Fin p.k ⊕ I) : 0 ≤ v j ∧ v j ≤ 1 := by
    cases j with
    | inl j => exact p.gap_bound j
    | inr i => exact hg i
  obtain ⟨a,h₁,h₂⟩ := choose_band v hv y (p.rep w) l hl hr
  refine ⟨fun j => a (.inl j), fun i => a (.inr i), ?_,?_⟩
  · rw [Fintype.sum_sum_type] at h₁
    exact h₁
  · simp only [Fintype.sum_sum_type] at h₂
    exact h₂

theorem choose_reps {I : Type*} [Fintype I] (B : J → ℝ)
    (w : J → Jet.Vec (k+1)) (T : J → ℝ) (h : ∀ i, Point (B i) (w i) (T i))
    (g : I → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (u : I → Jet.Vec (k+1)) :
    ∃ (b : J → Bool) (a : I → Bool),
    (∑ j, bandSign (b j)) = grandBit (Fintype.card J) ∧
    (∑ j, bandSign (b j) * B j) + (∑ i, bandSign (a i) * g i) ∈
      Set.Icc (grandBit (Fintype.card J)-1) (grandBit (Fintype.card J)+1) ∧
    ‖(∑ j, bandSign (b j) • w j) + ∑ i, bandSign (a i) • u i‖^2 ≤
      4*(∑ j, T j) + 2*(∑ i, ‖u i‖^2) := by
  let p := Classical.choice (GrandOrder.exists_order B
    (fun j => ⟨(h j).basic.1, (h j).basic.2.1⟩))
  let y := grandBit (Fintype.card J)
  have hy : y = 0 ∨ y = 1 := by unfold y grandBit; split <;> simp
  have hl : y-1-p.rep B ≤ 0 := by rcases hy with he|he <;> linarith only [he,p.rep_bound.1]
  have hr : 0 ≤ y-1-p.rep B+2 := by rcases hy with he|he <;> linarith only [he,p.rep_bound.2]
  obtain ⟨b,a,h₁,h₂⟩ := choose_band_extra p w g hg u _ hl hr
  refine ⟨p.lift b true,a,?_,?_,?_⟩
  · rw [p.lift_count,bandSign_true, one_mul]
    rfl
  · rw [p.lift_value,bandSign_true,one_mul,add_assoc]
    rw [Set.mem_Icc] at h₁ ⊢
    change y-1 ≤ _ ∧ _ ≤ y+1
    constructor <;> linarith only [h₁.1,h₁.2]
  · rw [p.lift_sum,bandSign_true,one_smul,add_assoc]
    exact h₂.trans (by linarith only [rep_groups_energy p h])

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
open GrandJoint

variable {k : ℕ} {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {B : ∀ i, J i → ℝ} {w : ∀ i, J i → Jet.Vec (k+1)} {T : ∀ i, J i → ℝ}

theorem groups_joint (p : ∀ i, Group (B i) (w i) (T i)) :
    ∃ a b : I → Bool,
      (∑ i, bandSign (b i) * grandBit (Fintype.card (J i))) =
        grandBit (∑ i, Fintype.card (J i)) ∧
      (∑ i, (bandSign (b i) * (p i).x + bandSign (a i) * (p i).g)) ∈
        Set.Icc (grandBit (∑ i, Fintype.card (J i))-1) (grandBit (∑ i, Fintype.card (J i))+1) ∧
      ‖∑ i, (bandSign (b i) • (p i).r + bandSign (a i) • (p i).u)‖^2 ≤
        4*(∑ i, ∑ j, T i j) := by
  have hbit := bit_odd_group (J := J) (B := fun _ _ => (0:ℝ)) (fun i =>
    Classical.choice (GrandOrder.exists_order _ (fun _ => ⟨le_rfl,zero_le_one⟩)))
  obtain ⟨b,a,h₁,h₂,h₃⟩ := choose_reps (fun i : OddGroup J => (p i.val).x)
    (fun i => (p i.val).r) (fun i => (p i.val).R) (fun i => (p i.val).point)
    (fun i => (p i).g) (fun i => (p i).span) (fun i => (p i).u)
  refine ⟨a,extend b,?_,?_,?_⟩
  · rw [bit_sum,h₁,hbit]
  · rw [sum_add_distrib, odd_sum (J := J) (fun i => bandSign (extend b i)*(p i).x)
      (fun i he => by rw [((p i).even_zero he).1, mul_zero])]
    simp only [extend_val]
    rw [hbit] at h₂
    exact h₂
  · rw [sum_add_distrib, odd_sum (J := J) (fun i => bandSign (extend b i) • (p i).r)
      (fun i he => by rw [((p i).even_zero he).2.1, smul_zero])]
    simp only [extend_val]
    apply h₃.trans
    have ht : (∑ i, ∑ j, T i j) =
        (∑ i : OddGroup J, (p i.val).R) + ∑ i, (p i).S := by
      have hm (i : I) := (p i).cost
      simp_rw [← hm]
      rw [sum_add_distrib, odd_sum (J := J) _ (fun i he => ((p i).even_zero he).2.2)]
    have hu := sum_le_sum (s := univ) (fun i _ => (p i).folded)
    rw [← mul_sum] at hu
    rw [ht]
    linarith only [hu]

theorem ordinary (B : ∀ i, J i → ℝ) (w : ∀ i, J i → Jet.Vec (k+1))
    (T : ∀ i, J i → ℝ) (hp : ∀ i j, Point (B i j) (w i j) (T i j)) :
    ∃ s t, SignedRow B w T 1 (fun i => fee (Fintype.card (J i))) s t := by
  let p := fun i => group (B i) (w i) (T i) (hp i)
  obtain ⟨a,b,h₁,h₂,h₃⟩ := groups_joint p
  let s := fun i => (p i).flags (a i) (b i)
  let t := fun i => (p i).turn (a i) (b i)
  let y := grandBit (∑ i, Fintype.card (J i))
  have hy : y = 0 ∨ y = 1 := by unfold y grandBit; split <;> simp
  let G := ∑ i, bandSign (t i) * ∑ j, bandSign (s i j) * B i j
  have hg : G ∈ Set.Icc (y-1) (y+1) := by
    unfold G t s
    simp only [Group.value]
    exact h₂
  refine ⟨s, fun i => direction y G == t i, ?_⟩
  constructor
  · exact fun i => (p i).count _ _
  · rw [sign_flip_real]
    have hb : (∑ i, bandSign (t i) * grandBit (Fintype.card (J i))) = y := by
      refine Eq.trans (sum_congr rfl fun i _ => ?_) h₁
      by_cases hi : Odd (Fintype.card (J i))
      · rw [show t i = b i from (p i).turn_odd _ _ hi]
      · simp [grandBit,hi]
    rw [hb]
    exact direction_bit hy G
  · exact fun i => (p i).anchor _ _
  · exact fun i => (p i).inside _ _
  · rw [sign_flip_real]
    exact direction_interval hy hg
  · rw [sign_flip_vector]
    have he : ‖∑ i, bandSign (t i) • (∑ j, bandSign (s i j) • w i j)‖^2 ≤
        4 * ∑ i, ∑ j, T i j := by
      unfold t s
      simp only [Group.vector]
      exact h₃
    have hh := sum_le_sum (s := univ) (fun i _ => group_energy (p i) (a i) (b i))
    rw [← mul_sum] at hh
    refine (add_le_add (mul_le_mul_of_nonneg_left he (by have := Fund.rate_pos; positivity)) hh).trans ?_
    conv_rhs => lhs; rw [← Fund.rate_identity]
    ring_nf
    exact le_rfl

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
namespace Arbor.OrientSign

theorem ordinary_pruned {k : ℕ} {I : Type*} [Fintype I] {m : I → ℕ}
    (a : ∀ i, Fin (m i) → Shape) (B : ∀ i, Fin (m i) → ℝ)
    (w : ∀ i, Fin (m i) → Jet.Vec (k+1)) (T : ∀ i, Fin (m i) → ℝ)
    (hp : ∀ i, (Shape.node (m i) (a i)).Pruned)
    (hpt : ∀ i j, Point (B i j) (w i j) (T i j))
    (hzero : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0) :
    ∃ s t, SignedRow B w T 1 (fun i => fee (slots (a i)).card) s t ∧
      ∀ i, Flags (a i) (B i) (s i) := by
  apply lift_signed_row hp hpt hzero
  have hh := ordinary (J := fun i => ↥(slots (a i))) (fun i j => B i j.val)
    (fun i j => w i j.val) (fun i j => T i j.val) (fun i j => hpt i j.val)
  simpa only [Fintype.card_coe] using hh

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign

def mirrorBoost (n : ℕ) : ℝ := if n = 1 then 12 else if Odd n then 3 else 6

theorem mirrorBoost_le (n : ℕ) : mirrorBoost n + fee n ≤ mirrorCap n := by
  unfold mirrorBoost fee mirrorCap
  split_ifs <;> norm_num

theorem mirrorBoost_ge (n : ℕ) : 3 ≤ mirrorBoost n := by
  unfold mirrorBoost
  split_ifs <;> norm_num

theorem mirror_default (n : ℕ) : 3 + fee n ≤ mirrorCap n :=
  le_trans (add_le_add_left (mirrorBoost_ge n) _) (mirrorBoost_le n)

variable {n k : ℕ} {m : Fin n → ℕ}
  {a : ∀ i, Fin (m i) → Shape} {B : ∀ i, Fin (m i) → ℝ}
  {w : ∀ i, Fin (m i) → Jet.Vec (k+1)} {T : ∀ i, Fin (m i) → ℝ}
  {s : ∀ i, Fin (m i) → Bool} {χ : ℝ} {ω : Fin n → ℝ}

private theorem mirror_zeros (u : Fin n) (s : ∀ i, Fin (m i) → Bool)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u)
    (hz : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0)
    (i : Fin n) (hi : i ≠ u) :
    (∑ j, bandSign (s i j) * B i j) = 0 ∧
      (∑ j, bandSign (s i j) • w i j) = 0 ∧ (∑ j, T i j) = 0 := by
  have h j := hz i j fun ha => hi ((hu i).mp (.inr ⟨j,ha⟩))
  refine ⟨sum_eq_zero fun j _ => ?_, sum_eq_zero fun j _ => ?_, sum_eq_zero fun j _ => ?_⟩
  · rw [(h j).1,mul_zero]
  · rw [(h j).2.1,smul_zero]
  exact (h j).2.2

theorem combine_mirror (u : Fin n)
    (hp : (Shape.node n fun i => Shape.node (m i) (a i)).Pruned)
    (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u)
    (hz : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0)
    (h : ∀ i, MirrorRow (a i) (B i) (w i) (T i) (s i))
    (hc : χ + ω u ≤ mirrorCap (slots (a u)).card) :
    SignedRow B w T χ ω s (mirrorTurns u) := by
  have h0 := mirror_zeros u s hu hz
  refine ⟨fun i => (h i).count,mirror_parity u hp hn hu,fun i => (h i).anchor,?_,?_,?_⟩
  · intro i
    have hv := (h i).near
    exact ⟨hv.1,hv.2.trans (by unfold grandBit; split <;> norm_num)⟩
  · exact mirror_outer u hp hn hu _ (h u).near (fun i hi => (h0 i hi).1)
  let v := fun i => ∑ j, bandSign (s i j) • w i j
  have ht : (∑ i, ∑ j, T i j) = ∑ j, T u j :=
    sum_eq_single u (fun i _ hi => (h0 i hi).2.2) (by simp)
  have hw : (∑ i, ω i * ‖v i‖^2) = ω u * ‖v u‖^2 := by
    apply sum_eq_single u
    · intro i _ hi
      simp only [show v i = 0 from (h0 i hi).2.1,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,mul_zero]
    simp
  have hv : (∑ i, bandSign (mirrorTurns u i) • v i) = bandSign (mirrorTurns u u) • v u := by
    apply sum_eq_single u
    · intro i _ hi
      rw [show v i = 0 from (h0 i hi).2.1, smul_zero]
    simp
  change (_ + _) * ‖∑ i, bandSign (mirrorTurns u i) • v i‖^2 +
    ∑ i, ω i * ‖v i‖^2 ≤ _
  rw [ht,hw,hv,norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul]
  have hu' := (h u).energy
  change (_ + _) * ‖v u‖^2 ≤ _ at hu'
  linarith only [hu', mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v u‖)]

theorem reflective_custom (a : ∀ i, Fin (m i) → Shape) (B : ∀ i, Fin (m i) → ℝ)
    (w : ∀ i, Fin (m i) → Jet.Vec (k+1)) (T : ∀ i, Fin (m i) → ℝ)
    (u : Fin n)
    (hp : (Shape.node n fun i => Shape.node (m i) (a i)).Pruned)
    (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u)
    (hpt : ∀ i j, Point (B i j) (w i j) (T i j))
    (hzero : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0)
    (hc : χ + ω u ≤ mirrorCap (slots (a u)).card) :
    ∃ s, SignedRow B w T χ ω s (mirrorTurns u) ∧
      (∀ i, Flags (a i) (B i) (s i)) ∧
      (∀ i, (∑ j, bandSign (s i j) * B i j) ≤ 1) ∧
      (∀ i, TrivialPlus (a i) (s i)) := by
  choose s h ht using fun i => choose_mirror (hp.child i) (hpt i) (hzero i)
  refine ⟨s,combine_mirror u hp hn hu hzero h hc,fun i => (h i).flags,?_,ht⟩
  intro i
  exact (h i).near.2.trans (by unfold grandBit; split <;> norm_num)

theorem reflective_pruned (a : ∀ i, Fin (m i) → Shape) (B : ∀ i, Fin (m i) → ℝ)
    (w : ∀ i, Fin (m i) → Jet.Vec (k+1)) (T : ∀ i, Fin (m i) → ℝ)
    (u : Fin n)
    (hp : (Shape.node n fun i => Shape.node (m i) (a i)).Pruned)
    (hn : n = 1 ∨ n = 3)
    (hu : ∀ i, (Shape.node (m i) (a i)).Active ↔ i = u)
    (hpt : ∀ i j, Point (B i j) (w i j) (T i j))
    (hzero : ∀ i j, ¬(a i j).Active → B i j = 0 ∧ w i j = 0 ∧ T i j = 0) :
    ∃ s, SignedRow B w T 3 (fun i => fee (slots (a i)).card) s (mirrorTurns u) ∧
      (∀ i, Flags (a i) (B i) (s i)) ∧
      (∀ i, (∑ j, bandSign (s i j) * B i j) ≤ 1) ∧
      (∀ i, TrivialPlus (a i) (s i)) :=
  reflective_custom a B w T u hp hn hu hpt hzero (mirror_default _)

end Arbor.OrientSign
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.OrientSign
variable {k : ℕ} {J : Type*} [Fintype J] {B : J → ℝ}
    {w : J → Jet.Vec (k+1)} {T : J → ℝ}

theorem Group.single (p : Group B w T) (h : ∀ i, Point (B i) (w i) (T i))
    (a : J) (ha : ∀ i, i ≠ a → B i = 0 ∧ w i = 0) (he : ¬Odd (Fintype.card J)) :
    Point p.g p.u p.S := by
  obtain ⟨hx,hr,hR⟩ := p.even_zero he
  have hv := p.value true true
  have hw := p.vector true true
  rw [sum_eq_single a] at hv hw
  · simp only [hx,hr,bandSign_true,one_mul,mul_zero,one_smul,smul_zero,zero_add,smul_smul,
      ← mul_assoc,← bandSign_mul] at hv hw
    have hT : T a ≤ p.S := by
      rw [← zero_add p.S, ← hR, p.cost]
      exact single_le_sum (fun i _ => (h i).nn) (mem_univ a)
    obtain ⟨b,hb,hbq⟩ := (h a).1
    have hn := (h a).2
    cases hsign : (p.turn true true == p.flags true true a) <;>
      rw [hsign] at hv hw
    · rw [bandSign_false,neg_one_mul] at hv
      rw [bandSign_false,neg_one_smul] at hw
      have hb0 : B a = 0 := by linarith only [hv,p.span.1,(h a).basic.1]
      have hw0 : w a 0 = 0 := by
        rcases hb with ⟨rfl,h₀,h₁⟩|⟨rfl,h₀,h₁⟩ <;>
          norm_num [Fund.q] at hbq <;> linarith
      rw [← hw,← hv,hb0]
      unfold Point
      simp only [PiLp.neg_apply,hw0,neg_zero,norm_neg]
      refine ⟨⟨0,Or.inl ⟨rfl, le_rfl, zero_le_one⟩, by ring⟩, ?_⟩
      rw [hw0] at hn
      linarith only [hT, hn]
    · rw [bandSign_true,one_mul] at hv
      rw [bandSign_true,one_smul] at hw
      rw [← hw,← hv]
      exact ⟨(h a).1, by linarith only [hT, hn]⟩
  · intro i _ hi
    simp [(ha i hi).2]
  · simp
  · intro i _ hi
    simp [(ha i hi).1]
  · simp

end Arbor.OrientSign
end
end
