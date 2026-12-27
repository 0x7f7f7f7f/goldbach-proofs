import Conjectures.SampleCompression.QuadraticBound.LeafMove
import Conjectures.SampleCompression.QuadraticBound.RealEdges

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RootEdges

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix OneInclusion OneInclusion.Row

variable {H : Type*} {n k : ℕ}

def unpack : {n : ℕ} → Row n → Mask n
  | 0, nil => Fin.elim0
  | _+1, Row.cons b y => Fin.cons b (unpack y)

lemma unpack_surjective (x : Mask n) : ∃ y : Row n, unpack y = x := by
  induction n with
  | zero => exact ⟨nil, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (fun i => x i.succ)
    refine ⟨Row.cons (x 0) y, ?_⟩
    simp [unpack,hy]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

lemma unpack_agree (s x y : Row n) :
    Agree s x y ↔ ∀ i, unpack s i = true → unpack x i = unpack y i := by
  induction n with
  | zero =>
    cases s; cases x; cases y
    exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ n ih =>
    cases s; cases x; cases y
    simp [Agree,ih,Fin.forall_fin_succ,unpack]

lemma sum_mask (f : Mask (n+1) → ℝ) :
    ∑ d, f d = (∑ e : Mask n, f (Fin.cons false e)) + ∑ e : Mask n, f (Fin.cons true e) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
      Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

lemma total_mask (w : Mask n → ℝ) : total (fun x => w (unpack x)) = ∑ x, w x := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    change w _ = w _
    exact congrArg w (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [total_succ, sum_mask w]
    exact congrArg₂ (· + ·) (ih fun x => w (Fin.cons false x)) (ih fun x => w (Fin.cons true x))

def edge (w : Mask n → ℝ) (i : Fin n) :=
  ∑ y, if y i then 0 else min (w y) (w (Function.update y i true))

lemma cons_update (y : Mask n) (i : Fin n) (b c : Bool) :
    Function.update (Fin.cons b y : Mask (n+1)) i.succ c =
      Fin.cons b (Function.update y i c) := by
  simp

lemma edge_first (w : Mask (n+1) → ℝ) :
    edge w 0 = ∑ x : Mask n, min (w (Fin.cons false x)) (w (Fin.cons true x)) := by
  have he (x : Mask n) : Function.update (Fin.cons false x : Mask (n+1)) 0 true =
      Fin.cons true x := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [edge,sum_mask]
  simp [he]

lemma edge_succ (w : Mask (n+1) → ℝ) (i : Fin n) :
    edge w i.succ = edge (fun x => w (Fin.cons false x)) i +
      edge (fun x => w (Fin.cons true x)) i := by
  unfold edge
  rw [sum_mask]
  simp [cons_update,-Fin.cons_update]

lemma edge_bridge (w : Mask n → ℝ) :
    edgeMass (fun x => w (unpack x)) = ∑ i, edge w i := by
  induction n with
  | zero => simp [edgeMass]
  | succ n ih =>
    rw [edgeMass, Fin.sum_univ_succ, edge_first]
    simp only [edge_succ,sum_add_distrib]
    rw [add_comm (∑ x : Mask n, min _ _)]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (ih fun x => w (Fin.cons false x)) (ih fun x => w (Fin.cons true x)))
      (total_mask fun x => min (w (Fin.cons false x)) (w (Fin.cons true x)))

def read (Y : H → Mask n) (d : Mask n) (h : H) : Mask n := fun i => d i && Y h i

def VC (Y : H → Mask n) (k : ℕ) := VCAtMost (fun x => ∃ h, unpack x = Y h) k

lemma vc_trace {Y : H → Mask n} (hv : VC Y k) (d : Mask n) (w : Mask n → ℝ)
    (hs : ∀ y, w y ≠ 0 → ∃ h, y = read Y d h) :
    VCAtMost (support (fun x => w (unpack x))) k := by
  intro s h
  apply hv s
  have kept (i : Fin n) (hi : unpack s i = true) : d i = true := by
    obtain ⟨ones,ho⟩ := unpack_surjective (n := n) (fun _ => true)
    obtain ⟨x,hx,he⟩ := h ones
    obtain ⟨a,ha⟩ := hs _ hx
    have ht := (unpack_agree _ _ _).mp he i hi
    rw [ha,ho] at ht
    exact (Bool.and_eq_true _ _ |>.mp ht).1
  intro y
  obtain ⟨x,hx,he⟩ := h y
  obtain ⟨a,ha⟩ := hs _ hx
  obtain ⟨z,hz⟩ := unpack_surjective (Y a)
  refine ⟨z,⟨a,hz⟩,(unpack_agree _ _ _).mpr ?_⟩
  intro i hi
  have ht := (unpack_agree _ _ _).mp he i hi
  rw [ha] at ht
  simpa [hz,read,kept i hi] using ht

lemma bound {Y : H → Mask n} (hv : VC Y k) (d : Mask n) (w : Mask n → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : ∀ y, w y ≠ 0 → ∃ h, y = read Y d h) :
    ∑ i, edge w i ≤ (k : ℝ) * ∑ x, w x := by
  rw [← edge_bridge,← total_mask]
  exact Teaching.real_edges _ (fun x => hw _) (vc_trace hv d w hs)

def toggle (i : Fin n) (x : Mask n) := Function.update x i (!x i)

lemma toggle_toggle (i : Fin n) (x : Mask n) : toggle i (toggle i x) = x := by
  simp [toggle]

lemma pair_sum (i : Fin n) (f : Mask n → ℝ) :
    ∑ x, f x = ∑ x, if x i then 0 else f x + f (Function.update x i true) := by
  let e : Mask n ≃ Mask n := ⟨toggle i,toggle i,toggle_toggle i,toggle_toggle i⟩
  have ht := e.sum_comp (fun x => if x i then f x else 0)
  calc
    _ = (∑ x, if x i then 0 else f x) + ∑ x, if x i then f x else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by cases h : x i <;> simp
    _ = _ := by
      rw [← ht,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      change _ + (if (toggle i x) i then f (toggle i x) else 0) = _
      cases h : x i <;> simp [toggle,h]

def erase (d : Mask n) (i : Fin n) := Function.update d i false

lemma erase_read (Y : H → Mask n) (d : Mask n) (i : Fin n) (h : H) :
    read Y (erase d i) h = erase (read Y d h) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [erase,read]
  · simp [erase,read,hj]

lemma erase_pair {y : Mask n} (i : Fin n) (hy : y i = false) (x : Mask n) :
    erase x i = y ↔ x = y ∨ x = Function.update y i true := by
  constructor
  · intro h
    rw [← h]
    cases hx : x i with
    | false =>
      left
      simpa only [erase,← hx] using (Function.update_eq_self i x).symm
    | true =>
      right
      simpa only [erase,Function.update_idem,← hx] using (Function.update_eq_self i x).symm
  · rintro (rfl | rfl) <;> simp [erase,← hy]

variable [Fintype H]

lemma merge {y : Mask n} (i : Fin n) (hy : y i = false) (f : H → Mask n) (p : H → ℝ) :
    push p (fun h => erase (f h) i) y =
      push p f y + push p f (Function.update y i true) := by
  unfold push mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  simp only [cut,erase_pair i hy]
  by_cases he : f h = y
  · have hn : y ≠ Function.update y i true := by
      intro hx
      have := congrFun hx i
      simp [hy] at this
    simp [he,hn]
  · simp [he]

lemma no_hit {y : Mask n} (i : Fin n) (hy : y i = true) (f : H → Mask n) (p : H → ℝ) :
    push p (fun h => erase (f h) i) y = 0 := by
  have hn (h : H) : erase (f h) i ≠ y := by
    intro hx
    have := congrFun hx i
    simp [erase,hy] at this
  simp [push,mass,cut,hn]

lemma merged_roots (r : Law H) (p : H → ℝ) (Y : H → Mask n) (d : Mask n) (i : Fin n) :
    roots r p (read Y (erase d i)) =
    ∑ x, if x i then 0 else √(push (tilt r p) (read Y d) x +
        push (tilt r p) (read Y d) (Function.update x i true)) := by
  have he : read Y (erase d i) = fun h => erase (read Y d h) i := funext (erase_read Y d i)
  rw [he,roots]
  refine sum_congr rfl fun x _ => ?_
  cases hx : x i with
  | false => simp only [merge i hx, Bool.false_eq_true, if_false]
  | true => simp [no_hit i hx]

lemma sqrt_merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a+b) ≤ √a + √b ∧ √a + √b ≤ 3/2 * √(a+b) ∧
    √a + √b - √(a+b) ≤ min (√a) (√b) := by
  have h0 := sqrt_nonneg a
  have h1 := sqrt_nonneg b
  have h2 := sqrt_nonneg (a+b)
  have e0 := sq_sqrt ha
  have e1 := sq_sqrt hb
  have e2 := sq_sqrt (add_nonneg ha hb)
  refine ⟨?_,?_,le_min ?_ ?_⟩
  · nlinarith [mul_nonneg h0 h1]
  · nlinarith [sq_nonneg (√a - √b)]
  · linarith only [sqrt_le_sqrt (le_add_of_nonneg_left ha : b ≤ a+b)]
  · linarith only [sqrt_le_sqrt (le_add_of_nonneg_right hb : a ≤ a+b)]

theorem root_pair (r : Law H) (p : H → ℝ) (Y : H → Mask n) (d : Mask n) (i : Fin n) :
    roots r p (read Y (erase d i)) ≤ roots r p (read Y d) ∧
    roots r p (read Y d) ≤ 3/2 * roots r p (read Y (erase d i)) ∧
    roots r p (read Y d) - roots r p (read Y (erase d i)) ≤
      edge (fun x => √(push (tilt r p) (read Y d) x)) i := by
  rw [merged_roots,roots,pair_sum i (fun x => √(push (tilt r p) (read Y d) x)),
    mul_sum,← sum_sub_distrib]
  have hm (x : Mask n) := sqrt_merge (push_nonneg (tilt_nonneg r p) (read Y d) x)
      (push_nonneg (tilt_nonneg r p) (read Y d) (Function.update x i true))
  refine ⟨sum_le_sum (fun x _ => ?_),sum_le_sum (fun x _ => ?_),sum_le_sum (fun x _ => ?_)⟩
  · cases hx : x i
    · exact (hm x).1
    · exact le_rfl
  · cases hx : x i
    · exact (hm x).2.1
    · simp
  · cases hx : x i
    · exact (hm x).2.2
    · simp

lemma push_support (p : H → ℝ) (f : H → Mask n) (y : Mask n)
    (hy : √(push p f y) ≠ 0) : ∃ h, y = f h := by
  by_contra! hn
  have hz : push p f y = 0 := sum_eq_zero fun h _ => ite_eq_right (hn h).symm
  simp [hz] at hy

theorem root_budget (r : Law H) (p : H → ℝ) {Y : H → Mask n} (hv : VC Y k) (d : Mask n) :
    ∑ i, (roots r p (read Y d) - roots r p (read Y (erase d i))) ≤
      (k : ℝ) * roots r p (read Y d) := by
  have hb := bound hv d (fun x => √(push (tilt r p) (read Y d) x))
    (fun _ => sqrt_nonneg _) (push_support _ _)
  exact (sum_le_sum (fun i _ => (root_pair r p Y d i).2.2)).trans hb

end SampleCompression.RootEdges
