import Conjectures.SampleCompression.QuadraticBound.QueryTicks
import Conjectures.SampleCompression.QuadraticBound.QueryEndpoint
import Conjectures.SampleCompression.QuadraticBound.CoordinateWalk

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuidedBuild

open Finset Real Potential SegmentBudget Prefix LeafAncestry SharedSegment
  QueryBatch QueryControl GlobalStep GlobalQueries QueryWalk QueryScale
  LocalRates CoordinateWalk
open scoped Classical

variable {n m lag left : ℕ} {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {s : States n H} {a b θ d C L t R M : ℝ}
  {K : Kernels n H} {P : Fronts n H} {ρ : Fin n → ℝ}
  {u v : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}

def factor (d : ℝ) := 40 * (1/d^20)^2

def advance (lag left : ℕ) := (if left = 0 then lag else left) - 1

def reached (w : Law Z) (s : States n H) (a : ℝ) (v : Frontier (Space n H) Y) :=
  a ≤ QueryBatch.entropy (mix w s) Sigma.fst v

inductive Recording (d : ℝ) (g : Z → Base n) (w : Law Z) (K : Kernels n H)
    (rank : Y → ℕ) (read : Y → Space n H → Bool) (a b θ : ℝ) (lag : ℕ) :
    {m : ℕ} → {s : States n H} → Fronts n H → Frontier (Space n H) Y → ℕ →
      Tree g (factor d) m s → Type where
  | stop {m left : ℕ} {s : States n H} {P : Fronts n H} {u : Frontier (Space n H) Y}
      (v : Frontier (Space n H) Y) (batch : Batch rank (mix w s) Sigma.fst read a b θ u v)
      (done : m = 0 ∨ left = 0 ∧ reached w s a v) :
      Recording d g w K rank read a b θ lag P u left (Walk.stop (m := m) (s := s))
  | node {m left : ℕ} {s : States n H} {P : Fronts n H} {u : Frontier (Space n H) Y}
      (v : Frontier (Space n H) Y) (F : Frames g Unit (factor d) s)
      {plus : ∀ i, Tree g (factor d) m (moveAll (install F v) i true)}
      {minus : ∀ i, Tree g (factor d) m (moveAll (install F v) i false)}
      (batch : Batch rank (mix w s) Sigma.fst read a b θ u v)
      (go : reached w s a v → 0 < left)
      (rates : ∀ c, (F c).r = (P c).rates)
      (common : ∀ c e, (F c).w = (F e).w)
      (rule : ∀ c, Rule d (F c))
      (up : ∀ i, Recording d g w K rank read a b θ lag
        (QueryControl.after F K P v i true) (freeze F K v i true) (advance lag left) (plus i))
      (down : ∀ i, Recording d g w K rank read a b θ lag
        (QueryControl.after F K P v i false) (freeze F K v i false) (advance lag left) (minus i)) :
      Recording d g w K rank read a b θ lag P u left (.node (install F v) plus minus)

variable {T : Tree g (factor d) m s}

theorem Recording.rates (e : Recording d g w K rank read a b θ lag P u left T) :
    ∀ c, follows d c T := by
  induction e with
  | stop => exact fun _ => trivial
  | node _ _ _ _ _ _ rule _ _ up down =>
    exact fun c => ⟨rule c, fun i => up i c, fun i => down i c⟩

omit [Fintype Z] [DecidableEq Z] [DecidableEq (Space n H)] in
lemma valid_size (h : Finish.Scale C d L t R M n)
    (F : Frames g Unit (factor d) s) (rule : ∀ c, Rule d (F c)) (c : Z) (i : Fin n) :
    |(F c).w i| ≤ scaleB d L * (g c).a i := by
  have he := jump_bound h (F c) i ((rule c).choice i)
  have hp := ((g c).rates i).1
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hd := h.dp
  have hl := h.lp
  unfold LocalRates.jump scaleB
  field_simp
  linarith

theorem Recording.guided (e : Recording d g w K rank read a b θ lag P u left T)
    (h : Finish.Scale C d L t R M n) (r : Ready w g s K P read a b θ u)
    {budget : ℕ} (span : left ≤ budget) (full : ¬reached w s a u → lag ≤ budget) :
    Guided g (factor d) w K rank read a b θ (scaleB d L) P u budget T := by
  induction e generalizing budget with
  | stop _ batch => exact Guided.stop batch
  | @node m left s P u v F plus minus batch go rates common rule _ _ up down =>
    have rv := r.settled batch
    have inCap : reached w s a u → reached w s a v := by
      intro hu
      cases batch with
      | early => exact hu
      | quiet low => exact (hu.not_gt low).elim
      | query low => exact (hu.not_gt low).elim
    have eq (i : Fin n) (side : Bool) :
        reached w (moveAll (install F v) i side) a (freeze F K v i side) ↔ reached w s a v := by
      unfold reached
      change a ≤ QueryBatch.entropy _ Sigma.fst v ↔ _
      rw [← no_loss w F rv.batch]
    let j := if reached w s a v then budget-1 else budget
    have le : j ≤ budget := by unfold j; split <;> omega
    have delay : reached w s a v → j+1 ≤ budget := by
      intro hv
      rw [show j = budget-1 from ite_eq_left hv]
      have := go hv
      omega
    have room (hv : ¬reached w s a v) : lag ≤ j := by
      rw [show j = budget from ite_eq_right hv]
      exact full (mt inCap hv)
    have rest : advance lag left ≤ j := by
      by_cases hv : reached w s a v
      · have := go hv
        rw [show j = budget-1 from ite_eq_left hv,advance,ite_eq_right (by omega : left ≠ 0)]
        omega
      · have := room hv
        rw [show j = budget from ite_eq_right hv] at this ⊢
        unfold advance
        split <;> omega
    exact Guided.node F batch rates (valid_size h F rule) common le delay
      (fun i => up i (Ready.move F i true rv) rest (fun h => room (mt (eq i true).mpr h)))
      (fun i => down i (Ready.move F i false rv) rest (fun h => room (mt (eq i false).mpr h)))

theorem construct (hd : 2 ≤ d) (hn : 0 < n) (rank : Y → ℕ) (ht : 0 < θ)
    (base : ∀ c e, (g c).a = (g e).a) (m : ℕ) (lag left : ℕ)
    (r : Ready w g s K P read a b θ u)
    (rates : ∀ c, (P c).rates = ρ)
    (close : ∀ c i, |ρ i - (g c).a i| ≤ 6/100 * (g c).a i)
    (mask : ∀ c, (s c).μ.prob = Prefix.weight (productCoins ρ)) :
    ∃ T : Tree g (factor d) m s, Nonempty (Recording d g w K rank read a b θ lag P u left T) := by
  induction m generalizing s P u ρ left with
  | zero =>
    obtain ⟨v,batch⟩ := terminate rank r.supported ht r.batch
    exact ⟨.stop,⟨.stop v batch (.inl rfl)⟩⟩
  | succ m ih =>
    obtain ⟨v,batch⟩ := terminate rank r.supported ht r.batch
    by_cases done : left = 0 ∧ reached w s a v
    · exact ⟨.stop,⟨.stop v batch (.inr done)⟩⟩
    have go : reached w s a v → 0 < left :=
      fun hx => Nat.pos_of_ne_zero (fun he => done ⟨he,hx⟩)
    let F : Frames g Unit (factor d) s :=
      fun c => localFrame hd hn (close c) (mask c) (fun _ => ()) (fun _ => true)
    have rule (c : Z) : Rule d (F c) := fun _ => rfl
    have eq (c e : Z) : (F c).w = (F e).w := by
      funext i
      rw [rule c i,rule e i]
      have he : (F c).r = (F e).r := rfl
      rw [he]
      simp only [LocalRates.frozen,base c e]
      exact if_congr Iff.rfl rfl rfl
    have nz : Nonempty Z := by
      by_contra he
      haveI := not_nonempty_iff.mp he
      have := w.total
      simp at this
    let c₀ := Classical.choice nz
    have child (i : Fin n) (side : Bool) :
        ∃ T : Tree g (factor d) m (moveAll (install F v) i side),
          Nonempty (Recording d g w K rank read a b θ lag
            (QueryControl.after F K P v i side) (freeze F K v i side) (advance lag left) T) := by
      have rv := Ready.move F i side (r.settled batch)
      cases side
      · apply ih (ρ := Function.update ρ i (ρ i - (F c₀).w i)) _ rv
        · intro c
          rw [← eq c c₀,sub_eq_add_neg]
          rfl
        · intro c; rw [← eq c c₀]; exact ((rule c).close i).2
        · intro c; rw [← eq c c₀]; exact ((install F v c).step i).new_mask.2
      · apply ih (ρ := Function.update ρ i (ρ i + (F c₀).w i)) _ rv
        · intro c; rw [← eq c c₀]; rfl
        · intro c; rw [← eq c c₀]; exact ((rule c).close i).1
        · intro c; rw [← eq c c₀]; exact ((install F v c).step i).new_mask.1
    exact ⟨.node (install F v) (fun i => (child i true).choose) (fun i => (child i false).choose),
      ⟨.node v F batch go (fun c => (rates c).symm) eq rule
        (fun i => Classical.choice (child i true).choose_spec)
        (fun i => Classical.choice (child i false).choose_spec)⟩⟩

theorem build (h : Finish.Scale C d L t R M n) (rank : Y → ℕ)
    (_hlag : 0 < lag) (ht : 0 < θ)
    (r : Ready w g s K (beginAt g H) read a b θ (QueryBatch.first Sigma.fst Y))
    (common : ∀ c, (g c).a = ρ)
    (mask : ∀ c, (s c).μ.prob = Prefix.weight (productCoins ρ)) (m : ℕ) :
    ∃ T : Tree g (factor d) m s,
      Guided g (factor d) w K rank read a b θ (scaleB d L) (beginAt g H)
        (QueryBatch.first Sigma.fst Y) lag T ∧
      (∀ c, follows d c T) ∧
      Nonempty (Recording d g w K rank read a b θ lag (beginAt g H)
        (QueryBatch.first Sigma.fst Y) lag T) := by
  have close (c : Z) (i : Fin n) : |ρ i - (g c).a i| ≤ 6/100 * (g c).a i := by
    rw [← common c,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) ((g c).rates i).1.le
  obtain ⟨T,⟨e⟩⟩ := construct (by linarith only [h.td,h.t6] : 2 ≤ d)
    (Nat.cast_pos.mp h.np) rank ht (fun c e => (common c).trans (common e).symm)
    m lag lag r common close mask
  exact ⟨T,e.guided h r le_rfl (fun _ => le_rfl),e.rates,⟨e⟩⟩

end SampleCompression.GuidedBuild
end
