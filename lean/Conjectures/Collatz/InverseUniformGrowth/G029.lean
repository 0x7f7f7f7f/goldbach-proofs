import Conjectures.Collatz.InverseUniformGrowth.G024
import Conjectures.Collatz.InverseUniformGrowth.G028
import Conjectures.Collatz.InverseUniformGrowth.G097
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset Real
open scoped Classical

variable {d H h j n : ℕ} {c : Counts} {w : Word}

def representative (d : ℕ) (c : Counts) : Word :=
  if h : fits d c then (group_nonempty h).choose else []

def view (d H : ℕ) (ε : ℝ) (c : Counts) : ℝ :=
  cover d H (width d c) ε (representative d c)

def reached (j h : ℕ) (c : Counts) : Prop :=
  (c.take h).sum ≤ j ∧ j < c.sum

def frequencies (j : ℕ) : Finset (Ring3 (j+1)) := primitive j

theorem primitive_condition {v : G j 1} (h : v ∈ primitive j) :
    (3:G j 1)^j*v ≠ 0 := (mem_filter.mp h).2

def sample (d j h : ℕ) : Finset (Counts × Ring3 (j+1)) :=
  ((book d (h+1)).filter (reached j h)) ×ˢ frequencies j

theorem representative_mem (hc : fits d c) : representative d c ∈ group d c := by
  rw [representative,dite_eq_left hc]
  exact (group_nonempty hc).choose_spec

theorem view_word (hw : w ∈ group d c) (H : ℕ) (ε : ℝ) :
    view d H ε c = cover d H (width d c) ε w :=
  cover_visible (group_visible (representative_mem (group_data hw).2.2) hw _) _ _

theorem reached_iff (hw : w ∈ group d c) : stopped d j h w ↔ reached j h c := by
  rw [stopped,reached,(group_data (group_take hw h)).2.1,(group_data hw).2.1]

theorem selector_cell (z : Word → ℝ)
    (hz : ∀ u v : Word, u.length = n*d → v.length = n*d →
        visible d (n*d) u v → z u = z v)
    (hc : c ∈ book d n) (hw : w ∈ group d c) :
    z w = z (representative d c) := by
  have hu := representative_mem (book_fits hc)
  exact hz _ _ ((group_data hw).1.trans (book_width hc))
    ((group_data hu).1.trans (book_width hc)) (group_visible hw hu _)

theorem view_average (d H n : ℕ) (ε x : ℝ) (z : Word → ℝ)
    (hz : ∀ u v : Word, u.length = n*d → v.length = n*d →
        visible d (n*d) u v → z u = z v) :
    avg (n*d) (fun w => |z w| * mark (x ≤ cover d H (n*d) ε w)) =
      ∑ c ∈ book d n, pay d c * (|z (representative d c)| * mark (x ≤ view d H ε c)) := by
  apply visible_average
  intro c hc w hw
  rw [selector_cell z hz hc hw,view_word hw,book_width hc]

theorem reached_prefix (hr : reached j h c) (hc : c.length = h+1)
    {a b : Counts} (he : c = a++b) (hb : b ≠ []) : a.sum ≤ j := by
  have hh := List.length_pos_iff.mpr hb
  rw [he,List.length_append] at hc
  have ha : a.length ≤ h := by omega
  exact le_trans (by rw [he,List.take_append,List.take_of_length_le ha,List.sum_append]
                     exact Nat.le_add_right .. : a.sum ≤ (c.take h).sum) hr.1

theorem sample_mem {v : Ring3 (j+1)} :
    (c,v) ∈ sample d j h ↔ c ∈ book d (h+1) ∧ reached j h c ∧ v ∈ frequencies j := by
  rw [sample,mem_product,mem_filter,and_assoc]

theorem sample_halt {v : Ring3 (j+1)} (hh : (c,v) ∈ sample d j h) : Halt d c v := by
  obtain ⟨hc,hr,hv⟩ := sample_mem.mp hh
  obtain ⟨he,hf⟩ := book_mem.mp hc
  refine ⟨hf,kill_ambient hr.2 _ _,?_,List.ne_nil_of_length_pos (by omega)⟩
  intro a b h₁ h₂ hx
  have ha := reached_prefix hr he h₁ h₂
  have hy : (3:Ring3 (j+1))^a.sum * v = 0 := by
    rw [← after_eq (width d a),show advance (width d a) a.sum v = 0 from hx,mul_zero]
  have hu : (3:Ring3 (j+1))^j * v ≠ 0 := primitive_condition hv
  apply hu
  have hz := congrArg (fun t => (3:Ring3 (j+1))^t * v) (Nat.sub_add_cancel ha)
  rw [← hz,pow_add (3:Ring3 (j+1)) (j-a.sum) a.sum,mul_assoc,hy,mul_zero]

end MathFind.Raw
end
end
