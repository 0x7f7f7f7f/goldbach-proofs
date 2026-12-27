import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup084PdActive
import Conjectures.Goldbach.TgfqtLong.Exterior
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup079PdRational

section zPdCombined

/-! Euler's identity for a combination of the mixed derivatives. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

lemma conn_mult (x : Space r R) (i : I) :
    conn a W r R i (Mult r (eps R i) x) =
      euler a W r R i x + ((eps R i).val i:K) • x := by
  apply mult_inj r (eps R i)
  rw [restore,expand,map_add,map_smul]

def combined (r : Radii J I) (R : Finset I) (c : I → K) : Module.End K (Space r R) :=
  ∑ i, c i • (conn a W r R i).comp (Mult r (eps R i))

def plain (r : Radii J I) (R : Finset I) (c : I → K) : Module.End K (Space r R) :=
  ∑ i, c i • (degree r R i + ((eps R i).val i : K) • (1:Module.End K _))

def mix (c : I → K) (l : A) := ∑ i, c i * factor a W i l

lemma combined_eq (r : Radii J I) (R : Finset I) (c : I → K) :
    combined a W r R c = plain r R c +
      ∑ l, mix a W c l • Mult r (pos R (W l)) := by
  apply LinearMap.ext
  intro x
  simp only [combined,plain,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    conn_mult,euler_apply,aug_apply,LinearMap.add_apply,one_apply_eq_self]
  conv_lhs =>
    arg 2
    ext i
    rw [add_right_comm,smul_add,Finset.smul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by
    rw [mix,Finset.sum_smul]
    exact sum_congr rfl fun i _ => smul_smul .. 

lemma plain_le {c : I → K} (hc : ∀ i, ‖c i‖≤1)
    (x : Space r R) (j : J) : size j (plain r R c x) ≤ size j x := by
  rw [plain,LinearMap.sum_apply]
  refine size_sum _ (size_nonneg ..) fun i _ => ?_
  rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self]
  refine (size_smul ..).trans ((mul_le_of_le_one_left (size_nonneg ..) (hc i)).trans ?_)
  exact (size_add ..).trans (max_le (degree_le ..)
    ((size_smul ..).trans (mul_le_of_le_one_left (size_nonneg ..) (coord_small ..))))

end DSWBlock.Phase.Grid

end

end zPdCombined

section zPdSeparated

/-! A disjoint support criterion for all successive eliminations. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

open Forms Forms.Koszul
variable {a W} {B : Finset I} {m : I → L R}

def DisjointAt (R : Finset I) (B : Finset I) (m : I → L R) : Prop :=
  ∀ i ∉ B, ∀ k ∉ B, i≠k → ∀ t ∉ R, (m i).val t=0 ∨ (m k).val t=0

def mask (m : I → L R) (i : I) := {u | ¬∃ v, m i+v=u}

omit [BasePrime] [Fintype I] in
lemma stable (h : DisjointAt R B m) {i k : I} (hi : i ∉ B) (hk : k ∉ B) (hne : i ≠ k)
    (v : L R) : m i+v ∈ mask m k ↔ v ∈ mask m k := by
  apply not_congr
  rw [divides,divides]
  constructor
  · intro he t ht
    rcases h i hi k hk hne t ht with h₁|h₂
    · simpa [h₁] using he t ht
    rw [h₂]
    exact v.property t ht
  exact fun he t ht => (he t ht).trans (le_add_of_nonneg_left ((m i).property t ht))

structure Separated (a : A → K) (W : A → Index I) (r : Radii J I) (B : Finset I)
    (m : I → L R) : Prop where
  disjoint : DisjointAt R B m
  lead : ∀ i ∉ B, ∃ l, dominant a W r R i l ∧ pos R (W l)=eps R i + m i

variable [Nonempty J]
lemma Separated.available (h : Separated a W r B m) (e : Order I) :
    Available (conn a W r R) e B (mask m) := by
  intro T ht P i hi hb
  obtain ⟨l,hl,he⟩ := h.lead i hb
  have hc : factor a W i l ≠ 0 := by
    obtain ⟨j⟩ := ‹Nonempty J›
    intro hn
    have hu := (hl j).1
    rw [rate,hn,norm_zero,zero_mul] at hu
    exact one_pos.not_gt hu
  exact (move r (m i)).supplies (cut := mask m) (A:=T) (U:=conn a W r R) (e:=e) hc rfl hi
    (fun k hk => stable h.disjoint hb (mt (@ht k) hk) (ne_of_mem_of_not_mem hi hk))
      (hl.strict he) P

theorem Separated.top (h : Separated a W r B m) (e : Order I)
    {n : ℕ} (hn : Fintype.card I = #B + n) :
    ∃ P : Stage (conn a W r R) e B (region (mask m) B),
      Clear e univ (conn a W r R) n ∧
      ∃ f : H e univ (conn a W r R) n →ₗ[K] H e B P.op 0, Function.Injective f :=
  (h.available e).top (flat a W r R e) hn

end DSWBlock.Phase.Grid

end

end zPdSeparated

section zPdLastCost

/-! A single dominant monomial for an Euler combination acts after every projection. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

def charge (r : Radii J I) (R : Finset I) (c : I → K) (l : A) (j : J) : ℝ :=
  ‖mix a W c l‖ * (weights r R j (pos R (W l))).val

variable {a W} {c : I → K} {l : A} {j : J}

structure Final (a : A → K) (W : A → Index I) (r : Radii J I) (R : Finset I)
    (c : I → K) (l : A) (j : J) : Prop where
  norm : ∀ i, ‖c i‖≤1
  large : 1 < charge a W r R c l j
  high : ∀ t, t≠l → charge a W r R c t j < charge a W r R c l j
  away : ∀ i ∉ R, W l i = 0

lemma Final.strict (h : Final a W r R c l j) :
    Shift.Strict (combined a W r R c - mix a W c l • Mult r (pos R (W l))) j
      (charge a W r R c l j) := by
  rw [combined_eq,← add_sum_erase _ _ (mem_univ l)]
  have trim (x y z : Module.End K (Space r R)) : x+(y+z)-y = x+z := by abel
  rw [trim]
  refine strict_add ⟨1,zero_le_one,h.large,fun x => ?_⟩
    (bound_sum _ _ _ _ (zero_lt_one.trans h.large) fun t ht => ?_)
  · rw [one_mul]
    exact plain_le h.norm x j
  exact ⟨_,mul_nonneg (norm_nonneg _) (weights r R j (pos R (W t))).2.le,
    h.high _ (mem_erase.mp ht).1,fun x => bill ..⟩

lemma exact_cost (x : Space r R) (m : L R) (a : K) (j : J) :
    ‖a‖ * (weights r R j m).val * size j x ≤ size j (a • Mult r m x) := by
  by_cases ha : a=0
  · simpa only [ha,norm_zero,zero_mul] using size_nonneg j (a • Mult r m x)
  let p := (move r m).pivot ha
  exact (show (p.μ j).val * size j x ≤ size j (p.up x) by
    simpa only [p.inv] using p.fall j (p.up x))

end DSWBlock.Phase.Grid

end

end zPdLastCost

section zPdLastShift

/-! The final weighted combination is injective on the supported classes. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {a W} {c : I → K} {l : A} {j : J} {m : I → L R} {e : Order I} {B : Finset I}

abbrev remaining (r : Radii J I) (m : I → L R) (B : Finset I) :=
  Rows (weights r R) (region (mask m) B)

omit [Fintype A] in
lemma Final.preserve (h : Final a W r R c l j) (x : remaining r m B) :
    Supported (region (mask m) B) (mix a W c l •
      Mult r (pos R (W l)) (enter _ _ x)) := by
  intro u hu
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply]
  by_cases hv : ∃ v, pos R (W l)+v=u
  · obtain ⟨v,rfl⟩ := hv
    rw [at_add]
    have h₀ : v ∉ region (mask m) B := by
      intro hv
      apply hu
      intro k hk h₁
      apply hv k hk
      apply divides.mpr
      intro t ht
      have hh := divides.mp h₁ t ht
      simpa [h.away t ht] using hh
    exact smul_eq_zero.mpr (Or.inr (x.property.1 _ h₀))
  rw [off _ _ _ _ hv,smul_zero]

lemma Final.project (h : Final a W r R c l j)
    (P : Stage (conn a W r R) e B (region (mask m) B)) (x : remaining r m B)
    (hx : P.proj (combined a W r R c (enter _ _ x)) = 0) : x=0 := by
  obtain ⟨b,_,hb,hd⟩ := h.strict
  let y := enter _ _ x
  let z := mix a W c l • Mult r (pos R (W l)) y
  have he : size j (P.proj z) ≤ b * size j y := by
    have ht := (P.small j _).trans (hd y)
    rw [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,hx,zero_sub,size_neg] at ht
    exact ht
  have hu := P.recover z (h.preserve x)
  have hh : charge a W r R c l j * size j y ≤ b * size j y := by
    refine (exact_cost y _ _ j).trans ?_
    change size j z ≤ _
    rwa [← hu]
  apply eq_zero (j:=j)
  exact nonpos_of_mul_nonpos_right
    (show (charge a W r R c l j-b)*size j x ≤ 0 by rw [sub_mul];exact sub_nonpos.mpr hh)
    (sub_pos.mpr hb)

end DSWBlock.Phase.Grid

end

end zPdLastShift

section zPdLast

/-! Concentration at the top for the localized complex. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {a W} {c : I → K} {l : A} {j : J} {m : I → L R} {e : Order I} {B : Finset I}

omit [Fintype I] [BasePrime] in
lemma log_eps (hi : i ∈ R) : eps R i=0 := by
  exact Subtype.ext (funext fun u => by rw [eps_at,ite_eq_left hi];rfl)

lemma Final.trivial (h : Final a W r R c l j)
    (P : Stage (conn a W r R) e R (region (mask m) R)) (x : remaining r m R)
    (hx : ∀ i ∈ R, P.op i x = 0) : x=0 := by
  apply h.project P
  rw [combined,LinearMap.sum_apply,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [LinearMap.smul_apply,map_smul,LinearMap.comp_apply]
  by_cases hi : i ∈ R
  · rw [log_eps hi,mult_zero,P.compression hi,hx i hi,smul_zero]
  rw [P.vanish i hi,smul_zero]

theorem localized_clear (hd : Separated a W r {i} m) (h : R={i})
    (hl : Final a W r R c l j) (e : Order I) :
    Clear e univ (conn a W r R) (Fintype.card I) := by
  let : Nonempty J := ⟨j⟩
  subst R
  let n := Fintype.card I - 1
  have hn : Fintype.card I = #({i}:Finset I) + n := by
    have h0 : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [card_singleton]
    unfold n
    omega
  have h₁ := (hd.available e).clear (flat a W r {i} e) hn
    fun P x hx => hl.trivial P x hx
  rwa [hn,card_singleton,add_comm]

end DSWBlock.Phase.Grid

end

end zPdLast

section zPdFall

/-! Factorial losses can be absorbed by a strict reduction of radii. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
lemma ladder_cost (n : ℕ) : ‖(ladder pz n)⁻¹‖ ≤ (n+1:ℝ)*pz := by
  refine (inv_ladder (Nat.lt_pow_succ_log_self pprime.one_lt n)).trans ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_log_le_add_one pz n)
    (Nat.cast_nonneg _)

lemma cost_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(ladder pz n)⁻¹‖*v^(n+1) ≤ C := by
  obtain ⟨C,hC⟩ := (tendsto_self_mul_const_pow_of_lt_one hv hv').bddAbove_range
  refine ⟨C*pz,mul_nonneg ?_ (Nat.cast_nonneg _),fun n => ?_⟩
  · simpa using hC (Set.mem_range_self 0)
  calc
    _ ≤ ((n+1:ℝ)*pz)*v^(n+1) := mul_le_mul_of_nonneg_right (ladder_cost n) (pow_nonneg hv _)
    _ = ((↑(n+1:ℕ):ℝ)*v^(n+1))*pz := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC (Set.mem_range_self (n+1))) (Nat.cast_nonneg _)

def depth (h : I) (u : L R) := (-u.val h-1).toNat

omit [Fintype I] [BasePrime] in
lemma neg_depth {u : L R} (hu : u.val h < 0) : u.val h = -((depth h u : ℤ)+1) := by
  unfold depth
  omega
end DSWBlock.Phase.Grid

end

end zPdFall

section zPdDiagonal

/-! Changing radii and diagonal multipliers on supported coefficients. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}

def BoundedMap (r : Radii J I) (t : Radii J' I) (c : L R → K) :=
  ∀ j', ∃ j C, 0 ≤ C ∧ ∀ u, ‖c u‖ * (weights t R j' u).val ≤ C * (weights r R j u).val

def diagonal {c : L R → K} (H : BoundedMap r t c) : Space r R →ₗ[K] Space t R where
  toFun x := ⟨fun u => c u * x.val u,by
    refine ⟨by simp,fun j' => ?_⟩
    obtain ⟨j,C,hC,h⟩ := H j'
    refine ⟨C * size j x,mul_nonneg hC (size_nonneg ..),fun u => ?_⟩
    rw [norm_mul,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (h u) (norm_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm (weights r R j u).val]
    exact mul_le_mul_of_nonneg_left (digit_le ..) hC⟩
  map_add' x y := Subtype.ext (funext fun u => mul_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun u => mul_left_comm _ _ _)

def Relax (r : Radii J I) (t : Radii J' I) (R : Finset I) :=
  ∀ j', ∃ j, ∀ u, (weights t R j' u).val ≤ (weights r R j u).val

lemma Relax.bounded (H : Relax r t R) {c : L R → K} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ u, ‖c u‖ ≤ C) : BoundedMap r t c := by
  intro j'
  obtain ⟨j,hj⟩ := H j'
  exact ⟨j,C,hC,fun u => mul_le_mul (hc u) (hj u) (weights t R j' u).2.le hC⟩

def Relax.inc (H : Relax r t R) : Space r R →ₗ[K] Space t R :=
  diagonal (H.bounded (c:=fun _ => 1) zero_le_one (by simp))

lemma Relax.app (H : Relax r t R) (x : Space r R) (u : L R) :
    (H.inc x).val u = x.val u := one_mul _

lemma Relax.self (r : Radii J I) (R : Finset I) : Relax r r R :=
  fun j => ⟨j,fun _ => le_rfl⟩

end DSWBlock.Phase.Grid

end

end zPdDiagonal

section zPdPrincipal

/-! Negative-power projection and renormalization by Dwork factorials. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}

def part (h : I) (c : ℕ → K) (u : L R) := if u.val h < 0 then c (depth h u) else 0

lemma bounded_part (H : Relax r t R) (h : I) {c : ℕ → K} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, ‖c n‖ ≤ C) : BoundedMap r t (part h c (R:=R)) := by
  refine H.bounded hC (fun u => ?_)
  unfold part
  split
  · exact hc _
  · rwa [norm_zero]

def rhs (n : ℕ) : K := -ladder pz (n+1) / dworkGamma pz

lemma rhs_bound (H : Relax r t R) (h : I) :
    BoundedMap r t (part h rhs (R:=R)) := by
  refine bounded_part H h (C:=1 / ‖dworkGamma pz‖) (by positivity) ?_
  intro n
  rw [rhs,norm_div,norm_neg]
  exact div_le_div_of_nonneg_right (norm_ladder_le ..) (norm_nonneg _)

def Room (h : I) (s : Radii Unit I) (t : Radii J' I) :=
  ∀ j, ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ ∀ u : L {h}, u.val h < 0 →
    (weights t {h} j u).val ≤ v^(depth h u + 1) * (weights s {h} () u).val

lemma Room.inverse (H : Room h s t) :
    BoundedMap s t (part h (fun n => (ladder pz n)⁻¹) (R:={h})) := by
  intro j
  obtain ⟨v,hv,hv',hl⟩ := H j
  obtain ⟨C,hC,hb⟩ := cost_bound hv hv'
  refine ⟨(),C,hC,fun u => ?_⟩
  rw [part]
  split
  · rename_i hu
    refine (mul_le_mul_of_nonneg_left (hl u hu) (norm_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _) (weights s {h} () u).2.le
  · rw [norm_zero,zero_mul]
    exact mul_nonneg hC (weights s {h} () u).2.le

lemma diag_at {c : ℕ → K} {b : BoundedMap r t (part h c (R:=R))}
    (x : Space r R) (u : L R) :
    (diagonal b x).val u = (if u.val h < 0 then c (depth h u) else 0) * x.val u := rfl

end DSWBlock.Phase.Grid

end

end zPdPrincipal

section zPdSliding

/-! Contraction for the renormalized negative-power recurrence. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

def slideCoeff (h : I) (l : A) := if W l h = 1 then a l else 0

def slide (r : Radii J I) (h : I) : Module.End K (Space r {h}) :=
  ∑ l, slideCoeff a W h l • Mult r (pos {h} (W l))

def below (r : Radii J I) (h : I) : Module.End K (Space r {h}) :=
  diagonal (bounded_part (Relax.self r {h}) h (c:=fun _ => 1) zero_le_one (by simp))

lemma below_le (j : J) (x : Space r {h}) : size j (below r h x) ≤ size j x := by
  apply size_le (size_nonneg ..)
  intro u
  rw [below,diag_at]
  split
  · rw [one_mul]; exact digit_le ..
  rw [zero_mul,norm_zero,zero_mul]
  exact size_nonneg ..

def Cooler (h : I) (s : Radii Unit I) :=
  ∀ l, W l h = 1 → ‖a l‖ * (weights s {h} () (pos {h} (W l))).val < 1

theorem cooled (H : Cooler a W h s) :
    Nonempty (Contracts ((below s h).comp (slide a W s h))) := by
  have hs : Shift.Strict (slide a W s h) () 1 := by
    refine bound_sum _ _ _ _ one_pos (fun l _ => ?_)
    let u := pos {h} (W l)
    refine ⟨‖slideCoeff a W h l‖ * (weights s {h} () u).val,
      mul_nonneg (norm_nonneg _) (weights s {h} () u).2.le,?_,fun x => bill ..⟩
    rw [slideCoeff]
    split
    · exact H l ‹_›
    simp
  obtain ⟨c,hb,hc,hf⟩ := hs
  exact ⟨⟨fun _ => c,fun _ => hb,fun _ => hc,fun _ x =>
    (below_le () _).trans (hf x)⟩⟩

lemma slide_at (x : Space r {h}) (u : L {h}) :
    (slide a W r h x).val u =
      ∑ l, slideCoeff a W h l * (Mult r (pos {h} (W l)) x).val u := by
  simp only [slide,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]

end DSWBlock.Phase.Grid

end

end zPdSliding

section zPdConjugate

/-! Coefficient identities for factorial conjugation. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

omit [Fintype I] in
lemma rhs_diag {u : L {h}} (hu : u.val h < 0) :
    rhs (depth h u) * (u.val h : K) = ladder pz (depth h u) := by
  rw [neg_depth hu,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
    rhs,div_mul_eq_mul_div,neg_mul_neg,mul_comm,ladder_succ]
  exact mul_div_cancel_left₀ _ (gamma_nz _)

lemma neg_shift {x : Space r {h}} {z : Space t {h}}
    (hz : ∀ u : L {h}, u.val h < 0 → z.val u = ladder pz (depth h u) * x.val u)
    (l : A) (hl : W l h ≤ 1) (u : L {h}) (hu : u.val h < 0) :
    -(slideCoeff a W h l * (Mult t (pos {h} (W l)) z).val u) =
      rhs (depth h u) * (factor a W h l * (Mult r (pos {h} (W l)) x).val u) := by
  by_cases he : W l h = 1
  · by_cases hm : ∃ v, pos {h} (W l)+v=u
    · obtain ⟨v,rfl⟩ := hm
      rw [at_add,at_add]
      have hn : v.val h < 0 := by rw [add_at,pos_at,he] at hu;omega
      have hd : depth h v = depth h (pos {h} (W l)+v) + 1 := by
        unfold depth
        rw [add_at,pos_at,he] at hu ⊢
        omega
      rw [hz v hn,hd,slideCoeff,ite_eq_left he,factor,he,Nat.cast_one,one_mul,rhs]
      have := gamma_nz pz
      field_simp
    rw [off _ _ _ _ hm,off _ _ _ _ hm]
    simp
  have hh : W l h=0 := by omega
  simp [slideCoeff,hh,factor]

lemma log_conn (x : Space r {h}) :
    conn a W r {h} h x = euler a W r {h} h x := by
  simpa only [log_eps (mem_singleton_self h),mult_zero] using
    (restore a W (i:=h) x)

end DSWBlock.Phase.Grid

end

end zPdConjugate

section zPdRecurrence

/-! The logarithmic derivative on the principal parts is an invertible recurrence. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

def regular (r : Radii J I) (h : I) : Submodule K (Space r {h}) := {
  carrier := {x | ∀ u : L {h}, u.val h < 0 → x.val u=0}
  zero_mem' _ _ := rfl
  , add_mem' {x y} hx hy u hu := by
    change x.val u+y.val u=0
    rw [hx u hu,hy u hu,add_zero]
  smul_mem' c x hx u hu := by
    change c*x.val u=0
    rw [hx u hu,mul_zero]
}

lemma neg_rec {x : Space r {h}} {z : Space t {h}}
    (hz : ∀ u : L {h}, u.val h < 0 → z.val u = ladder pz (depth h u) * x.val u)
    (hl : ∀ l, W l h ≤ 1) (u : L {h}) (hu : u.val h < 0) :
    (z-(below t h).comp (slide a W t h) z).val u =
      rhs (depth h u) * (conn a W r {h} h x).val u := by
  rw [Submodule.coe_sub,Pi.sub_apply,LinearMap.comp_apply,below,diag_at,ite_eq_left hu,
    one_mul,slide_at,sub_eq_add_neg,← sum_neg_distrib,hz u hu,log_conn,euler_apply,
    aug_apply,Submodule.coe_add,Pi.add_apply,degree_apply,Submodule.coe_sum,Finset.sum_apply,
    mul_add,←mul_assoc,rhs_diag hu,mul_sum]
  congr 1
  refine sum_congr rfl (fun l _ => ?_)
  exact neg_shift a W hz l (hl l) u hu

theorem principal_inj (H : Cooler a W h s) (hs : Relax r s {h}) (hl : ∀ l, W l h ≤ 1)
    (x : Space r {h}) (hx : conn a W r {h} h x ∈ regular r h) :
    x ∈ regular r h := by
  let z := diagonal (bounded_part hs h (c:=fun n => ladder pz n) zero_le_one (fun n => norm_ladder_le pz n)) x
  have hz : ∀ u : L {h}, u.val h < 0 → z.val u = ladder pz (depth h u) * x.val u := by
    intro u hu
    unfold z
    rw [diag_at,ite_eq_left hu]
  obtain ⟨C⟩ := cooled a W H
  have hz0 : z=0 := by
    apply C.unique
    refine Subtype.ext (funext fun u => ?_)
    by_cases hu : u.val h < 0
    · rw [neg_rec a W hz hl u hu,hx u hu,mul_zero];rfl
    unfold z
    rw [Submodule.coe_sub,Pi.sub_apply,LinearMap.comp_apply,below,diag_at,diag_at,
      ite_eq_right hu,ite_eq_right hu,zero_mul,zero_mul,sub_zero]
    rfl
  intro u hu
  have h1 := hz u hu
  rw [hz0] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (ladder_ne pz _)

end DSWBlock.Phase.Grid

end

end zPdRecurrence

section zPdOnto

/-! Surjectivity on principal parts with a controlled loss of radii. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

theorem principal_onto (H : Cooler a W h s) (hs : Relax r s {h}) (hl : ∀ l, W l h ≤ 1)
    (hr : Room h s t) (ht : Relax r t {h}) (b : Space r {h}) :
    ∃ x : Space t {h}, ht.inc b - conn a W t {h} h x ∈ regular t h := by
  obtain ⟨C⟩ := cooled a W H
  let z := C.solve (diagonal (rhs_bound hs h) b)
  let x := diagonal hr.inverse z
  have hz (u : L {h}) (hu : u.val h < 0) :
      z.val u = ladder pz (depth h u) * x.val u := by
    unfold x
    rw [diag_at,ite_eq_left hu,←mul_assoc,mul_inv_cancel₀ (ladder_ne _ _),one_mul]
  refine ⟨x,fun u hu => ?_⟩
  have hm := neg_rec a W hz hl u hu
  have he : z-(below s h).comp (slide a W s h) z = diagonal (rhs_bound hs h) b :=
    C.solve_spec _
  rw [he,diag_at,ite_eq_left hu] at hm
  have hn : rhs (depth h u) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ladder_ne pz _)) (gamma_nz _)
  rw [Submodule.coe_sub,Pi.sub_apply,ht.app,sub_eq_zero]
  exact mul_left_cancel₀ hn hm

lemma conn_regular (i : I) {x : Space r {h}} (hx : x ∈ regular r h) :
    conn a W r {h} i x ∈ regular r h := by
  intro u hu
  have hh : (eps {h} i+u).val h < 0 := by
    rw [add_at,eps_at]
    by_cases hi : i=h
    · simpa [hi] using hu
    simpa [hi,Ne.symm hi] using hu
  rw [conn,LinearMap.comp_apply,at_lower,euler_apply,aug_apply,
    Submodule.coe_add,Pi.add_apply,degree_apply,hx _ hh,mul_zero,zero_add,
    Submodule.coe_sum,Finset.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply]
  by_cases he : ∃ v, pos {h} (W l)+v = eps {h} i+u
  · obtain ⟨v,hv⟩ := he
    rw [← hv,at_add,hx v,smul_zero]
    rw [← hv,add_at,pos_at] at hh
    omega
  rw [off _ _ _ _ he,smul_zero]

end DSWBlock.Phase.Grid

end

end zPdOnto

section zPdInclusion

/-! Shrinking the simultaneous radii defines a map of complexes. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

open Forms Forms.Koszul

lemma Relax.mult (H : Relax r t R) (x : Space r R) (m : L R) :
    H.inc (Mult r m x) = Mult t m (H.inc x) := by
  refine Subtype.ext (funext fun u => ?_)
  rw [H.app]
  by_cases hu : ∃ y, m+y=u
  · obtain ⟨v,rfl⟩ := hu
    rw [at_add,at_add,H.app]
  rw [off _ _ _ _ hu,off _ _ _ _ hu]

lemma Relax.conn_inc (H : Relax r t R) (x : Space r R) (i : I) :
    H.inc (conn a W r R i x) = conn a W t R i (H.inc x) := by
  apply mult_inj t (eps R i)
  rw [←H.mult,restore,restore,euler_apply,euler_apply,aug_apply,aug_apply,map_add,map_sum]
  congr 1
  · refine Subtype.ext (funext fun u => ?_)
    rw [H.app,degree_apply,degree_apply,H.app]
  exact sum_congr rfl (fun l _ => by rw [map_smul,H.mult])

lemma Relax.delta (H : Relax r t R) (e : Order I) (y : Sheet I (Space r R)) (S : Finset I) :
    H.inc (delta e (conn a W r R) y S) =
      delta e (conn a W t R) (fun T => H.inc (y T)) S := by
  rw [delta_apply,delta_apply,map_sum]
  exact sum_congr rfl (fun l _ => by rw [map_smul,H.conn_inc])

end DSWBlock.Phase.Grid

end

end zPdInclusion

section zPdCorrect

/-! Correct a primitive by a boundary to make all its h-components regular. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {v : Radii Unit I} {e : Order I} {d : ℕ}

theorem correct (H : Cooler a W h s) (hs : Relax r s {h}) (hl : ∀ l, W l h ≤ 1)
    (hr : Room h s t) (ht : Relax r t {h}) (e : Order I) (y : Sheet I (Space r {h})) :
    ∃ b : Sheet I (Space t {h}),
      (∀ S, h ∈ S → b S ∈ regular t h) ∧
      (∀ S, delta e (conn a W t {h}) b S = ht.inc (delta e (conn a W r {h}) y S)) := by
  choose x hx using principal_onto a W H hs hl hr ht
  let z : Sheet I (Space t {h}) := fun S =>
    if h ∈ S then 0 else sign e S h • x (y (insert h S))
  let u : Sheet I (Space t {h}) := fun S => ht.inc (y S)
  let D := conn a W t {h}
  refine ⟨u-delta e D z,?_,fun S => ?_⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩ : ∃ T : Finset I, h ∉ T ∧ S = insert h T :=
      ⟨S.erase h,notMem_erase _ _,(insert_erase hS).symm⟩
    rw [Pi.sub_apply,delta_apply,sum_insert hT,erase_insert hT,sum_eq_zero,add_zero]
    · dsimp only [z]
      rw [ite_eq_right hT,map_smul,smul_smul,sign_sq,one_smul]
      exact hx _
    · intro j hj
      have hm : h ∈ (insert h T).erase j :=
        mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hT).symm,mem_insert_self ..⟩
      have hh : z ((insert h T).erase j)=0 := ite_eq_left hm
      rw [hh,map_zero,smul_zero]
  rw [map_sub,Pi.sub_apply,flat a W t {h} e z S (subset_univ _),sub_zero,ht.delta]

end DSWBlock.Phase.Grid

end

end zPdCorrect

section zPdRegular

/-! All components are regular once the logarithmic ones and their differential are. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
open TgfqtLongProof.Polar
variable {h : I} {s : Radii Unit I} {J' : Type} {t : Radii J' I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {v : Radii Unit I} {e : Order I} {d : ℕ}

theorem regular_all (H : Cooler a W h v) (hv : Relax t v {h}) (hl : ∀ l, W l h ≤ 1)
    (b : Sheet I (Space t {h})) (hb : ∀ S, h ∈ S → b S ∈ regular t h)
    (hc : ∀ S : Finset I, #S=d → delta e (conn a W t {h}) b S ∈ regular t h)
    (S : Finset I) (hd : #S+1=d) : b S ∈ regular t h := by
  by_cases hi : h ∈ S
  · exact hb S hi
  have hz := hc (insert h S) (by rw [card_insert_of_notMem hi,hd])
  rw [delta_apply,sum_insert hi,erase_insert hi] at hz
  have hs : sign e S h • conn a W t {h} h (b S) ∈ regular t h := by
    refine (Submodule.add_mem_iff_left _ ?_).mp hz
    refine Submodule.sum_mem _ (fun j hj => ?_)
    exact Submodule.smul_mem _ _ (conn_regular a W j (hb _
      (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hi).symm,mem_insert_self ..⟩)))
  apply principal_inj a W H hv hl
  simpa only [smul_smul,sign_sq,one_smul] using (regular t h).smul_mem (sign e S h) hs

structure Descent (r : Radii J I) (h : I) (s v : Radii Unit I) (t : Radii J' I) : Prop where
  low : ∀ l, W l h ≤ 1
  first : Cooler a W h s
  next : Cooler a W h v
  initial : Relax r s {h}
  space : Room h s t
  shift : Relax r t {h}
  terminal : Relax t v {h}

variable {a W}
lemma Descent.lower (H : Descent a W r h s v t)
    {x : Sheet I (Space r {h})} (hx : ∀ S, x S ∈ regular r h)
    (hy : Boundary e univ (conn a W r {h}) d x) :
    ∃ b : Sheet I (Space t {h}), (∀ S : Finset I, #S+1=d → b S ∈ regular t h) ∧
      ∀ S : Finset I, #S=d → delta e (conn a W t {h}) b S = H.shift.inc (x S) := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨b,hb,hc⟩ := correct a W H.first H.initial H.low H.space H.shift e y
  have he (S : Finset I) (hd : #S=d) := (hc S).trans (congrArg H.shift.inc (hy S (subset_univ _) hd))
  refine ⟨b,regular_all a W H.next H.terminal H.low b hb (e:=e) ?_,he⟩
  intro S hd
  rw [he S hd]
  intro u hu
  rw [Relax.app,hx S u hu]

end DSWBlock.Phase.Grid

end

end zPdRegular

section zPdModels

/- Adapted from Models.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment


namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Dwork Finset
open scoped Classical
noncomputable section

structure Model (s : ℕ → ℤ) where
  G : Series
  H : Series
  g0 : PowerSeries.coeff 0 G = 1
  h0 : PowerSeries.coeff 0 H = 1
  entG : Ent G
  entH : Ent H
  zero : s 0 = 0
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j
  diff : LogDiff G H (PowerSeries.mk fun n => (s n : K))

namespace Model
variable {s : ℕ → ℤ}

def mult (M : Model s) := weight M.G M.H

lemma packet (M : Model s) (e : K →+* ℂ) : Nonempty (Packet s M.mult e) := by
  obtain ⟨B,hB,hb⟩ := M.bound
  exact packet_nonempty M.g0 M.h0 M.entG M.entH s M.zero hB hb M.diff e

lemma positive_powers (M : Model s) (e : K →+* ℂ) (h : ∀ z, z ≠ 0 → 0 ≤ M.mult z) :
    ∃ (m : ℕ) (a : Fin m → ℂ), (∀ j : ℕ, 0 < j → (s j : ℂ) = ∑ i, a i ^ j) ∧
    ∀ z : K, z ≠ 0 → 0 < M.mult z → ∃ i, a i = e (z⁻¹) := by
  obtain ⟨p⟩ := M.packet e
  refine ⟨_,p.pos,?_,p.detect⟩
  intro j hj
  have hn : ∑ z ∈ p.S, (-M.mult z).toNat = 0 :=
    sum_eq_zero fun z hz => Int.toNat_eq_zero.mpr (neg_nonpos.mpr (h z ((p.mem z).mp hz).1))
  have : IsEmpty (Fin (∑ z ∈ p.S, (-M.mult z).toNat)) := by rw [hn]; infer_instance
  have hne : (∑ i, p.neg i ^ j) = 0 := Fintype.sum_empty _
  rw [p.eqn j hj, hne, sub_zero]

section Families
variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {I : ι → Type} {J : κ → Type}
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    {w : ∀ i, I i → PosReal} {v : ∀ i, J i → PosReal}

def fromOperators (s : ℕ → ℤ) (U : FredFamily w) (V : FredFamily v)
    (hU : ∀ i, IsNuclear (U i)) (hV : ∀ i, IsNuclear (V i))
    (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ j : ℕ, 0 < j → fdTrace V j - fdTrace U j = (s j : K)) : Model s where
  G := fdProduct U
  H := fdProduct V
  g0 := fdProduct_zero U
  h0 := fdProduct_zero V
  entG := fd_ent U hU
  entH := fd_ent V hV
  zero := hs
  bound := hb
  diff := by
    have he : (fun n => (s n : K)) = fun n => if n = 0 then 0 else fdTrace V n - fdTrace U n := by
      funext n
      by_cases hn : n = 0
      · simp [hn,hs]
      · rw [ite_eq_right hn, ht n (Nat.pos_of_ne_zero hn)]
    rw [he]
    exact fd_logDiff U V hU hV

lemma fromOperators_mult (s : ℕ → ℤ) (U : FredFamily w) (V : FredFamily v)
    (hU : ∀ i, IsNuclear (U i)) (hV : ∀ i, IsNuclear (V i))
    (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ j : ℕ, 0 < j → fdTrace V j - fdTrace U j = (s j : K))
    {z : K} (hz : z ≠ 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (fromOperators s U V hU hV hs hb ht).mult z =
      (fdRank V z k : ℤ) - fdRank U z k := by
  obtain ⟨a,ha⟩ := fd_hasOrder U hU hz
  obtain ⟨b,hb⟩ := fd_hasOrder V hV hz
  refine ⟨max a b,fun k hk => ?_⟩
  change (orderAt (fdProduct V) z : ℤ) - orderAt (fdProduct U) z = _
  rw [(hb k ((le_max_right _ _).trans hk)).1.order_eq hz,
    (ha k ((le_max_left _ _).trans hk)).1.order_eq hz]

end Families
end Model
end
end DSWBlock.Phase.Germ

end zPdModels
