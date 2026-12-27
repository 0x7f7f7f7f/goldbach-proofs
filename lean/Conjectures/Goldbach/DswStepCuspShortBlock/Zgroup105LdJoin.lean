import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup104RdSlope
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup103CoPower

section zLdJoin

/-! Uniform form for the logarithmic chain, its vertex terms and coupling monomials. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}

abbrev Ax (k : ℕ) (G : Type) := Option (Fin (k+1) × Var G)
abbrev Terms (k : ℕ) (G : Type) := (Fin (k+1) × Label G) ⊕ Link k

def cell (i : Fin (k+1)) (s : Var G) : Ax k G := some (i,s)
def site (i : Fin (k+1)) (a : Label G) : Terms k G := .inl (i,a)
def hub (k : ℕ) (G : Type) : Terms k G := .inr (.inl ())
def summit (G : Type) (i : Fin (k+1)) (b : Bool) : Terms k G := .inr (.inr (.inl (i,b)))
def edge (G : Type) (i : Fin k) (b : Bool) : Terms k G := .inr (.inr (.inr (i,b)))

def graft (k : ℕ) (L₀ : Coeff G (FQ d)) :=
  joinCoeff (k+1) (Cover.Coords.coeff L₀) (ones d k)
def monoms (k q M : ℕ) (G : Type) : Terms k G → Index (Ax k G) :=
  joinIndex (powers q) (DSWBlock.Phase.Count.links G M)
def amplify (k : ℕ) (L₀ : Coeff G (FQ d)) (a : Terms k G) := teich d (graft k L₀ a)

def gauges (k : ℕ) (h : ℝ) (v : Var G → ℝ) : Ax k G → ℝ
  | none => h
  | some p => v p.2

lemma site_value (h : ℝ) (v : Var G → ℝ) (i : Fin (k+1)) (m : Index (Var G)) :
    value (gauges k h v) (chainEmbIdx i m) = value v m := by
  rw [value,Fintype.prod_option,Fintype.prod_prod_type]
  simp only [chainEmbIdx,gauges,pow_zero,one_mul]
  rw [prod_eq_single i]
  · simp [value]
  · intro j _ hj;simp [hj]
  simp

lemma site_term (h : ℝ) (v : Var G → ℝ) (i : Fin (k+1)) (a : Label G) :
    value (gauges k h v) (monoms k q M G (site i a))=value v (powers q a) :=
  site_value h v i _

end DSWBlock.Phase.Design

end

end zLdJoin

section zLdElim

/-! Eliminators for the four types of terms and the three types of non-logarithmic coordinates. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma term_cases {P : Terms k G → Prop} (a : Terms k G)
    (vertex : ∀ i t, P (site i t)) (constant : P (hub k G))
    (power : ∀ i b, P (summit G i b)) (pair : ∀ i b, P (edge G i b)) : P a := by
  rcases a with ⟨i,t⟩|⟨⟩|⟨i,b⟩|⟨i,b⟩
  · exact vertex i t
  · exact constant
  · exact power i b
  exact pair i b

lemma cell_cases {P : Ax k G → Prop} (t : Ax k G)
    (log : P none)
    (plane : ∀ i b, P (cell i (base b)))
    (source : ∀ i u, P (cell i (src u)))
    (target : ∀ i u, P (cell i (dst u))) : P t := by
  rcases t with _|⟨i,b|u|u⟩
  · exact log
  · exact plane i b
  · exact source i u
  exact target i u

lemma log_low (k q M : ℕ) (G : Type) [Fintype G] (a : Terms k G) :
    monoms k q M G a none ≤ 1 := by
  cases a using term_cases
  · exact Nat.zero_le 1
  all_goals exact le_rfl

end DSWBlock.Phase.Design

end

end zLdElim

section zLdRadius

/-! The two radius regimes are compatible with the same degree M. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

structure Band (L₀ : Coeff G (FQ d)) (q M : ℕ) (C h x : ℝ) (v₀ : Var G → ℝ) : Prop where
  phase : Slice L₀ q C v₀
  degree : Usable M
  high : γ⁻¹ < C
  base : ∀ b, v₀ (base b)=x
  radius : 1<x
  low : 0<h
  peak : C < h*x^M
  speed : max 1 h*x^M < maxDist pz

structure Bands (L₀ : Coeff G (FQ d)) (q M : ℕ) where
  C : ℝ
  h : Bool → ℝ
  x : Bool → ℝ
  v : Bool → Var G → ℝ
  band : ∀ b, Band L₀ q M C (h b) (x b) (v b)
  lower : h false < 1
  upper : C < h true
  tiny : ‖(pz:K)‖*(x true*x true)<1

lemma Band.full (hB : Band L₀ q M C h x v₀) : γ⁻¹ < h*x^M := hB.high.trans hB.peak

lemma Band.cost (hB : Band L₀ q M C h x v₀) : C < maxDist pz :=
  hB.peak.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 h)
    (pow_nonneg (zero_lt_one.trans hB.radius).le M)).trans_lt hB.speed)

end DSWBlock.Phase.Design

end

end zLdRadius

section zLdSmall

/-! Choosing the inner radius as an Mth root without losing the residue condition on M. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma small_power (hH : 1<H) {P : ℝ → Prop} (hP : ∀ᶠ x : ℝ in 𝓝[>] 1, P x) :
    ∃ (M : ℕ) (x : ℝ), Usable M ∧ 1<x ∧ x^M=H ∧ P x := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt H hb
  let M := pz*(n+1)+2
  have hm : 0<M := by unfold M;omega
  have hn' : n≤M := by
    have hh := Nat.le_mul_of_pos_left (n+1) pprime.pos
    unfold M;omega
  let x := H^((M:ℝ)⁻¹)
  have hx : 1<x := Real.one_lt_rpow hH (by positivity)
  have he : x^M=H := Real.rpow_inv_natCast_pow (zero_lt_one.trans hH).le hm.ne'
  refine ⟨M,x,usable _ (Nat.succ_pos _),hx,he,hs ⟨hx,?_⟩⟩
  by_contra! he'
  have hh := (pow_le_pow_right₀ hb.le hn').trans
    (pow_le_pow_left₀ (zero_lt_one.trans hb).le he' M)
  exact hn.not_ge (hh.trans he.le)

lemma inner_band (hY : γ⁻¹ < Y) (hy : Y<C) (hC : C<H) (hH : H < maxDist pz)
    (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d) :
    ∃ (M : ℕ) (h x : ℝ), Band L₀ (pz^d) M C h x (stretch w Y x) ∧ h<1 := by
  have hc := (gamma_one.trans hY).trans hy
  have hh := hc.trans hC
  obtain ⟨M,x,hM,hx,he,ha⟩ := small_power hh (admissible hY hy hs hd hq)
  have hp := zero_lt_one.trans hh
  obtain ⟨h,hb,h₁⟩ := exists_between ((div_lt_one hp).mpr hC)
  refine ⟨M,h,x,⟨ha,hM,hY.trans hy,stretch_base _ _ _,hx,
    (div_pos (zero_lt_one.trans hc) hp).trans hb,?_,?_⟩,h₁⟩
  · rw [he];exact (div_lt_iff₀ hp).mp hb
  rw [max_eq_left h₁.le,he,one_mul]
  exact hH

end DSWBlock.Phase.Design

end

end zLdSmall

section zLdChoose

/-! Choosing the outer radius and both sets of weights at the common power. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma outer_band (hY : γ⁻¹ < Y) (hy : Y<C) (hC : C<H) (hH : H < maxDist pz)
    (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d) (hm : Usable M) :
    ∃ x, Band L₀ (pz^d) M C H x (stretch w Y x) ∧ ‖(pz:K)‖*(x*x)<1 := by
  have hh := ((gamma_one.trans hY).trans hy).trans hC
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 1, H*x^M < maxDist pz :=
    (show Continuous fun x : ℝ => H*x^M by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hH))
  have h₂ : ∀ᶠ x : ℝ in 𝓝[>] 1, ‖(pz:K)‖*(x*x)<1 :=
    (show Continuous fun x : ℝ => ‖(pz:K)‖*(x*x) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using prime_small))
  obtain ⟨x,⟨hx,ha⟩,hb,hc⟩ := ((bigger.and (admissible hY hy hs hd hq)).and (h₁.and h₂)).exists
  refine ⟨x,⟨ha,hm,hY.trans hy,stretch_base _ _ _,hx,zero_lt_one.trans hh,?_,?_⟩,hc⟩
  · exact hC.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hh).le (one_le_pow₀ hx.le))
  rwa [max_eq_right hh.le]

lemma choose_bands (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d) :
    ∃ M, Nonempty (Bands L₀ (pz^d) M) := by
  obtain ⟨C,hc₁,hc₂⟩ := exists_between gamma_gap
  obtain ⟨Y,hy₁,hy₂⟩ := exists_between hc₁
  obtain ⟨H,hh₁,hh₂⟩ := exists_between hc₂
  obtain ⟨M,h,x,hi,hl⟩ := inner_band hy₁ hy₂ hh₁ hh₂ hs hd hq
  obtain ⟨y,ho,ht⟩ := outer_band hy₁ hy₂ hh₁ hh₂ hs hd hq hi.degree
  exact ⟨M,⟨C,(fun b => if b then H else h),(fun b => if b then y else x),
    (fun b => stretch w Y (if b then y else x)),(by rintro (_|_);exact hi;exact ho),
    hl,hh₁,ht⟩⟩

end DSWBlock.Phase.Design

end

end zLdChoose

section zLdLogAxis

/-! The Laurent pivots overlap only in the invertible variable. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

def logPower (q M : ℕ) : Ax k G → Index (Ax k G)
  | none => 0
  | some (i,.inl b) => coord none + (M-1) • coord (cell i (base b))
  | some (i,.inr (.inl u)) => coord (cell i (dst u))
  | some (i,.inr (.inr u)) => q • coord (cell i (src u))

def swapFiber : Var G → Var G
  | .inl b => base b
  | .inr (.inl u) => dst u
  | .inr (.inr u) => src u

lemma swap_twice (t : Var G) : swapFiber (swapFiber t)=t := by
  rcases t with b|u|u <;>rfl

lemma touches (q M : ℕ) (i j : Fin (k+1)) (s t : Var G)
    (h : logPower q M (cell i s) (cell j t)≠0) : i=j ∧ swapFiber s=t := by
  rcases s with b|u|u <;>
    simp only [cell,logPower,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord] at h <;>
    simp [cell] at h <;>simp [swapFiber] <;>grind

def logAxis (q M : ℕ) (t : Ax k G) := pos {none} (logPower q M t)

lemma log_disjoint (k q M : ℕ) (G : Type) [Fintype G] :
    DisjointAt {none} {none} (logAxis (G:=G) (k:=k) q M) := by
  rintro (_|⟨i,s⟩) hi (_|⟨j,t⟩) hj hn (_|⟨l,u⟩) hl <;>simp only [mem_singleton,reduceCtorEq,not_false_eq_true,not_true_eq_false] at hi hj hl <;>try contradiction
  simp only [logAxis,pos_at,Nat.cast_eq_zero]
  by_contra! he
  obtain ⟨ha,hb⟩ := touches q M i l s u he.1
  obtain ⟨hc,hd⟩ := touches q M j l t u he.2
  have heq := congrArg swapFiber (hb.trans hd.symm)
  rw [swap_twice,swap_twice] at heq
  exact hn (by rw [heq,ha,hc])

end DSWBlock.Phase.Design

end

end zLdLogAxis

section zLdShapes

/-! Each coupling monomial has one copy of the logarithmic variable. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma hub_exact (k q M : ℕ) (G : Type) :
    monoms k q M G (hub k G)=coord none := by
  funext t
  cases t <;>simp [coord] <;>rfl

lemma summit_exact (q M : ℕ) (G : Type) (i : Fin (k+1)) (b : Bool) :
    monoms k q M G (summit G i b)=coord none+M • coord (cell i (base b)) := by
  funext t
  cases t with
  | none => simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord];simp [cell];rfl
  | some t =>
    change (M • coord (i,base b)) t=_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord]
    simp [cell]

lemma edge_exact (q M : ℕ) (G : Type) (i : Fin k) (b : Bool) :
    monoms k q M G (edge G i b)=coord none+
      (coord (cell i.castSucc (base b))+coord (cell i.succ (base b))) := by
  funext t
  cases t with
  | none => simp [cell,coord];rfl
  | some t =>
    change coord (i.castSucc,base b) t+coord (i.succ,base b) t=_
    by_cases ha : t=(i.castSucc,base b) <;>by_cases hb : t=(i.succ,base b) <;> simp [cell,coord,ha,hb]

lemma amplify_hub (k : ℕ) (L₀ : Coeff G (FQ d)) : amplify k L₀ (hub k G)=1 :=
  map_one (teich d)
lemma amplify_summit (L₀ : Coeff G (FQ d)) (i : Fin (k+1)) (b : Bool) :
    amplify k L₀ (summit G i b)=1 := map_one (teich d)
lemma amplify_edge (L₀ : Coeff G (FQ d)) (i : Fin k) (b : Bool) :
    amplify k L₀ (edge G i b)=1 := map_one (teich d)

end DSWBlock.Phase.Design

end

end zLdShapes

section zLdImage

/-! Embedding the single-row pivots into any row of a chain. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma emb_add (i : Fin k) (s t : Index I) :
    chainEmbIdx i (s+t)=chainEmbIdx i s+chainEmbIdx i t := by
  funext j
  rcases j with _|⟨j,u⟩ <;>simp [chainEmbIdx] <;>split <;>simp

lemma emb_mul (i : Fin k) (m : ℕ) (s : Index I) :
    chainEmbIdx i (m • s)=m • chainEmbIdx i s := by
  funext j
  rcases j with _|⟨j,u⟩ <;>simp only [chainEmbIdx,Pi.smul_apply,smul_eq_mul] <;>simp

lemma emb_coord (i : Fin (k+1)) (s : Var G) :
    chainEmbIdx i (coord s)=coord (cell i s) := by
  funext j
  rcases j with _|⟨j,u⟩
  · simp [chainEmbIdx,coord,cell]
  by_cases h : j=i <;>simp [chainEmbIdx,coord,cell,h]

lemma site_src (i : Fin (k+1)) (u : G) :
    monoms k q M G (site i (.inl (false,u)))=
      coord (cell i (src u))+logPower q M (cell i (src u)) := by
  change chainEmbIdx i (powers q (.inl (false,u)))=_
  rw [(pivot_eq q u).1,emb_add,emb_coord]
  exact congrArg (_+·) (emb_coord i (dst u))

lemma site_dst (i : Fin (k+1)) (u : G) :
    monoms k q M G (site i (.inl (true,u)))=
      coord (cell i (dst u))+logPower q M (cell i (dst u)) := by
  change chainEmbIdx i (powers q (.inl (true,u)))=_
  rw [(pivot_eq q u).2,emb_add,emb_coord]
  change _ + chainEmbIdx i (q • coord (src u))=_
  rw [emb_mul,emb_coord]
  rfl

end DSWBlock.Phase.Design

end

end zLdImage

section zLdValues

/-! The four product weights are explicit in terms of two radii. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma hub_value (k q M : ℕ) (h : ℝ) (v : Var G → ℝ) :
    value (gauges k h v) (monoms k q M G (hub k G))=h := by
  rw [hub_exact,value_coord];rfl

lemma summit_value (q M : ℕ) (h : ℝ) (v : Var G → ℝ) (i : Fin (k+1)) (b : Bool) :
    value (gauges k h v) (monoms k q M G (summit G i b))=h*(v (base b))^M := by
  rw [summit_exact,value_add,value_smul,value_coord,value_coord];rfl

lemma edge_value (q M : ℕ) (h : ℝ) (v : Var G → ℝ) (i : Fin k) (b : Bool) :
    value (gauges k h v) (monoms k q M G (edge G i b))=h*(v (base b)*v (base b)) := by
  rw [edge_exact,value_add,value_add,value_coord,value_coord,value_coord];rfl

lemma site_size (h : ℝ) (v : Var G → ℝ) (i : Fin (k+1)) (a : Label G) (t : Var G) :
    sizeTerm (gauges k h v) (amplify k L₀ (site i a)) (monoms k q M G (site i a)) (cell i t)=
      sizeTerm v (lifted L₀ a) (powers q a) t := by
  rw [sizeTerm,sizeTerm,site_term]
  have ht : monoms k q M G (site i a) (cell i t) = powers q a t :=
    if_pos rfl
  rw [ht]
  rfl

lemma site_zero (i j : Fin (k+1)) (a : Label G) (t : Var G) (hn : i≠j) :
    monoms k q M G (site j a) (cell i t) = 0 := if_neg hn

end DSWBlock.Phase.Design

end

end zLdValues

section zLdSpeed

/-! Simultaneous speed bounds for every chain term, including the inner radius. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma Band.charges (B : Band L₀ q M C h x v₀) (a : Terms k G) :
    value (gauges k (max 1 h) v₀) (monoms k q M G a) < maxDist pz := by
  have hp := zero_lt_one.trans B.radius
  have hm := B.degree.1
  cases a using term_cases with
  | vertex i t => rw [site_term];exact (B.phase.small t).trans B.cost
  | constant =>
    rw [hub_value]
    exact (le_mul_of_one_le_right (le_max_iff.mpr (Or.inr B.low.le))
      (one_le_pow₀ B.radius.le)).trans_lt B.speed
  | power i b => rw [summit_value,B.base];exact B.speed
  | pair i b =>
    rw [edge_value,B.base,←sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B.radius.le hm.le)
      (B.low.le.trans (le_max_right _ _))).trans_lt B.speed

def profile (B : Bands L₀ q M) (k : ℕ) : Radii Bool (Ax k G) :=
  fun b i => ⟨gauges k (B.h b) (B.v b) i, by
    cases i with
    | none => exact (B.band b).low
    | some p => exact zero_lt_one.trans ((B.band b).phase.outer p.2)⟩

lemma Bands.speed (B : Bands L₀ q M) (k : ℕ) :
    Speed (profile B k) (graft k L₀) (amplify k L₀) (monoms k q M G) := by
  apply speed_of_upper (fun b => gauges k (max 1 (B.h b)) (B.v b))
  · rintro b (_|p)
    · exact le_max_left _ _
    exact ((B.band b).phase.outer p.2).le
  · rintro b (_|p)
    · exact le_max_right _ _
    exact le_rfl
  exact fun b => (B.band b).charges

end DSWBlock.Phase.Design

end

end zLdSpeed

section zLdSummit

/-! The pure powers dominate in each base coordinate. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma gauges_pos (B : Band L₀ q M C h x v₀) (k : ℕ) (t : Ax k G) :
    0 ≤ gauges k h v₀ t := by
  cases t with
  | none => exact B.low.le
  | some t => exact (zero_lt_one.trans (B.phase.outer t.2)).le

lemma amplified_small (k : ℕ) (L₀ : Coeff G (FQ d)) (a : Terms k G) :
    ‖amplify k L₀ a‖ ≤ 1 := lift_bound _

lemma summit_size (B : Band L₀ q M C h x v₀) (i : Fin (k+1)) (b : Bool) :
    sizeTerm (gauges k h v₀) (amplify k L₀ (summit G i b))
      (monoms k q M G (summit G i b)) (cell i (base b))=h*x^M := by
  rw [sizeTerm,summit_value,B.base,amplify_summit,norm_one,summit_exact]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord]
  simp [cell,B.degree.2.1]

lemma summit_off {i j : Fin (k+1)} {b c : Bool} (hne : summit G i b ≠ summit G j c) :
    monoms k q M G (summit G i b) (cell j (base c))=0 := by
  have hn : cell j (base c) ≠ (cell i (base b) : Ax k G) := by
    simp only [cell,base,Option.some.injEq,Prod.mk.injEq,Sum.inl.injEq]
    rintro ⟨rfl,rfl⟩
    exact hne rfl
  rw [summit_exact]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord,if_neg hn,mul_zero,add_zero]
  simp [cell]

end DSWBlock.Phase.Design

end

end zLdSummit

section zLdRow

/-! All off-row and coupling monomials disappear from each fiber derivative. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma cell_inj (i j : Fin (k+1)) (t u : Var G) : cell i t=cell j u ↔ i=j ∧ t=u := by
  simp [cell]

lemma row_zero (M q : ℕ) (i : Fin (k+1)) {t : Var G} (ht : t ∉ ground G) (a : Terms k G)
    (ha : ∀ u, a≠site i u) : monoms k q M G a (cell i t)=0 := by
  have ht' (b : Bool) : t≠base b := fun e => ht (e ▸ grounds G b)
  cases a using term_cases with
  | vertex j u =>
    exact site_zero i j u t (by intro e;subst j;exact ha u rfl)
  | constant => rw [hub_exact];simp [cell,coord]
  | power j b =>
    rw [summit_exact]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord]
    simp [cell,ht']
  | pair j b => rw [edge_exact];simp [cell,ht',coord]

lemma row_leads {t : Var G} (ht : t ∉ ground G) (h : ℝ) (M : ℕ)
    {a : Label G} (ha : Leads v₀ (lifted L₀) (powers q) t a) (i : Fin (k+1)) :
    Leads (gauges k h v₀) (amplify k L₀) (monoms k q M G) (cell i t) (site i a) := by
  unfold Leads
  rw [site_size]
  refine ⟨ha.1,fun b hb => ?_⟩
  by_cases he : ∃ u, b=site i u
  · obtain ⟨u,rfl⟩ := he
    rw [site_size]
    exact ha.2 u (fun h => hb (by rw [h]))
  push Not at he
  rw [sizeTerm,row_zero _ _ _ ht _ he,Nat.cast_zero,norm_zero,zero_mul,zero_mul]
  exact (zero_lt_one.trans gamma_one).trans ha.1

end DSWBlock.Phase.Design

end

end zLdRow

section zLdPeak

/-! Dominance in the two remaining coordinates in each row. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma Band.summit_leads (B : Band L₀ q M C h x v₀) (i : Fin (k+1)) (b : Bool) :
    Leads (gauges k h v₀) (amplify k L₀) (monoms k q M G)
      (cell i (DSWBlock.Phase.Count.base b)) (summit G i b) := by
  unfold Leads
  rw [summit_size B]
  refine ⟨B.full,fun t ht => ?_⟩
  have hl := sizeTerm_le (gauges_pos B k) (amplified_small k L₀ t)
    (monoms k q M G t) (cell i (DSWBlock.Phase.Count.base b))
  cases t using term_cases with
  | vertex j a =>
    rw [site_term] at hl
    exact hl.trans_lt ((B.phase.small a).trans B.peak)
  | constant =>
    rw [hub_value] at hl
    have hm := B.degree.1
    exact hl.trans_lt (lt_mul_of_one_lt_right B.low (one_lt_pow₀ B.radius (by omega)))
  | power j c =>
    rw [sizeTerm,summit_off ht,Nat.cast_zero,norm_zero,zero_mul,zero_mul]
    exact (zero_lt_one.trans gamma_one).trans B.full
  | pair j c =>
    rw [edge_value,B.base,←sq] at hl
    exact hl.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ B.radius B.degree.1) B.low)

end DSWBlock.Phase.Design

end

end zLdPeak

section zLdShift

/-! The distinguished row monomials after subtracting one derivative exponent. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

def leader (k : ℕ) (G : Type) : Ax k G → Terms k G
  | none => hub k G
  | some (i,.inl b) => summit G i b
  | some (i,.inr (.inl u)) => site i (.inl (false,u))
  | some (i,.inr (.inr u)) => site i (.inl (true,u))

lemma log_leads (B : Band L₀ q M C h x v₀) (t : Ax k G) (ht : t≠none) :
    Leads (gauges k h v₀) (amplify k L₀) (monoms k q M G) t (leader k G t) := by
  cases t using cell_cases with
  | log => exact (ht rfl).elim
  | plane i b => exact B.summit_leads i b
  | source i u => exact row_leads (sources u) h M (B.phase.sources u) i
  | target i u => exact row_leads (targets u) h M (B.phase.targets u) i

lemma log_shift (hM : 2<M) (q : ℕ) (t : Ax k G) (ht : t≠none) :
    monoms k q M G (leader k G t) = coord t + logPower q M t := by
  cases t using cell_cases with
  | log => exact (ht rfl).elim
  | source i u => exact site_src i u
  | target i u => exact site_dst i u
  | plane i b =>
    change monoms k q M G (summit G i b) =
      coord (cell i (base b)) + (coord none + (M-1) • coord (cell i (base b)))
    rw [summit_exact,add_left_comm,add_comm (coord (cell i (base b))) ((M-1) • _),←succ_nsmul,Nat.sub_add_cancel (by omega : 1≤M)]

end DSWBlock.Phase.Design

end

end zLdShift

section zLdSeparation

/-! Disjoint dominant monomials at any family of admissible radii. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

lemma shift_pos {t : Ax k G} (ht : t≠none) (hM : 2<M) (q : ℕ) :
    pos {none} (monoms k q M G (leader k G t)) =
      eps {none} t + logAxis q M t := by
  rw [log_shift hM q t ht]
  exact Subtype.ext (funext fun i => by simp [eps,ht,logAxis])

lemma full_separation {r : Radii J (Ax k G)} [Nonempty J]
    (hr : ∀ j, ∃ h x v₀, Band L₀ q M C h x v₀ ∧
      (fun i => (r j i).val)=gauges k h v₀) :
    Separated (amplify k L₀) (monoms k q M G) r {none} (logAxis q M) := by
  refine ⟨log_disjoint k q M G,fun t ht => ?_⟩
  have hn : t≠none := by simpa using ht
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨_,_,_,B,_⟩ := hr j
  refine ⟨leader k G t,dominant_of_leads ?_,shift_pos hn B.degree.1 q⟩
  intro j'
  obtain ⟨h,x,v₀,B',e⟩ := hr j'
  rw [e]
  exact log_leads B' _ hn

end DSWBlock.Phase.Design

end

end zLdSeparation

section zLdExtra

/-! Adding a slightly smaller inner circle before inverting the derivative on negative powers. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
variable {C H h x : ℝ} {v₀ : Var G → ℝ}

structure Buffer (B : Bands L₀ q M) where
  z : ℝ
  smaller : z < B.h false
  band : Band L₀ q M B.C z (B.x false) (B.v false)

lemma spare (B : Bands L₀ q M) : Nonempty (Buffer B) := by
  have hf := B.band false
  have hp := pow_pos (zero_lt_one.trans hf.radius) M
  obtain ⟨z,hz,hb⟩ := exists_between ((div_lt_iff₀ hp).mpr hf.peak)
  have hh := hf.speed
  rw [max_eq_left B.lower.le] at hh
  exact ⟨z,hb,⟨hf.phase,hf.degree,hf.high,hf.base,hf.radius,
    (div_pos ((zero_lt_one.trans gamma_one).trans hf.high) hp).trans hz,(div_lt_iff₀ hp).mp hz,
    by rw [max_eq_left (hb.trans B.lower).le];exact hh⟩⟩

variable {B : Bands L₀ q M}

def wide (D : Buffer B) (k : ℕ) : Radii (Option Bool) (Ax k G)
  | none => fun i => ⟨gauges k D.z (B.v false) i,by
      cases i with
      | none => exact D.band.low
      | some p => exact zero_lt_one.trans (D.band.phase.outer p.2)⟩
  | some b => profile B k b

lemma wide_separation (D : Buffer B) (k : ℕ) :
    Separated (amplify k L₀) (monoms k q M G) (wide D k) {none} (logAxis q M) := by
  apply full_separation (C:=B.C)
  rintro (_|b)
  · exact ⟨_,_,_,D.band,rfl⟩
  exact ⟨_,_,_,B.band b,rfl⟩

lemma wide_outer (D : Buffer B) (k : ℕ) : Outer (wide D k) := by
  refine full_outer (j:=some true) (wide D k (some true)) ?_ (fun _ => rfl)
  rintro (_|p)
  · exact gamma_one.trans ((B.band true).high.trans B.upper)
  exact (B.band true).phase.outer p.2

end DSWBlock.Phase.Design

end

end zLdExtra
