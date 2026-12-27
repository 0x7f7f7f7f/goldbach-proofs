import Conjectures.SampleCompression.QuadraticBound.UniformDriving
import Conjectures.SampleCompression.QuadraticBound.QueryTicks
import Conjectures.SampleCompression.QuadraticBound.GlobalWalk
import Conjectures.SampleCompression.QuadraticBound.PublicLanding

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RowProjection

open Finset Potential Compactness GlobalStep GlobalPotential
open GuardedWalk GlobalWalk BinaryTrace Coupling PublicReset
open Return (Rows old column)
open Teaching.TraceEntropy
open scoped Classical

variable {A B W U V I T Z : Type} [Fintype A] [Fintype B] [Fintype W]

def ExactAt (s : W → U) (mark : W → Option I) (send : W → V)
    (u : U) (k : I) (v : V) : Prop :=
  ∀ w, send w = v ↔ s w = u ∧ mark w = some k

theorem cut_eq {s : W → U} {mark : W → Option I} {send : W → V}
    {u : U} {k : I} {v : V} (eq : ExactAt s mark send u k v)
    (p : Law W) [DecidableEq V] [DecidableEq (U × Option I)] :
    cut p.prob send v = cut p.prob (report s mark) (u,some k) := by
  funext w
  simp only [cut,eq w,report,Prod.mk.injEq]

theorem weight_eq {s : W → U} {mark : W → Option I} {send : W → V}
    {u : U} {k : I} {v : V} (eq : ExactAt s mark send u k v)
    (p : Law W) [DecidableEq V] :
    push p.prob send v = BinaryTrace.weight p s mark u k := by
  letI : DecidableEq (U × Option I) := fun a b => Classical.propDecidable (a = b)
  exact congrArg mass (cut_eq eq p)

theorem given_eq {s : W → U} {mark : W → Option I} {send : W → V}
    {u : U} {k : I} {v : V} (eq : ExactAt s mark send u k v) (p : Law W) :
    given p send v = given p (report s mark) (u,some k) := by
  letI : DecidableEq (U × Option I) := fun a b => Classical.propDecidable (a = b)
  have he := cut_eq eq p
  have hp : push p.prob send v = push p.prob (report s mark) (u,some k) :=
    congrArg mass he
  apply GuardedWalk.law_ext
  by_cases hv : 0 < push p.prob send v
  · have hk := hv.trans_eq hp
    funext w
    rw [given_positive _ _ _ hv,given_positive _ _ _ hk,he,hp]
  · have hk : ¬0 < push p.prob (report s mark) (u,some k) := hp ▸ hv
    rw [given,given,dite_eq_right hv,dite_eq_right hk]

section Push
variable [DecidableEq B]

theorem blend_push (p : Law W) (m : W → Law A) (r : W → Law B) (π : A → B)
    (proj : ∀ w, push (m w).prob π = (r w).prob) :
    push (Cross.blend p m).prob π = (Cross.blend p r).prob := by
  funext b
  simp only [Cross.blend,push,mass,cut,← sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum]
  have h := congrFun (proj w) b
  simp only [push,mass,cut,← sum_filter] at h
  rw [h]

theorem mean_push {s : W → U} {mark : W → Option I} {send : W → V}
    {u : U} {k : I} {v : V} (eq : ExactAt s mark send u k v)
    (p : Law W) {D : Type} (run : W → Permanent.Run I A T D)
    (r : W → Law B) (π : A → B)
    (proj : ∀ w, push (run w).path.final.prob π = (r w).prob) :
    push (BinaryTrace.mean p s mark run u k).prob π = (posterior p send r v).prob := by
  rw [posterior,given_eq eq]
  exact blend_push _ (fun w => (run w).path.final) r π proj

theorem obs_push [Fintype Z] [DecidableEq Z] {m : Law A} {p : Law B}
    (π : A → B) (proj : push m.prob π = p.prob) (z : B → Z) :
    obs m (z ∘ π) = obs p z := by
  rw [obs_entropy,obs_entropy,← MenuSeed.push_comp,proj]

end Push

section Physical
variable [DecidableEq Z] {z : B → Z} {N : ℕ}

abbrev Atom (z : B → Z) (N : ℕ) := Space N (Fiber z)

def row (a : Atom z N) : B := a.2.2.val

omit [DecidableEq Z] [Fintype B] in
theorem parent_of_row (a : Atom z N) : z (row a) = a.1 := a.2.2.property

variable [Fintype Z] [DecidableEq B]

theorem physical_push (w : Law Z) (s : Family z N) :
    push (mix w s).prob row = (assemble w s).prob := by
  funext h
  simpa [push,mass,cut,row,mul_ite] using! QueryWalk.row_sum w s
    (fun i => if i = h then 1 else 0)
end Physical

section Records
variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X} {q : Law ↥H}
    {l N : ℕ} {L : List ↥S}

theorem answers_iff (hl : L.length ≤ l) (i j : Rows q) :
    answers (column q) l L i = answers (column q) l L j ↔
      old q L.toFinset i = old q L.toFinset j := by
  rw [Return.old_iff]
  constructor
  · intro he x hx
    obtain ⟨n,rfl⟩ := List.get_of_mem (List.mem_toFinset.mp hx)
    have h := congrFun he ⟨n.val,n.isLt.trans_le hl⟩
    simpa only [answers,dite_eq_left n.isLt] using h
  · intro he
    funext n
    by_cases hn : n.val < L.length
    · simp only [answers,dite_eq_left hn]
      exact he _ (List.mem_toFinset.mpr (List.get_mem _ _))
    · simp only [answers,dite_eq_right hn]

variable {z : Rows q → Z} {E : Finset ↥S}

abbrev Joint (z : Rows q → Z) (E : Finset ↥S) (N : ℕ) :=
  Atom (label z (old q E)) N

abbrev read (z : Rows q → Z) (E : Finset ↥S) (N : ℕ) :=
  QueryWalk.liftRead (n := N) (label z (old q E)) (column (S := S) q)

theorem parent_iff (i j : Joint z E N) :
    i.1 = j.1 ↔ (z (row i), old q E (row i)) = (z (row j), old q E (row j)) := by
  rw [← parent_of_row i,← parent_of_row j]
  exact ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩

theorem read_iff (hl : L.length ≤ l) (i j : Joint z E N) :
    answers (read z E N) l L i = answers (read z E N) l L j ↔
      old q L.toFinset (row i) = old q L.toFinset (row j) :=
  answers_iff hl (row i) (row j)

variable [DecidableEq Z]

theorem output_push (P : Law (Rows q)) (u : Stage z (old q E) N) :
    push (mix (weights (label z (old q E)) P) u).prob row = (output P u).prob :=
  physical_push _ _

variable {s : W → U} {mark : W → Option I} {send : W → V}
    {u : U} {k : I} {v : V}
    {p : Law W} {P : Law (Rows q)} {st : W → Stage z (old q E) N}
    {run : W → Permanent.Run I (Joint z E N) T (List ↥S)}

theorem posterior_push (eq : ExactAt s mark send u k v)
    (land : ∀ w, (run w).path.final = mix (weights (label z (old q E)) P) (st w)) :
    push (BinaryTrace.mean p s mark run u k).prob row =
      (posterior p send (fun w => output P (st w)) v).prob := by
  apply mean_push eq
  intro w
  rw [land]
  exact output_push P _

variable [Fintype Z]

theorem answer_entropy (hl : L.length ≤ l) (m : Law (Joint z E N))
    (r : Law (Rows q)) (proj : push m.prob row = r.prob) :
    Teaching.TraceEntropy.cond m Sigma.fst (answers (read z E N) l L) =
      Teaching.TraceEntropy.cond r (fun i => (z i,old q E i)) (old q L.toFinset) := by
  unfold Teaching.TraceEntropy.cond
  rw [← obs_push row proj (fun i => ((z i,old q E i),old q L.toFinset i)),
      ← obs_push row proj (fun i => (z i,old q E i))]
  congr 1
  · apply obs_eq
    · intro i j he
      exact Prod.ext ((parent_iff i j).mp (Prod.mk.inj he).1)
        ((read_iff hl i j).mp (Prod.mk.inj he).2)
    · intro i j he
      exact Prod.ext ((parent_iff i j).mpr (Prod.mk.inj he).1)
        ((read_iff hl i j).mpr (Prod.mk.inj he).2)
  · exact obs_eq m (fun i j => (parent_iff i j).mp) (fun i j => (parent_iff i j).mpr)

theorem entropy_eq (eq : ExactAt s mark send u k v)
    (land : ∀ w, (run w).path.final = mix (weights (label z (old q E)) P) (st w))
    (hl : L.length ≤ l) :
    Teaching.TraceEntropy.cond (BinaryTrace.mean p s mark run u k) Sigma.fst
      (answers (read z E N) l L) =
    Teaching.TraceEntropy.cond (posterior p send (fun w => output P (st w)) v)
      (fun i => (z i,old q E i)) (old q L.toFinset) :=
  answer_entropy hl _ _ (posterior_push eq land)

def Selected (p : Law W) (s : W → U) (mark : W → Option I)
    (P : Law (Rows q)) (st : W → Stage z (old q E) N)
    (run : W → Permanent.Run I (Joint z E N) T (List ↥S))
    (l : ℕ) (gain cap : ℝ) : Prop :=
  ∃ (reject : U → I → Bool) (choose : U → I → List ↥S),
    rejected p s mark reject ≤ cap ∧
    (∀ u k, (choose u k).length ≤ l) ∧
    ∀ {V : Type} [DecidableEq V] (send : W → V) (u : U) (k : I) (v : V),
      ExactAt s mark send u k v → 0 < push p.prob send v → reject u k = false →
      (∃ w, 0 < p.prob w ∧ send w = v ∧ (run w).table = choose u k) ∧
      (choose u k).toFinset.card ≤ l ∧
      gain ≤ Teaching.TraceEntropy.cond (posterior p send (fun w => output P (st w)) v)
        (fun i => (z i,old q E i)) (old q (choose u k).toFinset)

theorem select {gain cap : ℝ}
    (land : ∀ w, (run w).path.final = mix (weights (label z (old q E)) P) (st w))
    (columns : ∃ (reject : U → I → Bool) (choose : U → I → List ↥S),
      rejected p s mark reject ≤ cap ∧
      (∀ u k, (choose u k).length ≤ l) ∧
      ∀ u k, 0 < BinaryTrace.weight p s mark u k → reject u k = false →
        (∃ w, 0 < p.prob w ∧ s w = u ∧ mark w = some k ∧ (run w).table = choose u k) ∧
        gain ≤ Teaching.TraceEntropy.cond (BinaryTrace.mean p s mark run u k) Sigma.fst
          (answers (read z E N) l (choose u k))) :
    Selected p s mark P st run l gain cap := by
  obtain ⟨reject,choose,bad,len,offer⟩ := columns
  refine ⟨reject,choose,bad,len,?_⟩
  intro V _ send u k v eq hp ok
  have hw := hp.trans_eq (weight_eq eq p)
  obtain ⟨⟨w,hw,hs,hk,hc⟩,ent⟩ := offer u k hw ok
  exact ⟨⟨w,hw,(eq w).mpr ⟨hs,hk⟩,hc⟩,
    (List.toFinset_card_le _).trans (len u k), ent.trans_eq (entropy_eq eq land (len u k))⟩

section Uniform
open UniformDriving
variable {D : Type} [Fintype D] [LinearOrder I] [Fintype I] [Fintype T] [DecidableEq T]
    {m : ℕ} {B θ Vw Vs Vf : ℝ} {hn : 0 < N} {cuts : Finset ℕ}
    {M : Machine N (Joint z E N) B} {budget : Permanent.Budget I}
    {mark : Word N m → Option I} {X₀ : Word N m → Permanent.Run I (Joint z E N) T (List ↥S)}
    {st₀ : Word N m → Stage z (old q E) N}

theorem uniform_rows (step : D → Driving.Coin N → D) (x : D)
    (d : Schedule M hn (fun w => (X₀ w).path) cuts)
    (ref : (↥cuts → D) → I → Joint z E N → ℝ) (hp : Cross.positive M.initial)
    (ht : 0 < θ) (hN : 2 * (lengthBound budget θ : ℝ) ≤ budget.N)
    (hη : 0 < budget.η) (hd : 0 < budget.δ) (hB : 0 < B) (hr : 2*(12*B) ≤ 1/2)
    (hw : 0 ≤ Vw) (hm : 0 < Real.log 2 - 2*Vw) (hf : 0 ≤ Vf)
    (stops : ∀ w k, mark w = some k →
      Early budget M.initial (ref (skeleton hn step x cuts w)) Sigma.fst (read z E N) θ k (X₀ w))
    (window : ∀ k, ((d.right k - d.left k : ℕ) : ℝ) * (2*(12*B))^2 ≤ Vw)
    (pay : m*(2*(12*B))^2 ≤ Vs)
    (suffix : ∀ k, ((m - d.right k : ℕ) : ℝ) * Driving.moment N B ≤ Vf)
    (land : ∀ w, (X₀ w).path.final = mix (weights (label z (old q E)) P) (st₀ w)) :
    Selected (UniformDriving.law hn m) (skeleton hn step x cuts) mark P st₀ X₀
      (lengthBound budget θ) (budget.a / 68)
      (TransferLaw.allowance budget (2*(12*B)) (12*B) Vw Vs Vf) :=
  select land (UniformDriving.uniform_columns step x d ref hp ht hN hη hd hB hr hw hm hf
    stops window pay suffix)
end Uniform

end Records

end SampleCompression.RowProjection
end
