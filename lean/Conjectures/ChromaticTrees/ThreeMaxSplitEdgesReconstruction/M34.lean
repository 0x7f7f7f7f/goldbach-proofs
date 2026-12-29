import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M14
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M31
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M33

noncomputable section

-- === StanleyM3.Cross.SafePath ===
section
/-! Transport of a silent profile through a marked path. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}

inductive SafePath (B : TripleSeries) (V n : ℕ) : (Fin 3 → List RTree) → Prop where
  | nil : SafePath B V n (fun _ => [])
  | cons {W : Fin 3 → RTree} {P : Fin 3 → List RTree} {d : ℕ}
      (size : ∀ i,(W i).order=d) (frame : Safe B V n (cutP W))
      (next : SafePath B V n P) : SafePath B V n (fun i => W i :: P i)

theorem SafePath.append (h₁ : SafePath B₀ V n P) (h₂ : SafePath B₀ V n P₀) :
    SafePath B₀ V n (fun i => P i++P₀ i) := by
  induction h₁ with
  | nil => simpa only [List.nil_append]
  | cons hs hf _ ih => simp only [List.cons_append];exact .cons hs hf ih

theorem common_path (hc : ∑ i,B₀ i=0) (T : List RTree) :
    SafePath B₀ V n (fun _ => T) := by
  induction T with
  | nil => exact .nil
  | cons z T ih =>
    exact .cons (W:=fun _ => z) (fun _ => rfl) (safe_common hc (fun _ => rfl)) ih

theorem marked_completion {A : Fin 3 → R}
    (ha : Safe (pi0 F σ) V n (fun i => geom (A i))) (j : ℕ) :
    Safe (pi0 F σ) V n (fun i => geom (complete j (A i))) := by
  simp only [complete,map_sum,map_mul,geom_layer]
  apply safe_sum
  intro t _
  exact (ha.cell t).scale _

theorem frame_lower (hc : ∑ i,B₀ i=0) (hn : n≤2*V)
    (hs : ∀ i,(y i).order=a) (hx : ∀ i,x i=link (W i) (y i))
    (hw : Safe B₀ V n (cutP W)) (hp : Safe B₀ V n (cutP x)) :
    Safe B₀ V n (cutP y) := by
  have hq : Safe B₀ V n (cutP W*cutQ y) := by
    rw [show cutP W*cutQ y=cutP x from funext fun i => by
      rw [Pi.mul_apply,cutP,cutQ,cutP,hx,P_link,map_mul]]
    exact hp
  have hu : Safe B₀ V n (fun i => geom (y i).U) :=
    safe_common hc (fun i => geom_U ((hs i).trans (hs 0).symm))
  have he := (hq.cancel hw (cutP_zero _) hc hn).sub hu
  rw [show cutQ y-(fun i => geom (y i).U)=cutP y from funext fun i => by
    rw [Pi.sub_apply,cutQ,cutP,Q_eq,map_add,add_sub_cancel_right]] at he
  exact he

theorem frame_upper (hc : ∑ i,B₀ i=0) (hn : n≤2*V)
    (hs : ∀ i,(x i).order=a) (hx : ∀ i,x i=link (W i) (y i))
    (hw : Safe B₀ V n (cutP W)) (hp : Safe B₀ V n (cutP x))
    (hd : ∀ i,(W i).order=d) (hj : d≤j) (ha : 2*j<a)
    (he : Safe B₀ V n (cutE (a-d) (j-d) y)) (hb : B₀=pi0 F σ) :
    Safe B₀ V n (cutE a j x) := by
  subst B₀
  have hv : (fun i => geom (pderiv (a-j) (x i).P))=cutP W*cutE (a-d) (j-d) y := by
    funext i
    have hh := (W i).P_degree
    rw [hx,P_link,pderiv_mul,Connected.pderiv_of_degree
      (hh.trans (by rw [hd];omega : (W i).order<a-j)),zero_mul,zero_add,map_mul,
      Pi.mul_apply,cutP,cutE,show a-d-(j-d)=a-j by omega]
    rfl
  have h₀ : cutE a j x = cell (cutP x) j+(fun i => geom (pderiv (a-j) (x i).P))+
      (fun i => geom (complete j (pderiv (a-j) (x i).P))) := by
    funext i
    have ht := Connected.pderiv_Q (x i) (j:=j) (by rw [hs];omega)
    rw [hs] at ht
    rw [cutE,slope,ht,map_add,map_add,geom_layer,Pi.add_apply,Pi.add_apply,cell,cutP]
  have hm : Safe (pi0 F σ) V n (fun i => geom (pderiv (a-j) (x i).P)) := by
    rw [hv];exact hw.mul he hc hn
  rw [h₀]
  exact ((hp.cell j).add hm).add (marked_completion hm j)


theorem SafePath.mark (hf : SafePath (pi0 F σ) V n P)
    (hc : ∑ i,pi0 F σ i=0) (hn : n≤2*V)
    (ho : ∀ i,(x i).order=a) (hs : ∀ i,span (P i)=j) (ha : 2*j<a)
    (hx : ∀ i,x i=plug (P i) (y i)) (hp : Safe (pi0 F σ) V n (cutP x)) :
    Safe (pi0 F σ) V n (cutE a j x) := by
  induction hf generalizing x a j with
  | nil =>
    have he : j=0 := (hs 0).symm
    apply safe_common hc
    intro i
    rw [he,cutE,cutE,Nat.sub_zero,slope,slope,top_deriv (ho i),top_deriv (ho 0)]
  | @cons W P d hd hw _ ih =>
    let z := fun i => plug (P i) (y i)
    have he (i) : x i=link (W i) (z i) := hx i
    have hv (i) : d+span (P i)=j := by
      have hh := hs i
      simpa only [span,hd] using hh
    have ht (i) : (z i).order=a-d := by
      have hh := ho i
      rw [he,order_link,hd] at hh
      omega
    have hj : d≤j := by have := hv 0;omega
    have h₀ := frame_lower hc hn ht he hw hp
    have h₁ := ih ht (fun i => by have := hv i;omega) (by omega : 2*(j-d)<a-d)
      (fun _ => rfl) h₀
    exact frame_upper hc hn ho he hw hp hd hj ha h₁ rfl

end StanleyM3.Cross
end

-- === StanleyM3.Cross.SafeFrame ===
section
/-! A recorded segment inherits the coefficient relations through its own degree. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}

theorem Safe.through (h : Safe B₀ V (min n d) Y)
    (hd : ∀ i,(Y i).natDegree<d) (hb : ∀ i,(B₀ i).natDegree≤0) :
    Safe B₀ V n Y := by
  refine ⟨h.flat,?_⟩
  rcases le_total n d with hn|hn
  · simpa only [min_eq_left hn] using h.silent
  have hi := h.silent
  rw [min_eq_right hn] at hi
  have hh := degree_sum (n:=d-1) hb (fun i => Nat.le_sub_one_of_lt (hd i))
  rw [low_degree hi (hh.trans_lt (by have := hd 0;omega))]
  exact dvd_zero _

theorem Safe.constant_cancel (h : Safe B₀ V n (fun i => A*Y i)) (ha : A.coeff 0=1) :
    Safe B₀ V n Y := by
  have he := h.silent
  rw [dot_scale] at he
  exact ⟨fun i j => (h.flat i j).cancel (ha.trans_ne one_ne_zero),unit_cancel ha he⟩

variable (f : Record a 3 s c k w H K d₀ h₀ l h u v x y W₀ P₀)
variable (g₀ : Stage a k K d₀ h₀ α β x)
include f g₀

theorem Stage.segment_safe (hv : V≤α) (hs : X^(min n d₀) ∣ sigma0 F σ (cutE a K x)) :
    Safe (pi0 F σ) V n (cutP W₀) := by
  have he : Safe (pi0 F σ) V (min n d₀) (cutE a K x) :=
    ⟨(show Flat α (cutE a K x) from g₀.contact).mono hv,hs⟩
  let A := geom (off (P₀ 0))
  have hc (i : Fin 3) : Close d₀ (cutE a K x i) (A*cutP W₀ i) := by
    have ht := geom_close ((f.first (f.left_mem i)).trans (f.local_base 0 i))
    rw [map_mul] at ht
    exact ht
  have hh := hv.trans (g₀.order.trans g₀.high.le)
  have hp := he.transfer (Z:=fun i => A*cutP W₀ i)
    (fun i => (hc i).mono hh) (fun i => (hc i).mono (min_le_right ..))
  apply (hp.constant_cancel (geom_zero (off_zero _))).through
  · intro i
    exact (cutP_bound (f.size i)).trans_lt (by have := g₀.high;omega)
  intro i
  simp [pi0,iso]

theorem Stage.mark_safe (hv : V≤α) (hn : n≤2*V) (ht : ∑ i,pi0 F σ i=0)
    (hs : X^(min n d₀) ∣ sigma0 F σ (cutE a K x))
    (hf : SafePath (pi0 F σ) V n P₀) (hp : Safe (pi0 F σ) V n (cutP x)) :
    X^n ∣ sigma0 F σ (cutE a K x) := by
  have hm := g₀.segment_safe f hv hs
  have hh := hf.append (SafePath.cons f.size hm SafePath.nil)
  have h₁ (i) : span (P₀ i++[W₀ i])=K := by
    rw [← f.route_J];exact (f.present_J _ (f.left_mem i)).spec.1
  have h₂ (i) : x i=plug (P₀ i++[W₀ i]) (lower (x i) K) := by
    rw [← f.route_J];exact (f.present_J _ (f.left_mem i)).spec.2.symm
  exact (hh.mark ht hn f.left_order h₁ f.half_J h₂ hp).silent

end StanleyM3.Cross
end

-- === StanleyM3.Cross.LengthBound ===
section
/-! Close comparison at every earlier position excludes short predecessor segments. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (g₀ : Stage a k K d₀ h₀ α β x)

include p₀

theorem Probe.constant_zero : ∑ i,pi0 (gapE a (J+δ) x y) σ i=0 := by
  rw [const_sum,X_pow_dvd_iff.mp p₀.total σ (by have := p₀.positive;omega),map_zero]

theorem Probe.safe_earlier
    (hk : Kernel3 k σ κ (gapE a (J+δ) x y))
    (hv : V<d₀) (hn : n≤2*V) (hn' : n≤κ+V+1)
    (hb : K≤J) (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀) :
    SafePath (pi0 (gapE a (J+δ) x y) σ) V n P₀ := by
  induction hr with
  | first op f => exact common_path p₀.constant_zero _
  | @next K d₁ e₁ A g D W₁ U P₁ T h₀ f ih =>
    obtain ⟨α,β,hg⟩ := h₀.record.stage
    have hl := f.total
    have ht := f.short
    have hh := hg.bound
    have ha := hg.order
    have hd := hg.high
    have hv' : V<α := by omega
    have hk' := hg.beta_lt
    have hl' := hg.test p₀ (by omega)
    have hs := hk.null (Y:=cutE a K x) hg.contact (by omega : min n d₁ ≤ κ+α)
      (by omega) (mono_dvd hl' (by omega))
    have h₁ := hg.segment_safe h₀.record hv'.le hs
    have h₂ := (ih (by omega) (by omega)).append (SafePath.cons h₀.record.size h₁ SafePath.nil)
    have h₃ := h₂.append (common_path p₀.constant_zero T)
    rw [show join x K T=(fun i => P₁ i++[W₁ i]++T) from funext fun i => by
      rw [join,h₀.record.route_J]]
    exact h₃

theorem Probe.safe_input (hk : Kernel3 k σ κ (gapE a (J+δ) x y))
    (hn : n≤2*k) (hn' : n ≤ κ+k) (hv : V≤k) :
    Safe (pi0 (gapE a (J+δ) x y) σ) V n (cutP x) := by
  have hp := p₀.stop.trans p₀.short_delta
  have hm := p₀.mean (q:=3*k) (fun i => (p₀.late_diag p₀.delayed i).le)
    (n:=σ+n) (by omega) (by omega)
  exact ⟨p₀.profile_flat.mono hv,hk.null p₀.profile_flat hn' hn hm⟩

include g₀

theorem Stage.long_predecessor (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀)
    (hb : K≤J) (hk : 0<κ) (hl : κ<α)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) (cells (cutC K x) α))) :
    α+κ<d₀ := by
  have hv := g₀.alpha_lt
  have hp := g₀.order.trans_lt g₀.high
  have h₀ : cells (cutC K x) α=cells (cutE a K x) α :=
    funext fun i => (g₀.leading i).symm.coeff hp
  rw [h₀] at hh
  have hx := to_kernel p₀.vector p₀.total hk (hl.trans hv) hh
  have ht := g₀.test p₀ hb
  have he := hx.critical hk (hl.trans hv) hh g₀.contact hv (mono_dvd ht (by omega))
  by_contra! hD
  apply he.2
  have hh' := p₀.safe_earlier hx hp (by omega : α+κ+1≤2*α) (by omega) hb hr
  have hm := p₀.safe_input hx (by omega : α+κ+1≤2*k) (by omega) hv.le
  have h₁ := g₀.mark_safe hr.record le_rfl (by omega) p₀.constant_zero
    (mono_dvd he.1 (by omega)) hh' hm
  exact X_pow_dvd_iff.mp h₁ _ (Nat.lt_succ_self _)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.SpanPair ===
section
/-! Two consecutive paired positions, with both geometric sets of contacts. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}

structure SpanPair (a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ : ℕ)
    (l h u v : Multiset RTree) (x y W₀ : Fin 3 → RTree) (P₀ : Fin 3 → List RTree)
    (U : Fin 3 → RTree) (T : List RTree) : Prop
    extends Pieces a 3 s c k w H K d₀ h₀ A₀ g D l h u v x y W₀ P₀ U T where
  old : Stage a k K d₀ h₀ V V₀ x
  young : Stage a k (K+A₀) D (H-g) V₁ R₁ x

def cutAt (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) := lower (x i) j

def cutUpper (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) :=
  if j=0 then (1:Series) else geom (upper (x i) j).Q

theorem short_prefix (hj : Present z j) (hb : 2*(j+i) ≤ z.order)
    (hp : Present (lower z j) i) :
    lower (lower z j) i=lower z (j+i) := by
  have hv : span (route z j++route (lower z j) i)=j+i := by
    rw [span_append,hj.spec.1,hp.spec.1]
  have he : plug (route z j++route (lower z j) i) (lower (lower z j) i)=z := by
    rw [plug_append,hp.spec.2,hj.spec.2]
  exact (identify hb hv he).2.symm

theorem append_top {L : List RTree} (hL : L≠[]) (T : List RTree) :
    upperPath (T++L)=plug T (upperPath L) := by
  induction T with
  | nil => rfl
  | cons z T ih =>
    rw [List.cons_append,upperPath,ite_eq_right (by simp [hL]),ih,plug]

theorem upper_zero (x : Fin 3 → RTree) (j : ℕ) (i : Fin 3) :
    (cutUpper x j i).coeff 0=1 := by
  rw [cutUpper]
  split
  · simp
  exact geom_zero (((truncate_Q _) _ (upper (x i) j).order_pos).trans (P_zero _))

variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
include f

theorem SpanPair.nest : R₁<D ∧ D≤A₀ ∧ A₀≤V ∧ V<d₀ ∧ d₀≤k ∧ k≤K :=
  ⟨f.young.high,by have := f.total;omega,f.short.trans f.old.bound,
    f.old.order.trans_lt f.old.high,f.width,f.endpoint⟩

theorem SpanPair.below (i : Fin 3) : (cutAt x K i).order=a-K := f.left_below i

theorem SpanPair.known_join (i : Fin 3) :
    cutAt (cutAt x K) A₀ i=cutAt x (K+A₀) i :=
  short_prefix (f.present_J _ (f.left_mem i)) (f.next_half.le.trans_eq (f.left_order i).symm)
    (f.change.present _ (f.left_mem i))

theorem SpanPair.plenty : 2*(K+A₀)+k<a := by
  have hh := f.site.strong_room
  have hl := f.aw
  norm_num at hh
  omega

theorem SpanPair.after_room (hn : n≤H-g) :
    K<a-K-(A₀+n) ∧ 2*(A₀+n)<a-K ∧ V₁+R₁<d₀+(A₀+n) := by
  have hp := f.plenty
  have hv := f.young.bound
  have hu := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  omega

theorem SpanPair.current (i : Fin 3) :
    cutC (K+A₀) x i=cutC K x i * (geom (off T)*cutP U i) := by
  rw [cutC,product,f.route_join,join,off_append,off_append,off,off,mul_one,
    map_mul,map_mul,mul_assoc]
  rfl

end StanleyM3.Cross
end

-- === StanleyM3.Cross.PriorPath ===
section
/-! Positions before a new segment have a common upper tree and a common denominator in the quotient formula. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)

theorem last_member {p q r : List RTree} (he : p++[z]=q++r) (hr : r≠[]) : z∈r := by
  induction r using List.reverseRecOn with
  | nil => contradiction
  | append_singleton r w _ =>
    rw [← List.append_assoc] at he
    have h₀ := congrArg List.getLast? he
    simp at h₀
    simp [h₀]

theorem same_cutP (hy : ∀ i,(x i).order=a) (hh : 2*j≤a) (hd : n≤a-j)
    (hs : ∀ i t,SameThrough (x i) (x t) j)
    (hp : Present (x 0) j) (hf : Flat n (cutP x)) :
    Flat n (cutP (cutAt x j)) := by
  have hv (i) : Present (x i) j := ((hs 0 i).present _ le_rfl).mp hp
  have ht (i) : Close n (cutP x i) (cutC j x i * cutP (cutAt x j) i) := by
    have he := geom_close ((remove_path (hv i)).mono (show n≤(x i).order-j by rwa [hy]))
    rw [map_mul] at he;exact he
  intro i t
  have he := (ht i).symm.trans ((hf i t).trans (ht t))
  rw [cutC,(hs i t).product_eq le_rfl (hh.trans_eq (hy i).symm)] at he
  exact he.cancel ((geom_zero (product_zero ..)).trans_ne one_ne_zero)

include f

theorem SpanPair.before_cut (hb : b<A₀) (i t : Fin 3) :
    SameThrough (cutAt x K i) (cutAt x K t) b :=
  (f.change.prior _ (f.left_mem i) _ (f.left_mem t)).mono (by omega)

theorem SpanPair.before_gap (hb : b<A₀) (hp : Present (cutAt x K 0) b) : D≤A₀-b := by
  have h₀ : Present (cutAt x K 0) A₀ := f.change.present _ (f.left_mem 0)
  obtain ⟨L,hL,_,hs⟩ := nested_positions hp h₀ hb.le (by
    rw [f.below];have := f.lower_half;omega)
  rw [cutAt,f.route_new] at hL
  have hh : L≠[] := mt (zero_iff L).mpr (by omega)
  rw [← f.size_new 0,← hs]
  exact span_le _ (last_member hL hh)

theorem SpanPair.upper_common (hb : b<A₀) (i : Fin 3) :
    cutUpper (cutAt x K) b i=cutUpper (cutAt x K) b 0 := by
  rw [cutUpper,cutUpper,upper,upper,(f.before_cut hb i 0).route_eq le_rfl
    (by rw [f.below];have := f.lower_half;omega)]

theorem SpanPair.before_flat (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    Flat k (cutC K x * cutP (cutAt (cutAt x K) b)) := by
  have h₁ (i) : Present (cutAt x K i) b := ((f.before_cut hb 0 i).present _ le_rfl).mp hp
  have h₂ (i) : Close k (cutP (cutAt x K) i)
      (cutC b (cutAt x K) 0 *cutP (cutAt (cutAt x K) b) i) := by
    have he := geom_close ((remove_path (h₁ i)).mono (show k≤(cutAt x K i).order-b by
      rw [f.below];have := f.plenty;omega))
    rw [map_mul,(f.before_cut hb i 0).product_eq le_rfl
      (by rw [f.below];have := f.lower_half;omega)] at he
    exact he
  intro i t
  have hh : Close k (cutC K x i*cutP (cutAt x K) i) (cutC K x t*cutP (cutAt x K) t) := by
    have he := geom_close (f.below_total (f.left_mem i) (f.left_mem t))
    rw [map_mul,map_mul] at he;exact he
  have hv := ((h₂ i).symm.mul_left (cutC K x i)).trans
    (hh.trans ((h₂ t).mul_left (cutC K x t)))
  rw [mul_left_comm (cutC K x i),mul_left_comm (cutC K x t)] at hv
  exact hv.cancel ((cutC_zero ..).trans_ne one_ne_zero)

theorem SpanPair.before_lower (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    Flat V (cutP (cutAt (cutAt x K) b)) :=
  ((f.before_flat hb hp).mono f.old.alpha_lt.le).cancel f.old.trunks (cutC_zero x K)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.UpperBlock ===
section
/-! The varying segment factors out of the geometric upper profile. The common remainder starts at the segment order. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}

theorem plug_rest (T : List RTree) (ho : ∀ i,(U i).order=D) :
    ∃ B : Series,X^D ∣ B ∧ ∀ i,
      geom (plug T (U i)).Q=geom (off T)*cutP U i+B := by
  refine ⟨geom (plug T (U 0)).Q-geom (off T)*cutP U 0,?_,?_⟩
  · have he := geom_close (((truncate_Q (plug T (U 0))).mono (by
      rw [order_plug];exact Nat.le_add_left ..)).trans (truncate_path T (U 0)))
    rw [ho,map_mul] at he
    exact he
  intro i
  have hv := geom_plug T ((ho i).trans (ho 0).symm)
  rw [cutP,cutP]
  linear_combination hv

theorem upper_block (T : List RTree) (ho : ∀ i,(U i).order=D)
    (L : List RTree) :
    ∃ A B : Series,A.coeff 0=1 ∧ X^D ∣ B ∧ ∀ i,
      geom (upperPath ((T++[U i])++L)).Q=geom (off T)*cutP U i*A+B := by
  by_cases h : L=[]
  · subst L
    obtain ⟨B,hb,he⟩ := plug_rest T ho
    refine ⟨1,B,by simp,hb,?_⟩
    intro i;rw [List.append_nil,upper_snoc,mul_one,he]
  let z := upperPath L
  let W := fun i => link (U i) z
  have hv (i : Fin 3) : (W i).order=D+z.order := by rw [show W i=link (U i) z from rfl,
    order_link,ho]
  obtain ⟨B,hb,he⟩ := plug_rest T hv
  refine ⟨geom z.Q,B,geom_zero (((truncate_Q z) _ z.order_pos).trans (P_zero _)),
    mono_dvd hb (Nat.le_add_right ..),?_⟩
  intro i
  rw [append_top h,plug_append]
  change geom (plug T (W i)).Q=_
  rw [he,cutP,show W i=link (U i) z from rfl,P_link,map_mul,mul_assoc]
  rfl

theorem upper_between (hf : Present z j) (hv : Present (lower z j) r)
    (hh : 2*(j+r)≤z.order) :
    upper z (j+r)=upperPath (route z j++route (lower z j) r) := by
  rw [upper,extend_route hh hf hv]

theorem link_lower_order (hx : ∀ i,(x i).order=a) (hp : ∀ i,Present (x i) j) :
    ∀ i,(cutAt x j i).order=a-j := fun i => sub_order (hp i) (hx i)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.LaterPath ===
section
/-! Passage to a common suffix after the varying segment. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)

include f

theorem SpanPair.fore (i : Fin 3) : Present (cutAt x K i) A₀ :=
  f.change.present _ (f.left_mem i)

theorem SpanPair.foot : cutAt (cutAt x K) A₀=cutAt x (K+A₀) :=
  funext f.known_join

theorem SpanPair.path_width : 3*(H-g)<a-(K+A₀) := by
  have := f.young.bound
  have := f.young.order
  have := f.young.high
  have := f.plenty
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  omega

theorem SpanPair.lower_E : Flat (H-g) (cutP (cutAt x (K+A₀))) :=
  fun i t => geom_close (f.record.below_common (f.left_mem i) (f.left_mem t))

include hn

theorem SpanPair.later_iff (ht : t≤n) (i : Fin 3) :
    Present (cutAt (cutAt x K) A₀ i) t ↔ Present (cutAt x K i) (A₀+t) :=
  present_shift (f.fore i) (by rw [f.below];have := (f.after_room hn.le).2.1;omega)

include hc

omit hn in
theorem SpanPair.known_tail (ht : t≤n) (i j : Fin 3) :
    SameThrough (cutAt (cutAt x K) A₀ i) (cutAt (cutAt x K) A₀ j) t := by
  rw [f.foot]
  exact (hc _ (f.left_mem i) _ (f.left_mem j)).mono ht

theorem SpanPair.later_present (hb : b≤A₀+n) (i t : Fin 3) :
    Present (cutAt x K i) b ↔ Present (cutAt x K t) b := by
  rcases lt_or_ge b A₀ with hh|hh
  · exact (f.before_cut hh i t).present _ le_rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  have hj : j≤n := by omega
  rw [← f.later_iff hn hj,← f.later_iff hn hj]
  exact (f.known_tail hc hj i t).present _ le_rfl

theorem SpanPair.later_lower (ht : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    Flat (H-g) (cutP (cutAt (cutAt x K) (A₀+t))) := by
  have hh := (f.after_room hn.le).2.1
  have h₁ (i : Fin 3) : Present (cutAt (cutAt x K) A₀ i) t :=
    (f.later_iff hn ht i).mpr ((f.later_present hn hc (by omega : A₀+t≤A₀+n) 0 i).mp hp)
  have he : cutAt (cutAt x K) (A₀+t)=cutAt (cutAt (cutAt x K) A₀) t := by
    funext i
    exact (short_prefix (f.fore i) (by rw [f.below];omega) (h₁ i)).symm
  have hv := f.path_width
  rw [he]
  apply same_cutP (a:=a-(K+A₀)) _ (by omega) (by omega) (f.known_tail hc ht) (h₁ 0)
  · rw [f.foot];exact f.lower_E
  rw [f.foot];exact f.record.left_below

theorem SpanPair.later_upper (ht : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    ∃ A B : Series,A.coeff 0=1 ∧ X^D ∣ B ∧ ∀ i,
      cutC K x i * cutUpper (cutAt x K) (A₀+t) i =
        cutC (K+A₀) x i * A+cutC K x i*B := by
  have hh := (f.after_room hn.le).2.1
  have h₁ (i : Fin 3) : Present (cutAt (cutAt x K) A₀ i) t :=
    (f.later_iff hn ht i).mpr ((f.later_present hn hc (by omega : A₀+t≤A₀+n) 0 i).mp hp)
  let L := route (cutAt (cutAt x K) A₀ 0) t
  obtain ⟨A,B,hA,hB,h₀⟩ := upper_block T f.size_new L
  refine ⟨A,B,hA,hB,?_⟩
  intro i
  have he : route (cutAt (cutAt x K) A₀ i) t=L :=
    (f.known_tail hc ht i 0).route_eq le_rfl (by
      rw [f.foot]
      change 2*t ≤ (lower (x i) (K+A₀)).order
      rw [f.record.left_below];have := f.path_width;omega)
  have hs := upper_between (f.fore i) (h₁ i) (by rw [f.below];omega)
  change route (lower (cutAt x K i) A₀) t=L at he
  rw [show route (cutAt x K i) A₀=T++[U i] from f.route_new i,he] at hs
  rw [cutUpper,ite_eq_right (by have := f.distance;omega),hs,h₀,f.current]
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Slices ===
section
/-! The geometric path formula cut at the older record. Position zero accounts for the root term. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)

def slice (x : Fin 3 → RTree) (K N b : ℕ) (i : Fin 3) :=
  if Present (cutAt x K 0) b then
    cutC K x i*cutUpper (cutAt x K) b i*cell (cutP (cutAt (cutAt x K) b)) (N-b) i
  else 0

theorem slice_zero (x : Fin 3 → RTree) (K N : ℕ) (i : Fin 3) :
    slice x K N 0 i=cutC K x i*cell (cutP (cutAt x K)) N i := by
  simp [slice,cutUpper,cell,cutP,cutAt,present_zero]

theorem range_erase (n : ℕ) : (range (n+1)).erase 0=Icc 1 n := by
  ext i
  rw [mem_erase,mem_range,mem_Icc]
  omega

include f hn hc

theorem SpanPair.single_slice (hb : b≤A₀+n) (hp : 0<b) (i : Fin 3) :
    slice x K (A₀+n) b i =
      cutC K x i*geom (piece RTree.Q (cutAt x K i) (A₀+n) b) := by
  rw [slice,piece,cutUpper,ite_eq_right hp.ne']
  by_cases h₀ : Present (cutAt x K 0) b
  · rw [ite_eq_left h₀,ite_eq_left ((f.later_present hn hc hb 0 i).mp h₀),
      map_mul,geom_layer,mul_assoc]
    rfl
  rw [ite_eq_right h₀,ite_eq_right (mt (f.later_present hn hc hb i 0).mp h₀),map_zero,mul_zero]

theorem SpanPair.sliced (i : Fin 3) :
    Close (V₁+R₁+1) (cutE a (K+A₀+n) x i)
      (∑ b ∈ range (A₀+n+1),slice x K (A₀+n) b i) := by
  obtain ⟨ht,hl,hr⟩ := f.after_room hn.le
  have he := geom_close ((f.transfer (f.left_mem i) ht).mono hr)
  have hh : 2*(A₀+n)<(lower (x i) K).order := by rw [f.left_below];exact hl
  rw [marked_lower _ hh,map_mul,map_add,map_sum,geom_layer,mul_add,mul_sum] at he
  rw [← add_sum_erase _ _ (show 0∈range (A₀+n+1) from mem_range.mpr (by omega)),range_erase,
    slice_zero]
  rw [sum_congr (s₁:=Icc 1 (A₀+n)) rfl (g:=fun b =>
    cutC K x i*geom (piece RTree.Q (cutAt x K i) (A₀+n) b))
      (fun b hb => f.single_slice hn hc (mem_Icc.mp hb).2 (mem_Icc.mp hb).1 i)]
  rw [cutE,add_assoc K,← Nat.sub_sub]
  exact he

omit hn hc in
theorem SpanPair.before_slice (hb : b<A₀) :
    Flat D (slice x K (A₀+n) b) := by
  have hu := f.before_gap hb
  intro i t
  rw [slice,slice]
  split
  · next hp =>
    have h₀ := hu hp
    exact Close.of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _)
  exact Close.refl ..

theorem SpanPair.after_slice (ht : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    ∃ A B : Series,A.coeff 0=(if t=n then 1 else 0) ∧ X^D ∣ B ∧
      slice x K (A₀+n) (A₀+t) =
        (fun i => cutC (K+A₀) x i*A)+(fun i => cutC K x i*B) := by
  obtain ⟨A,B,hA,hB,he⟩ := f.later_upper hn hc ht hp
  let Y := cutP (cutAt (cutAt x K) (A₀+t))
  let Z := cell Y (n-t) 0
  have h₀ (i : Fin 3) : cell Y (n-t) i=Z := by
    unfold Z Y
    rw [cell,cell,(f.later_lower hn hc ht hp).coeff (by omega) i 0]
  refine ⟨A*Z,B*Z,?_,dvd_mul_of_dvd_left hB _,?_⟩
  · rw [Obstruction.mul_0,hA,one_mul]
    unfold Z Y
    rw [cell,coeff_C_mul_X_pow]
    by_cases hh : t=n
    · rw [ite_eq_left hh,Nat.sub_eq_zero_of_le hh.ge,ite_eq_left rfl,cutP_zero]
    rw [ite_eq_right hh,ite_eq_right (by omega)]
  funext i
  rw [slice,ite_eq_left hp,he,Nat.add_sub_add_left,Pi.add_apply]
  change (_+_)*cell Y (n-t) i=_
  rw [h₀]
  ring


theorem SpanPair.slice_flat (hb : b≤A₀+n) : Flat V₁ (slice x K (A₀+n) b) := by
  have hu := f.young.order.trans_lt f.young.high
  rcases lt_or_ge b A₀ with hh|hh
  · exact (f.before_slice hh).mono hu.le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hp : Present (cutAt x K 0) (A₀+t)
  · obtain ⟨A,B,_,hB,he⟩ := f.after_slice hn hc (by omega : t≤n) hp
    rw [he]
    intro i j
    exact ((f.young.trunks i j).mul_right _).add
      (Close.of_dvd (dvd_mul_of_dvd_right (mono_dvd hB hu.le) _)
        (dvd_mul_of_dvd_right (mono_dvd hB hu.le) _))
  intro i j
  rw [slice,slice,ite_eq_right hp,ite_eq_right hp]
  exact Close.refl ..

theorem SpanPair.extension_flat : Flat V₁ (cutE a (K+A₀+n) x) := by
  intro i j
  exact ((f.sliced hn hc i).mono (by omega)).trans
    ((Close.sum _ (fun b hb => f.slice_flat hn hc
      (Nat.le_of_lt_succ (mem_range.mp hb)) i j)).trans ((f.sliced hn hc j).symm.mono (by omega)))

theorem SpanPair.dot_sliced (hf : Low3 σ F) :
    Close (σ+(V₁+R₁)+1) (dot3 F (cutE a (K+A₀+n) x))
      (∑ b ∈ range (A₀+n+1),dot3 F (slice x K (A₀+n) b)) := by
  have he := dot_close (Y:=cutE a (K+A₀+n) x)
    (Z:=fun i => ∑ b ∈ range (A₀+n+1),slice x K (A₀+n) b i) hf (f.sliced hn hc)
  rw [show σ+(V₁+R₁)+1=σ+(V₁+R₁+1) by omega]
  apply he.trans
  simp only [dot3,mul_sum]
  rw [sum_comm];exact Close.refl ..

end StanleyM3.Cross
end

-- === StanleyM3.Cross.SliceValue ===
section
/-! At the critical weight only two types of path terms remain. A position in the suffix contributes exactly at the endpoint. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)
variable (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
variable (hm : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x)))

theorem right_unit (ha : X^n ∣ A) (hb : B.coeff 0=1) : Close (n+1) (A*B) A := by
  apply Close.inc (Close.of_dvd (dvd_mul_of_dvd_left ha B) ha)
  rw [Disjoint.edge _ _ ha,hb,mul_one]

theorem left_unit (ha : X^n ∣ A) (hb : B.coeff 0=1) : Close (n+1) (B*A) A := by
  rw [mul_comm];exact right_unit ha hb

theorem dot_sum_low {ι : Type} (S : Finset ι) {Y : ι → TripleSeries}
    (h : ∀ t ∈ S,X^n ∣ dot3 F (Y t)) :
    X^n ∣ ∑ t ∈ S,dot3 F (Y t) := dvd_sum h

include f hf ht

omit ht in
theorem SpanPair.before_value (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    ∃ B : Series,B.coeff 0=1 ∧
      Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) b))
        (B*dot3 F (cell (cutP (cutAt (cutAt x K) b)) (A₀+n-b))) := by
  let B := cutC K x 0*cutUpper (cutAt x K) b 0
  refine ⟨B,by rw [show B=_ from rfl,Obstruction.mul_0,cutC_zero,upper_zero,mul_one],?_⟩
  rw [← dot_scale]
  have he := f.before_gap hb hp
  have hv := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  apply Close.mono (n:=σ+(V+D)) _ (by omega)
  apply dot_close hf.low
  intro i
  rw [slice,ite_eq_left hp,f.upper_common hb i]
  exact ((f.old.trunks i 0).mul_right _).times
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)

theorem SpanPair.before_void (hb : b<A₀) (hi : A₀+n-b<V) :
    X^(σ+(V₁+R₁)+1) ∣ dot3 F (slice x K (A₀+n) b) := by
  by_cases hp : Present (cutAt x K 0) b
  · obtain ⟨B,_,he⟩ := f.before_value (n:=n) hf hb hp
    let Y := cutP (cutAt (cutAt x K) b)
    have hc : cell Y (A₀+n-b)=copyS (cell Y (A₀+n-b) 0) := by
      funext i
      unfold Y
      rw [cell,(f.before_lower hb hp).coeff hi i 0];rfl
    apply he.dvd
    change X^_ ∣ B*dot3 F (cell Y _)
    rw [hc,dot_copy]
    have hv := f.young.beta_lt
    have hu := f.young.order
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mono_dvd ht (by omega)) _) _
  simp [slice,hp,dot3]

include hn hc hm

theorem SpanPair.after_value {t : ℕ} (hh : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) (A₀+t)))
      (if t=n then dot3 F (cutC (K+A₀) x) else 0) := by
  obtain ⟨A,B,ha,hb,he⟩ := f.after_slice hn hc hh hp
  have hv := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  have h₁ := Flat.dot (show Flat V (cutC K x) from f.old.trunks)
    (mono_dvd ht (by omega : σ+V ≤ σ+2*k)) hf.low
  have h₂ := mono_dvd (times_low h₁ hb) (by omega : σ+(V₁+R₁)+1≤σ+V+D)
  rw [he,dot_add,dot_mul,dot_mul]
  apply (Close.plus h₂ _).trans
  by_cases hi : t=n
  · rw [ite_eq_left hi]
    rw [ite_eq_left hi] at ha
    exact right_unit hm.1 ha
  rw [ite_eq_right hi,Close,sub_zero]
  rw [ite_eq_right hi] at ha
  exact times_low hm.1 (by rw [pow_one,X_dvd_iff];exact ha)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Opposite ===
section
/-! At the first differing layer the inverse and direct profiles have opposite differences. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)
variable (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
variable (hm : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x)))

theorem opposite_change (hy : Flat V Y) (hz : Flat V Z) (hh : Flat k (Y*Z))
    (hk : V<k) (ha : ∀ i,(Y i).coeff 0=1) (hb : ∀ i,(Z i).coeff 0=1) (i j : Fin 3) :
    (Y i).coeff V + (Z i).coeff V = (Y j).coeff V + (Z j).coeff V := by
  have he := sub_eq_zero.mpr (hh.coeff hk i j)
  rw [Pi.mul_apply,Pi.mul_apply,← coeff_sub,
    show Y i*Z i-Y j*Z j=(Y i-Y j)*Z i+(Z i-Z j)*Y j by ring,coeff_add,
    Disjoint.edge _ _ (hy i j),Disjoint.edge _ _ (hz i j),hb,ha,coeff_sub,coeff_sub] at he
  linear_combination he

theorem high_sum_pair (ht : X^n ∣ ∑ i,F i)
    (h : ∀ i,Y i+Z i=Y 0+Z 0) : Close n (dot3 F Y) (-dot3 F Z) := by
  rw [Close,sub_neg_eq_add,← dot_add,show Y+Z=copyS (Y 0+Z 0) from funext h,dot_copy]
  exact dvd_mul_of_dvd_left ht _

theorem common_neg (hc : Close n A (-B)) : Close n B (-A) := by
  rw [Close,sub_neg_eq_add] at hc ⊢
  rw [add_comm];exact hc

theorem neg_transfer (hc : Close n A (-B)) (hd : Close n A (-C')) : Close n B C' := by
  have hv := hc.symm.trans hd
  rw [Close,neg_sub_neg] at hv
  exact Close.symm hv

theorem known_zero (f : Record a 3 s c k w H K d₀ h₀ l h u v x y W₀ P₀) :
    Known l h K 0 := by
  intro z hz z' hz'
  refine ⟨(f.below_order hz).trans (f.below_order hz').symm,?_,?_⟩
  · intro j hj;rw [show j=0 by omega];exact iff_of_true (present_zero _) (present_zero _)
  intro j hj hp;omega

include f ht

theorem SpanPair.inverse_cell (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    Close (σ+(V₁+R₁)+1)
      (dot3 F (cell (cutP (cutAt (cutAt x K) b)) V))
      (-dot3 F (cell (cutC K x) V)) := by
  have hr := f.young.beta_lt
  have hu := f.young.order
  apply high_sum_pair (mono_dvd ht (by omega))
  intro i
  have he := opposite_change (Y:=cutC K x) f.old.trunks (f.before_lower hb hp)
    (f.before_flat hb hp) f.old.alpha_lt (cutC_zero x K) (cutP_zero _) i 0
  rw [cell,cell,cell,cell,← add_mul,← add_mul,← map_add,← map_add]
  rw [add_comm,he,add_comm]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.OldSignal ===
section
/-! At distance zero the terminal term is isolated from all intermediate positions. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)
variable (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
variable (hm : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x)))
variable (he : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀) x))

theorem isolate_ends {f : ℕ → Series} (hi : 0 < i) (hs : X^n ∣ ∑ b ∈ range (i+1),f b)
    (hm : ∀ b,0 < b → b < i → X^n ∣ f b) : Close n (f 0) (-f i) := by
  rw [Close,sub_neg_eq_add]
  rw [sum_range_succ,← add_sum_erase _ _ (mem_range.mpr hi),add_right_comm] at hs
  exact (dvd_add_left (dvd_sum fun b hb =>
    hm b (Nat.pos_of_ne_zero (mem_erase.mp hb).1) (mem_range.mp (mem_erase.mp hb).2))).mp hs

theorem zero_neg_congr (hh : Close n A (-B)) (ht : Close n B C') : Close n A (-C') := by
  apply hh.trans
  rw [Close,neg_sub_neg]
  exact ht.symm

include f hf ht hm he

theorem SpanPair.first_value :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K A₀ 0)) (-dot3 F (cutC (K+A₀) x)) := by
  have hk := known_zero f.record
  have hp : 0<H-g := by have := f.gain_bound;omega
  have hv := f.young.beta_lt
  have hA := f.distance
  have hw := (f.dot_sliced hp hk hf.low).symm.dvd (mono_dvd he
    (by omega : σ+(V₁+R₁)+1≤σ+k+V₁))
  have h₀ := f.after_value hp hk hf ht hm (le_rfl : 0≤0) (f.fore 0)
  rw [ite_eq_left rfl,Nat.add_zero] at h₀
  apply zero_neg_congr _ h₀
  apply isolate_ends hA hw
  intro b hb hb'
  have hh := f.short.trans f.old.bound
  exact f.before_void (n:=0) hf ht hb' (by omega)

theorem SpanPair.equal_step : A₀=V := by
  refine le_antisymm (f.short.trans f.old.bound) ?_
  by_contra! hh
  have h₀ := f.before_void (n:=0) hf ht f.distance (by omega)
  have hv := f.first_value hf ht hm he
  exact hm.neg.2 (X_pow_dvd_iff.mp (hv.symm.dvd h₀) _ (Nat.lt_succ_self _))

theorem SpanPair.signal :
    Close (σ+(V₁+R₁)+1) (dot3 F (cutC (K+A₀) x)) (dot3 F (cell (cutC K x) V)) := by
  have hv := f.first_value hf ht hm he
  obtain ⟨B,hB,h₀⟩ := f.before_value (n:=0) hf f.distance (present_zero _)
  rw [show A₀+0-0=V by simpa only [Nat.add_zero,Nat.sub_zero] using f.equal_step hf ht hm he] at h₀
  have h₁ := hv.symm.trans h₀
  have h₂ := unit_cancel hB ((h₁.symm.mono (Nat.le_succ _)).dvd hm.neg.1)
  have h₃ := f.inverse_cell ht f.distance (present_zero _)
  apply neg_transfer hv
  exact (h₀.trans (left_unit h₂ hB)).trans h₃


omit f hf ht hm he in
theorem dot_first (hh : Flat n Y) (hv : Low3 σ F) (hs : X^(σ+n+1) ∣ ∑ i,F i) :
    Close (σ+n+1) (dot3 F Y) (dot3 F (cell Y n)) := by
  have hh' : Flat (n+1) (Y-cell Y n) := by
    intro i t
    apply Close.inc (hh.sub (hh.cell n) i t)
    simp only [Pi.sub_apply,coeff_sub,cell,coeff_C_mul_X_pow,ite_true,sub_self]
  rw [Close,← dot_sub,add_assoc]
  rw [add_assoc] at hs
  exact hh'.dot hs hv

theorem SpanPair.key (ho : X^(σ+k+V) ∣ dot3 F (cutE a K x)) :
    ∃ κ, V₁+R₁=V+κ ∧ 0<κ ∧ κ<V₁ ∧
      Hit (σ+κ) (phi F (cells (cutC K x) V)) := by
  have hh := hm.congr (f.signal hf ht hm he)
  have hv : V < V₁+R₁ := by
    by_contra! h
    have h₀ := f.old.alpha_lt
    have h₁ := dot_first (show Flat V (cutC K x) from f.old.trunks) hf.low
      (mono_dvd ht (by omega))
    have h₂ := dot_close hf.low f.old.leading
    have h₃ := f.old.order.trans_lt f.old.high
    have hp := ((h₁.symm.mono (by omega : σ+(V₁+R₁)+1≤σ+V+1)).dvd
      ((h₂.symm.mono (by omega)).dvd (mono_dvd ho (by omega))))
    exact hh.2 (X_pow_dvd_iff.mp hp _ (Nat.lt_succ_self _))
  have h₀ := (dot_cell_shift hh).2
  have hw := f.young.high
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  rw [show σ+(V₁+R₁)-V=σ+(V₁+R₁-V) by omega] at h₀
  exact ⟨_,by omega,by omega,by omega,h₀⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Reversal ===
section
/-! The forced shift and the critical coefficient at a backward step. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)

structure Reversal (a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ : ℕ)
    (l h u v : Multiset RTree) (x y W₀ : Fin 3 → RTree) (P₀ : Fin 3 → List RTree)
    (U : Fin 3 → RTree) (T : List RTree) (F : TripleSeries) : Prop
    extends SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T where
  vector : First3 σ F
  mass : X^(σ+2*k) ∣ ∑ i,F i
  test_old : X^(σ+k+V) ∣ dot3 F (cutE a K x)
  test_new : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀) x)
  critical : Hit (σ+(V₁+R₁)) (dot3 F (cutC (K+A₀) x))
  next_index : V₁+R₁=V+κ
  shifted : 0<κ
  index_lt : κ<V₁
  via : Hit (σ+κ) (phi F (cells (cutC K x) V))
  length_gt : V₁+R₁<d₀

variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
include f p₀ in
theorem SpanPair.reverse (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀)
    (hb : K+A₀ ≤ J)
    (hm : Hit (σ+(V₁+R₁)) (dot3 (gapE a (J+δ) x y) (cutC (K+A₀) x))) :
    ∃ κ,Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
      (gapE a (J+δ) x y) := by
  have hh := f.old.test p₀ (by omega)
  have hn := f.young.test p₀ hb
  obtain ⟨κ,he,hp,hκ,hf⟩ := f.key p₀.vector p₀.total hm hn hh
  have ht := f.young.order
  obtain ⟨_,_,_,_,_,_⟩ := f.nest
  have hd := f.old.long_predecessor p₀ hr (by omega) hp (by omega) hf
  exact ⟨κ,f,p₀.vector,p₀.total,hh,hn,hm,he,hp,hκ,hf,by omega⟩

variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)
include p₁

theorem Reversal.kern : Kernel3 k σ κ F :=
  to_kernel p₁.vector p₁.mass p₁.shifted (p₁.index_lt.trans p₁.young.alpha_lt) p₁.via

theorem Reversal.dist : A₀=V :=
  p₁.equal_step p₁.vector p₁.mass p₁.critical p₁.test_new

theorem Reversal.prev_high :
    X^(σ+(V₁+R₁)+1) ∣ dot3 F (cutC K x) := by
  have he := p₁.length_gt
  have hk := p₁.old.width
  exact ((dot_close p₁.vector.low p₁.old.leading).symm.mono (by omega)).dvd
    (mono_dvd p₁.test_old (by omega))

theorem Reversal.prev_reciprocal :
    X^(σ+(V₁+R₁)+1) ∣ singleRow F (cutC K x) := by
  have he := p₁.length_gt
  have hk := p₁.old.width
  have hv := p₁.young.order
  obtain ⟨_,_,_,_,_,_⟩ := p₁.nest
  rw [add_assoc]
  exact reciprocal_high (mono_dvd p₁.mass (by omega)) p₁.vector.low
    (fun i => p₁.old.trunks i 0) (by omega) (by rw [← add_assoc];exact p₁.prev_high)


omit p₁ in
theorem unequal_third {a b c : Fin 3} {k σ V V₀ : ℕ}
    (h : Test3 k σ V V₀ F Y a b c) (hv : V<V₀) :
    Hit (σ+(V₀-V)) (phi F (cells Y V)) := by
  have hv' : cells Y V b=cells Y V a :=
    sub_eq_zero.mp (by rw [cells,cells,← coeff_sub];exact X_pow_dvd_iff.mp h.branch.1 _ hv)
  have hn : cells Y V c-cells Y V a ≠ 0 := by
    rw [cells,cells,← coeff_sub];exact h.far.2
  rw [phi,h.center,show iso (cells Y V) b=iso (cells Y V) a from congrArg C hv',
    sub_self,mul_zero,zero_add,add_comm ((∑ i,F i)*_ : Series),show iso (cells Y V) c-iso (cells Y V) a =
      C (cells Y V c-cells Y V a) from (map_sub ..).symm,mul_comm (F c)]
  apply (h.third.by_C hn).congr
  exact Close.symm (Close.plus (dvd_mul_of_dvd_left
    (mono_dvd h.total (by have := h.small;omega)) _) _)

theorem Reversal.gap_choice : V₀-V=0 ∨ V₀-V=κ := by
  obtain ⟨a,b,c,hh⟩ := p₁.old.spacing
  rcases p₁.old.order.eq_or_lt with he|he
  · exact .inl (by omega)
  have h₀ : Test3 k σ V V₀ F (cutE _ K x) a b c :=
    ⟨hh,p₁.old.beta_lt,p₁.vector,p₁.mass,p₁.test_old⟩
  exact .inr (p₁.kern.unique (by omega) (by have := p₁.old.beta_lt;omega)
    (unequal_third h₀ he))

theorem Reversal.gap_eq : V₀-V=R₁-V₁ := by
  obtain ⟨a,b,c,hh⟩ := p₁.old.spacing
  obtain ⟨a',b',c',hh'⟩ := p₁.young.spacing
  have h₀ : Test3 k σ V V₀ F _ a b c :=
    ⟨hh,p₁.old.beta_lt,p₁.vector,p₁.mass,p₁.test_old⟩
  exact h₀.gap ⟨hh',p₁.young.beta_lt,p₁.vector,p₁.mass,p₁.test_new⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Quotient3 ===
section
/-! Through the critical order a quotient is linear in the varying parts of its factors. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

theorem difference_product (F Y Z : TripleSeries) :
    dot3 F (Y*Z) = Y 0 * dot3 F Z + Z 0 * dot3 F Y -
      (Y 0 * Z 0 * ∑ i,F i) + dot3 F (center3 Y (Y 0)*center3 Z (Z 0)) := by
  simp only [dot3,Pi.mul_apply,center3,Fin.sum_univ_three]
  ring

theorem late_quotient (hy : Flat u Y) (hz : Flat u Z)
    (hp : (Y 0).coeff 0=1) (hn : n≤2*u)
    (hf : Low3 σ F) (ht : X^(σ+n) ∣ ∑ i,F i)
    (he : X^(σ+n) ∣ dot3 F Y) (hg : X^(σ+n) ∣ dot3 F (Y*Z)) :
    X^(σ+n) ∣ dot3 F Z := by
  have hv : Low3 n (center3 Y (Y 0)*center3 Z (Z 0)) := by
    intro i
    exact mono_dvd (times_low (hy i 0) (hz i 0)) (by omega)
  rw [difference_product] at hg
  apply unit_cancel hp
  exact (dvd_add_left (dvd_mul_of_dvd_right he _)).mp
    ((dvd_sub_left (dvd_mul_of_dvd_right ht _)).mp ((dvd_add_left (hf.dot hv)).mp hg))

theorem Kernel3.no_cell (h : Kernel3 k σ κ F) (hv : Flat u Y)
    (hs : n=u+κ) (hk : n<k) (hp : X^(σ+n+1) ∣ dot3 F Y)
    (hm : u<j) (hl : j<n) :
    X^(σ+n+1) ∣ dot3 F (cell Y j) := by
  have hd := h.null hv (by omega : n≤κ+u) (by omega) (mono_dvd hp (Nat.le_succ _))
  have he := X_pow_dvd_iff.mp hd j hl
  rw [sigma_coeff] at he
  have h₀ := h.reverse (u:=0) (Y:=iso (cells Y j)) (fun _ _ => by simp [Close])
    (le_refl κ) (by omega) (by rw [const_coeff,he,map_zero];exact dvd_zero _)
  rw [dot_cell,phi]
  exact mono_dvd (times_low h₀ (dvd_refl (X^j))) (by omega)

theorem high_cell (hf : Low3 σ F) (hi : n<j) : X^(σ+n+1) ∣ dot3 F (cell Y j) := by
  have hj : Low3 j (cell Y j) := fun _ => dvd_mul_left _ _
  exact mono_dvd (hf.dot hj) (by omega)

theorem flat_cell (ht : X^n ∣ ∑ i,F i) (hv : Flat u Y) (hj : j<u) :
    X^n ∣ dot3 F (cell Y j) := by
  rw [show cell Y j=copyS (cell Y j 0) by
    funext i
    rw [cell,hv.coeff hj i 0];rfl,dot_copy]
  exact dvd_mul_of_dvd_left ht _

theorem cell_sum (hf : Low3 σ F) (Y : TripleSeries) (n : ℕ) :
    Close (σ+n+1) (dot3 F Y) (∑ i ∈ range (n+1),dot3 F (cell Y i)) := by
  have he : (∑ i ∈ range (n+1),dot3 F (cell Y i)) =
      dot3 F (fun j => ∑ i ∈ range (n+1),cell Y i j) := by
    simp only [dot3,mul_sum]
    rw [sum_comm]
  rw [he,add_assoc]
  apply dot_close hf
  intro i
  apply Close.of_coeff
  intro j hj
  rw [finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [cell,coeff_C_mul_X_pow,ite_eq_left rfl]
  intro t _ hn
  rw [cell,coeff_C_mul_X_pow]
  simp [hn.symm]

theorem Kernel3.last_cell (h : Kernel3 k σ κ F) (hv : Flat u Y)
    (hs : n=u+κ) (hk : n<k) (hp : X^(σ+n+1) ∣ dot3 F Y) (hf : Low3 σ F) :
    Close (σ+n+1) (dot3 F (cell Y u)) (-dot3 F (cell Y n)) := by
  have ht := h.lower
  have he := (cell_sum hf Y n).symm.dvd hp
  rw [sum_range_succ,← add_sum_erase _ _ (mem_range.mpr (show u<n by omega)), add_right_comm (dot3 F _)] at he
  rw [Close,sub_neg_eq_add]
  apply (dvd_add_left _).mp he
  apply dvd_sum
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hl|hl
  · exact flat_cell (mono_dvd h.total (by omega)) hv hl
  exact h.no_cell hv hs hk hp hl (mem_range.mp (mem_erase.mp hj).2)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.BackCell ===
section
/-! Only the two opposite contributions at indices V and V+κ survive before the cut. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)

include p₁

theorem Reversal.level_lt : V₁+R₁<k := p₁.length_gt.trans_le p₁.old.width

theorem Reversal.step_lt : V₁<A₀ :=
  p₁.young.order.trans_lt (p₁.young.high.trans_le (by have := p₁.total;omega))

theorem Reversal.early_quotient (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    X^(σ+(V₁+R₁)+1) ∣ dot3 F (cutP (cutAt (cutAt x K) b)) := by
  have hk := p₁.level_lt
  have hv := p₁.young.order
  have hr := p₁.young.high
  have hh := p₁.dist
  have hl := p₁.step_lt
  have ht := p₁.total
  rw [add_assoc]
  have hf := p₁.before_flat hb hp
  apply late_quotient (Y:=cutC K x) p₁.old.trunks (p₁.before_lower hb hp) (cutC_zero ..)
    (by omega) p₁.vector.low (mono_dvd p₁.mass (by omega)) (by
      rw [← add_assoc];exact p₁.prev_high)
  exact (hf.mono (by omega : V₁+R₁+1 ≤ k)).dot (mono_dvd p₁.mass (by omega)) p₁.vector.low

theorem Reversal.before_cells (hb : b<A₀) (hp : Present (cutAt x K 0) b) (j : ℕ) :
    Close (σ+(V₁+R₁)+1) (dot3 F (cell (cutP (cutAt (cutAt x K) b)) j))
      ((if j=V then -dot3 F (cutC (K+A₀) x) else 0) +
       (if j=V₁+R₁ then dot3 F (cutC (K+A₀) x) else 0)) := by
  let Y := cutP (cutAt (cutAt x K) b)
  have hq := p₁.early_quotient hb hp
  have he := p₁.next_index
  have hi := p₁.shifted
  have hk := p₁.level_lt
  have hv := p₁.before_lower hb hp
  have h₀ := p₁.inverse_cell p₁.mass hb hp
  have h₁ := p₁.signal p₁.vector p₁.mass p₁.critical p₁.test_new
  have h₂ := zero_neg_congr h₀ h₁.symm
  by_cases ht : j=V
  · rw [ite_eq_left ht,ite_eq_right (by omega),add_zero,ht]
    exact h₂
  rw [ite_eq_right ht,zero_add]
  by_cases h' : j=V₁+R₁
  · rw [ite_eq_left h',h']
    exact neg_transfer (p₁.kern.last_cell hv he hk hq p₁.vector.low) h₂
  rw [ite_eq_right h',Close,sub_zero]
  rcases lt_or_gt_of_ne h' with hh|hh
  · rcases lt_or_gt_of_ne ht with hm|hm
    · exact flat_cell (mono_dvd p₁.mass (by omega)) hv hm
    exact p₁.kern.no_cell hv he hk hq hm hh
  exact high_cell p₁.vector.low hh

theorem Reversal.before_shift (hb : b<A₀) (hp : Present (cutAt x K 0) b) (n : ℕ) :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) b))
      ((if b=n then -dot3 F (cutC (K+A₀) x) else 0) +
       (if b+κ=n then dot3 F (cutC (K+A₀) x) else 0)) := by
  obtain ⟨B,hB,he⟩ := p₁.before_value (n:=n) p₁.vector hb hp
  have hh := p₁.before_cells hb hp (A₀+n-b)
  have hv := p₁.dist
  have ht := p₁.next_index
  simp only [show A₀+n-b=V ↔ b=n by omega,show A₀+n-b=V₁+R₁ ↔ b+κ=n by omega] at hh
  apply (he.trans (hh.mul_left B)).trans
  apply left_unit _ hB
  exact dvd_add (by split;exact p₁.critical.neg.1;exact dvd_zero _)
    (by split;exact p₁.critical.1;exact dvd_zero _)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.BackSlice ===
section
/-! Summing the three possible nonzero contributions gives the shift identity of the path indicators. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)

def bit (z : RTree) (b : ℕ) (A : Series) := if Present z b then A else 0

def pattern3 (z : RTree) (N n κ b : ℕ) (A : Series) :=
  (if b=N then bit z b A else 0) + (if b=n then -bit z b A else 0) +
    (if b+κ=n then bit z b A else 0)

theorem pattern3_sum (z : RTree) (hn : n≤N) (hk : κ≤n) (A : Series) :
    ∑ b ∈ range (N+1),pattern3 z N n κ b A =
      bit z N A - bit z n A + bit z (n-κ) A := by
  have he (b : ℕ) : b+κ=n ↔ b=n-κ := by omega
  simp only [pattern3,he,sum_add_distrib,sum_ite_eq',mem_range,
    show N<N+1 by omega,show n<N+1 by omega,show n-κ<N+1 by omega,ite_true,sub_eq_add_neg]

theorem bit_step (hh : Hit i A) (hp : Present z (n-κ))
    (he : X^(i+1) ∣ bit z N A-bit z n A+bit z (n-κ) A) :
    Present z n ∧ ¬Present z N := by
  have hv := X_pow_dvd_iff.mp he i (Nat.lt_succ_self _)
  unfold bit at hv
  rw [ite_eq_left hp] at hv
  by_cases hn : Present z n
  · refine ⟨hn,?_⟩
    intro hN
    rw [ite_eq_left hn,ite_eq_left hN,sub_self,zero_add] at hv
    exact hh.2 hv
  rw [ite_eq_right hn,sub_zero] at hv
  split at hv
  · rw [coeff_add,← two_mul] at hv
    exact (hh.2 ((mul_eq_zero.mp hv).resolve_left (by norm_num))).elim
  rw [zero_add] at hv
  exact (hh.2 hv).elim

include p₁ hn hc

theorem Reversal.slice_pattern (hb : b≤A₀+n) :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) b))
      (pattern3 (cutAt x K 0) (A₀+n) n κ b (dot3 F (cutC (K+A₀) x))) := by
  by_cases hp : Present (cutAt x K 0) b
  · have hv := p₁.young.bound
    have hA := p₁.step_lt
    rw [pattern3,bit,ite_eq_left hp]
    rcases lt_or_ge b A₀ with hh|hh
    · rw [ite_eq_right (by omega : b≠A₀+n),zero_add]
      exact p₁.before_shift hh hp n
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [ite_eq_right (by omega : A₀+t≠n),ite_eq_right (by omega : A₀+t+κ≠n), add_zero,add_zero]
    simp only [Nat.add_right_inj]
    exact p₁.after_value hn hc p₁.vector p₁.mass p₁.critical (by omega : t≤n) hp
  simp [pattern3,bit,hp,slice,dot3,Close]

theorem Reversal.indicators (hk : κ≤n) (hp : Present (cutAt x K 0) (n-κ))
    (he : X^(σ+k+V₁) ∣ dot3 F (cutE a (K+A₀+n) x)) :
    Present (cutAt x K 0) n ∧ ¬Present (cutAt x K 0) (A₀+n) := by
  have hh := Close.sum (range (A₀+n+1)) (fun b hb =>
    p₁.slice_pattern hn hc (Nat.le_of_lt_succ (mem_range.mp hb)))
  rw [pattern3_sum _ (Nat.le_add_left n A₀) hk] at hh
  have hv := p₁.dot_sliced hn hc p₁.vector.low
  exact bit_step p₁.critical hp ((hv.trans hh).symm.dvd
    (mono_dvd he (by have := p₁.young.beta_lt;omega)))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Proceed ===
section
/-! A shift by the intrinsic index propagates presence at the older position and absence at the newer one. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T (gapE a (J+δ) x y))

include p₀ p₁

theorem Probe.proceed (hn : n<H-g) (hc : Known l h (K+A₀) n) (hb : K+A₀+n<J+δ)
    (hk : κ≤n) (hp : Present (cutAt x K 0) (n-κ)) :
    Present (cutAt x K 0) n ∧ ¬Present (cutAt x K 0) (A₀+n) := by
  apply p₁.indicators hn hc hk hp
  exact p₀.test hb (.inr p₀.delayed) p₁.young.alpha_lt.le
    ((p₁.young.alpha_lt.le.trans p₁.young.endpoint).trans (Nat.le_add_right ..))
    (fun i => p₁.extension_flat hn hc i 0)

theorem Probe.at_shift (hk : κ<H-g) (hc : Known l h (K+A₀) κ) (hb : K+A₀+κ<J+δ) :
    Present (x 0) (K+κ) ∧ ¬Present (x 0) (K+A₀+κ) := by
  have h₁ := p₀.proceed p₁ hk hc hb le_rfl (by rw [Nat.sub_self];exact present_zero _)
  have hv := p₁.plenty
  have hr := p₁.young.bound.trans p₁.young.alpha_lt.le
  have hK := p₁.present_J _ (p₁.left_mem 0)
  rw [add_assoc,← present_shift hK (by rw [p₁.left_order];omega),
    ← present_shift hK (by rw [p₁.left_order];omega)]
  exact h₁

omit p₀ p₁ in
theorem maximum_position (z : RTree) (hp : 0<δ)
    (hk : 0<κ)
    (hs : ∀ n,n<δ → κ≤n → Present z (n-κ) → Present z n) :
    ∃ j,Present z j ∧ j<δ ∧ δ≤j+κ := by
  let I := (range δ).filter (Present z)
  have hh : I.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hp,present_zero _⟩⟩
  let j := I.max' hh
  obtain ⟨hv,hj⟩ := mem_filter.mp (I.max'_mem hh)
  refine ⟨j,hj,mem_range.mp hv,?_⟩
  by_contra! he
  have ht : j+κ∈I := mem_filter.mpr ⟨mem_range.mpr he,hs _ he (by omega)
    (by rw [Nat.add_sub_cancel];exact hj)⟩
  exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right hk : j<j+κ) (I.le_max' _ ht)

omit p₀ p₁
variable (p : Probe a s c k w H (K+A₀) D (H-g) δ σ l h u v x y U (join x K T))
variable (r₀ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
  (gapE a (K+A₀+δ) x y))
include p r₀

theorem Probe.index_room : σ+κ<δ :=
  p.index_bound r₀.young r₀.index_lt r₀.via

theorem Probe.shift_present : Present (x 0) (K+κ) ∧ ¬Present (x 0) (K+A₀+κ) := by
  have h₁ := p.index_room r₀
  have hh := p.short
  exact p.at_shift r₀ (by omega) (fun z hz z' hz' => (p.prior z hz z' hz').mono (by omega))
    (by omega)

theorem Probe.distance_room : D+δ≤V₁+R₁ := by
  obtain ⟨j,hj,hl,hv⟩ := maximum_position (cutAt x K 0) p.distance r₀.shifted
    (fun n hn hk hp => (p.proceed r₀ (hn.trans_le p.short)
      (fun z hz z' hz' => (p.prior z hz z' hz').mono (by omega)) (by omega) hk hp).1)
  have hh := p.short.trans r₀.young.bound
  have ht := r₀.step_lt
  have hd := r₀.before_gap (show j<A₀ by omega) hj
  have hs := r₀.dist
  have hk := r₀.next_index
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Previous ===
section
/-! The previous reciprocal test vanishes identically because the remaining product is too short. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₀ : Probe a s c k w H (K+A₀) D (H-g) δ σ l h u v x y U (join x K T))
variable (r₀ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
  (gapE a (K+A₀+δ) x y))

include p₀ r₀

theorem Probe.previous_identity :
    singleRow (gapE a (K+A₀+δ) x y) (cutC K x) =
      cutC K x 0*cutC K x 1*cutC K x 2 *
        (geom (off T)*dot3 (cutP U) (gapJ (K+A₀) δ x y)) := by
  let Z := fun i => geom (off T)*(cutP U i*gapJ (K+A₀) δ x y i)
  have hv : gapE a (K+A₀+δ) x y=(fun i => cutC K x i*Z i) := by
    funext i
    rw [p₀.leading_jump p₀.delayed,r₀.current]
    unfold Z
    ring
  rw [hv,reciprocal_sum,dot3]
  congr 1
  rw [mul_sum]

theorem Probe.short_product : dot3 (cutP U) (gapJ (K+A₀) δ x y)=0 := by
  have he := r₀.prev_reciprocal
  rw [p₀.previous_identity r₀] at he
  have h₁ : (cutC K x 0*cutC K x 1*cutC K x 2).coeff 0=1 := by
    rw [Obstruction.mul_0,Obstruction.mul_0,cutC_zero,cutC_zero,cutC_zero,one_mul,one_mul]
  have h₂ := unit_cancel (geom_zero (off_zero T)) (unit_cancel h₁ he)
  have hv := degree_sum (G:=cutP U) (fun i => cutP_bound (r₀.size_new i)) p₀.gap_degree
  exact low_degree h₂ (hv.trans_lt (by have := p₀.distance_room r₀;omega))

theorem Probe.previous_hit :
    Hit (σ+(V+V₀)) (dot3 (gapE a (K+A₀+δ) x y) (cutC K x)) := by
  apply r₀.old.reverse p₀ (Nat.le_add_right ..)
  rw [p₀.previous_identity r₀,p₀.short_product r₀,mul_zero,mul_zero]
  exact dvd_zero _

theorem Probe.no_first_step (he : K=k) : False := by
  subst K
  obtain ⟨hh,hv⟩ := p₀.theta r₀.old (p₀.previous_hit r₀)
  let m := V+V₀-k
  have hm : m<V := by have := r₀.old.beta_lt;unfold m;omega
  have hA := r₀.dist
  have hk := r₀.short.trans r₀.reduced
  have hd := r₀.next_half
  have hσ := p₀.stop.trans p₀.short_delta
  have hq : ∀ i,σ+(k+m)<orders x y i :=
    fun i => lt_trans (by have := r₀.old.alpha_lt;omega) (p₀.late_diag p₀.delayed i)
  have hr : RootRun a s c k w H m l h u v x y := by
    exact ⟨p₀.toOpening,by omega,by omega,
      fun z hz z' hz' => (r₀.change.prior z hz z' hz').mono (by omega),
      fun i => by have := hq i;omega⟩
  exact p₀.root_clash hr hv hq

end StanleyM3.Cross
end

-- === StanleyM3.Cross.ThreeBack ===
section
/-! Consecutive backward steps force incompatible presence indicators at the same index. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₀ : Probe a s c k w H (K+A₀) D (H-g) δ σ l h u v x y U (join x K T))
variable (r₀ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T
  (gapE a (K+A₀+δ) x y))

include p₀ r₀ in
theorem Probe.no_predecessor (hr : History a 3 s c k w H l h u v x y K d₀ h₀ W₀ P₀) :
    False := by
  cases hr with
  | first _ _ => exact p₀.no_first_step r₀ rfl
  | @next j d e b G D' W₁ U₁ P₁ T₁ h₀ f₁ =>
    obtain ⟨V₂,R₂,hs⟩ := h₀.record.stage
    have h₁ := p₀.previous_hit r₀
    have h₂ := SpanPair.mk f₁ hs r₀.old
    obtain ⟨κ',r₁⟩ := h₂.reverse p₀ h₀ (Nat.le_add_right ..) h₁
    have he := r₀.kern.unique r₁.shifted (r₁.index_lt.trans r₁.young.alpha_lt) r₁.via
    subst κ'
    have hk := r₀.index_lt.trans r₀.step_lt
    have hm := p₀.at_shift r₁ (hk.trans_le r₀.short)
      (fun z hz z' hz' => (r₀.change.prior z hz z' hz').mono (by omega)) (by omega)
    exact hm.2 (p₀.shift_present r₀).1

theorem Probe.no_history (p : Probe a s c k w H J d e δ σ l h u v x y W P)
    (hr : History a 3 s c k w H l h u v x y J d e W P) : False := by
  cases hr with
  | first _ _ => exact p.excludes_initial rfl
  | @next j d e b G D' W₁ U₁ P₁ T₁ h₀ f₁ =>
    obtain ⟨V₂,R₂,hs⟩ := h₀.record.stage
    obtain ⟨V₃,R₃,ht⟩ := f₁.record.stage
    obtain ⟨κ',r₁⟩ := (SpanPair.mk f₁ hs ht).reverse p h₀ le_rfl (p.last ht)
    exact p.no_predecessor r₁ h₀

theorem Mismatch.no_history (p : Mismatch a 3 s c k w H J d e δ l h u v x y W P)
    (hr : History a 3 s c k w H l h u v x y J d e W P) : False := by
  obtain ⟨_,hp⟩ := p.probe
  exact hp.no_history hr

theorem threeback (op : Opening a 3 s c k w H l h u v x y) : False := by
  obtain ⟨_,_,_,_,_,_,hr,hw⟩ := op.firstwrong
  exact hw.no_history hr

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Beta ===
section
/-! Cross-side alternative at the first failure. Only the exclusion of a mismatch with at least four rows is delegated. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}



theorem beta_mixed (q : Mixed a m s c k l h u v)
    (many : ∀ {w H J d e δ x y W P}, Mismatch a m s c k w H J d e δ l h u v x y W P →
      4 ≤ m → False) : False := by
  obtain ⟨x,y,h₀⟩ := q.align
  obtain ⟨w,H,g⟩ := opening q h₀
  rcases q.three.eq_or_lt with hm|hm
  · subst m
    exact threeback g
  obtain ⟨_,_,_,_,_,_,_,p⟩ := g.firstwrong
  exact many p hm

theorem beta (q : Comparison a m s c l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hv : ¬Common (l+h) (fun x => code x k))
    (many : ∀ {w H J d e δ x y W P}, Mismatch a m s c k w H J d e δ l h u v x y W P →
      4 ≤ m → False) : ∀ x ∈ l,∀ y ∈ h,code x k ≠ code y k :=
  fun x hx y hy he => beta_mixed ⟨q,hf,ht,hv,x,hx,y,hy,he⟩ many

theorem beta_three (q : Comparison a 3 s c l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hv : ¬Common (l+h) (fun x => code x k)) : ∀ x ∈ l,∀ y ∈ h,code x k ≠ code y k :=
  beta q hf ht hv fun _ hm => by omega

end StanleyM3.Cross
end

-- === StanleyM3.Many.Evaluation ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

/-- Keep the weight while evaluating at a rational point. -/
def readAt (τ : ℕ → ℚ) : R →+* T := (mapRingHom (MvPolynomial.eval τ)).comp wt.toRingHom

theorem readAt_coeff (τ : ℕ → ℚ) (F : R) (n) :
    (readAt τ F).coeff n = MvPolynomial.eval τ (layer F n) := coeff_map _ _

theorem readAt_low (τ : ℕ → ℚ) (h : Agree n F 0) : Van n (readAt τ F) :=
  X_pow_dvd_iff.mpr fun i hi => by rw [readAt_coeff,layers_agree h hi,map_zero]

theorem readAt_p (τ : ℕ → ℚ) (i : ℕ) : readAt τ (p i)=C (τ i)*X^i := by
  change (wt (p i)).map _ = _
  rw [wt_p,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    p,MvPolynomial.eval_X]

theorem readAt_deg (τ : ℕ → ℚ) (F : R) : (readAt τ F).natDegree ≤ (wt F).natDegree :=
  natDegree_map_le

def assess (σ : ℕ → T) := MvPolynomial.eval₂Hom C σ

theorem assess_p (σ : ℕ → T) (i : ℕ) : assess σ (p i) = σ i :=
  MvPolynomial.eval₂Hom_X' ..

theorem assess_standard (τ : ℕ → ℚ) : assess (fun i => C (τ i)*X^i) = readAt τ := by
  ext i k
  · simp [assess,readAt,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  · exact congrArg (fun p : T => p.coeff k) ((assess_p (fun i => C (τ i)*X^i) i).trans (readAt_p τ i).symm)

def dye (σ : ℕ → T) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (p 1 ^ i) * (σ i).map MvPolynomial.C

theorem dye_p (σ : ℕ → T) (i : ℕ) :
    dye σ (p i) = C (p 1 ^ i) * (σ i).map MvPolynomial.C := MvPolynomial.aeval_X ..

theorem dye_graded (σ : ℕ → T) : Graded (dye σ) := by
  intro i j
  rw [dye_p,coeff_C_mul,coeff_map,Pure,map_mul,map_pow,wt_p,pow_one,mul_pow,← map_pow,
    map_mul]
  have he (a : ℚ) : wt (MvPolynomial.C a) = C (MvPolynomial.C a) := by
    simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  rw [he];ring

def undye (d : ℕ → ℚ) : R[X] →+* T := mapRingHom (MvPolynomial.eval d)

theorem undye_apply (d : ℕ → ℚ) (P : R[X]) : undye d P=P.map (MvPolynomial.eval d) := rfl

theorem undye_dye (d : ℕ → ℚ) (σ : ℕ → T) (F : R) :
    undye d (dye σ F) = assess (fun i => C (d 1 ^ i)*σ i) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [undye_apply,dye,assess,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hF hG => rw [map_add,map_add,map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,← show p i = MvPolynomial.X i from rfl,dye_p,assess_p,undye_apply,
      Polynomial.map_mul,Polynomial.map_C,map_pow,p,MvPolynomial.eval_X,Polynomial.map_map]
    rw [show (MvPolynomial.eval d).comp MvPolynomial.C = RingHom.id ℚ by ext; simp,Polynomial.map_id]

end StanleyM3.Many
end

-- === StanleyM3.Many.Recover ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

theorem all_points {P : R[X]} (h : ∀ d, Van n (undye d P)) : X^n ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  apply MvPolynomial.funext
  intro d
  rw [map_zero,← coeff_map]
  exact (h d).at_zero hk

theorem van_at (σ : ℕ → T)
    (h : ∀ b : ℚ, Van n (assess (fun i => C (b ^ i)*σ i) F)) :
    X^n ∣ dye σ F :=
  all_points (fun d => by rw [undye_dye];exact h _)

theorem van_at_one (h : X^n ∣ dye σ F) : Van n (assess σ F) := by
  have hh := map_dvd (undye (fun _ => 1)) h
  rw [undye_dye] at hh
  simpa only [Van,undye_apply,Polynomial.map_pow,Polynomial.map_X,one_pow,map_one,one_mul] using hh

theorem extract (q : Pair a m s l h v v) (ht : t ∈ l) (σ : ℕ → T)
    (hf : X^n ∣ dye σ (subst a (-tailQ t) (core l h))) :
    X^n ∣ dye σ (core l h) := by
  have hz : layer ((dye σ (-tailQ t)).coeff 0) 0 ≠ 0 := by
    rw [(dye_graded σ).comm,show layer (-tailQ t) 0= -layer (tailQ t) 0 by simp [layer],tail_prefix (q.left t ht) _ q.pos,
      P_zero,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
    exact neg_ne_zero.mpr one_ne_zero
  have hv : X^n ∣ (transformed a l h v v (dye σ)).eval (dye σ (-tailQ t)) := by
    rw [transformed,cost_at_mark,M3.delta,← sub_mul,map_mul,map_mul]
    exact dvd_mul_of_dvd_left hf _
  have hh := dvd_eval (q.eval_dvd (dye_graded σ) hz hv) (dye σ (p a))
  rw [transformed,cost_full,M3.delta,← sub_mul,map_mul] at hh
  apply cancel_cost _ hh
  intro he
  have hw := (dye_graded σ).comm (forest v) 0 0
  rw [he,(forest_bound _).2,map_one,coeff_one,ite_eq_left rfl] at hw
  simp [layer] at hw

theorem recover (q : Pair a m s l h v v) (ht : t ∈ l) (σ : ℕ → T)
    (hf : ∀ b : ℚ, Van n (assess (fun i => C (b ^ i)*σ i) (subst a (-tailQ t) (core l h)))) :
    Van n (assess σ (core l h)) := van_at_one (extract q ht σ (van_at σ hf))

end StanleyM3.Many
end

-- === StanleyM3.Many.Marks ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

structure Marks (a r b : ℕ) : Prop where
  small : b<r
  middle : r<a
  high : a<2*b

def perturb (σ : ℕ → T) (a r b : ℕ) (w z v : T) (i : ℕ) :=
  σ i + if i=a then w else if i=r then z else if i=b then v else 0

theorem perturb_fixed (σ : ℕ → T) (w z v : T) (ha : pderiv a F=0)
    (hr : pderiv r F=0) (hb : pderiv b F=0) :
    assess (perturb σ a r b w z v) F = assess σ F := by
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have h₁ : i≠a := fun e => avoids ha (e ▸ hi)
  have h₂ : i≠r := fun e => avoids hr (e ▸ hi)
  have h₃ : i≠b := fun e => avoids hb (e ▸ hi)
  simp [perturb,h₁,h₂,h₃]

theorem slope_off (ht : t.order=a) (hn : a-r < b) :
    pderiv b (M3.slope r t)=0 := Connected.pderiv_of_degree
      ((slope_bound ht r).trans_lt hn)

theorem Marks.form (h : Marks a r b) (ht : t.order=a) (σ : ℕ → T) (w z v : T) :
    assess (perturb σ a r b w z v) t.Q =
      w + assess σ t.Q + z * assess σ (M3.slope r t) + v * assess σ (M3.slope b t) := by
  have ⟨hb,hr,h₂⟩ := h
  have hv := perturb_fixed σ w z v
    (slope_off ht (r:=r) (b:=a) (by omega)) (slope_off ht (b:=r) (by omega))
      (slope_off ht (b:=b) (by omega))
  have hv' := perturb_fixed σ w z v
    (slope_off ht (r:=b) (b:=a) (by omega)) (slope_off ht (b:=r) (by omega))
      (slope_off ht (b:=b) (by omega))
  let G := t.Q - p a - p r*M3.slope r t - p b*M3.slope b t
  have h₀ : pderiv a G=0 := by
    simp only [G,map_sub,pderiv_mul,top_deriv ht,slope_off ht (r:=r) (b:=a) (by omega),
      slope_off ht (r:=b) (b:=a) (by omega),p,pderiv_X_self,pderiv_X_of_ne hr.ne,
      pderiv_X_of_ne (by omega : b≠a)]
    ring
  have h₁ : pderiv r G=0 := by
    simp only [G,map_sub,pderiv_mul,slope_off ht (r:=r) (b:=r) (by omega),
      slope_off ht (r:=b) (b:=r) (by omega),p,pderiv_X_self,pderiv_X_of_ne hr.ne',
      pderiv_X_of_ne hb.ne]
    unfold M3.slope;ring
  have h₃ : pderiv b G=0 := by
    simp only [G,map_sub,pderiv_mul,slope_off ht (r:=r) (b:=b) (by omega),
      slope_off ht (r:=b) (b:=b) (by omega),p,pderiv_X_self,pderiv_X_of_ne hb.ne',
      pderiv_X_of_ne (by omega : a≠b)]
    unfold M3.slope;ring
  have he := perturb_fixed σ w z v h₀ h₁ h₃
  simp only [G,map_sub,map_mul,hv,hv',assess_p] at he
  simp only [perturb,ite_true,ite_eq_right hr.ne,ite_eq_right hb.ne,
    ite_eq_right (by omega : b≠a)] at he
  linear_combination he

end StanleyM3.Many
end

-- === StanleyM3.Many.Dilation ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

def dilate (v : ℚ) : T →+* T := compRingHom (C v * X)

theorem dilate_X (v : ℚ) : dilate v X = C v*X := X_comp

theorem dilate_C (v t : ℚ) : dilate v (C t) = C t := C_comp

theorem Van.dilate {p : T} (h : Van n p) (v : ℚ) : Van n (Many.dilate v p) := by
  have hh := map_dvd (Many.dilate v) h.dvd
  rw [map_pow,dilate_X,mul_pow] at hh
  exact (dvd_mul_left _ _).trans hh

theorem dilate_back {v : ℚ} (hv : v ≠ 0) (p : T) : dilate v (dilate v⁻¹ p) = p := by
  change (p.comp (C v⁻¹*X)).comp (C v*X) = p
  rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,inv_mul_cancel₀ hv,
    map_one,one_mul,comp_X]

theorem dilate_find (c : ℚ) (h : k≤r) (hr : 0<r) (p : T) :
    ∃ P : T, dilate c (X^k*P)=C (c^r)*(X^k*p) := by
  by_cases hc : c=0
  · exact ⟨0,by rw [hc,zero_pow hr.ne',map_zero,zero_mul,mul_zero,map_zero]⟩
  refine ⟨C (c^(r-k))*dilate c⁻¹ p,?_⟩
  rw [map_mul,map_mul,map_pow (dilate c),dilate_X,dilate_C,mul_pow,← map_pow,dilate_back hc,
    show c^r= c^k*c^(r-k) by rw [← pow_add,Nat.add_sub_of_le h],map_mul]
  ring

def base (τ : ℕ → ℚ) (i : ℕ) : T := C (τ i)*X^i

theorem base_eval (τ : ℕ → ℚ) (F : R) : assess (base τ) F = readAt τ F := by
  unfold base;rw [assess_standard]

theorem dilate_base (c : ℚ) (τ : ℕ → ℚ) (F : R) :
    assess (fun i => C (c^i)*base τ i) F = dilate c (readAt τ F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [← base_eval]
    simp [assess,dilate_C]
  | add F G hF hG => rw [map_add,map_add,map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,← show p i = MvPolynomial.X i from rfl,assess_p,readAt_p,
      map_mul,dilate_C,map_pow (dilate c),dilate_X,mul_pow,← map_pow,base];ring

theorem perturb_dilated (c : ℚ) (σ : ℕ → T) (w z v : T) (a r b : ℕ) :
    (fun i => C (c^i)*perturb σ a r b w z v i) =
      perturb (fun i => C (c^i)*σ i) a r b (C (c^a)*w) (C (c^r)*z) (C (c^b)*v) := by
  funext i
  simp only [perturb,mul_add,mul_ite,mul_zero]
  split_ifs <;> subst_vars <;> rfl

end StanleyM3.Many
end

-- === StanleyM3.Many.Chart ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

def Arow (τ : ℕ → ℚ) (x : Fin m → RTree) (i : Fin m) := readAt τ (x i).Q
def Erow (τ : ℕ → ℚ) (r : ℕ) (x : Fin m → RTree) (i : Fin m) :=
  readAt τ (M3.slope r (x i))

structure Chart (a m s r b : ℕ) (l h v : Multiset RTree) (x y : Fin m → RTree) : Prop
    extends Pair a m s l h v v, Marks a r b where
  alignL : univ.val.map x=l
  alignR : univ.val.map y=h
  same : ∀ i, M3.slope r (y i)=M3.slope r (x i)

theorem forest_rows (h : univ.val.map x=l) (σ : ℕ → T) :
    assess σ (forest l)=∏ i, assess σ (x i).Q := by
  rw [forest,← h,map_multiset_prod,Multiset.map_map,Multiset.map_map];rfl

theorem code_value (p : Marks a r b) (ho : ∀ i,(x i).order=a)
    (h : univ.val.map x=l) (τ : ℕ → ℚ) (w z v : T) :
    assess (perturb (base τ) a r b w z v) (forest l) =
      pencil (Arow τ x) (Erow τ r x) (Erow τ b x) w z v := by
  rw [forest_rows h,pencil]
  refine prod_congr rfl fun i _ => ?_
  rw [p.form (ho i),base_eval,base_eval,base_eval];rfl

variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.left_order (i : Fin m) : (x i).order=a :=
  q.left _ (by rw [← q.alignL];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))

theorem Chart.right_order (i : Fin m) : (y i).order=a :=
  q.right _ (by rw [← q.alignR];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))

theorem Chart.same_row (τ : ℕ → ℚ) : Erow τ r y = Erow τ r x := by
  funext i
  simp only [Erow]
  rw [q.same i]

theorem Chart.eval (τ : ℕ → ℚ) (w z v' : T) :
    assess (perturb (base τ) a r b w z v') (core l h) =
      spread (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y) w z v' := by
  rw [core,map_sub,code_value q.toMarks q.left_order q.alignL,
    code_value q.toMarks q.right_order q.alignR,q.same_row,spread]

theorem Chart.at_root (σ : ℕ → T) (i : Fin m) :
    assess σ (subst a (-tailQ (x i)) (core l h)) =
      -(∏ j, (assess σ (y j).Q-assess σ (x i).Q)) := by
  have hx : x i ∈ l := by rw [← q.alignL];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i))
  rw [core,map_sub,true_root hx (q.left_order i),zero_sub,map_neg,other_product q.right,
    map_multiset_prod,← q.alignR,Multiset.map_map,Multiset.map_map]
  change -(∏ j, assess σ (tailQ (y j)-tailQ (x i)))=_
  refine congrArg Neg.neg (prod_congr rfl fun j _ => ?_)
  rw [tailQ,tailQ,q.left_order,q.right_order,sub_sub_sub_cancel_right,map_sub]

end StanleyM3.Many
end

end
