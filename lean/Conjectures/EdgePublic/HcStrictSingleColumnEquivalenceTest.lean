import Mathlib

section
set_option maxHeartbeats 1200000 in
open scoped Classical in
private theorem hcc23p0 : ((∀ (A J:Type) [DecidableEq A] [DecidableEq J] (L:Set J) (i:L)
  (M:A → J →₀ ℕ) (F B:L → ℕ) (N D m:ℕ) (r:ℝ)
  (c:Option L → ℝ) (rank:Option L → ℕ → ℕ),
  let obj:=fun U:A →₀ ℕ => U.sum (fun a n => n • M a)
  let Hom:=fun {X:Type} (U V:X →₀ ℕ) => ∀ x:X,Matrix (Fin (V x)) (Fin (U x)) ℂ
  ∀ (act:∀ U V:A →₀ ℕ,Hom U V →ₗ[ℂ] Hom (obj U) (obj V)),
  let eqv:=(∀ U V,Function.Bijective (act U V)) ∧
    (∀ V:J →₀ ℕ,∃ U,obj U=V)
  let scale:ℝ:=(N:ℝ)*(D:ℝ)^(-(m:ℤ))
  let test:=fun (z:L → ℝ) (j:L) =>
    (j=i → |scale*z j-1| <1/2) ∧ (j≠i → 1/2<scale*z j)
  let ratio:=fun j:L => c (some j)/c none
  let read:=fun s:ℕ => fun j:L => (rank (some j) s:ℝ)/rank none s
  (eqv ↔ F i=1 ∧ ∀ j:L,0<F j) →
  0<N → 0<D → 0< m → 0≤r → (N:ℝ)*r^m<1/2 →
  (∀ j:L,|scale*B j-F j| ≤(N:ℝ)*r^m) →
  0<c none → (∀ j,ratio j=B j) →
  (∀ x,∃ k,∀ s≥k,(rank x s:ℝ)=c x) →
  (∀ j,|scale*ratio j-F j| <1/2) ∧
  ((∀ j:L,test ratio j) ↔ F i=1 ∧ ∀ j:L,0<F j) ∧
  (eqv ↔ ∀ j:L,test ratio j) ∧
  (∀ j:L,∃ k,∀ s≥k,0<rank none s ∧ read s j=ratio j) ∧
  (∀ T:Finset L,∃ k,∀ s≥k,0<rank none s ∧
     (∀ j∈T,read s j=ratio j) ∧
     ((∀ j:L,j∈T) → (eqv ↔ ∀ j∈T,test (read s) j))) ∧
  (∀ s:ℕ, (∀ x,(rank x s:ℝ)=c x) → (eqv ↔ ∀ j:L,test (read s) j)))) := by
  classical
  intro A J _ _ L i M F B N D m r c rank obj Hom act eqv scale test ratio read
    he _ _ _ _ hr hb hc hratio hstab
  have clos (j : L) : |scale*ratio j-F j| < 1/2 := by
    rw [hratio]
    exact (hb j).trans_lt hr
  have iffTest : (∀ j : L, test ratio j) ↔ F i = 1 ∧ ∀ j : L, 0 < F j := by
    constructor
    · intro h
      have fi : F i = 1 := by
        obtain ⟨p,q⟩ := abs_lt.mp ((h i).1 rfl)
        obtain ⟨u,v⟩ := abs_lt.mp (clos i)
        have g : 0 < (F i : ℝ) := by linarith only [p,v]
        have l : (F i : ℝ) < 2 := by linarith only [q,u]
        have g' : 0 < F i := by exact_mod_cast g
        have l' : F i < 2 := by exact_mod_cast l
        omega
      refine ⟨fi,fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj,fi]
      have g : 0 < (F j : ℝ) := by
        linarith only [(h j).2 hj,(abs_lt.mp (clos j)).2]
      exact_mod_cast g
    rintro ⟨fi,hf⟩ j
    constructor
    · intro hji
      rw [hji]
      simpa only [fi,Nat.cast_one] using clos i
    intro _
    have g : 1 ≤ (F j : ℝ) := by exact_mod_cast (show 1 ≤ F j from hf j)
    linarith only [g,(abs_lt.mp (clos j)).1]
  have et : eqv ↔ ∀ j : L, test ratio j := he.trans iffTest.symm
  refine ⟨clos,iffTest,et,?_,?_,?_⟩
  · intro j
    obtain ⟨u,hu⟩ := hstab none
    obtain ⟨v,hv⟩ := hstab (some j)
    refine ⟨max u v,fun s hs => ?_⟩
    have e₀ := hu s ((le_max_left ..).trans hs)
    have e₁ := hv s ((le_max_right ..).trans hs)
    have hp : 0 < (rank none s:ℝ) := e₀.symm ▸ hc
    exact ⟨by exact_mod_cast hp,by unfold read ratio;rw [e₁,e₀]⟩
  · intro T
    choose k hk using hstab
    refine ⟨max (k none) (T.sup (fun j => k (some j))),fun s hs => ?_⟩
    have e₀ := hk none s ((le_max_left ..).trans hs)
    have hp : 0 < (rank none s:ℝ) := e₀.symm ▸ hc
    have e (j : L) (hj : j ∈ T) : read s j = ratio j := by
      have le := Finset.le_sup (f := fun j => k (some j)) hj
      unfold read ratio
      rw [hk (some j) s (le.trans ((le_max_right ..).trans hs)),e₀]
    refine ⟨by exact_mod_cast hp,e,fun all => ?_⟩
    rw [show read s = ratio from funext (fun j => e j (all j))]
    exact et.trans ⟨fun f j _ => f j,fun f j => f j (all j)⟩
  intro s hs
  have eq : read s = ratio := by
    funext j
    unfold read ratio
    rw [hs,hs]
  rw [eq]
  exact et
end

section
open scoped Classical in
private theorem hcc23p1 : ((∀ (I:Type) (d:Option I → ℕ)
  (X:Option I → Type) (reg:∀ z,Set (X z))
  (x:∀ z,Fin (d z) → X z) (E:∀ z,Fin (d z))
  (v:∀ z,Fin (d z) → X z → ℂ) (θ:∀ z,X z → ℂ)
  (a:∀ z,Fin (d z) → ℂ) (r:Option I → ℕ → ℕ),
  let P:∀ z,Matrix (Fin (d z)) (Fin (d z)) ℂ:=fun z => (fun j i => v z i (x z j):Matrix (Fin (d z)) (Fin (d z)) ℂ)
  let read:=fun z => ∑ j,(P z)⁻¹ (E z) j*θ z (x z j)
  (∀ z j,x z j∈reg z) → (∀ z,Matrix.det (P z)≠0) →
  (∀ z,∀ y∈reg z,θ z y=∑ i,a z i*v z i y) →
  a none (E none)≠0 →
  (∀ z,∃ k,∀ s≥k,(r z s:ℂ)=a z (E z)) →
  (∀ z,read z=a z (E z)) ∧
  ∀ j:I,∃ k,∀ s≥k,read none≠0 ∧
   read (some j)/read none=(r (some j) s:ℂ)/(r none s:ℂ))) := by
  classical
  intro I d X reg x E v θ a r P read hx hdet hθ hn hr
  have he (z) : read z = a z (E z) := by
    have hv : (fun j => θ z (x z j)) = (P z).mulVec (a z) := by
      funext j
      rw [hθ z _ (hx z j)]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    change ((P z)⁻¹.mulVec (fun j => θ z (x z j))) (E z) = _
    rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet z)),
      Matrix.one_mulVec]
  refine ⟨he,fun j => ?_⟩
  obtain ⟨k,hk⟩ := hr none
  obtain ⟨l,hl⟩ := hr (some j)
  refine ⟨max k l,fun s hs => ?_⟩
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hs
  rw [he,he,hk s hs₀,hl s hs₁]
  exact ⟨hn,rfl⟩
end

section
open scoped Classical in
private theorem hcc23p2 : (∀ (A:Type) [Fintype A] [DecidableEq A] (e:A) (d:A → ℕ)
 (act:(A →₀ ℕ) → (A →₀ ℕ) → (A →₀ ℕ)) (reg:A →₀ ℕ),
 let simple:=fun x:A => Finsupp.single x (1:ℕ)
 let step:=fun U => fun W:(A →₀ ℕ)×(A →₀ ℕ) => (act U W.1,act U W.2)
 let obj:=fun U => step U (simple e,0)
 let col:=fun j:Bool×A => if j.1 then (obj reg).2 j.2 else (obj reg).1 j.2
 (∀ a,0<d a) → d e=1 → (∀ a,reg a=d a) →
 (∀ U,act U 0=0) → (∀ U,act U (simple e)=U) →
 col (false,e)=1 ∧ (∀ a,0<col (false,a)) ∧ (∀ a,col (true,a)=0) ∧
 (¬∀ j,0<col j) ∧ (¬∃ U,obj U=(0,simple e)) ∧
 ¬Function.Surjective obj) := by
  classical
  intro A _ _ e d act reg simple step obj col hd he hr h0 h1
  have ho (U) : obj U = (U,0) := by simp [obj,step,h0,h1]
  have hne : ¬∃ U, obj U=(0,simple e) := by
    rintro ⟨U,hU⟩
    have hh := congrArg (fun v : (A →₀ ℕ) × (A →₀ ℕ) => v.2 e) hU
    simp [ho,simple] at hh
  refine ⟨by simp [col,ho,hr,he],fun a => ?_,fun a => ?_,?_,hne,
    fun hs => hne (hs (0,simple e))⟩
  · simpa [col,ho,hr] using hd a
  · simp [col,ho]
  · intro h
    simpa [col,ho] using h (true,e)
end

theorem Conjectures.EdgePublic.HcStrictSingleColumnEquivalenceTest : (by
  classical
  exact ((∀ (A J:Type) [DecidableEq A] [DecidableEq J] (L:Set J) (i:L)
  (M:A → J →₀ ℕ) (F B:L → ℕ) (N D m:ℕ) (r:ℝ)
  (c:Option L → ℝ) (rank:Option L → ℕ → ℕ),
  let obj:=fun U:A →₀ ℕ => U.sum (fun a n => n • M a)
  let Hom:=fun {X:Type} (U V:X →₀ ℕ) => ∀ x:X,Matrix (Fin (V x)) (Fin (U x)) ℂ
  ∀ (act:∀ U V:A →₀ ℕ,Hom U V →ₗ[ℂ] Hom (obj U) (obj V)),
  let eqv:=(∀ U V,Function.Bijective (act U V)) ∧
    (∀ V:J →₀ ℕ,∃ U,obj U=V)
  let scale:ℝ:=(N:ℝ)*(D:ℝ)^(-(m:ℤ))
  let test:=fun (z:L → ℝ) (j:L) =>
    (j=i → |scale*z j-1| <1/2) ∧ (j≠i → 1/2<scale*z j)
  let ratio:=fun j:L => c (some j)/c none
  let read:=fun s:ℕ => fun j:L => (rank (some j) s:ℝ)/rank none s
  (eqv ↔ F i=1 ∧ ∀ j:L,0<F j) →
  0<N → 0<D → 0< m → 0≤r → (N:ℝ)*r^m<1/2 →
  (∀ j:L,|scale*B j-F j| ≤(N:ℝ)*r^m) →
  0<c none → (∀ j,ratio j=B j) →
  (∀ x,∃ k,∀ s≥k,(rank x s:ℝ)=c x) →
  (∀ j,|scale*ratio j-F j| <1/2) ∧
  ((∀ j:L,test ratio j) ↔ F i=1 ∧ ∀ j:L,0<F j) ∧
  (eqv ↔ ∀ j:L,test ratio j) ∧
  (∀ j:L,∃ k,∀ s≥k,0<rank none s ∧ read s j=ratio j) ∧
  (∀ T:Finset L,∃ k,∀ s≥k,0<rank none s ∧
     (∀ j∈T,read s j=ratio j) ∧
     ((∀ j:L,j∈T) → (eqv ↔ ∀ j∈T,test (read s) j))) ∧
  (∀ s:ℕ, (∀ x,(rank x s:ℝ)=c x) → (eqv ↔ ∀ j:L,test (read s) j))) ∧
 (∀ (I:Type) (d:Option I → ℕ)
  (X:Option I → Type) (reg:∀ z,Set (X z))
  (x:∀ z,Fin (d z) → X z) (E:∀ z,Fin (d z))
  (v:∀ z,Fin (d z) → X z → ℂ) (θ:∀ z,X z → ℂ)
  (a:∀ z,Fin (d z) → ℂ) (r:Option I → ℕ → ℕ),
  let P:∀ z,Matrix (Fin (d z)) (Fin (d z)) ℂ:=fun z => (fun j i => v z i (x z j):Matrix (Fin (d z)) (Fin (d z)) ℂ)
  let read:=fun z => ∑ j,(P z)⁻¹ (E z) j*θ z (x z j)
  (∀ z j,x z j∈reg z) → (∀ z,Matrix.det (P z)≠0) →
  (∀ z,∀ y∈reg z,θ z y=∑ i,a z i*v z i y) →
  a none (E none)≠0 →
  (∀ z,∃ k,∀ s≥k,(r z s:ℂ)=a z (E z)) →
  (∀ z,read z=a z (E z)) ∧
  ∀ j:I,∃ k,∀ s≥k,read none≠0 ∧
   read (some j)/read none=(r (some j) s:ℂ)/(r none s:ℂ)) ∧
 ∀ (A:Type) [Fintype A] [DecidableEq A] (e:A) (d:A → ℕ)
 (act:(A →₀ ℕ) → (A →₀ ℕ) → (A →₀ ℕ)) (reg:A →₀ ℕ),
 let simple:=fun x:A => Finsupp.single x (1:ℕ)
 let step:=fun U => fun W:(A →₀ ℕ)×(A →₀ ℕ) => (act U W.1,act U W.2)
 let obj:=fun U => step U (simple e,0)
 let col:=fun j:Bool×A => if j.1 then (obj reg).2 j.2 else (obj reg).1 j.2
 (∀ a,0<d a) → d e=1 → (∀ a,reg a=d a) →
 (∀ U,act U 0=0) → (∀ U,act U (simple e)=U) →
 col (false,e)=1 ∧ (∀ a,0<col (false,a)) ∧ (∀ a,col (true,a)=0) ∧
 (¬∀ j,0<col j) ∧ (¬∃ U,obj U=(0,simple e)) ∧
 ¬Function.Surjective obj)) := by
  exact ⟨hcc23p0, hcc23p1, hcc23p2⟩
