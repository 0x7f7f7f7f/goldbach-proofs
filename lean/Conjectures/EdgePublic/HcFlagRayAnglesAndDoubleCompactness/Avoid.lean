import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.JBridge

namespace RayComp

private theorem choose_delta {a : ℕ} {F : Type*} [Field F] (E : Matrix (Fin a) (Fin a) F)
    (he : E ≠ 0) (lam : ℕ → Fin a → ℤ) :
    ∃ δ : ℕ → ℤ, ∀ j, (∀ i l, E i l ≠ 0 → δ j ≤ lam j i - lam j l) ∧
         ∃ i l, E i l ≠ 0 ∧ δ j = lam j i - lam j l := by
  classical
  let s := Finset.univ.filter (fun p : Fin a × Fin a => E p.1 p.2 ≠ 0)
  have hs : s.Nonempty := by
    by_contra hf
    apply he
    ext i l
    by_contra h
    exact hf ⟨(i,l), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  choose p hp hm using fun j => Finset.exists_min_image s
    (fun q => lam j q.1 - lam j q.2) hs
  exact ⟨fun j => lam j (p j).1 - lam j (p j).2, fun j =>
    ⟨fun i l h => hm j (i,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
     (p j).1,(p j).2,(Finset.mem_filter.mp (hp j)).2,rfl⟩⟩

theorem avoid (F X : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [ProperSpace F] [MetricSpace X] (a m : ℕ) (O : Subring F) (π : F)
    (ha : 1 < a) (ho : ∀ x:F, x∈O ↔ ‖x‖≤1) (hp : 0 < ‖π‖) (h1 : ‖π‖ < 1)
    (hd : ∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) :
 let M := Matrix (Fin a) (Fin a) F
 ∀ (P:Mˣ → (Fin a → ℝ) → X) (ball:X → Set M),
 (∀ (A:Mˣ) (y:Fin a → ℝ) (Z:M), Z∈ball (P A y) ↔
   ∀ i l, ‖((↑A⁻¹:M)*Z*(A:M)) i l‖*‖π‖^(y i-y l)≤‖π‖^(-(m:ℤ))) →
 (∀ (A C : Mˣ) (w u : Fin a → ℤ) (q : Equiv.Perm (Fin a)) (lam : ℕ → Fin a → ℤ),
 (∀ i j, ‖(A:M) i j‖ ≤ 1 ∧ ‖(↑A⁻¹:M) i j‖ ≤ 1) →
 (∀ k, Submodule.span F {v | ∃ i,k≤w i ∧ v=fun l => (A:M) l i}=
   Submodule.span F {v | ∃ i,k≤u i ∧ v=fun l => (C:M) l i}) →
 (∀ j k, Submodule.span F {v | ∃ i, k≤lam j i ∧ v=Pi.single i (1:F)}=
   Submodule.span F {v | ∃ i,k≤lam j (q i) ∧ v=fun l => (C:M) l i}) →
 Filter.Tendsto (fun j => ∑ i,∑ l, ((lam j (q i):ℝ)-lam j (q l))*((u i:ℝ)-u l)) Filter.atTop Filter.atTop →
 ∃ j, dist (P 1 (fun i => (lam j i:ℝ))) (P A (fun i => (w i:ℝ)))^2 <
   dist (P 1 (fun i => (lam j i:ℝ))) (P 1 (fun _ => 0))^2) →
 ∀ (E Z:M) (lam:ℕ → Fin a → ℤ), E≠0 → E^a=0 →
 (∀ j i l, lam j i≤lam j l ↔ lam 0 i≤lam 0 l) →
 (∀ i l, E i l≠0 → Filter.Tendsto (fun j => lam j i-lam j l) Filter.atTop Filter.atTop) →
 (∀ j, Z∈ball (P 1 (fun _ => 0)) ∧ ∀ (A:Mˣ) (w:Fin a → ℤ),
   let Y := P A (fun i => (w i:ℝ))
   dist (P 1 (fun i => (lam j i:ℝ))) Y^2<dist (P 1 (fun i => (lam j i:ℝ))) (P 1 (fun _ => 0))^2 →
   Z∉ball Y) → Z*E≠E*Z := by
  classical
  intro M P ball hball geo E Z lam he hn hor hdiv hz hcom
  obtain ⟨r,len,e,b,hl,_,hj,_,_,hc,_⟩ := flag_pair.{_,0,0}.1 F a E hn
  let w := fun i:Fin a => (1:ℤ)-(len (e.symm i).1:ℤ)+2*(e.symm i).2.val
  obtain ⟨_,A,p,hA,hf,hscale⟩ := flag_pair.{0,_,0}.2.1 F O π ho hp h1 hd a b w
  obtain ⟨δ,hδ⟩ := choose_delta E he lam
  obtain ⟨C,u,q,hu,hq,_,_,_,hdbl,ht⟩ :=
    flag_pair.{0,0,_}.2.2 F a r len e b E he hl hj lam δ hor hδ hdiv
  have hA' : ∀ i j, ‖(A:M) i j‖ ≤ 1 ∧ ‖(↑A⁻¹:M) i j‖ ≤ 1 :=
    fun i j => ⟨(ho _).mp (hA i j).1,(ho _).mp (hA i j).2⟩
  have ht' := ht.const_mul_atTop (by have : 0 < a := Nat.zero_lt_of_lt ha; positivity : (0:ℝ) < 2*a)
  obtain ⟨j,hj'⟩ := geo A C (fun i => w (p i)) (fun i => w (u i)) q lam
    hA' (fun k => (hf k).symm.trans (hu k)) hq (ht'.congr (fun j => (hdbl j).symm))
  apply (hz j).2 A (fun i => w (p i)) hj'
  apply (hball _ _ _).mpr
  have hZ : ∀ i j, ‖Z i j‖ ≤ ‖π‖^(-(m:ℤ)) := by
    simpa using (hball 1 (fun _ => 0) Z).mp (hz 0).1
  simpa only [one_mul] using (hscale Z m hZ (hc Z hcom)).2 1 zero_le_one

end RayComp
