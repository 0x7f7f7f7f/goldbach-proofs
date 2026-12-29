import Mathlib

set_option maxHeartbeats 1300000 in
theorem Conjectures.LanglandsBridges.DiagramTorusPicardMultiplicativeDescent : (by
  classical
  exact
    ∀ (k P N : Type) [Field k] [CharZero k] [CommGroup P] [CommGroup N]
      (i : N →* P) (σ : P ≃* P) (τ : N ≃* N)
      (c : P → P → kˣ) (u : N → kˣ) (a : P → kˣ),
      (∀ x y z, c x y * c (x*y) z = c y z * c x (y*z)) →
      (∀ x y, c x y = c y x) → (∀ x, c 1 x = 1) →
      (∀ n m, c (i n) (i m) * u (n*m) = u n * u m) → u 1 = 1 →
      (∀ n, σ (i n) = i (τ n)) →
      (∀ x y, c x y * a (x*y) = a x * a y * c (σ x) (σ y)) →
      (∀ n, a (i n) * u (τ n) = u n) →
      a 1 = 1 ∧
      ∃! tr : N → P → kˣ,
        (∀ n x, u n * tr n x = c (i n) x) ∧
        (∀ x, tr 1 x = 1) ∧
        (∀ n m x, tr n x * tr m (i n*x) = tr (m*n) x) ∧
        (∀ n m x y, tr n x * tr m y * c (i n*x) (i m*y) =
          c x y * tr (n*m) (x*y)) ∧
        (∀ n x, tr n x * a (i n*x) = a x * tr (τ n) (σ x)) ∧
        (∀ n, (i n = 1 → ∀ x, tr n x = (u n)⁻¹)) ∧
        ∀ (J : Type) [Fintype J],
          ∃! fuse : P → (J → P) → kˣ,
            fuse = (fun x y =>
              (((Finset.univ : Finset J).toList.foldl
                (fun (z : P × kˣ) j => (z.1 * y j, z.2 * c z.1 (y j))) (x, (1 : kˣ)))).2) ∧
            (∀ (l : List J) (x : P) (y : J → P),
              (l.Perm (Finset.univ : Finset J).toList →
                l.foldl (fun (z : P × kˣ) j => (z.1 * y j, z.2 * c z.1 (y j))) (x, (1 : kˣ)) =
                  (x * (∏ j, y j), fuse x y))) ∧
            (∀ (l : List (List J)) (x : P) (y : J → P),
              let block := fun b : List J =>
                b.foldl (fun (z : P × kˣ) j => (z.1 * y j, z.2 * c z.1 (y j)))
                  ((1 : P), (1 : kˣ))
              (l.flatten.Perm (Finset.univ : Finset J).toList →
                l.foldl (fun (z : P × kˣ) b =>
                  (z.1 * (block b).1, z.2 * (block b).2 * c z.1 (block b).1))
                  (x,(1 : kˣ)) = (x * (∏ j, y j), fuse x y))) ∧
            (∀ n (m : J → N) x (y : J → P),
              tr n x * (∏ j, tr (m j) (y j)) * fuse (i n*x) (fun j => i (m j)*y j) =
                fuse x y * tr (n * ∏ j, m j) (x * ∏ j, y j)) ∧
            (∀ x (y : J → P), fuse x y * a (x * ∏ j, y j) =
              a x * (∏ j, a (y j)) * fuse (σ x) (σ ∘ y))) := by
  classical
  intro k P N _ _ _ _ i σ τ c u a coc sym one uc u1 equiv ac au
  let tr (n : N) (x : P) := c (i n) x / u n
  have rel (n x) : u n * tr n x = c (i n) x := by simp [tr]
  have tc (n m : N) (x : P) : tr n x * tr m (i n*x) = tr (m*n) x := by
    apply mul_left_cancel (a := u m * u n)
    calc
      _ = c (i n) x * c (i m) (i n*x) := by rw [← rel, ← rel]; ac_rfl
      _ = c (i m) (i n) * c (i m * i n) x := (coc _ _ _).symm
      _ = _ := by rw [← uc m n,← map_mul,← rel (m*n)];ac_rfl
  have slide (n : N) (x y) :
      tr n x * c (i n*x) y = c x y * tr n (x*y) := by
    apply mul_left_cancel (a := u n)
    rw [← mul_assoc,rel,coc,mul_left_comm (u n),rel]
  have pair (n m : N) (x y) :
      tr n x * tr m y * c (i n*x) (i m*y) = c x y * tr (n*m) (x*y) := by
    rw [mul_assoc,sym (i n*x),slide,sym y,← mul_assoc,slide,
      show y*(i n*x) = i n*(x*y) by ac_rfl,mul_assoc,tc,mul_comm m n]
  have transport (n x) : tr n x * a (i n*x) = a x * tr (τ n) (σ x) := by
    apply mul_left_cancel (a := u n)
    rw [← mul_assoc,rel,ac,equiv,← rel,← au n]
    ac_rfl
  constructor
  · simpa [u1] using au 1
  refine ⟨tr,⟨rel,fun x => by simp [tr,one,u1],tc,pair,transport,
    fun n h x => by simp [tr,h,one],?_⟩,?_⟩
  · intro J F
    let r := (Finset.univ : Finset J).toList
    let step (y : J → P) (z : P × kˣ) (j : J) := (z.1*y j,z.2*c z.1 (y j))
    let g (l : List J) (x : P) (y : J → P) := (l.foldl (step y) (x,1)).2
    have fst (l : List J) (x : P) (y : J → P) :
        (l.foldl (step y) (x,1)).1 = x * (l.map y).prod := by
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l j ih => simp [List.foldl_append,step,show (l.foldl (step y) (x,1)).1 = _ from ih,mul_assoc]
    have last (l : List J) (j : J) (x : P) (y : J → P) :
        g (l++[j]) x y = g l x y * c (x*(l.map y).prod) (y j) := by
      unfold g
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact congrArg (fun z => _ * c z (y j)) (fst l x y)
    have prod {A : Type} [CommMonoid A] (w : J → A) :
        (r.map w).prod = ∏ j,w j := by
      simp [r]
    have perm (l : List J) (x : P) (y : J → P) (h : l.Perm r) :
        l.foldl (step y) (x,1) = (x * (∏ j,y j),g r x y) := by
      have hh (j : J) (_ : j ∈ l) (z : J) (_ : z ∈ l) (w : P × kˣ) :
          step y (step y w j) z = step y (step y w z) j := by
        apply Prod.ext
        · dsimp [step];ac_rfl
        dsimp [step]
        rw [mul_assoc,coc,mul_assoc w.2,coc (w.1) (y z),sym (y j), mul_comm (y j)]
      rw [h.foldl_eq' hh]
      exact Prod.ext ((fst _ _ _).trans (congrArg (x * ·) (prod y))) rfl
    refine ⟨g r,⟨rfl,perm,?_,?_,?_⟩,fun f h => h.1⟩
    · intro l x y block h
      have blockEq (z : P × kˣ) (b : List J) :
          (z.1*(block b).1,z.2*(block b).2*c z.1 (block b).1) = b.foldl (step y) z := by
        induction b using List.reverseRecOn with
        | nil => simp [block,sym z.1 1,one]
        | append_singleton b j ih =>
          have he : block (b++[j]) = step y (block b) j := by
            unfold block
            rw [List.foldl_append]
            rfl
          rw [List.foldl_append,List.foldl_cons,List.foldl_nil, ← ih,he]
          apply Prod.ext
          · simp [step,mul_assoc]
          dsimp [step]
          rw [mul_assoc (z.2 * _),coc z.1]
          simp only [mul_assoc]
      have hb := perm l.flatten x y h
      rw [List.foldl_flatten] at hb
      simp_rw [blockEq]
      exact hb
    · intro n m x y
      have h (l : List J) :
          tr n x * (l.map (fun j => tr (m j) (y j))).prod *
              g l (i n*x) (fun j => i (m j)*y j) =
            g l x y * tr (n*(l.map m).prod) (x*(l.map y).prod) := by
        induction l using List.reverseRecOn with
        | nil => simp [g]
        | append_singleton l j ih =>
          have e : (i n*x) * (l.map (fun j => i (m j)*y j)).prod =
              i (n*(l.map m).prod) * (x*(l.map y).prod) := by
            simp only [List.prod_map_mul,map_mul,map_list_prod,List.map_map,Function.comp_def]
            ac_rfl
          rw [last,last]
          simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
          rw [e,← mul_assoc n,← mul_assoc x,mul_assoc (g l x y),← pair]
          rw [← mul_assoc (tr n x),mul_mul_mul_comm (tr n x * _) _ (g _ _ _),ih]
          ac_rfl
      simpa only [prod] using h r
    · intro x y
      have h (l : List J) :
          g l x y * a (x*(l.map y).prod) =
            a x * (l.map (fun j => a (y j))).prod * g l (σ x) (σ ∘ y) := by
        induction l using List.reverseRecOn with
        | nil => simp [g]
        | append_singleton l j ih =>
          rw [last,last]
          simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
          rw [← mul_assoc x,mul_assoc (g l x y),ac, map_mul,← mul_assoc _ (a (x*_)*_), ← mul_assoc, ih]
          simp only [map_list_prod,List.map_map]
          ac_rfl
      simpa only [prod] using h r
  · intro q h
    funext n x
    exact mul_left_cancel ((h.1 n x).trans (rel n x).symm)
