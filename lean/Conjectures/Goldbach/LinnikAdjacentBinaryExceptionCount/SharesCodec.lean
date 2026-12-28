import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFormula

/-! A compact representation of rational cone certificates.
The decoder is deliberately untrusted. Only the already proved geometric and
arithmetic checks on the decoded certificate enter the integral bound. -/
namespace AdjacentPair.Shares.Cone

structure Codec (P H : Type) where
  vertex : ℕ → P
  form : ℕ → H
  vertexBase : ℕ
  formBase : ℕ
  localBase : ℕ
  branchBase : ℕ

namespace Codec
variable {P H : Type} (C : Codec P H)

/-- Successive low digits select the local ray list. -/
def vertices : ℕ → ℕ → List P
  | 0, _ => []
  | n+1, z => C.vertex (z % C.vertexBase) :: vertices n (z / C.vertexBase)

def faces (next : ℕ → Fan P H × ℕ) : ℕ → ℕ → List (H × Fan P H) × ℕ
  | 0, z => ([],z)
  | m+1, z =>
    let child := next (z / C.formBase)
    let more := faces next m child.2
    ((C.form (z % C.formBase),child.1) :: more.1,more.2)

/-- The vertex, arity, and each facet in depth-first order.
A face of dimension at most two uses only one ray projection. -/
def fan (v : List P) : ℕ → ℕ → Fan P H × ℕ
  | 0, z => (.stop,z)
  | n+1, z =>
    let y := z / C.localBase
    let base := if n < 2 then 1 else C.branchBase
    let t := C.faces (fan v n) (y % base + 1) (y / base)
    (.step (v[z % C.localBase]?.getD (C.vertex 0)) t.1,t.2)

def cell (k : ℕ) (a : H) (z : ℕ) : Sheet P H H :=
  let n := z % C.localBase
  let y := z / C.localBase
  let v := C.vertices n y
  .cell v a (C.fan v k (y / C.vertexBase^n)).1

end Codec
end AdjacentPair.Shares.Cone
