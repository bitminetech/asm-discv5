import ImportedProofs.Secp256k1Sign.RecordChangeRetain

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Arm64 (Memory)

/-- The context pointers and both action buffer counters survive until publication. -/
structure Context (live : Address → Prop) (scratch buffer : Address) : Prop where
  state : covers live (scratch + 8) 8
  out : covers live (scratch + 16) 8
  size : covers live buffer 8
  used : covers live (buffer + 16) 8

structure Header (word : Address → Address) (scratch root buffer : Address)
    (capacity used : Nat) : Prop where
  state : word (scratch + 8) = root
  out : word (scratch + 16) = buffer
  size : (word buffer).toNat = capacity
  count : (word (buffer + 16)).toNat = used

variable {live : Address → Prop} {scratch root buffer : Address} {capacity used : Nat}

theorem Header.transfer {read word : Address → Address}
    (h : Header read scratch root buffer capacity used)
    (ctx : Context live scratch buffer)
    (move : ∀ q, covers live q 8 → word q = read q) :
    Header word scratch root buffer capacity used :=
  ⟨(move _ ctx.state).trans h.state,(move _ ctx.out).trans h.out,
    (congrArg BitVec.toNat (move _ ctx.size)).trans h.size,
    (congrArg BitVec.toNat (move _ ctx.used)).trans h.count⟩

theorem Header.retain {m n : Memory}
    (h : Header m.read64 scratch root buffer capacity used)
    (ctx : Context live scratch buffer)
    (frame : Retained live m.read8 n.read8) :
    Header n.read64 scratch root buffer capacity used :=
  h.transfer ctx (fun _ covered => frame.word covered)

end Discv5.RecordBuild.Change
