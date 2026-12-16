import ImportedProofs.Discv5OnPing.Visible
import ImportedProofs.Discv5OnPing.X86_64Outcome

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open Discv5.NodeAdd.X86_64 (spillAddress)
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))} {other v v' : Cpu} {e f : Trace}

structure Comparable (table : Table) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) (initial other : Cpu) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  input : Table.Visible (byteView initial.mem) (byteView other.mem) l table

theorem local_trace (same : Comparable d c c' initial other) :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp,(setup_cursor initial).2.1,(setup_cursor other).2.1]
  simp only [prologueTrace,prologueEvent,spillAddress,stack,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]

end Discv5.OnPing.X86_64
