import ImportedProofs.Discv5OnFindNode.Space
import Proofs.Discv5OnFindNodeX86_64Parse
import Proofs.Discv5OnFindNodeX86_64Unique
import Proofs.Discv5OnFindNodeX86_64Select
import Proofs.Discv5OnFindNodeX86_64Scan
import Proofs.Discv5OnFindNodeX86_64SlotStep
import Proofs.Discv5OnFindNodeX86_64Liveness
import Proofs.Discv5OnFindNodeX86_64Nonlocal
import Equal.Discv5MsgFieldX86_64
import Equal.Discv5ItemUIntX86_64
import Equal.Discv5LogDistanceX86_64
import Equal.Discv5NodesPackX86_64
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.X86_64.Expected
  item : Discv5.ItemUInt.X86_64.EqualStatement
  distance : Discv5.LogDistance.X86_64.EqualStatement
  pack : Equal Discv5.NodesPack.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_msg_field.equal,X86_64.discv5_item_uint.equal,
    X86_64.discv5_log_distance.equal,X86_64.discv5_nodes_pack.equal,
    every_call_site_exact⟩

def startTrace (initial : Cpu) :=
  prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]

structure Start (l : Layout) (i : Input) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base = top l
  work : initial.regs.rdi = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  before : Supplied l i d (byteView initial.mem)
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true

namespace Start
variable (o : Start l i d code initial)
include o

theorem parent : own l = ⟨(stack initial).base,80⟩ := by
  unfold own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 72 ≤ 80) _)⟩

theorem save : SaveFrame l code (byteView initial.mem) (byteView (frameState initial).mem) := by
  intro q _ free
  exact spills_outside o.entry 6 (by decide) (fun h => free (o.covers h))

theorem initial_path :
    Replay initial.rip (continuation initial) initial (startTrace initial) (frameState initial) :=
  setup o.entry

end Start
end Discv5.OnFindNode.X86_64
