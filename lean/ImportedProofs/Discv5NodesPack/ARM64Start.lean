import ImportedProofs.Discv5NodesPack.Frame
import ImportedProofs.Discv5NodesPack.ARM64Keep
import Proofs.Discv5NodesPackARM64Advance
import Proofs.Discv5NodesPackARM64Restore

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

structure Links : Prop where
  record : Discv5.Requirements.ResultRecord.ARM64.Expected
  send : Equal NodesSend.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_result_record.equal,ARM64.discv5_nodes_send.equal,
    every_call_linked⟩

def first (initial : State) :=
  init initial.pc (pushed initial 6)

def startTrace (initial : State) :=
  setupTrace initial ++ initTrace initial.pc

structure Start (l : Layout) (i : Input) (r : Request)
    (flag : Word) (code : Address → Prop) (initial : State) : Prop where
  space : Space l code
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = level l
  work : initial.readReg64 .x0 = l.scratch.base
  count : initial.readReg64 (.gpr 1) = r.hi
  mode : initial.readReg64 (.gpr 2) = flag
  total : initial.readReg64 (.gpr 3) = r.total
  zero : r.start = 0
  data : InputAt l r i initial.mem
  image : ∀ a, (callerCode initial).Contains a → code a

namespace Start
variable (o : Start l i r flag code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,96⟩ := by
  unfold outer Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code initial.mem (pushed initial 6).mem := by
  intro q _ free
  apply Crypto.ARM64.Imported.read8_of_cell
  exact stack_prefix_outside (bytes := savedBytes initial 6) o.entry (by rw [saved_length])
    (fun h => free (o.covers h))

theorem run : Replay initial.pc (continuation initial) initial (startTrace initial) (first initial) := by
  have cur : Cursor initial 7 (pushed initial 6) :=
    ⟨(setup_cursor initial).1,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6)
      o.entry (by rw [saved_length])⟩
  exact (setup o.entry).append (init_run o.entry cur).1

end Start
end Discv5.NodesPack.ARM64
