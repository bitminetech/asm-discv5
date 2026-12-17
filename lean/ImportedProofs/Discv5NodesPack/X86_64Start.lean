import ImportedProofs.Discv5NodesPack.Frame
import ImportedProofs.Discv5NodesPack.X86_64Keep
import Proofs.Discv5NodesPackX86_64Advance
import Proofs.Discv5NodesPackX86_64Restore
import Proofs.Discv5NodesPackX86_64Slots
import Proofs.Discv5NodesPackX86_64Limit

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

structure Links : Prop where
  record : Discv5.Requirements.ResultRecord.X86_64.Expected
  send : Equal NodesSend.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_result_record.equal,X86_64.discv5_nodes_send.equal,
    every_call_site_exact⟩

def first (initial : Cpu) :=
  init initial.rip (frameState initial)

def startTrace (initial : Cpu) :=
  (prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ initTrace initial.rip

structure Start (l : Layout) (i : Input) (r : Request)
    (flag : Word) (code : Address → Prop) (initial : Cpu) : Prop where
  canonicalSite : ∀ k, canonical (sitePC initial.rip k) = true
  space : Space l code
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base - 8#64 = level l
  work : initial.regs.rdi = l.scratch.base
  count : initial.regs.rsi = r.hi
  mode : initial.regs.rdx = flag
  total : initial.regs.rcx = r.total
  zero : r.start = 0
  data : InputAt l r i (byteView initial.mem)
  image : ∀ a, (callerCode initial).Contains a → code a
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true

namespace Start
variable (o : Start l i r flag code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,80⟩ := by
  unfold outer Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base-8#64+8#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.sub_add_cancel]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
  rw [o.parent]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 72 ≤ 80) _)⟩

theorem save : SaveFrame l code (byteView initial.mem) (byteView (frameState initial).mem) := by
  intro q _ free
  exact spills_outside o.entry 6 (by decide) (fun h => free (o.covers h))

theorem run : Replay initial.rip (continuation initial) initial (startTrace initial) (first initial) := by
  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  exact (setup o.entry).append (init_run o.entry cur).1

end Start
end Discv5.NodesPack.X86_64
