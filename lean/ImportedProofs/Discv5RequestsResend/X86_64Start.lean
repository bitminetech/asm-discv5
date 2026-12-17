import ImportedProofs.Discv5RequestsResend.Round
import ImportedProofs.Discv5RequestsResend.X86_64Deposit
import ImportedProofs.Discv5RequestsResend.X86_64Endpoint
import ImportedProofs.Discv5RequestsResend.X86_64Stores
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

def first (initial : Cpu) :=
  setupCall initial.rip (frameState initial)

def boot (initial : Cpu) (l : Layout) :=
  table initial.rip l.state (first initial)

def startTrace (initial : Cpu) (l : Layout) :=
  ((prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ setupEvents initial.rip) ++ tableTrace initial.rip l.scratch.base

structure Start (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base - 8#64 = l.sp
  work : initial.regs.rdi = l.scratch.base
  peer : initial.regs.rsi = (record l a.val).base
  image : ∀ q, (callerCode initial).Contains q → code q
  space : Space l i code
  data : Core (byteView initial.mem) l i
  node : Node (byteView initial.mem) (record l a.val).base i
  counts : Counts l (byteView initial.mem)
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true

namespace Start
variable (o : Start l i a code initial)
include o

theorem parent : upper l = ⟨(stack initial).base,64⟩ := by
  unfold upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base-8#64+8#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.sub_add_cancel]

theorem covers {q} (hit : (stack initial).Contains q) : (upper l).Contains q := by
  rw [o.parent]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 56 ≤ 64) _)⟩

theorem save : Reply.SaveFrame l code (byteView initial.mem) (byteView (frameState initial).mem) := by
  intro q _ free
  exact spills_outside o.entry 6 (by decide) (fun h => free (o.covers h))

theorem initial_path :
    Replay initial.rip (continuation initial) initial
      ((prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ setupEvents initial.rip) (first initial) := by
  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  exact (setup o.entry).append (setup_call o.entry cur)

end Start
end Discv5.RequestsResend.X86_64
