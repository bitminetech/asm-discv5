import ImportedProofs.Discv5LookupAdvance.Result
import Proofs.Discv5LookupAdvanceX86_64Tag
import Equal.Discv5RequestStartX86_64
import Equal.Discv5LookupDistancesX86_64
import Equal.Discv5EmitDoneX86_64
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def first (initial : Cpu) :=
  setupCall initial.rip (frameState initial)

def startTrace (initial : Cpu) (l : Layout) (i : Input) :=
  ((prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ setupEvents initial.rip) ++ activeTrace initial.rip (lookupArea l i.lookup).base

structure Start (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base - 8#64 = level l
  work : initial.regs.rdi = l.scratch.base
  peer : initial.regs.rsi = (lookupArea l i.lookup).base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Envelope l code
  validInput : i.Valid
  state : StateAt l d (loan l code) i.free (byteView initial.mem)
  flag : (byteView initial.mem).read64 ((lookupArea l i.lookup).base+32) = i.active
  live : i.active ≠ 0 → Remaining l i peers 0 (byteView initial.mem)
  cap : d.capacity = i.capacity
  used : d.used = i.used
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true

namespace Start
variable (o : Start l i peers d code initial)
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

theorem initial_path :
    Replay initial.rip (continuation initial) initial
      ((prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ setupEvents initial.rip) (first initial) := by
  have cur : Cursor initial 7 (frameState initial) :=
    ⟨(setup_cursor initial).1,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  exact (setup o.entry).append (setup_call o.entry cur)

end Start
end Discv5.LookupAdvance.X86_64
