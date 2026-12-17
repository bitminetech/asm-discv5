import ImportedProofs.Discv5LookupStart.Space
import ImportedProofs.Discv5LookupStart.X86_64Insert
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def source (initial : Cpu) : Address := initial.regs.rsi

def first (initial : Cpu) :=
  setupCall initial.rip (frameState initial)

def startTrace (initial : Cpu) (l : Layout) :=
  ((prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ setupEvents initial.rip) ++ tableTrace initial.rip l.scratch.base

structure Start (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base = top l
  work : initial.regs.rdi = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  input : Source l (source initial) code
  before : Before l i book d code (source initial) (byteView initial.mem)
  cap : d.capacity = i.capacity
  used : d.used = i.used
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true

namespace Start
variable (o : Start l i book d code initial)
include o

theorem parent : own l = ⟨(stack initial).base,64⟩ := by
  unfold own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 56 ≤ 64) _)⟩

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
end Discv5.LookupStart.X86_64
