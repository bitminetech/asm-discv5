import ImportedProofs.Discv5OnNodes.X86_64Start
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

/-- Two private words retain the packet count and list pointer across calls. -/
def spill (l : Layout) : Crypto.Baseline.Region := ⟨top l,16⟩

def held (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (own l).Contains q ∧ ¬ (spill l).Contains q

def Retained (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, held l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (code : Address → Prop) (initial : Cpu) (next : Address) (s : Cpu) : Prop where
  pc : s.rip = next
  sp : s.regs.rsp = top l
  work : s.regs.r15 = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  frame : Retained l code (byteView (frameState initial).mem) (byteView s.mem)

end Discv5.OnNodes.X86_64
