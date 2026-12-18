import ImportedProofs.Discv5HandleMessage.X86_64Short
import ImportedProofs.Discv5HandleMessage.X86_64Return

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 445000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (spills)
variable {d : SendMessage.Input}


def LocalReturn (initial : Cpu) (xs : List Access) (t : Cpu) :=
  Replay initial.rip (continuation initial) initial xs t ∧ t.rip = continuation initial

theorem short_complete (entry : SaveEntry initial)
    (arg : initial.regs.rdi = l.scratch.base) (v : l.Valid d)
    (input : Incoming l (byteView initial.mem) plaintext offset)
    (sep : ∀ q, Borrowed l q → ¬(stack initial).Contains q)
    (small : plaintext.size < 2)
    (valid : canonical (sitePC initial.rip 71) = true)
    (top : initial.regs.rsp.toNat + 8 ≤ 2^64)
    (back : canonical (continuation initial) = true) :
    reference plaintext.data.toList = .short ∧
    (∃ xs t, LocalReturn initial xs t) ∧
    ∀ xs t, LocalReturn initial xs t →
      xs = shortTrace initial l ∧ xs.length = 20 ∧
      t.mem = (frameState initial).mem ∧ Retained l (byteView initial.mem) (byteView t.mem) ∧
      OnPing.X86_64.Returned initial t := by
  obtain ⟨decision,t,run,frame,kept,abi⟩ :=
    short_run entry arg v input sep small valid top back
  refine ⟨decision,⟨_,t,run,abi.pc⟩,?_⟩
  rintro xs u ⟨path,pc⟩
  obtain ⟨rfl,rfl⟩ := run.return_unique path abi.pc pc
  exact ⟨rfl,short_length initial l,frame,kept,abi⟩

end Discv5.HandleMessage.X86_64
