import ImportedProofs.Discv5HandleMessage.Borrow
import ImportedProofs.Discv5HandleMessage.X86_64Exit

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

def prologue (initial : Cpu) :=
  prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩)]

private theorem spill_byte (m n : Mem) (q : Address) (h : n.read q = m.read q) :
    (byteView n).read8 q = (byteView m).read8 q := h

private theorem prologue_fixed (s : Cpu) : fixedRegs (frameState s) = fixedRegs s := by
  simp only [frameState,fixedRegs,Crypto.X86_64.platformState,Cpu.setFlags,Cpu.setReg,Cpu.setRip,
    Flags.sub,Flags.fromResult,afterPush]

theorem prologue_run (entry : SaveEntry initial)
    (arg : initial.regs.rdi = l.scratch.base) (v : l.Valid d)
    (input : Incoming l (byteView initial.mem) plaintext offset)
    (sep : ∀ q, Borrowed l q → ¬(stack initial).Contains q) :
    let t := frameState initial
    Replay initial.rip (continuation initial) initial (prologue initial) t ∧
    Cursor initial 7 t ∧ t.regs.rsp = (stack initial).base ∧ t.regs.rdi = l.scratch.base ∧
    fixedRegs t = fixedRegs initial ∧
    Incoming l (byteView t.mem) plaintext offset ∧ Retained l (byteView initial.mem) (byteView t.mem) := by
  let t := frameState initial
  have saved : Shield (Borrowed l) (byteView initial.mem) (byteView t.mem) := by
    constructor
    intro q hit
    rw [show t.mem = spills initial 6 from (setup_cursor initial).2.2.1]
    exact spill_byte _ _ q (spills_outside entry 6 (by decide) (sep q hit))
  obtain ⟨plain,held⟩ := after_save v input saved
  obtain ⟨pc,sp,_,live,work,_⟩ := setup_cursor initial
  have cur : Cursor initial 7 t :=
    ⟨pc,live.trans entry.running,afterPush_image entry 6 (by decide)⟩
  exact ⟨setup entry,cur,sp,work.trans arg,prologue_fixed initial,plain,held⟩

end Discv5.HandleMessage.X86_64
