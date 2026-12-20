import ImportedProofs.Secp256k1Sign.RecordChangeSequence
import ImportedProofs.Secp256k1Sign.RecordChangeCodeX86_64
import ImportedProofs.Secp256k1Sign.RecordPublishArgsX86_64

namespace Discv5.RecordChange.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild (stateAt)

set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

def sequenceField : Ea := {base := some .rbp, disp := 104}
def adjust (up : Bool) : Instr :=
  ⟨.un (if up then .inc else .dec) .q (.mem sequenceField),4⟩

theorem adjust_decoded (up : Bool) : decodeAt (if up then 101 else 128) = some (adjust up) := by
  cases up <;> decide +kernel

def adjusted (up : Bool) (s : Cpu) :=
  let addr := s.regs.rbp + 104
  let v := s.mem.readSize .q addr
  {s with
    mem := s.mem.writeSize .q addr (adjustWord up v)
    flags := if up then Flags.inc .q v s.flags else Flags.dec .q v s.flags
    rip := s.rip + 4}

theorem adjust_effect (up : Bool) (s : Cpu) (live : s.ms = none) :
    step (adjust up) s = adjusted up s := by
  have addr (q : Cpu) (pc : Val) : sequenceField.addr q pc = q.regs.rbp + 104 := by
    simp [sequenceField,Ea.addr,Ea.offset,Regs.get]
  cases up <;>
    simp [adjust,adjusted,adjustWord,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setFlags,
      addr,show sequenceField.lock = false from rfl,Value.trunc_q,Flags.addResult,Flags.subResult]

theorem adjust_bytes (up : Bool) (s : Cpu) (live : s.ms = none) (seq : UInt64)
    (initial : Sequence (stateAt (byteView s.mem) s.regs.rbp) seq) :
    Same (stateAt (byteView (step (adjust up) s).mem) s.regs.rbp)
      (writeSeq (if up then seq+1 else seq-1) (stateAt (byteView s.mem) s.regs.rbp)) := by
  rw [adjust_effect up s live,adjusted]
  simp only [byteView_write64,byteView_read64]
  exact adjust_sequence up initial

end Discv5.RecordChange.X86_64
