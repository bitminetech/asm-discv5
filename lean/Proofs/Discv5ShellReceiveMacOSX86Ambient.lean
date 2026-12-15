import Proofs.Discv5ShellReceiveMacOSX86Peer
import Proofs.Discv5ShellReceiveMacOSX86Native

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

set_option linter.unusedSimpArgs false

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
  {base stop : Val} {tr : List Access}

def Ambient (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
    (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

theorem Ambient.refl (s : Cpu) : Ambient s s := ⟨rfl,rfl,rfl,rfl⟩

theorem Ambient.trans (a : Ambient s u) (b : Ambient u v) : Ambient s v :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩

theorem ambient_native (s : Cpu) (vol : NativeVolatile) (r : Val) (m : Mem) :
    Ambient s (nativeReturn s vol r m) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change ((s.mxcsr &&& 0xffffffc0#32) ||| (vol.mxcsr &&& 0x3f#32)) &&& 0xffffffc0#32 = _
  simp [BitVec.and_or_distrib_right, BitVec.and_assoc]

local macro "ambient_step" live:ident : tactic =>
  `(tactic| (
    have liveState := $live
    simp (config := { maxSteps := 26000 }) [Ambient,step,liveState,Cpu.stopped,wellFormed2,
      Operand.isMem,Operand.locked,Cpu.setRip,Cpu.setReg,Cpu.push,Cpu.popValue,Cpu.setFlags,
      Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.undefBit,
      Oracle.draw,Regs.set,Regs.get,Value.writeView,Value.trunc,Size.mask,Cpu.setRipChecked,
      Cpu.halt,Cpu.setMdPair,Cpu.mdHi,Flags.sub,Flags.add,Flags.logic,Flags.fromResult,stringIter,
      repApplies,RepPrefix.terminates]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 26000 })
      [Ambient,Cpu.halt,Cpu.setRipChecked,Flags.sub,Flags.add,Flags.logic,Flags.fromResult]) | rfl)
  ))

theorem ambient_local (s : Cpu) (ins : Instr) (shape : LocalForm ins.op) (live : s.ms = none) :
    Ambient s (step ins s) := by
  rcases ins with ⟨operation,len⟩
  cases shape <;> ambient_step live

theorem ambient_bits (s : Cpu) (live : s.ms = none) :
    Ambient s (step (bitsetAccess .bts) s) ∧ Ambient s (step (bitsetAccess .bt) s) := by
  constructor <;> unfold bitsetAccess <;> ambient_step live

end Discv5.ShellReceive.MacOS.X86_64
