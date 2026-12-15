import Proofs.Discv5ShellReceiveMacOSX86BlockRun
import Proofs.Discv5ShellReceiveMacOSX86ReceiveFailure
import Proofs.Discv5ShellReceiveMacOSX86ReceiveArgs

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def datagramLength (u : Cpu) : Mem := u.mem.writeSize .d (u.regs.rsp + 144) 128

def datagramCall (u : Cpu) : Cpu := prepareDatagram.foldl (fun t ins => step ins t) u

theorem datagram_block {base : Val} {u : Cpu}
    (live : u.ms = none) (pc : u.rip = base + 741)
    (image : loaded u.mem base linkedBody) (saved : loaded (datagramLength u) base linkedBody) :
    Block base u prepareDatagram 146 := by
  have offsets : ∀ i : Fin prepareDatagram.length,
      offset ⟨146 + i.val, by have : i.val < 7 := i.isLt; omega⟩ =
        ([741,752,755,760,765,770,775] : List Nat)[i.val]! := by decide +kernel
  have each (i : Fin prepareDatagram.length) :
      let t := prefixState u prepareDatagram i.val
      t.ms = none ∧ loaded t.mem base linkedBody ∧ t.rip =
        pcAt base ⟨146 + i.val, by have : i.val < 7 := i.isLt; omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n, h⟩
    change n < 7 at h
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases slots with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨live, image, pc⟩
    all_goals
      simp [prefixState, prepareDatagram, step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Value.writeView,
        wellFormed2, Operand.isMem, Regs.get, Regs.set, atStack, Ea.addr, Ea.offset,
        Value.trunc, Size.mask, pc, BitVec.add_assoc, BitVec.reduceAdd]
      exact saved
  exact ⟨by decide, by decide +kernel, fun i => (each i).1,
    fun i => (each i).2.1, fun i => (each i).2.2⟩

end Discv5.ShellReceive.MacOS.X86_64
