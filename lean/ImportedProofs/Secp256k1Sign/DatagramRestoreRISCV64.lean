import ImportedProofs.Secp256k1Sign.DatagramMessageRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishRISCV64

namespace Discv5.OnDatagram.RISCV64

set_option maxRecDepth 48000

open Crypto.RISCV64 Crypto.RISCV64.SailPort

open Discv5.RecordBuild.RISCV64 (ordinary)

theorem exit_decoded (l : LinkLayout) :
    (block l .exit).map (fun op => aesInstruction (op.encoding.width,op.instr)) =
      RecordChange.RISCV64.exitOps.map (some ∘ ordinary) := by
  cases l <;> rfl

variable {s t v : CPU}

theorem restore (opened : Opened s t)
    (saved : ∀ i < 104, v.mem.read8 (t.reg 2 + BitVec.ofNat 64 i) =
      t.mem.read8 (t.reg 2 + BitVec.ofNat 64 i))
    (top : v.reg 2 = t.reg 2) (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    let z := RecordChange.RISCV64.exitState v
    RecordChange.RISCV64.WrapperReturnABI s z ∧ z.mem = v.mem := by
  apply RecordChange.RISCV64.finish_frame _ (top.trans opened.stack) even
  refine ⟨?_,gp,tp⟩
  rw [(RecordChange.RISCV64.open_frame s).memory]
  rw [opened.stack,opened.memory] at saved
  exact saved

end Discv5.OnDatagram.RISCV64
