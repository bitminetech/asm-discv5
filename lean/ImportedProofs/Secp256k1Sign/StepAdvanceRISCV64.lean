import ImportedProofs.Secp256k1Sign.StepNextRISCV64
import ImportedProofs.Secp256k1Sign.StepWalk

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

theorem Advanced.walk {s t : CPU} {base : Word} (h : Advanced s t base)
    {b p n size kind} (w : Walk s.mem.read8 (s.reg 22) (s.reg 23) (s.reg 24) b p n)
    (x : Item s.mem.read8 (s.reg 22) (s.reg 23) b p n size kind) :
    (t.reg 24).toNat = (s.reg 24).toNat+1 ∧
    Walk t.mem.read8 (t.reg 22) (t.reg 23) (t.reg 24) b (p+size.toNat) (n-size.toNat) := by
  have sz : sizeWord s = size := x.size_eq (word_view s.mem _ _)
  rw [h.cursor,sz,h.stop,h.counter,h.memory]
  exact w.step x

end Discv5.Step.RISCV64
