import ImportedProofs.Discv5PacketEncode.RISCV64RegKeep
import ImportedProofs.Discv5PacketEncode.RISCV64CipherReplay

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Crypto.Baseline (Region)

set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

variable {s t : Machine} {held : BitVec 64 → Prop} {stack output : Region}
    {p : Placement} {ret : BitVec 64}

theorem cipher_preserved
    (effect : CipherExit p held stack output ret s t) :
    Preserved s t ∧ t.regs.get? .x25 = s.regs.get? .x25 :=
  ⟨⟨effect.saved 2,
    effect.saved 3,
    effect.saved 4,
    effect.saved 5,
    effect.saved 6,
    effect.saved 7,
    effect.saved 8,
    effect.saved 9⟩,effect.saved 10⟩

end Discv5.PacketEncode.RISCV64
