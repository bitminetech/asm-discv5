import ImportedProofs.Discv5PacketEncode.ARM64RegKeep
import ImportedProofs.Discv5PacketEncode.ARM64CipherEnd

namespace Discv5.PacketEncode.ARM64

open Arm64
open Crypto.Baseline (Region)

set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

variable {s t : State} {held : BitVec 64 → Prop} {stack output : Region}

theorem cipher_preserved
    (effect : CipherReturn held stack output s t) :
    Preserved s t ∧ t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27) :=
  ⟨⟨effect.abi.saved 2,
    effect.abi.saved 3,
    effect.abi.saved 4,
    effect.abi.saved 5,
    effect.abi.saved 6,
    effect.abi.saved 7,
    effect.abi.saved 8,
    effect.abi.saved 9⟩,effect.abi.saved 10⟩

end Discv5.PacketEncode.ARM64
