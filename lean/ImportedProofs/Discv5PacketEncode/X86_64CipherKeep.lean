import ImportedProofs.Discv5PacketEncode.X86_64RegKeep
import ImportedProofs.Discv5PacketEncode.X86_64CipherEnd

namespace Discv5.PacketEncode.X86_64

open X86
open Crypto.Baseline (Region)

set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

variable {s t : Cpu} {held : BitVec 64 → Prop} {stack output : Region}

theorem cipher_preserved
    (effect : CipherReturn held stack output s t) :
    Preserved s t :=
  ⟨effect.saved 0,
    effect.saved 1,
    effect.saved 2,
    effect.saved 3,
    effect.saved 4,
    effect.saved 5⟩

end Discv5.PacketEncode.X86_64
