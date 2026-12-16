import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Handoff

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)

variable {l : Layout} {f : Frame} {i : Input} {a : Authdata} {text : Address → Prop}
  {m n : Memory}

theorem MaskReady.child (start : MaskReady m l f i a)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (keep : Retained l f text 0 m.read8 n.read8) :
    MaskData n l f i a := by
  have data := start.input.preserved w.valid (keep.inputs w)
  have slots := (keep.ranges w).2.2
  have input : SameBytes m n f.plain := slots 2 (by decide) (by decide)
  have out : SameBytes m n f.masked := slots 3 (by decide) (by decide)
  exact ⟨data.destination,data.iv,input.list sizes.plain le_rfl start.data.input,
    (out.first (by change 8 ≤ 520; decide)).trans start.data.capacity⟩

theorem SealReady.child (start : SealReady m l f i a)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (keep : Retained l f text 0 m.read8 n.read8) :
    SealData n l f i a := by
  have data := start.input.preserved w.valid (keep.inputs w)
  have out : SameBytes m n f.ciphertext := (keep.ranges w).2.2 4 (by decide) (by decide)
  exact ⟨data.key,data.nonce,data.message,keep.aad w sizes start.aad,
    (out.first (by change 8 ≤ 1304; decide)).trans start.data.capacity⟩

end Discv5.PacketEncode
