import ImportedProofs.Discv5PacketEncode.ARM64InitLists
import ImportedProofs.Discv5PacketEncode.ARM64PlainRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem segment_rights (w : Workspace l f i text)
    (host : HeaderHost base p l f text s)
    (sp : s.sp = f.workingSP) (k : Segment) :
    CopyRights base p s (nativeRegion (k.inputOwner l f))
      (nativeRegion (k.outputOwner l f)) := by
  exact copy_rights w host.copy sp host.site.rights (.segment w k)

end Discv5.PacketEncode.ARM64
