import Proofs.Discv5OnMessagePacketARM64Saved
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.OnMessagePacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access stack continuation pushed setupTrace)
open Discv5.Action.ARM64 (move_gpr load_gpr)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def mark (base : Address) (i : Site) : Access := ⟨sitePC base i,none,none⟩

end Discv5.OnMessagePacket.ARM64
