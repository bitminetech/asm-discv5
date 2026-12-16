import ImportedProofs.Discv5SendMessage.ARM64Retained
import ImportedProofs.Discv5SendMessage.ARM64Return

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 660000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open PacketEncode.ARM64 (fixedRegs)

theorem firstState_platform (s : State) (l : Layout) :
    fixedRegs (firstState s l) = fixedRegs s := rfl

theorem sendIv_platform (base : Address) (s : State) :
    fixedRegs (sendIv base s) = fixedRegs s := rfl

theorem sendSource_platform (base : Address) (s : State) :
    fixedRegs (sendSource base s) = fixedRegs s := rfl

theorem sendFind_platform (base : Address) (s : State) :
    fixedRegs (sendFind base s) = fixedRegs s := rfl

theorem selectSlot_platform (base : Address) (s : State) :
    fixedRegs (selectSlot base s) = fixedRegs s := rfl

theorem updated_platform (base : Address) (l : Layout) (i : Input) (j : Nat) (s : State) :
    fixedRegs (updated base l i j s) = fixedRegs s := rfl

theorem sendCount_platform (base : Address) (s : State) :
    fixedRegs (sendCount base s) = fixedRegs s := rfl

theorem sendSuffix_platform (base : Address) (s : State) :
    fixedRegs (sendSuffix base s) = fixedRegs s := rfl

theorem matched_platform (base : Address) (s : State) :
    fixedRegs (matched base s) = fixedRegs s := rfl

theorem sendNonce_platform (base : Address) (s : State) :
    fixedRegs (sendNonce base s) = fixedRegs s := rfl

theorem sendKey_platform (base : Address) (s : State) :
    fixedRegs (sendKey base s) = fixedRegs s := rfl

theorem probeHeader_platform (base work : Address) (s : State) :
    fixedRegs (probeHeader base work s) = fixedRegs s := rfl

theorem sendProbe_platform (base : Address) (s : State) :
    fixedRegs (sendProbe base s) = fixedRegs s := rfl

theorem unmatched_platform (base : Address) (s : State) :
    fixedRegs (unmatched base s) = fixedRegs s := rfl

theorem encodeStart_platform (base : Address) (l : Layout) (s : State) :
    fixedRegs (encodeStart base l s) = fixedRegs s := rfl

theorem statusBranch_platform (base : Address) (s : State) :
    fixedRegs (statusBranch base s) = fixedRegs s := rfl

theorem sendSend_platform (base : Address) (s : State) :
    fixedRegs (sendSend base s) = fixedRegs s := rfl

end Discv5.SendMessage.ARM64
