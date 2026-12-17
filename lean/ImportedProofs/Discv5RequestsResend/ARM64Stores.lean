import ImportedProofs.Discv5RequestDispatch.ARM64Store
import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestsResend.ARM64Identity
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem expiry_patch (base now : Address) (s : State) :
    Patch l code s.mem (refreshed base (record l j.val).base now s).mem j 128 8 (now+1000) :=
  RequestDispatch.ARM64.store8 s.mem ((record l j.val).base+128) (now+1000)

end Discv5.RequestsResend.ARM64
