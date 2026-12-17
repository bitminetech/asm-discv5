import ImportedProofs.Discv5RequestDispatch.X86_64Store
import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestsResend.X86_64Identity
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem expiry_patch (base now : Address) (s : Cpu) :
    Patch l code (byteView s.mem) (byteView (refreshed base (record l j.val).base now s).mem) j 128 8 (now+1000) :=
  RequestDispatch.X86_64.store8 s.mem ((record l j.val).base+128) (now+1000)

end Discv5.RequestsResend.X86_64
