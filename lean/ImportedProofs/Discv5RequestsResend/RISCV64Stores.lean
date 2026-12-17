import ImportedProofs.Discv5RequestDispatch.RISCV64Linear
import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestsResend.RISCV64Identity
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem expiry_patch (base now : Address) (s : Machine) (g : Space l i code) (linear : Linear p l code) :
    Patch l code (ramView p s) (ramView p (refreshed p base (record l j.val).base now s)) j 128 8 (now+1000) :=
  RequestDispatch.RISCV64.store8 s ((record l j.val).base+128) (now+1000) (linear.slot g j 128 8 (by decide) (by decide) (by decide))

end Discv5.RequestsResend.RISCV64
