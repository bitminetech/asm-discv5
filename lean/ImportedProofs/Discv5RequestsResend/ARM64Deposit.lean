import ImportedProofs.Discv5RequestDispatch.Deposit
import ImportedProofs.Discv5RequestsResend.ARM64Nonce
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


theorem nonce_written {xs} {before : Arm64.Memory} (g : Space l i code) (h : Holding l j s)
    (out : Sent l i code before s.mem)
    (args : CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall base s))
    (en : Copy.ARM64.Entry (nonceCall base s))
    (run : Copy.ARM64.Completed (nonceCall base s) t xs) :
    Resumed s t (sitePC base 42) ∧ Holding l j t ∧
    Deposited l i j code before s.mem t.mem := by
  have push := nonce_frame base g h
  have copy := args.effect (code := code) (nonce_transfer g j) en run
  have back := nonce_return en run
  exact ⟨back,back.holds h,deposit g out push copy⟩

end Discv5.RequestsResend.ARM64
