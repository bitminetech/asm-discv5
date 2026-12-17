import ImportedProofs.Discv5RequestDispatch.Deposit
import ImportedProofs.Discv5RequestsResend.X86_64Nonce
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


theorem nonce_written {xs} {before : Arm64.Memory} (g : Space l i code) (h : Holding l j s)
    (out : Sent l i code before (byteView s.mem))
    (args : CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall base s))
    (en : Copy.X86_64.Entry (copyAuthority auth) (nonceCall base s))
    (run : Copy.X86_64.Completed (nonceCall base s) t xs) :
    Resumed s t (sitePC base 39) ∧ Holding l j t ∧
    Deposited l i j code before (byteView s.mem) (byteView t.mem) := by
  have push := nonce_frame base g h
  have copy := args.effect (code := code) en run
  have back := nonce_return en run
  exact ⟨back,back.holds h,deposit g out push copy⟩

end Discv5.RequestsResend.X86_64
