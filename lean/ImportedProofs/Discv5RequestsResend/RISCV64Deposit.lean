import ImportedProofs.Discv5RequestDispatch.Deposit
import ImportedProofs.Discv5RequestsResend.RISCV64Nonce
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


theorem nonce_written {xs} {before : Arm64.Memory} (g : Space l i code) (h : Holding l j s)
    (out : Sent l i code before (ramView p s)) (unique : Reply.RISCV64.Unique p l code)
    (args : CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall s base l.nonce.base (record l j.val).base))
    (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base))
    (run : Copy.RISCV64.Call (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) t xs) :
    Resumed s t (sitePC base 46) ∧ Holding l j t ∧
    Deposited l i j code before (ramView p s) (ramView p t) := by
  have push := nonce_frame base p g h
  have copy := args.effect (code := code) (nonce_transfer g j) unique en run
  have back := nonce_return en run
  exact ⟨back,back.holds h,deposit g out push copy⟩

end Discv5.RequestsResend.RISCV64
