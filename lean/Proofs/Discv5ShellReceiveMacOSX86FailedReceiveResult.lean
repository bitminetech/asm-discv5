import Proofs.Discv5ShellReceiveMacOSX86FailedReceiveStage
import Proofs.Discv5ShellReceiveMacOSX86IdleResultStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
open Discv5.ShellReceive (ReceiveRequest received validError)
variable {req : ReceiveRequest}

theorem failed_receive_result (e : DatagramEntry s u p exports req) (h : Context s exports u)
    (a : Layout s p) (b : ReceiveSpace s p) (sep : SocketEventApart s)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (output : ReceiveArea watch s p) (idle : IdleArea watch s)
    (abi lookup : NativeVolatile) (reply : NativeReceive req)
    {errno writes} (failed : reply.reply = .failed errno writes) :
    let k := (l.advance s exports receiveImport).advance s exports errnoImport
    ∃ out, Stage watch s exports u out l k 36 [receiveCheck s p abi reply,lookupCheck s p 866 lookup] ∧
      Restored s (changeBytes k.writes out) ∧ validError .macos errno ∧
      EventImage s (changeBytes k.writes out) (received .macos req reply.reply) := by
  have stage := failed_receive_stage e h a b sep current area socket output idle abi lookup reply failed
  obtain ⟨_,_,_,pc,live,_,event,_,loans,_⟩ := receive_arguments_at_entry e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,restored,expected,valid,mem⟩ :=
    receive_failed_exit loans live pc abi lookup reply failed
  refine ⟨_,stage,returned_edits restored _,valid,?_⟩
  rw [expected]
  apply idle_code_edits _ stage.loaded idle
  rw [event] at mem
  have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [code] at mem
  exact idle_header_image s _ _ _ mem

end Timer

end Discv5.ShellReceive.MacOS.X86_64
