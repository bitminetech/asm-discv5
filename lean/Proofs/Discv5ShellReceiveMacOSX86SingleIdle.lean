import Proofs.Discv5ShellReceiveMacOSX86SinglePollStage
import Proofs.Discv5ShellReceiveMacOSX86DatagramPath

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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

open Discv5.ShellReceive (Event ReceiveRequest received)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
variable {req : ReceiveRequest}

theorem single_timeout (h : At s exports u 874) (space : ReceiveSpace s p) (zero : u.regs.r13 = 0)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (idle : IdleArea watch s) :
    ∃ out, Stage watch s exports u out l l 12 [] ∧ Restored s out ∧ EventImage s out (.idle 0) := by
  have stage := idle_return_stage h space current area idle
  obtain ⟨loans,_⟩ := h.toContext.receive_loans space
  obtain ⟨_,_,_,restored,mem⟩ := idle_return (s := s) (u := u) h.site h.stack h.live h.stable.image
    space.outside loans.code loans.stack h.stable.saved space.valid
  rw [h.event,zero] at mem
  exact ⟨_,stage,restored,idle_header_image s _ _ 0 mem⟩

theorem single_error (h : At s exports u 866) (a : Layout s p) (space : ReceiveSpace s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (idle : IdleArea watch s)
    (lookup : NativeVolatile) (errno : UInt32)
    (read : u.mem.readSize .d p.errnoAddress = errno.toBitVec.zeroExtend 64) :
    ∃ out, Stage watch s exports u out l (l.advance s exports errnoImport) 20 [lookupCheck s p 866 lookup] ∧
      Restored s out ∧ EventImage s out (nativeIdle errno) := by
  have stage := error_to_return_stage h a space errno read lookup current area idle
  obtain ⟨loans,_⟩ := h.toContext.receive_loans space
  obtain ⟨_,_,_,_,_,_,restored,bytes⟩ :=
    error_to_return (s := s) (u := u) h.site h.live h.stack h.stable.image space.outside
      loans.code loans.stack h.stable.saved space.valid h.stable.imports space.errnoTarget
      loans.imports p lookup loans.link errno read
  have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [h.event,code] at bytes
  exact ⟨_,stage,restored,idle_header_image s _ _ _ bytes⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
