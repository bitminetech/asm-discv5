import Proofs.Discv5ShellReceiveMacOSX86ReceiptRoute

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

variable {origin due : Nat} {old : CancelState} {q : Queue} {reg : Registration origin due}

theorem registration_stage (a : Layout s p) (t : Targets s) (h : At s exports u 199)
    (held : Held s p old q 0 u.mem) (result : RegisterOutput reg) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    ∃ call w tail v, RegisterRun s u exports p q result abi call w ∧
      Segment s.rip (continuation s) w tail v ∧ (call ++ tail).length ≤ 23 ∧
      Held s p old q 0 v.mem ∧ v.regs.r14 = 0 ∧ RegistrationRoute s exports p v reg ∧
      v.mem = registerMemory s p (pushed s 304 (registerInput s u)) reg ∧
      Stage watch s exports u v l (l.advance s exports Site.arm.image) 28
        [registerCheck s p q result abi] := by
  obtain ⟨call,w,body,n,site,kept,check,mem,first⟩ := register_stage a h held result abi current area
  obtain ⟨tail,v,j,branch,same,zero,route,last⟩ :=
    registration_route_stage site a t check first.loaded area
  exact ⟨call,w,tail,v,body,branch,by rw [List.length_append];omega,
    by rw [same];exact kept,zero,route,same.trans mem,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
