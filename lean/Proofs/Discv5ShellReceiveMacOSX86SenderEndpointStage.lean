import Proofs.Discv5ShellReceiveMacOSX86EndpointLoaded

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


open Discv5.Zero.X86_64 (Grants)

theorem sender_endpoint_stage {g : Grants} (h : At s exports u 788) (b : ReceiveSpace s p)
    (ok : u.regs.rax.msb = false) (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (child : ChildArea watch s) (output : ReceiveArea watch s p)
    (entry : Discv5.ShellEndpoint.X86_64.Entry .macos g (senderChild u))
    (body : Discv5.ShellEndpoint.X86_64.Completed .macos (LocalCall.endpoint.target s.rip)
      (LocalCall.endpoint.link s.rip) (senderChild u) xs v)
    (bound : xs.length ≤ 28) (frame : Discv5.ShellEndpoint.X86_64.Frame (senderChild u) v.mem) :
    Stage watch s exports u v l l 34 [endpointCheck s] := by
  obtain ⟨target,link,args,first⟩ := sender_child_stage h b ok current area
  have after := first.loaded.endpoint (v := v) output args frame
  have run : Perform s.rip exports (senderChild u) (endpointAction s) xs v := by
    rw [← args]
    exact .endpoint target entry link body
  exact first.append (endpoint_stage first.loaded after child run bound)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
