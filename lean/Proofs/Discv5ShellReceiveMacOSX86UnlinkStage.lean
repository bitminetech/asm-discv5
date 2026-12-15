import Proofs.Discv5ShellReceiveMacOSX86MaskStage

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


variable {old : CancelState} {q : Queue} {bitmap : Val}

theorem unlink_stage (a : Layout s p) (h : At s exports u 607)
    (held : Held s p old q bitmap u.mem) (current : LoadedAt s u exports l)
    (area : LoadArea watch s p) (ha : HandlerArea watch s p) :
    Stage watch s exports u (restoredCleanup u) l l 4 [] := by
  have stack : u.regs.rsp = sp s := h.stack
  have finish : LoadedAt s (restoredCleanup u) exports l := by
    apply current.frame area
    simp only [restoredCleanup,stack,held.handler.thread,held.handler.previous]
    exact detach_frame s p q u.mem
  refine Stage.block (unlink_block a h held) a.outside area current finish (cleanup_unlink u h.live) ?_
  intro addr m i
  have frame := (area.data _ m).2.1
  rcases i with ⟨n,fit⟩
  change n < 4 at fit
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases slots with rfl|rfl|rfl|rfl
  all_goals
    simp only [prefixState,unlinkCleanup,List.take_succ_cons,List.take_zero,List.foldl_cons,
      List.foldl_nil,stack_load64,h.live,head_store,Regs.set,stack,held.handler.thread]
    simp [observe,atStack,threadHead,Ea.addr,Ea.offset,Regs.get,Size.bytes,stack]
  · exact DataApart.load (part_frame frame 200 8 (by decide))
  · exact DataApart.load (part_frame frame 192 8 (by decide))
  · exact DataApart.store (ha _ m)
  · exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.X86_64
