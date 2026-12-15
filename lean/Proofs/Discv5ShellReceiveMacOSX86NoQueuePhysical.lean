import Proofs.Discv5ShellReceiveMacOSX86NoQueueStage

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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve)
variable {req : ReceiveRequest} {rights : Clock.Rights} {due : Nat} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration c.value.toNat due}
    {poll : PairPollResult due c.value.toNat}

variable {tr : Trace}

open Discv5.ShellReceive.MacOSQueue (Ownership)
open Discv5.ShellReceive.X86_64.Linux (EventImage)

theorem Execution.allocation_failure_physical (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : FailureABI)
    (failed : r.failed) (table : DescriptorTable) (head : UInt64) (idle : IdleArea watch s)
    (init : InitialLoader s exports l) (area : LoadArea watch s p) :
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Ownership old ⟨.start,table,old,head⟩ ⟨.disabledForAcquire,table,.disabled,head⟩ ∧
      Ownership old ⟨.disabledForAcquire,table,.disabled,head⟩ ⟨.returned,table,old,head⟩ ∧
      Completion req (waitPlan s c) c.value.toNat (nativeIdle r.errno) ∧ nativeIdle r.errno ≠ .idle 0 ∧
      Restored s v ∧ EventImage s v (nativeIdle r.errno) ∧
      (guardTrace s ++ ys).length ≤ 59 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v (queueChecks s p old abi.acquire r ++ failedOpenChecks s p old abi) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        v := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨_,v,_,_,point,_,_,mem,first⟩ := acquire_stage e.layout d mode e.failed old abi.acquire r loaded area
  rw [QueueOutput.error failed] at point
  have read : v.mem.readSize .d p.errnoAddress = r.errno.toBitVec.zeroExtend 64 := by
    rw [mem];exact read_errno _ _ _
  have saved : SavedMode s old v.mem := by rw [mem];exact acquired_mode e.layout u old r
  obtain ⟨_,z,_,_,restored,img,stage⟩ := failed_queue_stage (r := r) e.layout e.start.setup.receive
    point saved read e.back e.socket abi first.loaded area idle
  obtain ⟨ys,events,n,cert,path⟩ := (first.append stage).attach entry
  have actual := idle_code_edits (code := UInt64.ofNat r.errno.toNat) img stage.loaded idle
  exact ⟨u,_,ys,events,d,entry,.disable ..,.allocationFailure table head r.errno failed.2,
    .allocationError due mode r.errno failed.2,native_idle_nonzero _ failed.2,
    returned_edits restored _,actual,by rw [List.length_append];have := guard_bound s;omega,cert,path⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
