import Proofs.Discv5ShellReceiveMacOSX86RegistrationFailureStage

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

theorem Execution.registration_failure_physical {errno : UInt32} (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : Targets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : RegisterABI) (back : CleanupTargets s)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket) (result : RegisterOutput reg)
    (failed : Failure reg errno) (idle : IdleArea watch s)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) :
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      OwnsQueue old table q ∧ Owns (reserve table q) req.socket ∧
      Abort old table q ∧ Released old table q ∧ Owns table req.socket ∧
      Completion req (waitPlan s c) c.value.toNat (nativeIdle errno) ∧ nativeIdle errno ≠ .idle 0 ∧
      Restored s v ∧ EventImage s v (nativeIdle errno) ∧
      (guardTrace s ++ ys).length ≤ 137 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v (registrationFailureChecks s p old q abi r result) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        v := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨z,restored,img,stage⟩ := registration_failure_stage e targets back d mode old abi opened
    loc result failed loaded area handler idle
  obtain ⟨ys,events,n,cert,path⟩ := stage.attach entry
  have actual := idle_code_edits (code := UInt64.ofNat errno.toNat) img stage.loaded idle
  exact ⟨u,_,ys,events,d,entry,owns_queue old fresh,MacOSQueue.reserve_preserves_socket table q req.socket fresh owner,
    Ownership.abortRegistration _ _ errno failed.valid,released old fresh,owner,
    .registrationError due mode errno failed.valid,native_idle_nonzero _ failed.valid,
    returned_edits restored _,actual,by rw [List.length_append];have := guard_bound s;omega,cert,path⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
