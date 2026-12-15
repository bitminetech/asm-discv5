import Proofs.Discv5ShellReceiveMacOSX86CallbackFacts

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


variable {m : Mem} {q : Queue} {old : CancelState} {bitmap : Val} {anchor : Cpu}

def CallbackAudit (watch : Val → Prop) (s anchor u : Cpu) (exports : String → Val) (p : ProcessView)
    (q : Queue) (bitmap : Val) (l : Loader) (free : Cleanup.FreeABI) (abi : ReleaseABI) :=
  ∃ tr v k xs events, CallbackRun s exports p u q bitmap free abi tr v ∧ tr.length ≤ 11 ∧
    CallbackExit s p u v q ∧ k.binder = l.binder ∧
    LoadedAt anchor v exports k ∧ xs.length ≤ 21 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports)
      (changeBytes l.writes u) xs events (changeBytes k.writes v)
      (callbackChecks anchor u p q bitmap free abi) ∧
    CallbackResult s p (changeBytes l.writes u) (changeBytes k.writes v) q ∧
    CallbackFacts s.rip (continuation s) l.binder exports (changeBytes l.writes u)
      xs events (changeBytes k.writes v)

theorem CleanupReady.audit (h : CleanupReady s exports p m old q bitmap) (d : Dispatch s exports p m u)
    (a : Layout s p) (targets : CleanupTargets s) (loc : Location s p q)
    (load : CallbackLoad watch s anchor u exports p l) (sep : CallbackSeparation s anchor p)
    (layout : ExportLayout s.rip exports) (loader : ExternalPC s.rip l.binder)
    (last : ExternalPC s.rip (continuation u)) (free : Cleanup.FreeABI) (abi : ReleaseABI) :
    CallbackAudit watch s anchor u exports p q bitmap l free abi := by
  obtain ⟨tr,v,k,run,n,back,stage⟩ := d.loaded h.1 a targets loc load free abi
  obtain ⟨xs,events,len,cert⟩ := stage.path
  have result := back.result load sep stage
  have outside : ExternalPC s.rip (changeBytes k.writes v).rip := by
    rw [edited_state]
    exact back.restored.pc.symm ▸ last
  rw [load.base,load.stop] at cert
  exact ⟨tr,v,k,xs,events,run,n,back,stage.binder,stage.loaded,len,cert,result,
    callback_facts cert.run layout loader outside⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
