import Proofs.Discv5ShellReceiveMacOSArm64CallbackFacts

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


variable {q : Queue} {p : Address} {m : Memory}

def CallbackAudit (watch : Address → Prop) (c : Context) (s : State) (q : Queue) (p : Address) (l : Loader)
    (free : Cleanup.FreeABI) (abi : ReleaseABI) :=
  ∃ tr t k xs events, CallbackRun c s q p free abi tr t ∧ tr.length ≤ 15 ∧
    CallbackExit c s t q ∧ k.binder = l.binder ∧
    LoadedAt (callbackContext c s.sp) t k ∧ xs.length ≤ 31 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch c.base)
        (LinkedStep c.base c.stop) (Perform c.base c.exports)
      (Binding.ResolveEvent c.base l.binder c.exports)
      (changeBytes l.writes s) xs events (changeBytes k.writes t) (callbackChecks c s q p free abi) ∧
    CallbackResult c (changeBytes l.writes s) (changeBytes k.writes t) q ∧
    CallbackFacts c.base c.stop l.binder c.exports (changeBytes l.writes s)
      xs events (changeBytes k.writes t)

theorem CleanupReady.audit (h : CleanupReady c m q p) (d : Dispatch c m s)
    (a : Area c) (slide : (c.base - Linked.base) &&& 0xfff#64 = 0)
    (tls : ∀ i < 8, Apart (c.process.thread+8+BitVec.ofNat 64 i) c.process.errnoAddress 4)
    (load : CallbackLoad watch c s l) (sep : CallbackSeparation c s)
    (layout : ExportLayout c.base c.exports) (loader : ExternalPC c.base l.binder)
    (last : ExternalPC c.base (s.readReg64 .lr)) (free : Cleanup.FreeABI) (abi : ReleaseABI) :
    CallbackAudit watch c s q p l free abi := by
  obtain ⟨tr,t,k,run,n,back,stage⟩ := d.loaded h.1 a slide tls load free abi
  obtain ⟨xs,events,len,cert⟩ := stage.path
  have result := back.result sep stage
  have outside : ExternalPC c.base (changeBytes k.writes t).pc := by
    rw [result.restored.pc,edited_state]
    exact last
  exact ⟨tr,t,k,xs,events,run,n,back,stage.binder,stage.loaded,len,cert,result,
    callback_facts cert.run layout loader outside⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
