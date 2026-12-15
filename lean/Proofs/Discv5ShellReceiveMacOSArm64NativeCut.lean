import Proofs.Discv5ShellReceiveMacOSArm64Stage
import Proofs.Discv5ShellReceiveMacOSArm64Physical
import Proofs.Discv5ShellReceiveMacOSCertifiedCut

namespace Discv5.ShellReceive.MacOS.ARM64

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


variable {trace : Trace} {binder stack link : Address} {edits : ByteEdits}
    {schedule used : List Binding.Event} {pre post checks : List Contract}
    {effect : State → ServiceReturn → Prop}
    {exports : String → Address} {api : Address} {samples : ClockSamples}
    {xs ys : List Observation} {u : State}

/-- Stop before the export executes. The same trace includes every preceding
contract and any stub and binder actions needed to reach the export. -/
theorem Physical.native_cut {watch : BitVec 64 → Prop} (start : Physical s exports api binder samples edits trace xs schedule u)
    (loader : ExternalPC s.pc binder) (layout : ExportLayout s.pc exports)
    (cert : Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
      (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc binder exports) u ys used t checks)
    (split : checks = pre ++ expects op arg stack link abi effect :: post) :
    ∃ lead first w stub resolve v reply z tail rest,
      ys = lead ++ stub ++ [] ++ tail ∧
      used = first ++ resolve ++ [.inl (.native op arg stack link abi reply)] ++ rest ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
      (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc binder exports) u lead first w pre ∧
      (resolve = [] ∨ ∃ b, resolve = [.inr b]) ∧
      Binding.Run s.pc (s.readReg64 .lr) binder exports w stub resolve v ∧
      (xs ++ lead ++ stub).length ≤ (xs ++ ys).length ∧
      Physical s exports api binder samples edits trace (xs ++ lead ++ stub) (schedule ++ first ++ resolve) v ∧
      v.pc = exports op.symbol ∧ request op v = arg ∧ v.sp = stack ∧
      Discv5.ShellEndpoint.ARM64.continuation v = link ∧ effect v reply ∧
      Perform s.pc exports v (.native op arg stack link abi reply) [] z ∧
      Certified (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
        (Binding.ResolveEvent s.pc binder exports) z tail rest t post ∧
      (∀ o ∈ stub, SafeAccess watch o) ∧ (∀ e ∈ resolve, SafeBoundary watch s.pc e) := by
  obtain ⟨lead,first,w,stub,resolve,v,action,body,z,tail,rest,len,events,done,one,run,
    ⟨args,reply,rfl,eff⟩,call,last,reads,actions⟩ := cert.take_visit (Binding.rules loader layout) split
  have path := (start.append done.run).append run
  have original := call
  cases call with
  | native pc =>
    exact ⟨lead,first,w,stub,resolve,v,reply,_,tail,rest,len,events,done,one,run,
      by rw [len];simp only [List.length_append,List.length_nil];omega,
      path,pc,args,rfl,rfl,eff,original,last,reads,actions⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
