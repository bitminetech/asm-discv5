import Proofs.Discv5ShellReceiveMacOSX86Stage
import Proofs.Discv5ShellReceiveMacOSX86Physical
import Proofs.Discv5ShellReceiveMacOSCertifiedCut

namespace Discv5.ShellReceive.MacOS.X86_64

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


variable {trace : Trace} {binder stack link : Val} {edits : ByteEdits}
    {schedule used : List Binding.Event} {pre post checks : List Contract}
    {effect : Cpu → Return → Prop}

/-- Stop before the export executes. The same trace includes every preceding
contract and any stub and binder actions needed to reach the export. -/
theorem Physical.native_cut {watch : BitVec 64 → Prop} (start : Physical s exports api binder c edits trace xs schedule u)
    (loader : ExternalPC s.rip binder) (layout : ExportLayout s.rip exports)
    (cert : Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
      (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip binder exports) u ys used t checks)
    (split : checks = pre ++ expects op arg stack link abi effect :: post) :
    ∃ lead first w stub resolve v reply z tail rest,
      ys = lead ++ stub ++ [] ++ tail ∧
      used = first ++ resolve ++ [.inl (.native op arg stack link abi reply)] ++ rest ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
      (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip binder exports) u lead first w pre ∧
      (resolve = [] ∨ ∃ b, resolve = [.inr b]) ∧
      Binding.Run s.rip (continuation s) binder exports w stub resolve v ∧
      (xs ++ lead ++ stub).length ≤ (xs ++ ys).length ∧
      Physical s exports api binder c edits trace (xs ++ lead ++ stub) (schedule ++ first ++ resolve) v ∧
      v.rip = exports op.symbol ∧ request op v = arg ∧ v.regs.rsp = stack ∧
      Discv5.ShellEndpoint.X86_64.continuation v = link ∧ effect v reply ∧
      Perform s.rip exports v (.native op arg stack link abi reply) [] z ∧
      Certified (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip binder exports) z tail rest t post ∧
      (∀ o ∈ stub, SafeAccess watch o) ∧ (∀ e ∈ resolve, SafeBoundary watch s.rip e) := by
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

end Discv5.ShellReceive.MacOS.X86_64
