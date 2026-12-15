import Proofs.Discv5ShellReceiveMacOSArm64FreeLead
import Proofs.Discv5ShellReceiveMacOSArm64FreeCall
import Proofs.Discv5ShellReceiveMacOSArm64Stage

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


theorem Invocation.nested_physical (h : Invocation c site s arg abi r tr t)
    (active : Cleanup.Entry c s) (stack : s.sp = c.sp-16) (aligned : s.spAligned = true)
    (load : LoadedAt c s l) (a : LoadArea watch c) (room : NestedArea c) (write : NestedWrite c s.mem) :
    let i := site.image
    let target := c.exports i.symbol
    let stub := changeBytes (l.trimmed c).writes (Service.branch site c.base s)
    let dest := Binding.arrival c.base l.binder target i stub (l.flags site.image.pointerSlot)
    let path := observe (invocationInstruction i) s :: Binding.route c.base i stub (l.flags site.image.pointerSlot)
    let calls := Binding.events i ((c.sp-16)-16) (l.flags site.image.pointerSlot)
    let writes := (l.trimmed c).writes ++ Binding.bindingWrites (c.base-Linked.base) (c.sp-16) target i (l.flags site.image.pointerSlot)
    Binding.Run c.base c.stop l.binder c.exports (changeBytes (l.trimmed c).writes s) path calls dest ∧
      dest.pc = c.exports op.symbol ∧ request op dest = arg ∧
      dest.mem = Binding.overlay writes s.mem ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes (l.trimmed c).writes s) path
        (calls ++ [.inl (.native op arg (c.sp-16) (sitePC c.base (n+1)) abi (Binding.replyWith writes r))])
        (changeBytes writes t) := by
  let w := Service.branch site c.base s
  have pc : s.pc = c.base + BitVec.ofNat 64 site.image.callOffset := by
    rw [site.offset]; exact h.start
  have ready := invocation_ready site.member active.imports active.slide pc active.live
  have pos : w.sp = (c.sp-16) := h.run.stack.trans stack
  have mem : w.mem = s.mem := h.run.memory
  have slot : Binding.SlotMemory (c.base-Linked.base) w.sp l.binder (c.exports site.image.symbol)
      site.image (changeBytes (l.trimmed c).writes w) (l.flags site.image.pointerSlot) := by
    rw [pos]
    exact ((load.trimmed a).lower room write stack aligned site.member).same (by rw [Binding.edited_memory,Binding.edited_memory,mem])
  have lead := LinkedRun.changes h.run.transfer.block (edits := (l.trimmed c).writes) (by
    intro d m o ho
    rw [List.mem_singleton] at ho
    rw [ho,invocation_no_data,h.start]
    exact ⟨a.code _ ((load.trimmed a).support d m) ⟨n,site.fits⟩,by simp,by simp⟩)
  obtain ⟨run,atTarget,args,memory,_,reply⟩ :=
    Binding.SlotMemory.dispatch (exports := c.exports) ready slot site.name c.stop
  have argEq : request op w = arg :=
    (Binding.stub_arguments (c.exports site.image.symbol) w).args op |>.symm.trans h.args
  have path := Series.prepend lead run
  have done := Series.prepend lead (reply abi r)
  have argAt := h.args
  have stackAt := h.run.stack
  have memAt := h.run.memory
  have linkAt := h.run.link
  unfold Service.platform Service.branch at argAt stackAt memAt linkAt
  unfold w Service.branch at pos
  rw [pos] at path memory done
  rw [memAt] at memory
  rw [argAt,stackAt,stack,Discv5.ShellEndpoint.ARM64.continuation,linkAt] at done
  rw [h.finish]
  exact ⟨path,atTarget,(args.args op).trans argEq,memory,done⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
