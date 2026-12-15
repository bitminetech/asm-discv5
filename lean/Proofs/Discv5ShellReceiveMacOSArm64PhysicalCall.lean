import Proofs.Discv5ShellReceiveMacOSArm64DispatchRun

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

namespace Binding

theorem SlotMemory.same {s t : State} {slide stack binder api : Address}
    {i : Image (BitVec 32)} {pending : Bool}
    (h : SlotMemory slide stack binder api i s pending) (mem : t.mem = s.mem) :
    SlotMemory slide stack binder api i t pending := by
  have covered (p : Address) (n : Nat) : Cover (fun _ => True) p n := fun _ _ => trivial
  exact h.move (keep := fun _ => True)
    ⟨fun _ => covered _ _,covered _ _,fun _ _ _ _ => covered _ _,fun _ => covered _ _,
      fun _ => covered _ _⟩ (fun _ _ => by rw [mem]) (fun _ _ _ => by rw [mem])

end Binding

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation}
    {binder : Address} {edits : ByteEdits} {pending : Bool}

structure SiteLoaded (c : Context) (s : State) (site : Service.Site n op)
    (binder : Address) (edits : ByteEdits) (pending : Bool) : Prop where
  code : ∀ w ∈ edits, Apart w.1 (sitePC c.base n) 4
  slot : Binding.SlotMemory (c.base-Linked.base) c.sp binder (c.exports site.image.symbol)
    site.image (changeBytes edits s) pending

theorem Invocation.physical (h : Invocation c site s arg abi r tr t) (active : Active c s)
    (load : SiteLoaded c s site binder edits pending) :
    let i := site.image
    let target := c.exports i.symbol
    let stub := changeBytes edits (Service.branch site c.base s)
    let dest := Binding.arrival c.base binder target i stub pending
    let path := observe (invocationInstruction i) s :: Binding.route c.base i stub pending
    let calls := Binding.events i (c.sp-16) pending
    let writes := edits ++ Binding.bindingWrites (c.base-Linked.base) c.sp target i pending
    Binding.Run c.base c.stop binder c.exports (changeBytes edits s) path calls dest ∧
      dest.pc = c.exports op.symbol ∧ request op dest = arg ∧
      dest.mem = Binding.overlay writes s.mem ∧
      Binding.Run c.base c.stop binder c.exports (changeBytes edits s) path
        (calls ++ [.inl (.native op arg c.sp (sitePC c.base (n+1)) abi (Binding.replyWith writes r))])
        (changeBytes writes t) := by
  let w := Service.branch site c.base s
  have pc : s.pc = c.base + BitVec.ofNat 64 site.image.callOffset := by
    rw [site.offset]; exact h.start
  have ready := invocation_ready site.member active.loans.imports active.slide pc active.live
  have pos : w.sp = c.sp := h.run.stack.trans active.stack
  have mem : w.mem = s.mem := h.run.memory
  have slot : Binding.SlotMemory (c.base-Linked.base) w.sp binder (c.exports site.image.symbol)
      site.image (changeBytes edits w) pending := by
    rw [pos]
    exact load.slot.same (by rw [Binding.edited_memory,Binding.edited_memory,mem])
  have lead := LinkedRun.changes h.run.transfer.block (edits := edits) (by
    intro d m o ho
    rw [List.mem_singleton] at ho
    rw [ho,invocation_no_data,h.start]
    exact ⟨load.code d m,by simp,by simp⟩)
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
  rw [argAt,stackAt,active.stack,Discv5.ShellEndpoint.ARM64.continuation,linkAt] at done
  rw [h.finish]
  exact ⟨path,atTarget,(args.args op).trans argEq,memory,done⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
