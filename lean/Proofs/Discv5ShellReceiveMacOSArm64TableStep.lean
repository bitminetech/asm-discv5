import Proofs.Discv5ShellReceiveMacOSArm64TableSpace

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

namespace Binding

variable {slide stack binder : Address} {exports : String → Address}
    {s t : State} {flags : Pending} {i : Image (BitVec 32)} {edits : ByteEdits}

theorem Table.frame {allowed : Address → Prop}
    (h : Table slide stack binder exports (changeBytes edits s) flags)
    (free : ∀ j ∈ armImages, Footprint slide j (flags j.pointerSlot) (fun a => ¬ allowed a))
    (same : Changes allowed s.mem t.mem) :
    Table slide stack binder exports (changeBytes edits t) flags := by
  refine h.move free (fun a outside => changed_cell edits (same.cells a outside)) ?_
  intro test p n
  rw [changed_perm,changed_perm,same.perms]

theorem Table.after_call {allowed : Address → Prop}
    (h : Table slide stack binder exports (changeBytes edits s) flags)
    (space : TableSpace slide stack) (member : i ∈ armImages)
    (free : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
      Footprint slide j pending (fun a => ¬ allowed a))
    (same : Changes allowed s.mem t.mem) :
    let writes := edits ++ bindingWrites slide stack (exports i.symbol) i (flags i.pointerSlot)
    Table slide stack binder exports (changeBytes writes t) (clearSlot flags i.pointerSlot) := by
  have updated := h.step space member
  refine Table.frame updated (fun j m => free j m _ ?_) same
  intro lazy
  exact ((updated j m).mapping lazy).lazySlot

end Binding

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation}
    {binder : Address} {edits : ByteEdits} {flags : Pending} {allowed : Address → Prop}

theorem Invocation.table (h : Invocation c site s arg abi r tr t) (active : Active c s)
    (table : Binding.Table (c.base-Linked.base) c.sp binder c.exports (changeBytes edits s) flags)
    (space : Binding.TableSpace (c.base-Linked.base) c.sp)
    (code : ∀ w ∈ edits, ∀ k : Slot, Apart w.1 (Discv5.ShellNow.ARM64.System.sitePC c.base k.val) 4)
    (free : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
      Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ allowed a))
    (native : Changes allowed s.mem r.memory) :
    let i := site.image
    let lazy := flags i.pointerSlot
    let writes := edits ++ Binding.bindingWrites (c.base-Linked.base) c.sp (c.exports i.symbol) i lazy
    SiteLoaded c s site binder edits lazy ∧
      Binding.Table (c.base-Linked.base) c.sp binder c.exports (changeBytes writes t)
        (clearSlot flags i.pointerSlot) ∧ t.sp = c.sp := by
  refine ⟨⟨fun w m => code w m ⟨n,site.fits⟩,table _ site.member⟩,
    table.after_call space site.member free ?_,?_⟩
  · rw [h.finish]
    exact native
  rw [h.finish]
  exact h.run.stack.trans active.stack

end Timer

end Discv5.ShellReceive.MacOS.ARM64
