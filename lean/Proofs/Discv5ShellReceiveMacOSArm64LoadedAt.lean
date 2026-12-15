import Proofs.Discv5ShellReceiveMacOSArm64SafeImport
import Proofs.Discv5ShellReceiveMacOSArm64LoaderBytes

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

structure Loader where
  binder : Address
  writes : ByteEdits
  flags : Pending

def Loader.advance (l : Loader) (c : Context) (i : Image (BitVec 32)) : Loader :=
  ⟨l.binder,l.writes ++ Binding.bindingWrites (c.base-Linked.base) c.sp (c.exports i.symbol)
    i (l.flags i.pointerSlot),clearSlot l.flags i.pointerSlot⟩

structure LoadedAt (c : Context) (s : State) (l : Loader) : Prop where
  table : Binding.Table (c.base-Linked.base) c.sp l.binder c.exports (changeBytes l.writes s) l.flags
  support : Binding.Supported (c.base-Linked.base) c.sp l.writes

structure LoadArea (watch : Address → Prop) (c : Context) : Prop where
  stack : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint (c.base-Linked.base) j pending (Binding.Clear c.sp)
  keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ localWrite c a)
  guardCode : ∀ a, watch a → ∀ j : Slot, Apart a (sitePC c.base j.val) 4
  routes : ImportSeparation watch c.base c.sp
  code : ∀ a, Binding.LoaderByte (c.base-Linked.base) c.sp a →
    ∀ k : Slot, Apart a (sitePC c.base k.val) 4
  data : ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) →
    Apart a c.sp 272 ∧ Apart a c.process.errnoAddress 4

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

theorem LoadedAt.frame (h : LoadedAt c s l) (area : LoadArea watch c)
    (mem : Changes (localWrite c) s.mem t.mem) : LoadedAt c t l := by
  refine ⟨h.table.frame ?_ mem,h.support⟩
  exact fun j m => area.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)

theorem LoadedAt.same (h : LoadedAt c s l) (mem : t.mem = s.mem) : LoadedAt c t l := by
  refine ⟨fun j m => (h.table j m).same ?_,h.support⟩
  rw [Binding.edited_memory,Binding.edited_memory,mem]

theorem Invocation.loaded (h : Invocation c site s arg abi r tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c)
    (native : Changes (localWrite c) s.mem r.memory) :
    SiteLoaded c s site l.binder l.writes (l.flags site.image.pointerSlot) ∧
      LoadedAt c t (l.advance c site.image) := by
  obtain ⟨grant,nextTable,_⟩ := h.table active current.table
    (Binding.table_space _ _ area.stack) (fun w m => area.code w.1 (current.support w m))
    area.keep native
  exact ⟨grant,nextTable,current.support.step site.member _ _
    (fun lazy => ((current.table _ site.member).mapping lazy).lazySlot)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
