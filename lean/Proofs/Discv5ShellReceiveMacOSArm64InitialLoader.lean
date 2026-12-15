import Proofs.Discv5ShellReceiveMacOSArm64PairStage
import Proofs.Discv5ShellReceiveMacOSArm64FirstChecked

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

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {trace : Trace} {w : State}

structure InitialLoader (s : State) (exports : String → Address) (p : ProcessView) (l : Loader) : Prop where
  loaded : LoadedAt (context s exports p) s l
  slots : ∀ w ∈ l.writes, Binding.SlotByte (s.pc-Linked.base) w.1
  safe : ∀ w ∈ l.writes, BeforeWait s w.1
  keep : ∀ i ∈ armImages, Binding.Footprint (s.pc-Linked.base) i (l.flags i.pointerSlot)
    (fun z => ¬ SaveByte s z)

theorem InitialLoader.first (init : InitialLoader s exports p l)
    (area : LoadArea watch (context s exports p)) :
    Loading s exports l.binder l.writes (l.flags timebaseImport.pointerSlot) := by
  have member : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  have slot := init.loaded.table timebaseImport member
  refine ⟨init.safe,init.keep _ member,slot,?_⟩
  have support := init.loaded.support.step member (exports timebaseImport.symbol) _
    (fun lazy => (slot.mapping lazy).lazySlot)
  intro d m
  exact (area.data _ (.inl (support d m))).1.subspan 216 8 (by decide)

def afterScale (s w : State) (samples : ClockSamples) : State :=
  resume w samples.scale (timebaseReturn w.mem (savedBase s+216)
    samples.params.numerator samples.params.denominator)

theorem InitialLoader.scale (init : InitialLoader s exports p l)
    (area : LoadArea watch (context s exports p)) (before : BeforeImport s exports api samples trace w) :
    LoadedAt (context s exports p) (afterScale s w samples)
      (l.advance (context s exports p) timebaseImport) := by
  let c := context s exports p
  have member : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  have slot := init.loaded.table timebaseImport member
  have support := init.loaded.support.step member (exports timebaseImport.symbol) _
    (fun lazy => (slot.mapping lazy).lazySlot)
  have table : Binding.Table (s.pc-Linked.base) (savedBase s) l.binder exports
      (changeBytes l.writes w) l.flags :=
    init.loaded.table.move init.keep (before.frame l.writes).1 (before.frame l.writes).2
  refine ⟨table.after_call (Binding.table_space _ _ area.stack) member area.keep ?_,support⟩
  have stack := local_stack c
  have first := (Changes.refl _ w.mem).word samples.params.numerator (stack.part 216 4 (by decide))
  have next := (stack.part 216 8 (by decide)).part 4 4 (by decide)
  exact first.word samples.params.denominator next

end Timer

end Discv5.ShellReceive.MacOS.ARM64
