import Proofs.Discv5ShellReceiveMacOSArm64ReturnChecks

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

variable {a : Address} {watch : Address → Prop} {trace : Trace}

theorem OutsideFixed.no_loader (h : OutsideFixed i a) :
    ¬ Binding.LoaderByte (i.s.pc-Linked.base) (savedBase i.s) a := by
  have first := h.ordinary armImages[0] (List.getElem_mem (by decide : 0 < armImages.length))
  have inner := h.nested armImages[0] (List.getElem_mem (by decide : 0 < armImages.length))
  have scratch (sp : Address) (sep : Apart a (sp-16) 16) : ¬Binding.ScratchByte sp a := by
    rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩)
    · exact sep j (by omega) eq.symm
    rw [BitVec.add_assoc,show (8:Address) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add] at eq
    exact sep _ (by omega) eq.symm
  rintro (⟨j,m,_,k,hk,eq⟩|x|x)
  · exact (h.ordinary j m).slot k hk eq.symm
  · exact scratch _ first.parcel x
  exact scratch _ inner.parcel x

theorem OutsideFixed.initial (h : OutsideFixed i a) (load : LoadGrants watch i l)
    (pre : BeforeImport i.s i.exports i.api samples trace t) :
    let k := l.advance (context i.s i.exports i.process) timebaseImport
    readAt a (changeBytes k.writes (afterScale i.s t samples)) = readAt a i.s := by
  have save : ¬SaveByte i.s a := by
    rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩)
    · exact h.start.frame j hj eq.symm
    exact h.start.clock.scratch j hj eq.symm
  have supported := (load.initial.scale load.area pre).support
  refine (supported.outside _ h.no_loader).trans ?_
  change ((t.mem.write32 (savedBase i.s+216) samples.params.numerator).write32
    (savedBase i.s+216+4) samples.params.denominator).cells a = i.s.mem.cells a
  rw [BitVec.add_assoc]
  refine (word_outside _ _ (h.stackPart 220 4 (by decide))).trans ?_
  exact (word_outside _ _ (h.stackPart 216 4 (by decide))).trans ((pre.frame []).1 a save)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
