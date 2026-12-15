import Proofs.Discv5ShellReceiveMacOSArm64PairArrival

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


theorem loader_changes {edits : ByteEdits} {slide stack : Address}
    (supported : Binding.Supported slide stack edits) (m : Memory) :
    Changes (Binding.LoaderByte slide stack) m (Binding.overlay edits m) := by
  refine ByteEdits.preserve (P := Changes (Binding.LoaderByte slide stack) m)
    (Changes.refl _ _) ?_
  intro t prev w mem
  exact prev.byte _ (supported w mem)

theorem Handler.edited {m : Memory} {q : Queue} {bitmap : Address} {edits : ByteEdits}
    (h : Handler c m q bitmap) (area : LoadArea watch c) (ha : HandlerArea watch c)
    (supported : Binding.Supported (c.base-Linked.base) c.sp edits) :
    Handler c (Binding.overlay edits m) q bitmap := by
  have d := loader_changes supported m
  have kept (off : Nat) (fit : off+8 ≤ 272) :
      (Binding.overlay edits m).read64 (c.sp+BitVec.ofNat 64 off) =
        m.read64 (c.sp+BitVec.ofNat 64 off) :=
    same_word fun i hi => d.cells _ (fun z => ((area.data _ (.inl z)).1.subspan off 8 fit) i hi rfl)
  have head : (Binding.overlay edits m).read64 (c.process.thread+8) =
      m.read64 (c.process.thread+8) :=
    same_word fun i hi => d.cells _ (fun z => ha.head _ (.inl z) i hi rfl)
  have fd : (Binding.overlay edits m).read32 (c.sp+208) = m.read32 (c.sp+208) :=
    Discv5.ENREndpoint.ARM64.read32_same _ fun i hi =>
      d.cells _ (fun z => ((area.data _ (.inl z)).1.subspan 208 4 (by decide)) i hi rfl)
  exact ⟨⟨d.readable _ _ h.record.readFn,d.readable _ _ h.record.readArg,
      (kept 232 (by decide)).trans h.record.callback,(kept 240 (by decide)).trans h.record.argument⟩,
    h.location,head.trans h.head,d.readable _ _ h.readHead,(d.writable _ _).trans h.writeHead,
    d.readable _ _ h.readPrev,(kept 248 (by decide)).trans h.previous,
    d.readable _ _ h.readFd,fd.trans h.descriptor,d.readable _ _ h.readSet,
    (kept 264 (by decide)).trans h.bitmap⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
