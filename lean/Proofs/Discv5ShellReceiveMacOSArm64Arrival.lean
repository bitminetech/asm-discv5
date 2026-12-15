import Proofs.Discv5ShellReceiveMacOSArm64BindingArgs

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (Observation)
open Discv5.ShellEndpoint.ARM64 (continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api : Address} {i : Image (BitVec 32)}
    {s t : State} {op : NativeService} {exports : String → Address} {pending : Bool}

/-- Only the image at the call site needs to be bound. The other slots
may still point to their respective lazy helpers. -/
structure Ready (slide api : Address) (i : Image (BitVec 32)) (s : State) : Prop where
  image : i ∈ armImages
  live : s.status = .Running
  aligned : slide &&& 0xfff#64 = 0
  pc : s.pc = i.trampoline + slide
  executable : ∀ n : Fin 3,
    let p := i.trampoline + BitVec.ofNat 64 (4*n.val) + slide
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = i.trampolineCode[n.val]!
  pointer : s.mem.canRead (i.pointerSlot+slide) 8 = true ∧
    s.mem.read64 (i.pointerSlot+slide) = api

inductive SlotState (base binder api : Address) (i : Image (BitVec 32)) (s : State) : Bool → Prop
  | bound (h : Ready (base-Linked.base) api i s) : SlotState base binder api i s false
  | lazyBind (h : FirstUse (base-Linked.base) binder i s) : SlotState base binder api i s true

def route (base : Address) (i : Image (BitVec 32)) (s : State) (pending : Bool) :=
  if pending then firstTrace (base-Linked.base) s.sp i else trampolineTrace (base-Linked.base) i

def arrival (base binder api : Address) (i : Image (BitVec 32)) (s : State) (pending : Bool) :=
  if pending then boundState (base-Linked.base) binder api i s else (s.writeReg64 (.gpr 16) api).setPC api

def Transfer (base stop binder api : Address) (i : Image (BitVec 32)) (pending : Bool)
    (s : State) (xs : List Observation) (t : State) : Prop :=
  if pending then Handoff base stop binder api i s xs t else LinkedRun base stop s xs t

theorem SlotState.enter (h : SlotState base binder api i s pending) (stop : Address) :
    let t := arrival base binder api i s pending
    Transfer base stop binder api i pending s (route base i s pending) t ∧
      t.pc = api ∧ t.status = .Running ∧ t.mem.read64 (i.pointerSlot+(base-Linked.base)) = api ∧
      Arguments s t := by
  cases h with
  | bound r =>
    have path := trampoline_exact (base := base) r.executable r.pointer r.image r.live r.aligned r.pc
    exact ⟨path.block (stop := stop) r.image,rfl,r.live,r.pointer.2,stub_arguments api s⟩
  | lazyBind f =>
    obtain ⟨run,_,slot⟩ := first_use base api f
    exact ⟨run.handoff (stop := stop) f.mapping.image,rfl,f.live,slot,bound_arguments _ _ _ _ _⟩

theorem SlotState.symbol (h : SlotState base binder api i s pending)
    (site : serviceAt i.callOffset = some op) : op.symbol = i.symbol := by
  have member : i ∈ armImages := by
    cases h with
    | bound r => exact r.image
    | lazyBind f => exact f.mapping.image
  have check := List.all_eq_true.mp services_exact _ member
  simpa [site] using check

theorem SlotState.dispatch (h : SlotState base binder (exports i.symbol) i s pending)
    (site : serviceAt i.callOffset = some op) (stop : Address) (abi : ABICompletion) (r : ServiceReturn) :
    let api := exports i.symbol
    let t := arrival base binder api i s pending
    Transfer base stop binder api i pending s (route base i s pending) t ∧
      Perform base exports t (.native op (request op s) s.sp (continuation s) abi r) [] (resume s abi r) := by
  obtain ⟨run,pc,_,_,args⟩ := h.enter stop
  exact ⟨run,args.perform (by rw [h.symbol site]; exact pc) abi r⟩

end Binding

end Discv5.ShellReceive.MacOS.ARM64
