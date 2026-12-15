import Proofs.Discv5ShellReceiveMacOSX86BindingArgs

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Action.X86_64 (Access)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.ShellEndpoint.X86_64 (continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api : Val} {i : Image UInt8}
    {s t : Cpu} {op : Service} {exports : String → Val} {pending : Bool}

/-- Only the image at the call site needs to be bound. The other slots
may still point to their respective lazy helpers. -/
structure Ready (base api : Val) (i : Image UInt8) (s : Cpu) : Prop where
  image : i ∈ intelImages
  live : s.ms = none
  target : canonical api = true
  pc : s.rip = rebaseAddress base i.trampoline
  executable : loaded s.mem (rebaseAddress base i.trampoline) i.trampolineCode
  pointer : s.mem.readSize .q (rebaseAddress base i.pointerSlot) = api

theorem Ready.run (r : Ready base api i s) :
    ImportedExec base i s [trampolineTrace base i] (s.setRip api) := by
  rw [← trampoline_access r.pc]
  have branch := imported_stub base api i s r.live r.pc r.pointer r.target
  refine import_retire r.image (show (i.trampoline,i.trampolineCode,
    ripJump (i.pointerSlot - (i.trampoline+6))) ∈ importCode i from List.mem_cons_self ..)
    r.live r.pc r.executable ?_
  rw [branch]
  exact .done _

inductive SlotState (base binder api : Val) (i : Image UInt8) (s : Cpu) : Bool → Prop
  | bound (h : Ready base api i s) : SlotState base binder api i s false
  | lazyBind (h : FirstUse base binder i s) : SlotState base binder api i s true

def route (base : Val) (i : Image UInt8) (s : Cpu) (pending : Bool) :=
  if pending then firstTrace base s.regs.rsp i else [trampolineTrace base i]

def arrival (base api : Val) (i : Image UInt8) (s : Cpu) (pending : Bool) :=
  if pending then boundState base api i s else s.setRip api

def Transfer (base stop binder api : Val) (i : Image UInt8) (pending : Bool)
    (s : Cpu) (xs : List Access) (t : Cpu) : Prop :=
  if pending then Handoff base stop binder api i s xs t else LinkedRun base stop s xs t

theorem SlotState.enter (h : SlotState base binder api i s pending) (stop : Val)
    (loans : pending = true → StackLoans base i s op) (target : canonical api = true) :
    let t := arrival base api i s pending
    Transfer base stop binder api i pending s (route base i s pending) t ∧
      t.rip = api ∧ t.ms = none ∧ canonical t.rip = true ∧
      t.mem.readSize .q (rebaseAddress base i.pointerSlot) = api ∧ Arguments s t op := by
  cases h with
  | bound r =>
    exact ⟨r.run.block (stop := stop) r.image,rfl,r.live,target,r.pointer,stub_arguments api s op⟩
  | lazyBind f =>
    obtain ⟨run,_,slot⟩ := first_use f api
    refine ⟨run.handoff (stop := stop) f.mapping.member,?_,?_,?_,?_,?_⟩
    · simp only [arrival,if_true,boundState]
    · simp only [arrival,if_true,boundState,f.live]
    · simp only [arrival,if_true,boundState,target]
    · exact slot
    · exact bound_arguments api (loans rfl)

theorem SlotState.symbol (h : SlotState base binder api i s pending)
    (site : serviceAt i.callOffset = some op) : op.symbol = i.symbol := by
  have member : i ∈ intelImages := by
    cases h with
    | bound r => exact r.image
    | lazyBind f => exact f.mapping.member
  have check := List.all_eq_true.mp services_exact _ member
  simpa [site] using check

theorem SlotState.dispatch (h : SlotState base binder (exports i.symbol) i s pending)
    (site : serviceAt i.callOffset = some op) (stop : Val)
    (loans : pending = true → StackLoans base i s op) (target : canonical (exports i.symbol) = true)
    (abi : NativeVolatile) (r : Return) :
    let api := exports i.symbol
    let t := arrival base api i s pending
    Transfer base stop binder api i pending s (route base i s pending) t ∧
      Perform base exports t (.native op (request op s) s.regs.rsp (continuation s) abi r) [] (resume s abi r) := by
  obtain ⟨run,pc,_,_,_,args⟩ := h.enter stop loans target
  exact ⟨run,args.perform (by rw [h.symbol site]; exact pc) abi r⟩

end Binding

end Discv5.ShellReceive.MacOS.X86_64
