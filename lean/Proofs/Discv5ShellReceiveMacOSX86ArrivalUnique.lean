import Proofs.Discv5ShellReceiveMacOSX86ArrivalPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api a : Val} {i : Image UInt8}
    {s t : Cpu} {xs : List Access} {pending : Bool}


variable {op : Service} {other : Bool} {ys : List Access} {u : Cpu}

/-- A pointer into a helper cannot also be the external libSystem target. -/
theorem FirstUse.distinct (f : FirstUse base binder i s)
    (r : Ready base api i s) (outside : ExternalPC base api) : False := by
  have member : (i.helper,i.helperCode.take 5,
      (⟨.push .q (.imm (BitVec.ofNat 64 i.bindIndex)),5⟩ : Instr)) ∈ importCode i := by
    simp [importCode,f.mapping.lazySlot]
  exact outside.2 i r.image _ member (r.pointer.symm.trans f.pending)

theorem SlotState.unique (h : SlotState base binder api i s pending)
    (k : SlotState base binder api i s other) (outside : ExternalPC base api) : pending = other := by
  cases h with
  | bound r =>
    cases k with
    | bound => rfl
    | lazyBind f => exact (f.distinct r outside).elim
  | lazyBind f =>
    cases k with
    | bound r => exact (f.distinct r outside).elim
    | lazyBind => rfl

theorem Transfer.unique (h : Transfer base stop binder api i pending s xs t)
    (k : Transfer base stop binder api i pending s ys u)
    (loader : ExternalPC base binder) (left : ExternalPC base t.rip) (right : ExternalPC base u.rip) :
    xs = ys ∧ t = u := by
  cases pending with
  | false => exact LinkedRun.unique h k left right
  | true =>
    change Handoff base stop binder api i s xs t at h
    change Handoff base stop binder api i s ys u at k
    obtain ⟨w,p,first,rfl⟩ := h
    obtain ⟨z,q,second,rfl⟩ := k
    have ends : ExternalPC base w.rip := first.executing.symm ▸ loader
    have done : ExternalPC base z.rip := second.executing.symm ▸ loader
    obtain ⟨rfl,rfl⟩ := LinkedRun.unique p q ends done
    exact ⟨rfl,rfl⟩

theorem SlotState.determined (h : SlotState base binder api i s pending)
    (k : SlotState base binder api i s other) (loader : ExternalPC base binder)
    (outside : ExternalPC base api) (alt : Transfer base stop binder api i other s ys u)
    (last : u.rip = api)
    (loans : pending = true → StackLoans base i s op) (target : canonical api = true) :
    other = pending ∧ ys = route base i s pending ∧ u = arrival base api i s pending := by
  obtain rfl := k.unique h outside
  obtain ⟨run,pc,_⟩ := h.enter stop loans target
  exact ⟨rfl,alt.unique run loader (last.symm ▸ outside) (pc.symm ▸ outside)⟩

end Binding

end Discv5.ShellReceive.MacOS.X86_64
