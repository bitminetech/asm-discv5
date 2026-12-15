import Proofs.Discv5ShellReceiveMacOSArm64Retirement

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellNow.ARM64.System (sitePC)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

variable {base stop : Address} {i : Image (BitVec 32)} {s t u : State} {xs ys : List Observation}

/-- Raw execution up to the next native operation, verified child or return. -/
def LinkedStep (base stop : Address) (s : State) (o : Observation) (t : State) :=
  WrapperStep base stop s o t ∨ ∃ i ∈ armImages, ImportStep base (base - Linked.base) i s o t

def ExternalPC (base p : Address) :=
  (∀ j : Slot, p ≠ sitePC base j.val) ∧
    ∀ i ∈ armImages, ∀ item ∈ importSites i, p ≠ item.1 + (base - Linked.base)

abbrev LinkedRun (base stop : Address) := Retired (LinkedStep base stop)

theorem ExternalPC.outside (h : ExternalPC base s.pc) :
    Retired.Outside (LinkedStep base stop) s := by
  rintro _ _ (⟨_,j,_,_,pc,_⟩ | ⟨i,m,_,_,_,item,_,pc,_⟩)
  · exact h.1 j pc
  · exact h.2 i m _ item pc

theorem Segment.block (run : Segment base stop s xs t) : LinkedRun base stop s xs t := by
  have path := run.retired
  clear run
  induction path with
  | done => exact .done _
  | next h _ ih => exact .next (.inl h) ih

theorem ImportedExec.block (run : ImportedExec base (base - Linked.base) i s xs t)
    (m : i ∈ armImages) : LinkedRun base stop s xs t := by
  have path := run.retired
  clear run
  induction path with
  | done => exact .done _
  | next h _ ih => exact .next (.inr ⟨i,m,h⟩) ih

private theorem fetched_step {o : Observation} (h : LinkedStep base stop s o t) :
    ∃ ins, (linkedProgram base).fetchMem s.mem s.pc = some ins ∧ o = importObserve ins s ∧
      t = (linkedProgram base).evalInst ins s := by
  rcases h with ⟨ins,slot,_,_,_,dec,fetch,obs,ret⟩ | ⟨_,_,_,_,ins,_,_,_,_,rest⟩
  · have kind := linked_supported (List.getElem_mem slot.isLt) dec
    exact ⟨ins,fetch,obs.trans (ordinary_observation kind s).symm,ret⟩
  · exact ⟨ins,rest⟩

theorem linked_unique : Retired.Unique (LinkedStep base stop) := by
  intro _ _ _ _ _ a b
  obtain ⟨_,ha,rfl,rfl⟩ := fetched_step a
  obtain ⟨_,hb,rfl,rfl⟩ := fetched_step b
  cases Option.some.inj (ha.symm.trans hb)
  exact ⟨rfl,rfl⟩

theorem LinkedRun.unique (a : LinkedRun base stop s xs t) (b : LinkedRun base stop s ys u)
    (x : ExternalPC base t.pc) (y : ExternalPC base u.pc) : xs = ys ∧ t = u :=
  Retired.unique (step := LinkedStep base stop) linked_unique a b x.outside y.outside

theorem LinkedRun.bounded (part : LinkedRun base stop s xs t) (full : LinkedRun base stop s ys u)
    (last : ExternalPC base u.pc) :
    xs.length ≤ ys.length ∧ ∃ tail, ys = xs ++ tail ∧ LinkedRun base stop t tail u :=
  Retired.bounded (step := LinkedStep base stop) linked_unique part full last.outside

end Discv5.ShellReceive.MacOS.ARM64
