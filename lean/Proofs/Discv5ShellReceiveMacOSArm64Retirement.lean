import Proofs.Discv5ShellReceiveMacOSRetirement
import Proofs.Discv5ShellReceiveMacOSArm64ImportRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.ShellNow.ARM64.System (sitePC)

variable {base stop slide : Address} {i : Image (BitVec 32)}
    {s t u : State} {xs ys : List Observation}

def WrapperStep (base stop : Address) (s : State) (o : Observation) (t : State) :=
  ∃ (ins : Instr) (slot : Slot), s.status = .Running ∧ s.pc ≠ stop ∧ s.pc = sitePC base slot.val ∧
    decode Linked.words[slot.val] = some ins ∧ (linkedProgram base).fetchMem s.mem s.pc = some ins ∧
    o = observe ins s ∧ t = (linkedProgram base).evalInst ins s

def ImportStep (base slide : Address) (i : Image (BitVec 32)) (s : State)
    (o : Observation) (t : State) :=
  ∃ address word ins, (address,word) ∈ importSites i ∧ s.status = .Running ∧
    s.pc = address + slide ∧ decode word = some ins ∧ (linkedProgram base).fetchMem s.mem s.pc = some ins ∧
    o = importObserve ins s ∧ t = (linkedProgram base).evalInst ins s

theorem wrapper_unique : Retired.Unique (WrapperStep base stop) := by
  rintro _ _ _ _ _ ⟨_,_,_,_,_,_,a,rfl,rfl⟩ ⟨_,_,_,_,_,_,b,rfl,rfl⟩
  cases Option.some.inj (a.symm.trans b)
  exact ⟨rfl,rfl⟩

theorem import_unique : Retired.Unique (ImportStep base slide i) := by
  rintro _ _ _ _ _ ⟨_,_,_,_,_,_,_,a,rfl,rfl⟩ ⟨_,_,_,_,_,_,_,b,rfl,rfl⟩
  cases Option.some.inj (a.symm.trans b)
  exact ⟨rfl,rfl⟩

theorem Segment.retired (h : Segment base stop s xs t) : Retired (WrapperStep base stop) s xs t := by
  induction h with
  | done => exact .done _
  | step slot live away pc dec fetch _ ih => exact .next ⟨_, slot, live, away, pc, dec, fetch, rfl, rfl⟩ ih

theorem Segment.of_retired (h : Retired (WrapperStep base stop) s xs t) : Segment base stop s xs t := by
  induction h with
  | done => exact .done _
  | next head _ ih =>
    obtain ⟨ins,slot,live,away,pc,dec,fetch,rfl,rfl⟩ := head
    exact .step slot live away pc dec fetch ih

theorem Segment.cut (h : Segment base stop s xs t) (n : Nat) :
    ∃ v, Segment base stop s (xs.take n) v ∧ Segment base stop v (xs.drop n) t := by
  obtain ⟨v,first,last⟩ := h.retired.cut n
  exact ⟨v,.of_retired first,.of_retired last⟩

theorem Segment.bounded (part : Segment base stop s xs t) (full : Segment base stop s ys u)
    (last : Retired.Outside (WrapperStep base stop) u) :
    xs.length ≤ ys.length ∧ ∃ tail, ys = xs ++ tail ∧ Segment base stop t tail u := by
  obtain ⟨n,tail,eq,run⟩ := Retired.bounded (step := WrapperStep base stop)
    (wrapper_unique (base := base) (stop := stop)) part.retired full.retired last
  exact ⟨n,tail,eq,.of_retired run⟩

theorem Segment.unique (a : Segment base stop s xs t) (b : Segment base stop s ys u)
    (left : Retired.Outside (WrapperStep base stop) t) (right : Retired.Outside (WrapperStep base stop) u) :
    xs = ys ∧ t = u :=
  Retired.unique (step := WrapperStep base stop)
    (wrapper_unique (base := base) (stop := stop)) a.retired b.retired left right

theorem ImportedExec.retired (h : ImportedExec base slide i s xs t) : Retired (ImportStep base slide i) s xs t := by
  induction h with
  | done => exact .done _
  | step site live pc first second _ ih =>
    exact .next ⟨_,_,_,site,live,pc,first,second,rfl,rfl⟩ ih

theorem ImportedExec.of_retired (h : Retired (ImportStep base slide i) s xs t) : ImportedExec base slide i s xs t := by
  induction h with
  | done => exact .done _
  | next head _ ih =>
    obtain ⟨a,w,ins,site,live,pc,dec,fetched,rfl,rfl⟩ := head
    exact .step site live pc dec fetched ih

theorem ImportedExec.cut (h : ImportedExec base slide i s xs t) (n : Nat) :
    ∃ v, ImportedExec base slide i s (xs.take n) v ∧ ImportedExec base slide i v (xs.drop n) t := by
  obtain ⟨v,first,last⟩ := h.retired.cut n
  exact ⟨v,.of_retired first,.of_retired last⟩

theorem ImportedExec.bounded (part : ImportedExec base slide i s xs t) (full : ImportedExec base slide i s ys u)
    (last : Retired.Outside (ImportStep base slide i) u) :
    xs.length ≤ ys.length ∧ ∃ tail, ys = xs ++ tail ∧ ImportedExec base slide i t tail u := by
  obtain ⟨n,tail,eq,run⟩ := Retired.bounded (step := ImportStep base slide i)
    (import_unique (base := base) (slide := slide) (i := i)) part.retired full.retired last
  exact ⟨n,tail,eq,.of_retired run⟩

theorem ImportedExec.unique (a : ImportedExec base slide i s xs t) (b : ImportedExec base slide i s ys u)
    (left : Retired.Outside (ImportStep base slide i) t) (right : Retired.Outside (ImportStep base slide i) u) :
    xs = ys ∧ t = u :=
  Retired.unique (step := ImportStep base slide i)
    (import_unique (base := base) (slide := slide) (i := i)) a.retired b.retired left right

end Discv5.ShellReceive.MacOS.ARM64
