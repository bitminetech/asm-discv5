import Proofs.Discv5ShellReceiveMacOSRetirement
import Proofs.Discv5ShellReceiveMacOSX86ImportRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellClose.X86_64.MacOS (decode)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

variable {base stop : Val} {i : Image UInt8} {s t u : Cpu} {xs ys : List Access}

def WrapperStep (base stop : Val) (s : Cpu) (o : Access) (t : Cpu) :=
  ∃ slot, s.ms = none ∧ s.rip ≠ stop ∧ s.rip = pcAt base slot ∧
    decodeReceive (fetch s (instruction slot).len) = some (instruction slot) ∧
    o = observe s (instruction slot) ∧ step (instruction slot) s = t

def ImportStep (base : Val) (i : Image UInt8) (s : Cpu) (o : Access) (t : Cpu) :=
  ∃ address bytes ins, (address,bytes,ins) ∈ importCode i ∧ s.ms = none ∧
    s.rip = rebaseAddress base address ∧ fetch s ins.len = bytes ∧ decode bytes = some ins ∧
    o = observe s ins ∧ t = step ins s

private def indexAt (addr : Val) : Nat := linkedInstructionOffsets.idxOf addr.toNat

theorem pc_injective {a b : Slot} (h : pcAt base a = pcAt base b) : a = b := by
  have index : ∀ slot : Slot, indexAt (BitVec.ofNat 64 (offset slot)) = slot.val := by
    decide +kernel
  unfold pcAt at h
  rw [BitVec.add_right_inj] at h
  have eq := congrArg indexAt h
  rw [index,index] at eq
  exact Fin.ext eq

theorem wrapper_unique : Retired.Unique (WrapperStep base stop) := by
  rintro _ _ _ _ _ ⟨a,_,_,pc,_,rfl,rfl⟩ ⟨b,_,_,pc',_,rfl,rfl⟩
  cases pc_injective (pc.symm.trans pc')
  exact ⟨rfl,rfl⟩

theorem import_unique (member : i ∈ intelImages) : Retired.Unique (ImportStep base i) := by
  have table : intelImages.all (fun img => (importCode img).all (fun a =>
      (importCode img).all (fun b => decide (a.1 = b.1 → a.2.2.len = b.2.2.len)))) = true := by
    decide +kernel
  rintro _ _ _ _ _ ⟨_,_,_,a,_,pc,fa,da,rfl,rfl⟩ ⟨_,_,_,b,_,pc',fb,db,rfl,rfl⟩
  have address := pc.symm.trans pc'
  simp only [rebaseAddress,BitVec.add_right_inj,BitVec.sub_eq_add_neg,BitVec.add_left_inj] at address
  have len := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp table _ member) _ a) _ b) address
  dsimp only at len
  rw [len] at fa
  cases fa.symm.trans fb
  cases Option.some.inj (da.symm.trans db)
  exact ⟨rfl,rfl⟩

theorem Segment.retired (h : Segment base stop s xs t) : Retired (WrapperStep base stop) s xs t := by
  induction h with
  | done => exact .done _
  | ordinary slot live away pc dec retire _ ih => exact .next ⟨slot, live, away, pc, dec, rfl, retire⟩ ih

theorem Segment.of_retired (h : Retired (WrapperStep base stop) s xs t) : Segment base stop s xs t := by
  induction h with
  | done => exact .done _
  | next head _ ih =>
    obtain ⟨slot,live,away,pc,dec,rfl,retire⟩ := head
    exact .ordinary slot live away pc dec retire ih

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

theorem ImportedExec.retired (h : ImportedExec base i s xs t) : Retired (ImportStep base i) s xs t := by
  induction h with
  | done => exact .done _
  | step site live pc first second _ ih =>
    exact .next ⟨_,_,_,site,live,pc,first,second,rfl,rfl⟩ ih

theorem ImportedExec.of_retired (h : Retired (ImportStep base i) s xs t) : ImportedExec base i s xs t := by
  induction h with
  | done => exact .done _
  | next head _ ih =>
    obtain ⟨a,bytes,ins,site,live,pc,fetched,dec,rfl,rfl⟩ := head
    exact .step site live pc fetched dec ih

theorem ImportedExec.cut (h : ImportedExec base i s xs t) (n : Nat) :
    ∃ v, ImportedExec base i s (xs.take n) v ∧ ImportedExec base i v (xs.drop n) t := by
  obtain ⟨v,first,last⟩ := h.retired.cut n
  exact ⟨v,.of_retired first,.of_retired last⟩

theorem ImportedExec.bounded (member : i ∈ intelImages) (part : ImportedExec base i s xs t) (full : ImportedExec base i s ys u)
    (last : Retired.Outside (ImportStep base i) u) :
    xs.length ≤ ys.length ∧ ∃ tail, ys = xs ++ tail ∧ ImportedExec base i t tail u := by
  obtain ⟨n,tail,eq,run⟩ := Retired.bounded (step := ImportStep base i)
    (import_unique (base := base) member) part.retired full.retired last
  exact ⟨n,tail,eq,.of_retired run⟩

theorem ImportedExec.unique (member : i ∈ intelImages) (a : ImportedExec base i s xs t) (b : ImportedExec base i s ys u)
    (left : Retired.Outside (ImportStep base i) t) (right : Retired.Outside (ImportStep base i) u) :
    xs = ys ∧ t = u :=
  Retired.unique (step := ImportStep base i)
    (import_unique (base := base) member) a.retired b.retired left right

end Discv5.ShellReceive.MacOS.X86_64
