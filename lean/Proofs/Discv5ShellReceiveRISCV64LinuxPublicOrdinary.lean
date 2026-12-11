import Proofs.Discv5ShellReceiveRISCV64LinuxPublicBase

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option linter.unusedSimpArgs false

theorem publicLocalObservation (slot : Slot) (s : Machine) (ram : RAM) :
    localObservation slot {s with mem := ram} = localObservation slot s := by
  unfold localObservation
  dsimp only
  generalize (siteAt slot).scalar = instr
  cases instr <;> simp only [accesses, operands, readGPR_setMemory, show pc {s with mem := ram} = pc s from rfl]

private theorem publicLocalMemory {place : Placement} {owner s : Machine} (op : Local) (rf : Registers)
    (ram : RAM) (same : SameRAM (EventBacking place owner) s.mem ram) :
    SameRAM (EventBacking place owner) (op.memory place rf s).mem (op.memory place rf {s with mem := ram}).mem := by
  unfold Local.memory
  cases written : op.valueStored rf with
  | none => exact same
  | some item =>
    obtain ⟨address, size, word⟩ := item
    change SameRAM _ (writeRAM s (place.backing address) size (word.setWidth (8 * size))).mem
      (writeRAM {s with mem := ram} (place.backing address) size (word.setWidth (8 * size))).mem
    exact SameRAM.fold (List.range size) (fun i => place.backing address + BitVec.ofNat 64 i)
      (fun i => ((word.setWidth (8 * size)) >>> (8 * i)).setWidth 8) same

private theorem publicLocalDestination {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} (entry : Entry place table socket deadline owner)
    (op : Local) (rf : Registers) (next : Address) (ram : RAM)
    (same : SameRAM (EventBacking place owner) s.mem ram) (loan : LoadGranted owner (op.readAddress rf)) :
    op.destination (memoryView place s) rf next =
      op.destination (memoryView place {s with mem := ram}) rf next := by
  cases op
  all_goals try rfl
  case load64 dst src off =>
    have grant := (loan _ rfl).2
    have view : PublicView (EventBacking place owner) s {s with mem := ram} := ⟨rfl, same⟩
    have bytes := view.bytes (rf src + off.signExtend 64) 8
      (fun i hi => readVisible entry (grant i hi))
    exact congrArg (fun v => some (dst, v)) bytes

private theorem publicAfter {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} (entry : Entry place table socket deadline owner)
    (slot : Slot) (rf : Registers) (ram : RAM)
    (same : SameRAM (EventBacking place owner) s.mem ram)
    (loan : LoadGranted owner ((operation slot).readAddress rf)) :
    PublicView (EventBacking place owner) (afterNative place (pc owner) slot rf s)
      (afterNative place (pc owner) slot rf {s with mem := ram}) := by
  unfold afterNative Local.apply
  let before := put s .nextPC (fallthroughPC (pc owner) slot)
  let op := operation slot
  have choice := publicLocalDestination entry op rf (fallthroughPC (pc owner) slot) (s := before) ram same loan
  change PublicView _ _ _
  rw [show put {s with mem := ram} .nextPC (fallthroughPC (pc owner) slot) = {before with mem := ram} from rfl]
  rw [← choice]
  have memory := publicLocalMemory (place := place) (owner := owner) (s := before) op rf ram same
  have state : {(op.memory place rf before) with mem := (op.memory place rf {before with mem := ram}).mem} =
      op.memory place rf {before with mem := ram} := by
    unfold Local.memory
    cases op.valueStored rf with
    | none => rfl
    | some item =>
      obtain ⟨v, width, data⟩ := item
      rfl
  let target := op.target rf (sitePC (pc owner) slot) (fallthroughPC (pc owner) slot)
  have written : PublicView (EventBacking place owner)
      (op.memory place rf before) (op.memory place rf {before with mem := ram}) :=
    ⟨by rw [← state], memory⟩
  have setTarget := written.put .nextPC target
  generalize equation : op.destination (memoryView place before) rf (fallthroughPC (pc owner) slot) = chosen
  cases chosen with
  | none => exact setTarget.put .PC (nextPC (pc owner) slot rf)
  | some pair =>
    obtain ⟨g, v⟩ := pair
    exact (setTarget.gpr g v).put .PC (nextPC (pc owner) slot rf)

theorem ordinaryPublic {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner s : Machine} (entry : Entry place table socket deadline owner)
    (kept : Kept place owner owner s) (slot : Slot)
    (ordinary : (siteAt slot).instr ≠ .ECALL ()) (scalar : ordinaryInstruction (operation slot).lower = true)
    (rf : Registers) (known : agrees s rf) (atPC : s.regs.get? .PC = some (sitePC (pc owner) slot))
    (load : LoadGranted owner ((operation slot).readAddress rf))
    (store : StoreGranted owner ((operation slot).writeAddress rf))
    (arith : ArithmeticReady (operation slot) rf)
    (aligned : Sail.BitVec.access (nextPC (pc owner) slot rf) 0 = 0#1) :
    PublicEdge place owner s (afterNative place (pc owner) slot rf s) [localObservation slot s] [] := by
  intro ram live other original current transcript
  cases transcript
  have checked := entry.onPublicRAM ram original
  have frame := PublicView.frame kept ram live original current
  have regs : agrees {s with mem := live} rf := (show PublicView _ s {s with mem := live} from ⟨rfl, current⟩).known known
  have step := nativeStep checked frame slot ordinary scalar rf regs atPC load store arith aligned
  refine ⟨afterNative place (pc owner) slot rf {s with mem := live}, [], ?_, rfl, publicAfter entry slot rf live current load⟩
  have replay := step.replay
  rw [publicLocalObservation] at replay
  exact replay

end Discv5.ShellReceive.RISCV64.Linux
