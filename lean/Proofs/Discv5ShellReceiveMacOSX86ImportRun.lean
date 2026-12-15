import Proofs.Discv5ShellReceiveMacOSX86Lazy
import Proofs.Discv5ShellReceiveMacOSX86Peer
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump decode)
open Discv5.Action.X86_64 (Access)

def importedDisp (i : Image UInt8) : Val :=
  i.trampoline - (intelLinkBase + BitVec.ofNat 64 (i.callOffset + 5))

def importedCall (i : Image UInt8) : Instr :=
  ⟨if i.callOffset = 937 then .jmp (.rel (importedDisp i)) else .call (.rel (importedDisp i)), 5⟩

def importedIndex (i : Image UInt8) := linkedInstructionOffsets.idxOf i.callOffset

def importGeometry (i : Image UInt8) : Prop :=
  linkedInstructionOffsets[importedIndex i]? = some i.callOffset ∧
    importedIndex i < 197 ∧ (linkedSites[importedIndex i]?).map Prod.snd = some (importedCall i)

instance (i : Image UInt8) : Decidable (importGeometry i) := by
  unfold importGeometry
  infer_instance

set_option maxRecDepth 5000 in
private theorem import_geometry_check : intelImages.all (fun i => decide (importGeometry i)) = true :=
  by decide +kernel

theorem import_geometry (i : Image UInt8) (member : i ∈ intelImages) : importGeometry i :=
  of_decide_eq_true (List.all_eq_true.mp import_geometry_check i member)

def importSlot (i : Image UInt8) (member : i ∈ intelImages) : Slot :=
  ⟨importedIndex i, (import_geometry i member).2.1⟩

set_option maxRecDepth 5000 in
theorem import_instruction (i : Image UInt8) (member : i ∈ intelImages) :
    instruction (importSlot i member) = importedCall i ∧
      offset (importSlot i member) = i.callOffset := by
  obtain ⟨ofs, index, dec⟩ := import_geometry i member
  have nativeLen : importedIndex i < linkedSites.length := byte_geometry.2.1.symm ▸ index
  have codeLen : importedIndex i < linkedInstructionOffsets.length := by
    apply Classical.byContradiction
    intro outside
    have bound := Nat.le_of_not_gt outside
    rw [List.getElem?_eq_none bound] at ofs
    contradiction
  unfold instruction offset importSlot
  rw [getElem!_pos linkedSites _ nativeLen, getElem!_pos linkedInstructionOffsets _ codeLen]
  rw [List.getElem?_eq_getElem codeLen] at ofs
  rw [List.getElem?_eq_getElem nativeLen, Option.map_some] at dec
  exact ⟨Option.some.inj dec, Option.some.inj ofs⟩

theorem import_target (base : Val) (i : Image UInt8) :
    base + BitVec.ofNat 64 i.callOffset + 5#64 + importedDisp i = rebaseAddress base i.trampoline := by
  have start : base + BitVec.ofNat 64 i.callOffset =
      rebaseAddress base (intelLinkBase + BitVec.ofNat 64 i.callOffset) := by
    unfold rebaseAddress
    rw [BitVec.add_comm intelLinkBase _, BitVec.add_sub_cancel]
  unfold importedDisp
  rw [start, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact rebase_displacement base (intelLinkBase + BitVec.ofNat 64 i.callOffset) 5 i.trampoline

def importLink (base : Val) (i : Image UInt8) : Val :=
  base + BitVec.ofNat 64 i.callOffset + 5

theorem import_execution (base : Val) (i : Image UInt8) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 i.callOffset)
    (target : canonical (rebaseAddress base i.trampoline) = true) :
    step (importedCall i) s =
      if i.callOffset = 937 then s.setRip (rebaseAddress base i.trampoline)
      else ((s.push .q (importLink base i)).setRip (rebaseAddress base i.trampoline)) := by
  have destination : s.rip + 5#64 + importedDisp i = rebaseAddress base i.trampoline := by
    rw [pc, import_target]
  by_cases closing : i.callOffset = 937
  · simp only [importedCall, closing, if_true]
    simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false]
    change s.setRipChecked (s.rip + 5#64 + importedDisp i) = _
    rw [destination]
    simp [Cpu.setRipChecked, Cpu.setRip, target]
  · simp only [importedCall, closing, if_false]
    rw [Discv5.Bucket.X86_64.call_effect s (importedDisp i) live (destination ▸ target), destination, pc]
    rfl

def importCode (i : Image UInt8) : List (Val × List UInt8 × Instr) :=
  (i.trampoline, i.trampolineCode, ripJump (i.pointerSlot - (i.trampoline + 6))) ::
   if i.eager then [] else
   [(i.helper, i.helperCode.take 5, ⟨.push .q (.imm (BitVec.ofNat 64 i.bindIndex)), 5⟩),
   (i.helper + 5, i.helperCode.drop 5, ⟨.jmp (.rel (intelCommon - (i.helper + 10))), 5⟩),
   (intelCommon, intelCommonCode.take 7, ⟨.lea .q .r11
      {ripRel := true, disp := intelCookie - (intelCommon + 7)}, 7⟩),
   (intelCommon + 7, (intelCommonCode.drop 7).take 2, ⟨.push .q (.reg .r11), 2⟩),
   (intelCommon + 9, intelCommonCode.drop 9, ripJump (intelBinderSlot - (intelCommon + 15)))]

def importCodeValid (i : Image UInt8) : Prop :=
  (importCode i).all (fun (_, bytes, ins) =>
    decide (bytes.length = ins.len ∧ decode bytes = some ins)) = true

instance (i : Image UInt8) : Decidable (importCodeValid i) := by
  unfold importCodeValid
  infer_instance

set_option maxRecDepth 5000 in
private theorem import_code_check : intelImages.all (fun i => decide (importCodeValid i)) = true :=
  by decide +kernel

theorem import_decode {i : Image UInt8} (image : i ∈ intelImages)
    {address : Val} {bytes : List UInt8} {ins : Instr}
    (site : (address, bytes, ins) ∈ importCode i) :
    bytes.length = ins.len ∧ decode bytes = some ins :=
  of_decide_eq_true (List.all_eq_true.mp
    (of_decide_eq_true (List.all_eq_true.mp import_code_check i image) : importCodeValid i) _ site)

theorem fetch_at (s : Cpu) (bytes : List UInt8) (memory : loaded s.mem s.rip bytes) :
    fetch s bytes.length = bytes := by
  unfold fetch
  apply List.ext_getElem
  · simp
  · intro k left right
    simp only [List.getElem_map, List.getElem_range]
    rw [memory _ right, getElem!_pos bytes _ right]

/-- A user-space import instruction fetches the exact bytes from the mapped
node. Native binder and service transitions sit outside this relation. -/
inductive ImportedExec (base : Val) (i : Image UInt8) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : ImportedExec base i s [] s
  | step {s t : Cpu} {trace : List Access} {address : Val} {bytes : List UInt8} {ins : Instr}
      (site : (address, bytes, ins) ∈ importCode i)
      (live : s.ms = none) (pc : s.rip = rebaseAddress base address)
      (loaded : fetch s ins.len = bytes) (dec : decode bytes = some ins)
      (rest : ImportedExec base i (step ins s) trace t) :
      ImportedExec base i s (observe s ins :: trace) t

theorem import_retire {base : Val} {i : Image UInt8} (image : i ∈ intelImages)
    {s t : Cpu} {trace : List Access} {address : Val} {bytes : List UInt8} {ins : Instr}
    (site : (address, bytes, ins) ∈ importCode i)
    (live : s.ms = none) (pc : s.rip = rebaseAddress base address)
    (imageLoaded : loaded s.mem (rebaseAddress base address) bytes)
    (rest : ImportedExec base i (step ins s) trace t) :
    ImportedExec base i s (observe s ins :: trace) t := by
  obtain ⟨len, dec⟩ := import_decode image site
  apply ImportedExec.step site live pc _ dec rest
  rw [← len]
  exact fetch_at s bytes (pc.symm ▸ imageLoaded)

end Discv5.ShellReceive.MacOS.X86_64
