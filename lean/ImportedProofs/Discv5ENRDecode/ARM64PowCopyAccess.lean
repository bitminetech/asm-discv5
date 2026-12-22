import ImportedProofs.Discv5ENRDecode.ARM64FieldAccess
import Proofs.Secp256k1ModPow.ARMExecution

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.ModPow.ARM64
open Crypto.AES128CTR.ARM64 (instruction_register_frame)

private def copyTransfer : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16)]

private theorem copyAddresses (s : State) (dst src : Reg) (outOff inOff : BitVec 12)
    (different : dst ≠ .x13) :
    let t := runDecoded [address .x13 src inOff, address .x14 dst outOff] s
    t.readReg64 .x13 = s.readReg64 src + inOff.zeroExtend 64 ∧
    t.readReg64 .x14 = s.readReg64 dst + outOff.zeroExtend 64 := by
  have stay (w : BitVec 64) : (s.writeReg64 .x13 w).readReg64 dst = s.readReg64 dst := by
    cases dst with
    | sp => rfl
    | xzr => rfl
    | gpr r =>
      have ne : r ≠ 13#5 := fun h => different (congrArg Reg.gpr h)
      by_cases zero : r = 31#5
      · subst r; rfl
      · simp [Reg.x13, reg_write_gpr, zero, ne]
  let a := (s.writeReg64 .x13 (AddWithCarry64 (s.readReg64 src) (inOff.zeroExtend 64) false).1).advancePC
  let b := (a.writeReg64 .x14 (AddWithCarry64 (a.readReg64 dst) (outOff.zeroExtend 64) false).1).advancePC
  change b.readReg64 .x13 = _ ∧ b.readReg64 .x14 = _
  simp (config := {decide := true}) [b, a, addWithCarry64_add, stay, Reg.x13, Reg.x14]

private theorem transferAccess (s : State) :
    ((decodedEvents copyTransfer s).flatMap (fun e => (observationAccesses e).reads)) =
      (keccakFrameSpan 0 32).map (s.readReg64 .x13 + ·) ∧
    ((decodedEvents copyTransfer s).flatMap (fun e => (observationAccesses e).writes)) =
      (keccakFrameSpan 0 32).map (s.readReg64 .x14 + ·) := by
  let a := execInstWithSvc noSyscalls (copyTransfer[0]) s
  let b := execInstWithSvc noSyscalls (copyTransfer[1]) a
  let c := execInstWithSvc noSyscalls (copyTransfer[2]) b
  let keep : Nat → Bool := fun i => i == 13 || i == 14
  have a13 : a.readReg64 .x13 = s.readReg64 .x13 :=
    (instruction_register_frame keep s copyTransfer[0] (by decide +kernel)).regs 13#5 (by decide)
  have a14 : a.readReg64 .x14 = s.readReg64 .x14 :=
    (instruction_register_frame keep s copyTransfer[0] (by decide +kernel)).regs 14#5 (by decide)
  have b14 : b.readReg64 .x14 = s.readReg64 .x14 :=
    ((instruction_register_frame keep a copyTransfer[1] (by decide +kernel)).regs 14#5 (by decide)).trans a14
  have c14 : c.readReg64 .x14 = s.readReg64 .x14 :=
    ((instruction_register_frame keep b copyTransfer[2] (by decide +kernel)).regs 14#5 (by decide)).trans b14
  constructor
  · change (observationAccesses (instructionObservation copyTransfer[0] s)).reads ++
      ((observationAccesses (instructionObservation copyTransfer[1] a)).reads ++
        ((observationAccesses (instructionObservation copyTransfer[2] b)).reads ++
          ((observationAccesses (instructionObservation copyTransfer[3] c)).reads ++ []))) = _
    simp [copyTransfer, observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
      accessBytes, keccakFrameSpan, a13, List.map_map, BitVec.add_assoc]
    rfl
  · change (observationAccesses (instructionObservation copyTransfer[0] s)).writes ++
      ((observationAccesses (instructionObservation copyTransfer[1] a)).writes ++
        ((observationAccesses (instructionObservation copyTransfer[2] b)).writes ++
          ((observationAccesses (instructionObservation copyTransfer[3] c)).writes ++ []))) = _
    simp [copyTransfer, observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
      accessBytes, keccakFrameSpan, b14, c14, List.map_map, BitVec.add_assoc]
    rfl

theorem powCopyAccess (s : State) (dst src : Reg) (outOff inOff : BitVec 12) (different : dst ≠ .x13) :
    ((decodedEvents (copyWords dst src outOff inOff) s).flatMap (fun e => (observationAccesses e).reads)) =
      (keccakFrameSpan 0 32).map ((s.readReg64 src + inOff.zeroExtend 64) + ·) ∧
    ((decodedEvents (copyWords dst src outOff inOff) s).flatMap (fun e => (observationAccesses e).writes)) =
      (keccakFrameSpan 0 32).map ((s.readReg64 dst + outOff.zeroExtend 64) + ·) := by
  let head := [address .x13 src inOff, address .x14 dst outOff]
  have headRead : (decodedEvents head s).flatMap (fun e => (observationAccesses e).reads) = [] := rfl
  have headWrite : (decodedEvents head s).flatMap (fun e => (observationAccesses e).writes) = [] := rfl
  obtain ⟨source, target⟩ := copyAddresses s dst src outOff inOff different
  obtain ⟨read, write⟩ := transferAccess (runDecoded head s)
  change (decodedEvents (head ++ copyTransfer) s).flatMap _ = _ ∧
    (decodedEvents (head ++ copyTransfer) s).flatMap _ = _
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_append, List.flatMap_append, List.flatMap_append,
    headRead, headWrite, List.nil_append, List.nil_append, read, write, source, target]
  exact ⟨rfl, rfl⟩

theorem powCopyReady (s : State) (dst src : Reg) (outOff inOff : BitVec 12) (different : dst ≠ .x13)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : availableSpan paint known (s.readReg64 src + inOff.zeroExtend 64) 32) :
    ReplayReady paint known ((decodedEvents (copyWords dst src outOff inOff) s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents (copyWords dst src outOff inOff) s).map observationAccesses)
      (s.readReg64 dst + outOff.zeroExtend 64 + BitVec.ofNat 64 i) := by
  obtain ⟨reads, writes⟩ := powCopyAccess s dst src outOff inOff different
  constructor
  · apply keccakReadyWithReads
    intro e member a read marked
    have taken : a ∈ (decodedEvents (copyWords dst src outOff inOff) s).flatMap
        (fun e => (observationAccesses e).reads) := List.mem_flatMap.mpr ⟨e, member, read⟩
    rw [reads] at taken
    obtain ⟨_, point, rfl⟩ := List.mem_map.mp taken
    obtain ⟨i, bound, rfl⟩ := List.mem_map.mp point
    change paint (s.readReg64 src + inOff.zeroExtend 64 + (0#64 + BitVec.ofNat 64 i)) = true at marked
    change known (s.readReg64 src + inOff.zeroExtend 64 + (0#64 + BitVec.ofNat 64 i))
    rw [BitVec.zero_add] at marked ⊢
    exact source i (List.mem_range.mp bound) marked
  · intro i small
    apply replayWritten_iff.mpr
    have taken := List.mem_map_of_mem (f := (s.readReg64 dst + outOff.zeroExtend 64 + ·))
      (List.mem_map_of_mem (f := fun j => 0#64 + BitVec.ofNat 64 j) (List.mem_range.mpr small))
    change _ ∈ List.map _ (keccakFrameSpan 0 32) at taken
    dsimp only at taken
    rw [BitVec.zero_add, ← writes] at taken
    obtain ⟨e, member, wrote⟩ := List.mem_flatMap.mp taken
    exact .inr ⟨_, List.mem_map_of_mem member, wrote⟩

end Discv5.ENRDecode.ARM64
