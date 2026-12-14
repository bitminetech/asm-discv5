import ImportedProofs.Discv5ENRDecode.ARM64DecompressLiftAccess
import ImportedProofs.Secp256k1PointAffine.ARM64.ScheduledReplay

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events enter_code
  enteredState frameEnterEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.AES128CTR.ARM64 (instruction_register_frame)
open Discv5.Imported.Secp256k1PointAffine.ARM64

private def affineOneCode : List Instr :=
  [address .x13 .sp 32, movz .x9 1,
   .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16)]

private theorem affineOneWrites (s : State) :
    (decodedEvents affineOneCode s).flatMap (fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map ((s.sp + 32#64) + ·) := by
  let a := execInstWithSvc noSyscalls affineOneCode[0] s
  let b := execInstWithSvc noSyscalls affineOneCode[1] a
  let c := execInstWithSvc noSyscalls affineOneCode[2] b
  have pointer : a.readReg64 .x13 = s.sp + 32#64 := by
    change (s.writeReg64 .x13 (AddWithCarry64 s.sp 32 false).1).advancePC.readReg64 .x13 = _
    rw [addWithCarry64_add]
    rfl
  let keep : Nat → Bool := fun i => i == 13
  have bptr : b.readReg64 .x13 = s.sp + 32#64 :=
    ((instruction_register_frame keep a affineOneCode[1] (by decide +kernel)).regs 13#5 (by decide)).trans pointer
  have cptr : c.readReg64 .x13 = s.sp + 32#64 :=
    ((instruction_register_frame keep b affineOneCode[2] (by decide +kernel)).regs 13#5 (by decide)).trans bptr
  change (observationAccesses (instructionObservation affineOneCode[2] b)).writes ++
    ((observationAccesses (instructionObservation affineOneCode[3] c)).writes ++ []) = _
  simp [affineOneCode, observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
    accessBytes, keccakFrameSpan, bptr, cptr, BitVec.add_assoc, List.map_map]
  rfl

theorem affineEntrySaves {s : State} (grants : EntryGrants s) :
    ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ decodedEvents entry s := by
  intro e member
  rw [show entry = saveCode 96#64 ++ setup from rfl, decodedEvents_append,
    save_code_events _ _ grants.aligned grants.frameAligned grants.saved]
  exact List.mem_append_left _ member

theorem affineEntryReady (s : State) (grants : EntryGrants s) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) :
    ReplayReady paint known ((decodedEvents entry s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents entry s).map observationAccesses)
      (oneAddress s + BitVec.ofNat 64 i) := by
  let head := saveCode 96#64 ++ setup.take 4
  let middle := runDecoded head s
  have position : middle.sp = localStack s := by
    change (runDecoded (saveCode 96#64 ++ setup.take 4) s).sp = _
    rw [run_append, enter_code s 96#64 grants.aligned grants.frameAligned grants.saved]
    change (AddWithCarry64 (s.sp - 96#64) (~~~(64#64)) true).1 = _
    rw [addWithCarry64_sub, BitVec.sub_sub]
    rfl
  have headReads : ∀ e ∈ decodedEvents head s, (observationAccesses e).reads = [] := by
    intro e member
    change e ∈ decodedEvents (saveCode 96#64 ++ setup.take 4) s at member
    rw [decodedEvents_append, save_code_events _ _ grants.aligned grants.frameAligned grants.saved,
      List.mem_append] at member
    exact member.elim (armFrameEnterNoReads _ _ _ e)
      (wrapperNoRead_events (ops := setup.take 4) (by decide +kernel) _ e)
  let tail := setup.drop 8
  have code : entry = (head ++ affineOneCode) ++ tail := rfl
  have trace : decodedEvents entry s = (decodedEvents head s ++ decodedEvents affineOneCode middle) ++
      decodedEvents tail (runDecoded affineOneCode middle) := by
    rw [code, decodedEvents_append, decodedEvents_append, run_append]
    rfl
  constructor
  · apply keccakReadyNoReads
    intro e member
    rw [trace, List.mem_append, List.mem_append] at member
    rcases member with (earlier | one) | later
    · exact headReads e earlier
    · exact wrapperNoRead_events (ops := affineOneCode) (by decide +kernel) _ e one
    · exact wrapperNoRead_events (ops := tail) (by decide +kernel) _ e later
  · intro i small
    have wrote : oneAddress s + BitVec.ofNat 64 i ∈
        (decodedEvents affineOneCode middle).flatMap (fun e => (observationAccesses e).writes) := by
      rw [affineOneWrites, position]
      exact List.mem_map.mpr ⟨0#64 + BitVec.ofNat 64 i,
        List.mem_map_of_mem (List.mem_range.mpr small), by rw [BitVec.zero_add]; rfl⟩
    obtain ⟨event, member, writes⟩ := List.mem_flatMap.mp wrote
    apply replayWritten_iff.mpr
    refine .inr ⟨_, List.mem_map_of_mem ?_, writes⟩
    rw [trace]
    exact List.mem_append_left _ (List.mem_append_right _ member)

theorem affineProductReady (site : ProductSite) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (left : availableSpan paint known (site.arguments s).2.1 32)
    (right : availableSpan paint known (site.arguments s).2.2 32)
    (table : availableSpan paint known (s.readReg64 .x28) 40) :
    ReplayReady paint known ((productEvents site s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((productEvents site s).map observationAccesses)
      ((site.arguments s).1 + BitVec.ofNat 64 i) := by
  let head := decodedEvents site.prepare s ++ [instructionObservation site.call (site.prepared s)]
  let entered := site.callee s
  have regs := site.inputs s
  have leaf := fieldLeafReady .mul entered paint (replayWritten known (head.map observationAccesses)) (by
    intro r i pos arg small marked
    have hn : r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 := by omega
    rcases hn with h | h | h
    · obtain rfl : r = 1#5 := BitVec.eq_of_toNat_eq h
      change paint ((site.callee s).readReg64 .x1 + BitVec.ofNat 64 i) = true at marked
      change replayWritten known _ ((site.callee s).readReg64 .x1 + BitVec.ofNat 64 i)
      rw [regs.left] at marked ⊢
      exact availableSpan_after left _ i small marked
    · obtain rfl : r = 2#5 := BitVec.eq_of_toNat_eq h
      change paint ((site.callee s).readReg64 .x2 + BitVec.ofNat 64 i) = true at marked
      change replayWritten known _ ((site.callee s).readReg64 .x2 + BitVec.ofNat 64 i)
      rw [regs.right] at marked ⊢
      exact availableSpan_after right _ i small marked
    · obtain rfl : r = 3#5 := BitVec.eq_of_toNat_eq h
      change paint ((site.callee s).readReg64 .x3 + BitVec.ofNat 64 i) = true at marked
      change replayWritten known _ ((site.callee s).readReg64 .x3 + BitVec.ofNat 64 i)
      rw [regs.modulus] at marked ⊢
      exact availableSpan_after table _ i small marked)
  change ReplayReady paint known ((head ++ decodedEvents Crypto.P256.ModMul.ARM64.code entered).map observationAccesses) ∧ _
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨keccakReadyNoReads ?_, leaf.1⟩
    intro e member
    rcases List.mem_append.mp member with setup | call
    · exact wrapperNoRead_events (ops := site.prepare) (by cases site <;> decide +kernel) _ e setup
    · obtain rfl := List.mem_singleton.mp call
      exact wrapperNoRead_instruction (op := site.call) (by cases site <;> decide +kernel) _
  · intro i small
    change replayWritten known ((head ++ decodedEvents Crypto.P256.ModMul.ARM64.code entered).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact regs.destination ▸ leaf.2 i small

end Discv5.ENRDecode.ARM64
