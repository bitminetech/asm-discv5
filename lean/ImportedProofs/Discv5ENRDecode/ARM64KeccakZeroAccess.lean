import ImportedProofs.Discv5ENRDecode.ARM64KeccakRoundAccess
import Proofs.Keccak256.ARM64Zeroing

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (Execution zeroPair zeroSingle zeroStateCode zeroTailCode)

private def zeroStores : Instr → Option (List (BitVec 64))
  | .stp .W64 .xzr .xzr (.Offset .sp off) =>
      some (keccakFrameSpan off 8 ++ keccakFrameSpan (off + 8#64) 8)
  | .str .X64 .xzr (.Offset .sp off) => some (keccakFrameSpan off 8)
  | _ => none

set_option linter.unusedSimpArgs false in
private theorem zeroInstruction {op : Instr} {stores : List (BitVec 64)}
    (identified : zeroStores op = some stores) (s : State) :
    (replayExec op s).sp = s.sp ∧
    (observationAccesses (instructionObservation op s)).reads = [] ∧
    (observationAccesses (instructionObservation op s)).writes = stores.map (s.sp + ·) := by
  cases op <;> try simp [zeroStores] at identified
  case stp w first second mode =>
    cases w <;> cases first <;> cases second <;> cases mode <;> try simp [zeroStores] at identified
    rename_i r off
    cases r <;> simp [zeroStores] at identified
    subst stores
    refine ⟨?_, rfl, ?_⟩
    · unfold replayExec execInstWithSvc execStp
      simp only [evalAddrMode]
      split <;> try rfl
      split <;> rfl
    · simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
        State.readReg64, keccakFrameSpan, accessBytes, List.map_append, List.map_map, BitVec.add_assoc]
      rfl
  case str z r mode =>
    cases z <;> cases r <;> cases mode <;> try simp [zeroStores] at identified
    rename_i r off
    cases r <;> simp [zeroStores] at identified
    subst stores
    refine ⟨?_, rfl, ?_⟩
    · unfold replayExec execInstWithSvc execStr
      simp only [evalAddrMode]
      split <;> try rfl
      split <;> rfl
    · simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
        State.readReg64, keccakFrameSpan, accessBytes, List.map_map, BitVec.add_assoc]

private theorem zeroPath {base : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation} (path : Execution base s code events out)
    (identified : code.all (fun op => (zeroStores op).isSome) = true) :
    out.sp = s.sp ∧
    (∀ event ∈ events, (observationAccesses event).reads = []) ∧
    (events.flatMap fun event => (observationAccesses event).writes) =
      (code.flatMap fun op => (zeroStores op).getD []).map (s.sp + ·) := by
  induction path with
  | nil => exact ⟨rfl, by simp, rfl⟩
  | @step cpu final op rest trace running fetched tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at identified
      cases marked : zeroStores op with
      | none => simp [marked] at identified
      | some offsets =>
          obtain ⟨stack, loads, stores⟩ := zeroInstruction marked cpu
          change (execInstWithSvc noSyscalls op cpu).sp = cpu.sp at stack
          obtain ⟨afterStack, afterLoads, afterStores⟩ := ih identified.2
          refine ⟨afterStack.trans stack, ?_, ?_⟩
          · intro event member
            rcases List.mem_cons.mp member with rfl | later
            · exact loads
            · exact afterLoads event later
          · simp only [List.flatMap_cons, stores, afterStores, stack, marked, Option.getD_some,
              List.map_append]

private theorem stateZeroChecked :
    zeroStateCode.all (fun op => (zeroStores op).isSome) = true ∧
    (zeroStateCode.flatMap fun op => (zeroStores op).getD []) = keccakFrameSpan 0 200 := by
  decide +kernel

private theorem tailZeroChecked :
    zeroTailCode.all (fun op => (zeroStores op).isSome) = true ∧
    (zeroTailCode.flatMap fun op => (zeroStores op).getD []) = keccakFrameSpan 200 136 := by
  decide +kernel

/-- The actual zeroing runs publish the lane bytes and padded tail bytes,
respectively, without observing the prior contents of the frame. -/
theorem keccakZeroAccess {base : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation} {off : BitVec 64} {length : Nat}
    (path : Execution base s code events out)
    (phase : (code = zeroStateCode ∧ off = 0 ∧ length = 200) ∨
      (code = zeroTailCode ∧ off = 200 ∧ length = 136)) :
    out.sp = s.sp ∧
    (∀ event ∈ events, (observationAccesses event).reads = []) ∧
    (events.flatMap fun event => (observationAccesses event).writes) =
      (keccakFrameSpan off length).map (s.sp + ·) := by
  have checked : code.all (fun op => (zeroStores op).isSome) = true ∧
      (code.flatMap fun op => (zeroStores op).getD []) = keccakFrameSpan off length := by
    rcases phase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stateZeroChecked
    · exact tailZeroChecked
  obtain ⟨stack, reads, writes⟩ := zeroPath path checked.1
  exact ⟨stack, reads, writes.trans (congrArg (List.map (s.sp + ·)) checked.2)⟩

end Discv5.ENRDecode.ARM64
