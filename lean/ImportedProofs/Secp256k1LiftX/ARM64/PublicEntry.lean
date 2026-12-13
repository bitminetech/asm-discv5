import ImportedProofs.Secp256k1LiftX.ARM64.PublicExit

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters PublicFlow operations checkedFlow paired_flow)

private def allocateLocal : Instr := .addSubImm .W64 .SUB .sp .sp 192 false
private def setupFlow : PublicFlow := fixedRegisters [] (setup.drop 1)
private theorem setup_ops : setup = [allocateLocal] ++ operations setupFlow := rfl

private theorem open_public {s t : State} (same : WrapperPublic s t)
    (hs : PrefixEntry s) (ht : PrefixEntry t) :
    decodedEvents (saveCode 96#64 ++ setup) s = decodedEvents (saveCode 96#64 ++ setup) t := by
  have gs := hs.stackWrites
  have gt := ht.stackWrites
  have enterS := enter_code _ _ gs.aligned gs.frameAligned gs.saved
  have enterT := enter_code _ _ gt.aligned gt.frameAligned gt.saved
  have frameS := save_code_events _ _ gs.aligned gs.frameAligned gs.saved
  have frameT := save_code_events _ _ gt.aligned gt.frameAligned gt.saved
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc :=
    congrArg (fun a => a + 28#64) same.pc
  have sp : (enteredState s 96#64).sp = (enteredState t 96#64).sp :=
    congrArg (fun a => a - 96#64) same.sp
  have alloc := sp_immediate_observation_eq .SUB 192 false
    (enteredState s 96#64) (enteredState t 96#64) pc sp
  have entries : PublicRegisters [] (execute allocateLocal (enteredState s 96#64))
      (execute allocateLocal (enteredState t 96#64)) :=
    ⟨congrArg InstructionObservation.nextPC alloc, congrArg InstructionObservation.nextSP alloc,
      fun _ hit => (List.not_mem_nil hit).elim⟩
  have ready (u : State) (h : PrefixEntry u) :
      (runDecoded (operations setupFlow) (execute allocateLocal (enteredState u 96#64))).status = .Running := by
    rw [← enter_code _ _ h.stackWrites.aligned h.stackWrites.frameAligned h.stackWrites.saved]
    change (runDecoded (operations setupFlow)
      (runDecoded [allocateLocal] (runDecoded (saveCode 96#64) u))).status = .Running
    rw [← run_append, ← setup_ops, ← run_append]
    exact (open_frame u h.stackWrites).running.trans h.live
  have tail := (paired_flow setupFlow entries (fun absurd => by cases absurd) (by decide +kernel)
    (ready s hs) (ready t ht)).1
  change decodedEvents (operations setupFlow) (runDecoded [allocateLocal] (enteredState s 96#64)) =
    decodedEvents (operations setupFlow) (runDecoded [allocateLocal] (enteredState t 96#64)) at tail
  rw [decodedEvents_append _ _ s, decodedEvents_append _ _ t, enterS, enterT, frameS, frameT, same.pc, same.sp,
    setup_ops, decodedEvents_append _ _ (enteredState s 96#64),
    decodedEvents_append _ _ (enteredState t 96#64)]
  change _ ++ ([instructionObservation allocateLocal (enteredState s 96#64)] ++ _) =
    _ ++ ([instructionObservation allocateLocal (enteredState t 96#64)] ++ _)
  rw [show instructionObservation allocateLocal (enteredState s 96#64) = _ from alloc, tail]
  rfl

private def tagFlow : PublicFlow := fixedRegisters [] (testTag.take 3)
private def tagBranch : Instr := .bCond .HI 0x180
private theorem test_ops : testTag = operations tagFlow ++ [tagBranch] := rfl

private theorem public_tag_test {s t : State} (same : WrapperPublic s t)
    (hs : PrefixEntry s) (ht : PrefixEntry t) :
    decodedEvents testTag (runDecoded (saveCode 96#64 ++ setup) s) =
      decodedEvents testTag (runDecoded (saveCode 96#64 ++ setup) t) := by
  let opened (u : State) := runDecoded (saveCode 96#64 ++ setup) u
  let examined (u : State) := runDecoded (operations tagFlow) (opened u)
  have fs := open_frame s hs.stackWrites
  have ft := open_frame t ht.stackWrites
  have entries : PublicRegisters [20#5] (opened s) (opened t) := by
    refine ⟨?_, ?_, ?_⟩
    · exact fs.pc.trans ((congrArg (fun p => p + 0x30#64) same.pc).trans ft.pc.symm)
    · exact fs.sp.trans ((congrArg (fun p => p - 288#64) same.sp).trans ft.sp.symm)
    · intro r only
      rcases List.mem_singleton.mp only with rfl
      exact fs.input.trans (same.pointAddress.trans ft.input.symm)
  have done (u : State) : execute tagBranch (examined u) = afterTag u := by
    change runDecoded [tagBranch] (runDecoded (operations tagFlow) (opened u)) = _
    rw [← run_append, ← test_ops, afterTag, tag_code, run_append]
    rfl
  have live (u : State) (h : PrefixEntry u) : (examined u).status = .Running := by
    have endLive := (tag_outcome u h).live
    rw [← done] at endLive
    change (if Arm64.ConditionHolds .HI (examined u).pstate then
      (examined u).setPC ((examined u).pc + 0x180#64)
      else (examined u).advancePC).status = .Running at endLive
    split at endLive <;> exact endLive
  obtain ⟨front, suffix⟩ := paired_flow tagFlow entries (fun absurd => by cases absurd)
    (by decide +kernel) (live s hs) (live t ht)
  have finalPC : (afterTag s).pc = (afterTag t).pc := by
    rw [(tag_outcome s hs).pc, (tag_outcome t ht).pc, same.pc]
    exact congrArg (fun b : BitVec 8 => t.pc + if b = 2#8 ∨ b = 3#8 then 0x40#64 else 0x1bc#64) same.tag
  have finalSP : (afterTag s).sp = (afterTag t).sp := by
    rw [(tag_outcome s hs).stack, (tag_outcome t ht).stack, same.sp]
  have branch : instructionObservation tagBranch (examined s) =
      instructionObservation tagBranch (examined t) := by
    change (⟨(examined s).pc, (execute tagBranch (examined s)).pc, (examined s).sp,
      (execute tagBranch (examined s)).sp, []⟩ : InstructionObservation) =
      ⟨(examined t).pc, (execute tagBranch (examined t)).pc, (examined t).sp,
      (execute tagBranch (examined t)).sp, []⟩
    rw [done, done, suffix.pc, suffix.stack, finalPC, finalSP]
  rw [test_ops, decodedEvents_append, decodedEvents_append]
  exact congrArg₂ List.append front (congrArg List.singleton branch)

theorem WrapperPublic.tag_events {s t : State} (same : WrapperPublic s t)
    (hs : PrefixEntry s) (ht : PrefixEntry t) :
    decodedEvents Block.tag.ops s = decodedEvents Block.tag.ops t := by
  rw [tag_code]
  change decodedEvents ((saveCode 96#64 ++ setup) ++ testTag) s =
    decodedEvents ((saveCode 96#64 ++ setup) ++ testTag) t
  rw [decodedEvents_append _ _ s, decodedEvents_append _ _ t, open_public same hs ht]
  exact congrArg (_ ++ ·) (public_tag_test same hs ht)

end Discv5.Imported.Secp256k1LiftX.ARM64
