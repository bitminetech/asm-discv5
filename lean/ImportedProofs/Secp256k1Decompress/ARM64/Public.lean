import ImportedProofs.Secp256k1Decompress.ARM64.PublishPath
import ImportedProofs.Secp256k1LiftX.ARM64.PublicReturn
import ImportedProofs.Secp256k1PointAffine.ARM64.Equal

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode restoreCode
  enteredState enter_code save_code_events restore_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters checkedFlow paired_flow
  address)
open Crypto.X25519.Mul.ARM64 (movz)
open Secp256k1LiftX.ARM64 (originalTag originalX)

structure WrapperPublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  source : s.readReg64 .x0 = t.readReg64 .x0
  destination : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t

theorem WrapperPublic.lift {s t : State} (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t) :
    Secp256k1LiftX.ARM64.WrapperPublic (liftState s) (liftState t) := by
  have left := hs.liftRegisters
  have right := ht.liftRegisters
  have sp : (liftState s).sp = (liftState t).sp := by rw [left.stack, right.stack, same.sp]
  refine ⟨?_, sp, left.output.trans (sp.trans right.output.symm), ?_, ?_, ?_, ?_⟩
  · rw [left.pc, right.pc, same.pc]
  · rw [left.input, right.input, same.source]
  · rw [left.lr, right.lr, same.pc]
  · exact BitVec.eq_of_toNat_eq (hs.liftTag.trans (same.tag.trans ht.liftTag.symm))
  · exact hs.liftCoordinate.trans (same.coordinate.trans ht.liftCoordinate.symm)

private def allocate : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 160 false
private def setupFlow : PublicFlow := fixedRegisters [] (setup.drop 1)
private theorem setup_split : setup = [allocate] ++ operations setupFlow := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem WrapperPublic.entry_events {s t : State} (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t) :
    decodedEvents entry s = decodedEvents entry t := by
  have gs := hs.saveAccess
  have gt := ht.saveAccess
  have es := enter_code _ _ gs.aligned gs.frameAligned gs.saved
  have et := enter_code _ _ gt.aligned gt.frameAligned gt.saved
  have ss := save_code_events _ _ gs.aligned gs.frameAligned gs.saved
  have st := save_code_events _ _ gt.aligned gt.frameAligned gt.saved
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc :=
    congrArg (fun p => p + 28#64) same.pc
  have sp : (enteredState s 96#64).sp = (enteredState t 96#64).sp :=
    congrArg (fun p => p - 96#64) same.sp
  have alloc := sp_immediate_observation_eq .SUB 160 false
    (enteredState s 96#64) (enteredState t 96#64) pc sp
  have transfer : PublicRegisters [] (execute allocate (enteredState s 96#64))
      (execute allocate (enteredState t 96#64)) :=
    ⟨congrArg InstructionObservation.nextPC alloc, congrArg InstructionObservation.nextSP alloc,
      fun _ held => (List.not_mem_nil held).elim⟩
  have running (u : State) (h : Entry u) :
      (runDecoded (operations setupFlow) (execute allocate (enteredState u 96#64))).status = .Running := by
    have grants := h.saveAccess
    rw [← enter_code _ _ grants.aligned grants.frameAligned grants.saved]
    change (runDecoded (operations setupFlow)
      (runDecoded [allocate] (runDecoded (saveCode 96#64) u))).status = .Running
    rw [← run_append, ← setup_split, ← run_append]
    exact (open_frame u h.saveAccess).live.trans h.live
  have tail := (paired_flow setupFlow transfer (fun h => by cases h)
    (by decide +kernel) (running s hs) (running t ht)).1
  change decodedEvents (operations setupFlow) (runDecoded [allocate] (enteredState s 96#64)) =
    decodedEvents (operations setupFlow) (runDecoded [allocate] (enteredState t 96#64)) at tail
  change decodedEvents (saveCode 96#64 ++ setup) s = decodedEvents (saveCode 96#64 ++ setup) t
  rw [decodedEvents_append _ _ s, decodedEvents_append _ _ t, es, et, ss, st, same.pc,
    same.sp, setup_split, decodedEvents_append _ _ (enteredState s 96#64),
    decodedEvents_append _ _ (enteredState t 96#64)]
  change _ ++ ([instructionObservation allocate (enteredState s 96#64)] ++ _) =
    _ ++ ([instructionObservation allocate (enteredState t 96#64)] ++ _)
  rw [show instructionObservation allocate (enteredState s 96#64) = _ from alloc, tail]
  rfl

theorem WrapperPublic.lift_entry_events {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) :
    decodedEvents entry s ++ [instructionObservation liftCall (runDecoded entry s)] =
      decodedEvents entry t ++ [instructionObservation liftCall (runDecoded entry t)] := by
  have a := open_frame s hs.saveAccess
  have b := open_frame t ht.saveAccess
  have pc : (runDecoded entry s).pc = (runDecoded entry t).pc := by rw [a.pc, b.pc, same.pc]
  have sp : (runDecoded entry s).sp = (runDecoded entry t).sp := by rw [a.stack, b.stack, same.sp]
  exact congrArg₂ List.append (same.entry_events hs ht)
    (congrArg List.singleton (call_observation_public 0xaa0#64 pc sp))

private def publishFlow : PublicFlow :=
  [(address .x15 .sp 96, [15#5, 20#5])] ++
    fixedRegisters [15#5, 20#5] ((loadCoordinate 96).drop 1) ++
    fixedRegisters [20#5] (storeCoordinate .x20) ++
    [(address .x15 .sp 128, [15#5, 20#5])] ++
    fixedRegisters [15#5, 20#5] ((loadCoordinate 128).drop 1) ++
    [(address .x15 .x20 32, [15#5, 20#5])] ++
    fixedRegisters [15#5, 20#5] (storeCoordinate .x15) ++
    [(movz .x0 0, [20#5])]

private theorem publishFlow_ops : operations publishFlow = publish := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem publication_events {s t : State} (same : PublicRegisters [20#5] s t)
    (gs : PublicationAccess s) (gt : PublicationAccess t)
    (ls : s.status = .Running) (lt : t.status = .Running) :
    decodedEvents publish s = decodedEvents publish t := by
  have readyL : (runDecoded (operations publishFlow) s).status = .Running := by
    rw [publishFlow_ops]
    exact (publication s gs).live.trans ls
  have readyR : (runDecoded (operations publishFlow) t).status = .Running := by
    rw [publishFlow_ops]
    exact (publication t gt).live.trans lt
  have events := (paired_flow publishFlow same (fun h => by cases h)
    (by decide +kernel) readyL readyR).1
  simpa only [publishFlow_ops] using events

end Discv5.Imported.Secp256k1Decompress.ARM64
