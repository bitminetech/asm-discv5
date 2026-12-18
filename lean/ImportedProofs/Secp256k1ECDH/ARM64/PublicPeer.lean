import ImportedProofs.Secp256k1ECDH.ARM64.PublicLift

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters PublicFlow operations checkedFlow paired_flow)

open Crypto.AES128CTR.ARM64 (call_observation_public)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private def allocateLocal : Instr := .addSubImm .W64 .SUB .sp .sp 288 false
private def setupFlow : PublicFlow := fixedRegisters [] (setup.drop 1)
private theorem setup_ops : setup = [allocateLocal] ++ operations setupFlow := rfl

private theorem open_public {s t : State} (same : PublicInputs s t)
    (hs : Entry s) (ht : Entry t) :
    decodedEvents (saveCode 96#64 ++ setup) s = decodedEvents (saveCode 96#64 ++ setup) t := by
  have gs := hs.saveAccess
  have gt := ht.saveAccess
  have enterS := enter_code _ _ gs.aligned gs.frameAligned gs.saved
  have enterT := enter_code _ _ gt.aligned gt.frameAligned gt.saved
  have frameS := save_code_events _ _ gs.aligned gs.frameAligned gs.saved
  have frameT := save_code_events _ _ gt.aligned gt.frameAligned gt.saved
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc :=
    congrArg (fun a => a + 28#64) same.pc
  have sp : (enteredState s 96#64).sp = (enteredState t 96#64).sp :=
    congrArg (fun a => a - 96#64) same.stack
  have alloc := sp_immediate_observation_eq .SUB 288 false
    (enteredState s 96#64) (enteredState t 96#64) pc sp
  have entries : PublicRegisters [] (execute allocateLocal (enteredState s 96#64))
      (execute allocateLocal (enteredState t 96#64)) :=
    ⟨congrArg InstructionObservation.nextPC alloc, congrArg InstructionObservation.nextSP alloc,
      fun _ hit => (List.not_mem_nil hit).elim⟩
  have ready (u : State) (h : Entry u) :
      (runDecoded (operations setupFlow) (execute allocateLocal (enteredState u 96#64))).status = .Running := by
    rw [← enter_code _ _ h.saveAccess.aligned h.saveAccess.frameAligned h.saveAccess.saved]
    change (runDecoded (operations setupFlow)
      (runDecoded [allocateLocal] (runDecoded (saveCode 96#64) u))).status = .Running
    rw [← run_append, ← setup_ops, ← run_append]
    exact (open_frame u h.saveAccess.aligned h.saveAccess.frameAligned h.saveAccess.saved).live.trans h.live
  have tail := (paired_flow setupFlow entries (fun absurd => by cases absurd) (by decide +kernel)
    (ready s hs) (ready t ht)).1
  change decodedEvents (operations setupFlow) (runDecoded [allocateLocal] (enteredState s 96#64)) =
    decodedEvents (operations setupFlow) (runDecoded [allocateLocal] (enteredState t 96#64)) at tail
  rw [decodedEvents_append _ _ s, decodedEvents_append _ _ t, enterS, enterT, frameS, frameT, same.pc, same.stack,
    setup_ops, decodedEvents_append _ _ (enteredState s 96#64),
    decodedEvents_append _ _ (enteredState t 96#64)]
  change _ ++ ([instructionObservation allocateLocal (enteredState s 96#64)] ++ _) =
    _ ++ ([instructionObservation allocateLocal (enteredState t 96#64)] ++ _)
  rw [show instructionObservation allocateLocal (enteredState s 96#64) = _ from alloc, tail]
  rfl

theorem PublicInputs.prefix_eq {s t : State} (p : PublicInputs s t)
    (l : Entry s) (r : Entry t) : liftPrefix s = liftPrefix t := by
  have a := open_frame s l.saveAccess.aligned l.saveAccess.frameAligned l.saveAccess.saved
  have b := open_frame t r.saveAccess.aligned r.saveAccess.frameAligned r.saveAccess.saved
  have pc : (liftSite s).pc = (liftSite t).pc := a.pc.trans ((congrArg (· + 52#64) p.pc).trans b.pc.symm)
  have sp : (liftSite s).sp = (liftSite t).sp :=
    a.stack.trans ((congrArg (· - 384#64) p.stack).trans b.stack.symm)
  have jump : instructionObservation liftBranch (liftSite s) =
      instructionObservation liftBranch (liftSite t) := call_observation_public _ pc sp
  rw [liftPrefix, liftPrefix, jump]
  exact congrArg (· ++ _) (open_public p l r)

private theorem gate_public {s t : State} (pc : s.pc = t.pc)
    (next : (execute rejectGate s).pc = (execute rejectGate t).pc)
    (sp : (execute rejectGate s).sp = (execute rejectGate t).sp) :
    instructionObservation rejectGate s = instructionObservation rejectGate t := by
  have keep (u : State) : (execute rejectGate u).sp = u.sp := by rw [reject_step]; split <;> rfl
  change InstructionObservation.mk s.pc (execute rejectGate s).pc s.sp (execute rejectGate s).sp _ =
    InstructionObservation.mk t.pc (execute rejectGate t).pc t.sp (execute rejectGate t).sp _
  rw [rejectGate_pure.noAccess, rejectGate_pure.noAccess, pc, next, sp,
    (keep s).symm.trans (sp.trans (keep t))]

theorem PeerTrace.public {s t u v : State} {left right : List InstructionObservation}
    (ls : PeerTrace s u left) (lt : PeerTrace t v right)
    (a : PeerReady s u) (b : PeerReady t v)
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t) :
    left = right := by
  obtain ⟨l, _, retS, _, _, childS, formS, rfl⟩ := ls
  obtain ⟨r, _, retT, _, _, childT, formT, rfl⟩ := lt
  have initial := p.prefix_eq hs.entry ht.entry
  have pair := p.lift hs ht initial childS childT retS retT
  have pc : l.pc = r.pc := by rw [retS, retT, p.pc]
  rw [formS, formT, pair, gate_public pc (by rw [a.pc, b.pc, p.peer, p.pc])
    (by rw [a.stack, b.stack, p.stack])]

end Discv5.Imported.Secp256k1ECDH.ARM64
