import ImportedProofs.Secp256k1ECDH.ARM64.PublicValidation

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restore_code_events)

open Crypto.P256.ModPow.ARM64 (address)
open Secp256k1PublicKey.ARM64 (publish)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1PointAdd.ARM64 (publicWalk)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def pop := address .sp .sp 288
private theorem pop_state (u : State) : execute pop u = popped u := pop_effect u

theorem leave_public {s t : State} (location : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : ExitAccess s) (gt : ExitAccess t)
    (link : (runDecoded leave s).pc = (runDecoded leave t).pc) :
    decodedEvents leave s = decodedEvents leave t := by
  let after (u : State) := execute pop u
  have observation : instructionObservation pop s = instructionObservation pop t :=
    sp_immediate_observation_eq .ADD 288 false s t location stack
  have sp (u : State) : (after u).sp = u.sp + 288#64 := by
    unfold after
    rw [pop_state]; rfl
  have memory (u : State) : (after u).mem = u.mem := by
    unfold after
    rw [pop_state]; rfl
  have pc : (after s).pc = (after t).pc := by
    unfold after
    rw [pop_state, pop_state]; exact congrArg (· + 4#64) location
  have sameSP : (after s).sp = (after t).sp := by rw [sp, sp, stack]
  have ready (u : State) (g : ExitAccess u) :
      (after u).spAligned = true ∧
        ∀ i : Fin 12, (after u).mem.canRead ((after u).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    constructor
    · change ((after u).sp &&& 15#64 == 0#64) = true
      rw [sp, g.aligned]
      rfl
    · intro i
      rw [memory, sp]
      exact g.readable i
  have savedLink : (after s).mem.read64 ((after s).sp + 8#64) =
      (after t).mem.read64 ((after t).sp + 8#64) := by
    rw [memory, memory, sp, sp, BitVec.add_assoc, BitVec.add_assoc]
    exact (exit_effect s gs).pc.symm.trans (link.trans (exit_effect t gt).pc)
  have restore : decodedEvents (restoreCode 96#64) (after s) =
      decodedEvents (restoreCode 96#64) (after t) := by
    rw [restore_code_events _ _ (ready s gs).1 (ready s gs).2,
      restore_code_events _ _ (ready t gt).1 (ready t gt).2, savedLink, pc, sameSP]
  rw [leave, decodedEvents_append, decodedEvents_append]
  change [instructionObservation pop s] ++ decodedEvents (restoreCode 96#64) (after s) =
    [instructionObservation pop t] ++ decodedEvents (restoreCode 96#64) (after t)
  exact congrArg₂ List.append (congrArg List.singleton observation) restore

private def publishLedger : List (List (BitVec 5)) :=
  List.replicate 4 [20] ++ List.replicate 3 [15, 20] ++ List.replicate 7 [15] ++ [[]]

theorem finish_public {base : BitVec 64} {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (dst : s.readReg64 .x20 = t.readReg64 .x20) (addr : s.pc = base + 0xb0#64)
    (a : (program base).CodeLoaded s.mem) (b : (program base).CodeLoaded t.mem)
    (ls : (runDecoded publish s).status = .Running) (lt : (runDecoded publish t).status = .Running)
    (gs : ExitAccess (runDecoded publish s)) (gt : ExitAccess (runDecoded publish t))
    (link : (runDecoded leave (runDecoded publish s)).pc =
      (runDecoded leave (runDecoded publish t)).pc) :
    decodedEvents publish s = decodedEvents publish t ∧
      decodedEvents leave (runDecoded publish s) = decodedEvents leave (runDecoded publish t) := by
  have same : PublicRegisters [20] s t := by
    refine ⟨pc, sp, ?_⟩
    intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact dst
  have checked : publicWalk [20] publish publishLedger = true := by decide +kernel
  obtain ⟨events, pair⟩ := public_fragment publish_code.1 checked same addr a b ls lt
  exact ⟨events, leave_public pair.pc pair.stack gs gt link⟩

end Discv5.Imported.Secp256k1ECDH.ARM64
