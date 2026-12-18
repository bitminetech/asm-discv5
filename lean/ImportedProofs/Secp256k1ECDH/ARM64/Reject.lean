import ImportedProofs.Secp256k1ECDH.ARM64.SavedFrame

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PublicKey (validScalar)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def RejectedTrace (s out : State) (events : List InstructionObservation) : Prop :=
  ∃ u before, ValidationTrace s u before ∧ u.pc = s.pc + 0xec#64 ∧
    events = before ++ decodedEvents leave u ∧ ExitAccess u ∧ out = runDecoded leave u

theorem Entry.reject {s : State} (h : Entry s)
    (order : readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset) = orderLimbs)
    (bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ RejectedTrace s out events ∧
      events.length ≤ 120042 ∧ out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = (if (peerPoint s).isSome then 4#64 else 5#64) ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨t, events, replay, traced, cost⟩ := h.validated order
  obtain ⟨pc, live, sp, status⟩ := traced.rejected bad
  have memory := traced.frame
  obtain ⟨guard, saved⟩ := h.restoreSpills sp (fun p hp => memory p (h.liftAvoidsSaved p hp))
  have exit := exit_effect t guard
  have tail := exit_step pc (replay.keeps_code (h.code .wrapper)) live guard
  have bound : (events ++ decodedEvents leave t).length ≤ 120042 := by
    rw [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    change events.length + 8 ≤ 120042
    omega
  refine ⟨_, _, replay.append tail, ⟨t, events, traced, pc, rfl, guard, rfl⟩, bound, exit.pc.trans ?_,
    exit.live.trans live, exit.stack.trans ?_, exit.status.trans status,
    fun i => (exit.saved i).trans (saved i), ?_⟩
  · simpa only [BitVec.add_assoc] using saved 1
  · rw [sp, BitVec.sub_add_cancel]
  · intro p hp
    rw [exit.memory]
    exact (memory p (h.liftAvoidsOutsideStack p hp)).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) h.liftRegisters.memory).symm.trans
        (h.liftMemoryOutsideStack p hp))

end Discv5.Imported.Secp256k1ECDH.ARM64
