import ImportedProofs.Secp256k1PublicKey.ARM64.Dispatch

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister writeWords_word)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (compareModulus limbs)
open Crypto.Kzg.FrFromDigest (digestWords)

structure Rejected (s t : State) : Prop where
  status : t.readReg64 .x0 = 4#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : t.mem = frameMem s 96
  live : t.status = .Running

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem rejected_result {base : BitVec 64} {s decision : State} (checked : Dispatched base s decision)
    (entry : DispatchMemory base s) : Rejected s (runDecoded closeFrame decision) := by
  have aligned : decision.spAligned = true := by
    change (decision.sp &&& 15#64 == 0#64) = true
    rw [checked.stack, entry.localAligned]
    rfl
  have saves : decision.sp + 288#64 = s.sp - 96#64 := by rw [checked.stack]; bv_omega
  have reads (i : Fin 12) : decision.mem.canRead
      (decision.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [checked.memory, saves]
    exact entry.saveReads i
  have closed := closed_frame decision aligned reads
  refine ⟨closed.code.trans checked.code, ?_, ?_, ?_, closed.memory.trans checked.memory,
    closed.live.trans checked.live⟩
  · rw [closed.pc, show decision.sp + 296#64 = decision.sp + 288#64 + 8#64 by simp [BitVec.add_assoc],
      saves, checked.memory]
    exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
  · rw [closed.stack, checked.stack, BitVec.sub_add_cancel]
  · intro i
    rw [closed.registers, saves, checked.memory]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem reject_replay {base : BitVec 64} (s : State) (entry : DispatchMemory base s)
    (start : s.pc = base) (active : s.status = .Running)
    (image : (program base).CodeLoaded s.mem)
    (invalid : ¬ validScalar (digestWords s.mem (s.readReg64 .x0)).value) :
    ∃ events t, LinkedExecution (images base) s events t ∧ events.length = 37 ∧ Rejected s t := by
  obtain ⟨initialEvents, decision, dispatch, count, checked⟩ := dispatch_replay s entry start active image
  let result := runDecoded closeFrame decision
  have decisionPC : decision.pc = base + 0x128#64 := by rw [checked.pc, if_neg invalid]
  have closeAligned : decision.spAligned = true := by
    change (decision.sp &&& 15#64 == 0#64) = true
    rw [checked.stack, entry.localAligned]
    rfl
  have saves : decision.sp + 288#64 = s.sp - 96#64 := by
    rw [checked.stack]
    bv_omega
  have closeReads (i : Fin 12) : decision.mem.canRead
      (decision.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [checked.memory, saves]
    exact entry.saveReads i
  have closed := closed_frame decision closeAligned closeReads
  have rclose := wrapper_fragment publish_code.2 decisionPC
    (by rw [checked.memory]; exact entry.codeKept) (closed.live.trans checked.live)
  refine ⟨_, result, dispatch.append rclose, ?_, rejected_result checked entry⟩
  simp only [List.length_append, count, decodedEvents_length]
  decide +kernel

end Discv5.Imported.Secp256k1PublicKey.ARM64
