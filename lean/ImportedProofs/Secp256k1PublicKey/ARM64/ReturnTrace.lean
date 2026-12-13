import ImportedProofs.Secp256k1PublicKey.ARM64.DispatchTrace
import ImportedProofs.Secp256k1PublicKey.ARM64.Rejection

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem frameReturnEvents restoreCode restore_code_events
  writeWords_word decodedEvents_length)
open Crypto.Poly1305.ARM64 (releaseLocals)
open Crypto.Kzg.FrFromDigest (digestWords)

def closingEvents (pc sp link : BitVec 64) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp + 288#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (sp + 288#64) 96 link

private theorem raised_alignment (s : State) (initial : s.spAligned = true) : (raised s).spAligned = true := by
  have a : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp initial
  change (s.sp + 288#64 &&& 15#64) == 0#64
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  have h := congrArg BitVec.toNat a
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h ⊢
  rw [BitVec.toNat_add]
  simp only [BitVec.reduceToNat] at h ⊢
  omega

theorem close_trace (s : State) (aligned : s.spAligned = true)
    (reads : ∀ i : Fin 12, s.mem.canRead
      (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents closeFrame s = closingEvents s.pc s.sp (s.mem.read64 (s.sp + 296#64)) := by
  change instructionObservation (.addSubImm .W64 .ADD .sp .sp 288 false) s ::
      decodedEvents (restoreCode 96) (runDecoded [.addSubImm .W64 .ADD .sp .sp 288 false] s) = _
  rw [raise_frame, restore_code_events (raised s) 96 (raised_alignment s aligned) reads]
  have next : instructionObservation (.addSubImm .W64 .ADD .sp .sp 288 false) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 288#64, []⟩ := by
    have h := raise_frame s
    change (⟨s.pc, (runDecoded [.addSubImm .W64 .ADD .sp .sp 288 false] s).pc,
      s.sp, (runDecoded [.addSubImm .W64 .ADD .sp .sp 288 false] s).sp, []⟩ : InstructionObservation) = _
    rw [h]
    rfl
  rw [next]
  change (⟨s.pc, s.pc + 4#64, s.sp, s.sp + 288#64, []⟩ : InstructionObservation) ::
      frameReturnEvents (s.pc + 4#64) (s.sp + 288#64) 96 (s.mem.read64 (s.sp + 288#64 + 8#64)) = _
  simp only [closingEvents, BitVec.add_assoc, BitVec.reduceAdd]

theorem rejection_public {base : BitVec 64} {s t : State} (same : DispatchPublic s t)
    (links : s.readReg64 .lr = t.readReg64 .lr) (pc : s.pc = base)
    (grantS : DispatchMemory base s) (grantT : DispatchMemory base t)
    (imageS : (program base).CodeLoaded s.mem) (imageT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (invalid : ¬ validScalar (digestWords s.mem (s.readReg64 .x0)).value) :
    ∃ events outS outT,
      Crypto.ARM64.Linked.LinkedExecution (images base) s events outS ∧
      Crypto.ARM64.Linked.LinkedExecution (images base) t events outT ∧
      events.length = 37 ∧ Rejected s outS ∧ Rejected t outT := by
  have invT := fun h => invalid (same.branch.mpr h)
  have pcT := same.regs.pc.symm.trans pc
  have rest {u v : State} (d : Dispatched base u v) (grants : DispatchMemory base u)
      (bad : ¬ validScalar (digestWords u.mem (u.readReg64 .x0)).value) :
      let events := closingEvents (base + 0x128#64) (u.sp - 384#64) (u.readReg64 .lr)
      Crypto.ARM64.Linked.LinkedExecution (images base) v events (runDecoded closeFrame v) ∧
        events.length = 8 := by
    have atClose : v.pc = base + 0x128#64 := by rw [d.pc, if_neg bad]
    have aligned : v.spAligned = true := by
      change (v.sp &&& 15#64 == 0#64) = true
      rw [d.stack, grants.localAligned]
      rfl
    have stack : v.sp + 288#64 = u.sp - 96#64 := by rw [d.stack]; bv_omega
    have reads (i : Fin 12) : v.mem.canRead (v.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [d.memory, stack]
      exact grants.saveReads i
    have closed := closed_frame v aligned reads
    have run := wrapper_fragment publish_code.2 atClose
      (by rw [d.memory]; exact grants.codeKept) (closed.live.trans d.live)
    have link : v.mem.read64 (v.sp + 296#64) = u.readReg64 .lr := by
      rw [show v.sp + 296#64 = v.sp + 288#64 + 8#64 by simp [BitVec.add_assoc], stack, d.memory]
      exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
    have exactEvents := close_trace v aligned reads
    rw [atClose, link, d.stack] at exactEvents
    rw [← exactEvents]
    refine ⟨run, ?_⟩
    rw [decodedEvents_length]
    decide +kernel
  obtain ⟨ds, firstS, countS, checkedS, hS⟩ := dispatch_replay_trace s grantS pc liveS imageS
  obtain ⟨dt, firstT, _, checkedT, hT⟩ := dispatch_replay_trace t grantT pcT liveT imageT
  obtain ⟨closeS, closeCount⟩ := rest checkedS grantS invalid
  obtain ⟨closeT, _⟩ := rest checkedT grantT invT
  have sameEvents := dispatch_trace_public same pc grantS grantT imageS imageT liveS liveT
  rw [← sameEvents] at firstT
  rw [← same.regs.stack, ← links] at closeT
  refine ⟨_, _, _, firstS.append closeS, firstT.append closeT, ?_, ?_, ?_⟩
  · rw [List.length_append, countS, closeCount]
  · exact rejected_result checkedS grantS
  · exact rejected_result checkedT grantT

end Discv5.Imported.Secp256k1PublicKey.ARM64
