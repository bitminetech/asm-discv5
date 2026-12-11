import ImportedProofs.Discv5MessageDecrypt.ARM64.Prelude
import ImportedProofs.Discv5MessageDecrypt.ARM64.Platform
import ImportedProofs.Discv5MessageDecrypt.ARM64.ControlFlow
import ImportedProofs.Discv5MessageDecrypt.ARM64.GuardDomain

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word savedRegister)
open Crypto.AES128CTR.ARM64 (ctrFrameLeaveEvents)
open Crypto.AES128CTR.ARM64 (caller_restores decoded_register_frame)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

/-- The decoded-packet short exit executes no child call and only the
setup's writes to the private saved-register area. -/
theorem short_native {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    {packet clear header} (decoded : DecodedPrefix packet clear header)
    (short : (sealed packet header).size < 17)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writeFrame : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readFrame : ∀ i : Fin 12, (frameMem s 96#64).canRead
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (rdHeader : (frameMem s 96#64).canRead (headerCountAddress s) 8 = true)
    (rdPacket : (frameMem s 96#64).canRead (packetCountAddress s) 8 = true)
    (packetCount : ((frameMem s 96#64).read64 (packetCountAddress s)).toNat = packet.size)
    (headerCount : ((frameMem s 96#64).read64 (headerCountAddress s)).toNat = header.associated.size) :
    ∃ out events, LinkedExecution (imageAt base copy gcm calls) s events out ∧
      events.length ≤ 30 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x0 = 7#64 ∧ out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      RegisterFrame platformReserved s out ∧
      events = preludeTrace s ++ ctrFrameLeaveEvents (base + 168#64) (privateStack s)
        (s.readReg64 .lr) 1312#12 := by
  let guard := startGuard s
  have setup := setup_effect s aligned frameAligned writeFrame rdHeader rdPacket
  have setupLive : (runDecoded setupInstructions s).status = .Running := by
    rw [setup]
    exact live
  have enteredRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (setup_checked calls) (by simpa using pc) loaded setupLive
  rw [setup] at enteredRun
  have guardLive : guard.status = .Running := live
  have guardPC : guard.pc = base + 60#64 := by
    change s.pc + 60#64 = _
    rw [pc]
  have countPacket : (guard.readReg64 .x24).toNat = packet.size := by
    change ((frameMem s 96#64).read64 (packetCountAddress s)).toNat = _
    exact packetCount
  have countHeader : (guard.readReg64 .x23).toNat = header.associated.size := by
    change ((frameMem s 96#64).read64 (headerCountAddress s)).toNat = _
    exact headerCount
  obtain ⟨checked, checkedRun, checkCount, checkedTrace⟩ := guard_observed (copy := copy) (gcm := gcm) guardPC
    (enteredRun.keeps_code loaded) guardLive
  let ready := executeGuard guard
  have leavePC : ready.pc = base + 168#64 := by
    have branch := (guard_uses_decoded_sealed_count decoded guard countPacket countHeader).2.2
    rw [if_pos short, guardPC] at branch
    rw [branch]
    bv_omega
  have guardFacts := executeGuard_result guard
  have readyMemory : ready.mem = frameMem s 96#64 := guardFacts.2.2.2.2
  have readySP : ready.sp = (s.sp - 96#64) - 1312#64 := by
    have equal : guard.sp = (s.sp - 96#64) - 1312#64 := by
      change s.sp - 1408#64 = _
      bv_omega
    exact guardFacts.2.2.1.trans equal
  have readyLive : ready.status = s.status := guardFacts.2.2.2.1
  have saved (i : Fin 12) :
      ready.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) := by
    rw [readyMemory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result := caller_restores s ready 1312#12 frameAligned
    (fun i => by rw [readyMemory]; exact readFrame i) saved readySP readyLive
  change let out := runDecoded leaveInstructions ready
    out.pc = _ ∧ out.sp = _ ∧ out.status = _ ∧ out.mem = _ ∧ _ at result
  have leftRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (leave_checked calls) leavePC (checkedRun.keeps_code (enteredRun.keeps_code loaded))
    (result.2.2.1.trans live)
  have readyResult : ready.readReg64 .x0 = 7#64 :=
    ((guard_keeps_registers guard).regs 0#5 (by decide)).trans rfl
  have statusPreserved := (decoded_register_frame (fun n => n == 0) leaveInstructions ready
    (by decide +kernel)).regs 0#5 (by decide)
  have setupFrame := platform_setup s
  rw [setup] at setupFrame
  have popStack : ready.sp + 1312#64 = s.sp - 96#64 := by rw [readySP]; bv_omega
  have leaveTrace := leave_trace ready (s.readReg64 .lr) (by rwa [popStack])
    (fun i => by rw [popStack, readyMemory]; exact readFrame i)
    (by rw [popStack]; exact saved ⟨1, by decide⟩)
  refine ⟨_, _, (enteredRun.append checkedRun).append leftRun, ?_, result.1, result.2.1,
    result.2.2.1, statusPreserved.trans readyResult, result.2.2.2.1.trans readyMemory, result.2.2.2.2,
    (setupFrame.trans (platform_guard guard)).trans (platform_leave ready), ?_⟩
  · rw [List.length_append, List.length_append]
    change 15 + checked.length + 8 ≤ 30
    omega
  · rw [preludeTrace, setup_trace s aligned frameAligned writeFrame rdHeader rdPacket, checkedTrace,
      leaveTrace, leavePC, guardFacts.2.2.1]
    rfl

end Discv5.MessageDecrypt.ARM64
