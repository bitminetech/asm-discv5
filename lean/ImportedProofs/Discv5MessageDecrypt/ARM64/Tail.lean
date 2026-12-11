import ImportedProofs.Discv5MessageDecrypt.ARM64.Platform
import ImportedProofs.Discv5MessageDecrypt.ARM64.Stages
import ImportedProofs.Discv5MessageDecrypt.Reference

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)
open Crypto.AES128CTR.ARM64 (ctrFrameLeaveEvents)
open Crypto.AES128CTR.ARM64 (caller_restores decoded_register_frame NativeReturn)

open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem finish_after_open {base copy gcm : BitVec 64} {calls : CallWords} {entry s : State}
    (pc : s.pc = base + 156#64) (live : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (entryLive : entry.status = .Running)
    (stack : s.sp = privateStack entry)
    (aligned : (entry.sp - 96#64) &&& 15#64 = 0#64)
    (readFrame : ∀ i : Fin 12, s.mem.canRead (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      entry.readReg64 (savedRegister i.val)) :
    ∃ out events, LinkedExecution (imageAt base copy gcm calls) s events out ∧
      events.length ≤ 11 ∧ NativeReturn entry out ∧ RegisterFrame platformReserved s out ∧ out.mem = s.mem ∧
      out.readReg64 .x0 = (if s.readReg64 .x0 = 3#64 then 7#64 else s.readReg64 .x0) ∧
      events = remapEvents s ++ ctrFrameLeaveEvents (base + 168#64) (privateStack entry)
        (entry.readReg64 .lr) 1312#12 := by
  let ready := executeRemap s
  obtain ⟨remap, remapRun, remapCount, remapTrace⟩ := remap_observed (copy := copy) (gcm := gcm) pc loaded live
  obtain ⟨readyPC, readySP, readyMem, readyLive, readyRet⟩ := remap_registers s
  have leavePC : ready.pc = base + 168#64 := by
    change ready.pc = _ at readyPC
    rw [readyPC, pc]
    bv_omega
  have stackUnder : ready.sp = (entry.sp - 96#64) - 1312#64 := by
    change ready.sp = _ at readySP
    rw [readySP, stack, privateStack]
    bv_omega
  have restored := caller_restores entry ready 1312#12 aligned
    (fun i => readyMem.symm ▸ readFrame i) (fun i => readyMem.symm ▸ saved i)
    stackUnder (readyLive.trans (live.trans entryLive.symm))
  change let out := runDecoded leaveInstructions ready
    out.pc = _ ∧ out.sp = _ ∧ out.status = _ ∧ out.mem = _ ∧ _ at restored
  have leftRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (leave_checked calls) leavePC (remapRun.keeps_code loaded) (restored.2.2.1.trans entryLive)
  have abi : NativeReturn entry (runDecoded leaveInstructions ready) :=
    ⟨restored.1, restored.2.1, restored.2.2.1.trans entryLive, restored.2.2.2.2⟩
  have keepsStatus := (decoded_register_frame (fun n => n == 0) leaveInstructions ready
    (by decide +kernel)).regs 0#5 (by decide)
  have popStack : ready.sp + 1312#64 = entry.sp - 96#64 := by rw [stackUnder]; bv_omega
  have leftTrace := leave_trace ready (entry.readReg64 .lr) (by rwa [popStack])
    (fun i => by rw [popStack, readyMem]; exact readFrame i)
    (by rw [popStack, readyMem]; exact saved ⟨1, by decide⟩)
  refine ⟨_, _, remapRun.append leftRun, ?_, abi, (platform_remap s).trans (platform_leave ready),
    restored.2.2.2.1.trans readyMem, keepsStatus.trans readyRet, ?_⟩
  · rw [List.length_append]
    change remap.length + 8 ≤ 11
    omega
  · rw [remapTrace, leftTrace, leavePC]
    rw [readySP, stack]

theorem post_open_status (result : Nat × Option Crypto.Reference.ByteList) (small : result.1 < 2^64) :
    (if BitVec.ofNat 64 result.1 = 3#64 then 7#64 else BitVec.ofNat 64 result.1) =
      BitVec.ofNat 64 (translateStatus result).1 := by
  have exactThree : BitVec.ofNat 64 result.1 = 3#64 ↔ result.1 = 3 := by
    constructor
    · intro h
      have eq := congrArg BitVec.toNat h
      change result.1 % 2^64 = 3 at eq
      rwa [Nat.mod_eq_of_lt small] at eq
    · intro h
      simp [h]
  simp [translateStatus, exactThree]
  split <;> rfl

end Discv5.MessageDecrypt.ARM64
