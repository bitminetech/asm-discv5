import ImportedProofs.Discv5MessageDecrypt.ARM64.Trace

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def called (s : State) (target : BitVec 64) : State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC target

theorem enter_copy {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    (relocations : CallRelocation base copy gcm calls)
    (pc : s.pc = base + 88#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) (aligned : s.spAligned = true)
    (count : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (capacity : s.mem.canWrite s.sp 8 = true)
    (offset : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (packetOffset : (copyDescriptor s).canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (called (readyCopy s) copy) ∧
      events.length = 11 ∧ events = copyArgsTrace s.pc s.sp (s.readReg64 .x21) ++
        [⟨base + 128#64, copy, s.sp, s.sp, []⟩] := by
  have arguments := copy_arguments_effect s aligned count capacity offset packetOffset
  have nextLive : (runDecoded copyArguments s).status = .Running := by
    rw [arguments]
    exact live
  have setUp := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (copy_arguments_checked calls) pc loaded nextLive
  rw [arguments] at setUp
  have callPC : (readyCopy s).pc = base + 128#64 := by
    change s.pc + 40#64 = _
    rw [pc]
    bv_omega
  have decoded : Crypto.Poly1305.ARM64.decodeAt (wrapper calls) 128 =
      some (.bl (copy - (readyCopy s).pc)) := by
    rw [copy_call_decoded, callPC, relocations.copyTarget]
  have branch := native_call (copy := copy) (gcm := gcm)
    (off := 128) callPC (by decide) decoded (setUp.keeps_code loaded) (show (readyCopy s).status = .Running from live)
  exact ⟨_, setUp.append branch, rfl, by
    rw [copy_arguments_trace s aligned count capacity offset packetOffset, branch_trace, callPC]
    rfl⟩

theorem enter_gcm {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    (relocations : CallRelocation base copy gcm calls)
    (pc : s.pc = base + 132#64) (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (called (readyGcm s) gcm) ∧
      events.length = 6 ∧ events = gcmArgsTrace s.pc s.sp ++
        [⟨base + 152#64, gcm, s.sp, s.sp, []⟩] := by
  have arguments := gcm_arguments_effect s
  have nextLive : (runDecoded gcmArguments s).status = .Running := by
    rw [arguments]
    exact live
  have setUp := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (gcm_arguments_checked calls) pc loaded nextLive
  rw [arguments] at setUp
  have callPC : (readyGcm s).pc = base + 152#64 := by
    change s.pc + 20#64 = _
    rw [pc]
    bv_omega
  have decoded : Crypto.Poly1305.ARM64.decodeAt (wrapper calls) 152 =
      some (.bl (gcm - (readyGcm s).pc)) := by
    rw [gcm_call_decoded, callPC, relocations.gcmTarget]
  have branch := native_call (copy := copy) (gcm := gcm)
    (off := 152) callPC (by decide) decoded (setUp.keeps_code loaded) (show (readyGcm s).status = .Running from live)
  exact ⟨_, setUp.append branch, rfl, by
    rw [gcm_arguments_trace, branch_trace, callPC]
    rfl⟩

theorem remap_registers (s : State) :
    let ready := executeRemap s
    ready.pc = s.pc + 12#64 ∧ ready.sp = s.sp ∧ ready.mem = s.mem ∧ ready.status = s.status ∧
      ready.readReg64 .x0 = (if s.readReg64 .x0 = 3#64 then 7#64 else s.readReg64 .x0) := by
  rw [remap_effect]
  by_cases error : s.readReg64 .x0 = 3#64
  · simp only [if_pos error]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [if_neg error]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Discv5.MessageDecrypt.ARM64
