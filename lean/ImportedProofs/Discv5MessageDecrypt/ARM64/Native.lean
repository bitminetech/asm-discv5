import ImportedProofs.Discv5MessageDecrypt.ARM64.Arguments
import ImportedProofs.Discv5MessageDecrypt.ARM64.Return

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64
  (decodeAt checkStraightLine checkStraightLine_permitted local_codeLoaded local_running_before linear_pc)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

abbrev wrapper (calls : CallWords) (base : BitVec 64) : Program := program base calls

theorem wrapper_fetch {base : BitVec 64} {calls : CallWords} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fit : off < 2^64)
    (decoded : decodeAt (wrapper calls) off = some op) :
    (program base calls).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have unhooked : (program base calls).externAt? s.pc = none := by
    simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  unfold Program.fetch
  rw [unhooked]
  change ((program base calls).readWordOff (s.pc - base).toNat).bind decode = _
  rw [relative]
  exact decoded

private theorem earlier_live (code : List Instr) (s : State)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true)
    (live : (runDecoded code s).status = .Running) : s.status = .Running := by
  induction code generalizing s with
  | nil => exact live
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact local_running_before i allowed.1 s (ih (execute i s) allowed.2 live)

theorem wrapper_observed_fragment {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    {off : Nat} {code : List Instr}
    (checked : checkStraightLine (wrapper calls) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base calls).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) :
    LinkedExecution (imageAt base copy gcm calls) s (decodedEvents code s) (runDecoded code s) := by
  induction code generalizing s off with
  | nil => exact .nil s done
  | cons i tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fit⟩, permitted⟩, linear⟩, rest⟩ := checked
    let next := execute i s
    have live := earlier_live tail next (checkStraightLine_permitted rest) done
    have site := wrapper_fetch pc fit decoded
    have fetched := loaded_fetch_of_fetch loaded site
    have before := local_running_before i permitted s live
    cases tail with
    | nil =>
      exact @LinkedExecution.step Routine (imageAt base copy gcm calls) s next i .wrapper []
        (.localStep permitted) before site fetched (.nil next live)
    | cons j tail =>
      have moved := linear_pc i (by simpa using linear) s live
      change next.pc = _ at moved
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have later := ih rest moved (local_codeLoaded i permitted s loaded) done
      exact @LinkedExecution.step Routine (imageAt base copy gcm calls) s _ i .wrapper (decodedEvents _ next)
        (.localStep permitted) before site fetched later

theorem wrapper_fragment {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    {off : Nat} {code : List Instr}
    (checked : checkStraightLine (wrapper calls) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base calls).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (runDecoded code s) ∧
      events.length = code.length := by
  have length (ops : List Instr) (state : State) : (decodedEvents ops state).length = ops.length := by
    induction ops generalizing state with
    | nil => rfl
    | cons op rest ih => exact congrArg Nat.succ (ih _)
  exact ⟨decodedEvents code s, wrapper_observed_fragment (copy := copy) (gcm := gcm) checked pc loaded done,
    length code s⟩

theorem native_call {base copy gcm target : BitVec 64} {calls : CallWords} {s : State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fit : off < 2^64)
    (decoded : decodeAt (wrapper calls) off = some (.bl (target - s.pc)))
    (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base copy gcm calls) s
      [instructionObservation (.bl (target - s.pc)) s] ((s.writeReg64 .lr (s.pc + 4#64)).setPC target) := by
  have site := wrapper_fetch pc fit decoded
  have fetched := loaded_fetch_of_fetch loaded site
  have done : (execute (.bl (target - s.pc)) s).status = .Running := by
    rw [show execute (.bl (target - s.pc)) s = _ from branch_link_effect target s]
    exact live
  rw [← branch_link_effect target s]
  exact @LinkedExecution.step Routine (imageAt base copy gcm calls) s _ _ .wrapper []
    (.call _) live site fetched (.nil _ done)

theorem setup_checked (calls : CallWords) : checkStraightLine (wrapper calls) 0 setupInstructions = true := rfl

theorem copy_arguments_checked (calls : CallWords) :
    checkStraightLine (wrapper calls) 88 copyArguments = true := rfl

theorem gcm_arguments_checked (calls : CallWords) :
    checkStraightLine (wrapper calls) 132 gcmArguments = true := rfl

theorem leave_checked (calls : CallWords) : checkStraightLine (wrapper calls) 168 leaveInstructions = true := rfl

theorem copy_call_decoded (calls : CallWords) :
    decodeAt (wrapper calls) 128 = decode calls.copy := by
  change decode (calls.copy.extractLsb' 24 8 ++ calls.copy.extractLsb' 16 8 ++
    calls.copy.extractLsb' 8 8 ++ calls.copy.extractLsb' 0 8) = decode calls.copy
  congr 1
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 24 = 16 + 8 by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 16 = 8 + 8 by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 8 = 0 + 8 by decide),
    BitVec.extractLsb'_eq_self]

theorem gcm_call_decoded (calls : CallWords) :
    decodeAt (wrapper calls) 152 = decode calls.gcm := by
  change decode (calls.gcm.extractLsb' 24 8 ++ calls.gcm.extractLsb' 16 8 ++
    calls.gcm.extractLsb' 8 8 ++ calls.gcm.extractLsb' 0 8) = decode calls.gcm
  congr 1
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 24 = 16 + 8 by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 16 = 8 + 8 by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 8 = 0 + 8 by decide),
    BitVec.extractLsb'_eq_self]

end Discv5.MessageDecrypt.ARM64
