import ImportedProofs.Discv5HashX86_64.CallAudit
import ImportedProofs.Discv5HashX86_64.RestoreAudit

namespace Discv5.Hash.X86_64

open X86
open Crypto.X86_64 (Event callSteps bodySteps callEvents_length)
open Crypto.Keccak256.X86_64
open EthLib.Cryptography.Hash.Keccak (RATE_256)
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

private theorem observation_length (code : List Instr) (s : Cpu) :
    (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [observations, List.length_cons, ih]

private theorem full_length (code : List Instr) (n : Nat) :
    (fullBlocksCode code n).length = n * (fullBlockCode code).length := by
  induction n with
  | zero => simp only [fullBlocksCode, List.length_nil, Nat.zero_mul]
  | succ n ih => simp only [fullBlocksCode, List.length_append, ih, Nat.succ_mul]

private theorem keccak_child_bound (cpu s : Cpu) (n : Nat) (bound : n ≤ 304) :
    (observations (callCode roundBody (messageAt s n).bytes) cpu).length ≤ 60000 := by
  rw [observation_length]
  simp only [callCode, List.length_append, full_length, finalBlockCode, tailCode,
    List.length_replicate, message_size]
  have rate : RATE_256 = 136 := rfl
  rw [rate]
  have full : (fullBlockCode roundBody).length ≤ 19000 := by decide +kernel
  have begin : initializeCode.length ≤ 512 := by decide +kernel
  have guard : blockGuard.length ≤ 8 := by decide +kernel
  have zero : tailZeroSetup.length ≤ 32 := by decide +kernel
  have copy : tailCopySetup.length ≤ 32 := by decide +kernel
  have pad : suffixCode.length ≤ 32 := by decide +kernel
  have block : (blockCode roundBody).length ≤ 19000 := by decide +kernel
  have exit : exitCode.length ≤ 512 := by decide +kernel
  have blockCount : n / 136 ≤ 2 := by omega
  have mul := Nat.mul_le_mul blockCount full
  omega

theorem digest_bound {base sha keccak : Val} {s prep : Cpu} {n : Nat} {events : List Event}
    (trace : PublicDigestTrace base sha keccak prep (messageAt s n) events) (bound : n ≤ 304) :
    events.length ≤ (if selector prep = 0#64 then 25000 else 60000) := by
  cases trace with
  | sha selected =>
    simp only [if_pos selected, callEvents_length, message_size, callSteps, bodySteps]
    have optional : Crypto.X86_64.optionalMove (n % 64) ≤ 1 := by
      unfold Crypto.X86_64.optionalMove
      split <;> decide
    split <;> omega
  | keccak selected _ =>
    rw [if_neg selected]
    exact keccak_child_bound (keccakEntry base keccak prep) s n bound

theorem wrapper_local_bound (base sha keccak : Val) (s : Cpu) (n : Nat) :
    (prepareEvents base (localBase s) (s.regs.get .rdi) n ++
      [digestCallEvent base sha keccak (localBase s) (s.regs.get .rcx)]).length = n+21 := by
  simp [prepareEvents, repeatEvents, prologueEvents, dispatchEvents]

end Discv5.Hash.X86_64
