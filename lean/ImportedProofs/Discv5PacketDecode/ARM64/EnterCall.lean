import ImportedProofs.Discv5PacketDecode.ARM64.Native

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)

set_option maxRecDepth 12000

def called (s : State) (target : Addr) : State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC target

theorem call_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {offset : Nat} {target : Addr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fit : offset < 2^64)
    (decoded : decodeAt (fun addr => program addr calls) offset = some (.bl (target - (base + BitVec.ofNat 64 offset))))
    (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s
      [instructionObservation (.bl (target - s.pc)) s] (called s target) := by
  rw [← pc] at decoded
  have effect : execute (.bl (target - s.pc)) s = called s target := by
    change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (target - s.pc)) = _
    rw [show s.pc + (target - s.pc) = target by bv_omega]
    rfl
  have step := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc fit decoded loaded (.call _) live (by rw [effect]; exact live)
  rwa [effect] at step

theorem unpack_word (word : BitVec 32) :
    word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++ word.extractLsb' 8 8 ++
      word.extractLsb' 0 8 = word := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 24 = 16 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 16 = 8 + 8 from rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 8 = 0 + 8 from rfl)]
  simp

theorem widen_eq {m n : Nat} (fit : m ≤ n) (a b : BitVec m) :
    a.setWidth n = b.setWidth n ↔ a = b := by
  constructor
  · intro eq
    have same := congrArg (BitVec.setWidth m) eq
    simpa only [BitVec.setWidth_setWidth_of_le _ fit, BitVec.setWidth_eq] using same
  · exact congrArg (BitVec.setWidth n)

theorem first_copy_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 152 = decode calls.copyMasked := by
  change decode (calls.copyMasked.extractLsb' 24 8 ++ calls.copyMasked.extractLsb' 16 8 ++
    calls.copyMasked.extractLsb' 8 8 ++ calls.copyMasked.extractLsb' 0 8) = decode calls.copyMasked
  rw [unpack_word]

theorem ctr_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 172 = decode calls.ctr := by
  change decode (calls.ctr.extractLsb' 24 8 ++ calls.ctr.extractLsb' 16 8 ++ calls.ctr.extractLsb' 8 8 ++
    calls.ctr.extractLsb' 0 8) = decode calls.ctr
  rw [unpack_word]

end Discv5.PacketDecode.ARM64
