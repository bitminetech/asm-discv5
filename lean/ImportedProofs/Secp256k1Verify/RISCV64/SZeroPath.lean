import ImportedProofs.Secp256k1Verify.RISCV64.LoadS
import ImportedProofs.Secp256k1Verify.RISCV64.ZeroScalar
import ImportedProofs.Secp256k1Verify.RISCV64.RangeGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModPow.RISCV64 (run)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def sZeroGate : List Op := joinWords ++ [rejectZero 0x3f4#64]

structure CheckedS (s u v : CPU) : Prop where
  pc : v.pc = s.pc + (if (comparisonWords u).value = 0 then 0x70e#64 else 0x31e#64)
  registers : ∀ r : Reg, r ≠ 5#5 → v.reg r = u.reg r
  memory : v.mem = u.mem

set_option linter.unusedSimpArgs false in
private theorem s_zero_no_data (s : CPU) : dataEvents sZeroGate s = [] := by
  simp [sZeroGate, joinWords, rejectZero, dataEvents, Op.accesses, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem Entry.check_zero_s {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (first : Replay (images s.pc) s pre u) (entered : u.pc = s.pc + 0x30e#64) :
    Replay (images s.pc) u (observations sZeroGate u) (run sZeroGate u) ∧ CheckedS s u (run sZeroGate u) := by
  let tested := run joinWords u
  let branched := (rejectZero 0x3f4#64).step tested
  have test := test_effect u
  obtain ⟨pc, regs, mem⟩ := rejectZero_effect tested 0x3f4#64
  have runGate : run sZeroGate u = branched := by simp [sZeroGate, run, List.foldl_append, tested, branched]
  have result : CheckedS s u (run sZeroGate u) := by
    rw [runGate]
    refine ⟨?_, ?_, mem.trans test.memory⟩
    · change branched.pc = _
      rw [show branched.pc = _ from pc, test.pc, entered]
      change s.pc + 0x30e#64 + 12#64 + (if tested.reg 5#5 = 0#64 then 0x3f4#64 else 4#64) = _
      have zero : tested.reg 5#5 = 0#64 ↔ (comparisonWords u).value = 0 := test.zero
      by_cases z : tested.reg 5#5 = 0#64
      · simp [z, zero.mp z, BitVec.add_assoc]
      · have nonzero : (comparisonWords u).value ≠ 0 := fun v => z (zero.mpr v)
        simp [z, nonzero, BitVec.add_assoc]
    · intro r away
      exact (congrArg (fun rs => (CPU.mk 0 rs tested.mem).reg r) regs).trans (test.registers r away)
  have code : checkFragment (images s.pc) .verify 0x30e sZeroGate = true := scalar_zero_sites.2
  exact ⟨wrapper_replay code entered (first.keeps_code h.loaded) (first.keeps_exec (h.executable .verify))
    (data_grants (by simp [s_zero_no_data])), result⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
