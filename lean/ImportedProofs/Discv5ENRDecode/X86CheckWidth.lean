import ImportedProofs.Discv5ENRDecode.X86TwoByte

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

def checkSize (t : Cpu) (reg : GPR) (expected : Nat) (cc : Cc) (delta : Val) (n : Nat) :=
  jumped (compared t (t.regs.get reg) (BitVec.ofNat 64 expected) 4) cc delta n

theorem run_size (a : Authority) (t : Cpu) (reg : GPR) (expected : Nat) (cc : Cc)
    (delta : Val) (n : Nat) (live : t.ms = none)
    (target : canonical (t.rip + 4#64 + BitVec.ofNat 64 n + delta) = true) :
    Run a t [⟨.bin .cmp .q (.reg reg) (.imm (BitVec.ofNat 64 expected)), 4⟩, ⟨.jcc cc delta, n⟩]
      (checkSize t reg expected cc delta n) := by
  have cmp := run_cmp_imm a t reg (BitVec.ofNat 64 expected) 4 live
  exact cmp.append (run_jcc _ _ cc delta n cmp.live target)

theorem size_branch {t : Cpu} (reg : GPR) (expected : Nat) (delta : Val) (n len : Nat)
    (small : len ≤ 300) (size : t.regs.get reg = BitVec.ofNat 64 len) (bound : expected ≤ 300) :
    (checkSize t reg expected .ne delta n).rip =
      if len = expected then t.rip + 4#64 + BitVec.ofNat 64 n
      else t.rip + 4#64 + BitVec.ofNat 64 n + delta := by
  have eq : BitVec.ofNat 64 len = BitVec.ofNat 64 expected ↔ len = expected := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [checkSize, jumped, compared, cmp_ne, size, ne_eq, eq, ite_not]

end Discv5.ENRDecode.X86_64
