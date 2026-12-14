import ImportedProofs.Discv5ENRDecode.X86VerifyResult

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

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.IDVerify.X86_64 (VerifierResident verifierRegion verifier_resident_after_frame
  native_input hash_digest_octets)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}
def verifyTest (s : Cpu) : Cpu :=
  {afterTest s with rip := if s.regs.get .rax = 0 then s.rip + 5#64 else s.rip + 19#64}

theorem run_verifyTest (a : Authority) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 19#64) = true) : Run a s Block.at1139.ops (verifyTest s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  have effect := test_effect s live
  unfold testStatus at effect
  rw [effect, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 3#64 + 2#64 + 14#64) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [verifyTest, afterTest, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc]


def checkVerdict (t : Cpu) :=
  jumped (compared t (t.mem.readSize .q (t.regs.get .rbp + 472#64)) 0 8) .e 4 2

theorem run_checkVerdict (r : ParseRegisters s t) (pc : t.rip = base + 1144#64)
    (read : DataPermitted a ⟨false, verdictPtr s, 8⟩) (target : canonical (base + 1158#64) = true) :
    Run a t Block.at1144.ops (checkVerdict t) ∧
    (checkVerdict t).rip = if t.mem.readSize .q (verdictPtr s) = 0#64 then base + 1158#64 else base + 1154#64 := by
  have addr : t.regs.get .rbp + 472#64 = verdictPtr s := by rw [r.scratch]; rfl
  have cmp := run_compare a t .rbp 472#64 0 8 r.live (by rw [addr]; exact read)
  have jump := run_jcc a _ .e 4 2 cmp.live (by
    simp only [compared, pc, BitVec.add_assoc]; exact target)
  refine ⟨cmp.append jump, ?_⟩
  simp [checkVerdict, jumped, compared, addr, pc, Cc.eval, Flags.sub, Flags.fromResult,
    Flags.subResult, Value.isZero, Value.trunc_q, BitVec.add_assoc]

def zeroStatus (t : Cpu) : Cpu :=
  {t with
    regs := t.regs.set .rax 0
    flags := Flags.logic .d 0 (t.oracle.bits t.oracle.cursor) t.flags
    oracle := t.oracle.draw.2
    rip := t.rip + 2#64}

def success (t : Cpu) := jumpTo (zeroStatus t) 5 2

theorem run_success (a : Authority) (t : Cpu) (live : t.ms = none)
    (target : canonical (t.rip + 9#64) = true) :
    Run a t Block.at1154.ops (success t) := by
  have zero : Run a t [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] (zeroStatus t) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_xor_reg_reg _ _ _ live]
    simp only [BitVec.xor_self, zeroStatus]
    rfl
  exact zero.append (run_jump a _ 5 2 zero.live (by
    simp only [zeroStatus, BitVec.add_assoc]; exact target))

end Discv5.ENRDecode.X86_64
