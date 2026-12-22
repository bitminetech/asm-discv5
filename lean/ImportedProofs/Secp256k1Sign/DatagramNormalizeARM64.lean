import ImportedProofs.Secp256k1Sign.DatagramFields
import ImportedProofs.Secp256k1Sign.DatagramClearARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def normalized (s : State) :=
  if familyWord s = 4#64 then runDecoded clear (dispatch s) else dispatch s

private theorem cleared (q : State) (p : Word) (ctx : q.readReg64 (.gpr 28) = p)
    (lo : q.mem.canWrite (p+52) 4 = true)
    (hi : (q.mem.write32 (p+52) 0).canWrite (p+56) 8 = true) :
    let t := runDecoded clear q
    t.pc = q.pc+8 ∧ t.mem = zeroTail q.mem p ∧ t.status = q.status ∧ t.sp = q.sp ∧
      ∀ r, t.readReg64 r = q.readReg64 r := by
  subst p
  dsimp only
  rw [clear_effect q lo hi]
  refine ⟨?_,rfl,rfl,rfl,fun _ => rfl⟩
  change q.pc + 4 + 4 = _
  rw [BitVec.add_assoc]
  rfl

attribute [local irreducible] dispatch runDecoded

theorem normalize_effect (s : State) (base : Word) (pc : s.pc = base+52)
    (read : s.mem.canRead (s.readReg64 (.gpr 28) + 40) 8 = true)
    (write : familyWord s = 4#64 →
      s.mem.canWrite (s.readReg64 (.gpr 28)+52) 4 = true ∧
      (s.mem.write32 (s.readReg64 (.gpr 28)+52) 0).canWrite (s.readReg64 (.gpr 28)+56) 8 = true) :
    let t := normalized s
    t.pc = base+72 ∧ t.mem = normalize s.mem (s.readReg64 (.gpr 28)) ∧
      t.status = s.status ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  obtain ⟨ip,m,live,sp,regs⟩ := family_effect s base pc read
  have scratch := regs 28 (by decide)
  dsimp only [normalized,normalize]
  change _ = _ ∧ _ = (if familyWord s = 4#64 then _ else _) ∧ _
  split
  · rename_i four
    rw [if_pos four] at ip
    obtain ⟨next,mem,status,stack,kept⟩ := cleared (dispatch s) _ scratch
      (by rw [m]; exact (write four).1) (by rw [m]; exact (write four).2)
    rw [ip,BitVec.add_assoc] at next
    rw [m] at mem
    exact ⟨next,mem,status.trans live,stack.trans sp,fun r hr => (kept _).trans (regs r hr)⟩
  · rename_i other
    rw [if_neg other] at ip
    exact ⟨ip,m,live,sp,regs⟩

end Discv5.OnDatagram.ARM64
