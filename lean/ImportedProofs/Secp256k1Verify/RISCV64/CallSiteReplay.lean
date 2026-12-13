import ImportedProofs.Secp256k1Verify.RISCV64.CallSites
import ImportedProofs.Secp256k1Verify.RISCV64.RangeGrants
import ImportedProofs.Secp256k1Verify.RISCV64.Admission

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModPow.RISCV64 (run)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def Site.path (site : Site) := site.arguments ++ [site.branch]
def Site.calledState (site : Site) (u : CPU) := run site.path u

set_option linter.unusedSimpArgs false in
theorem Site.no_data (site : Site) (u : CPU) : dataEvents site.path u = [] := by
  cases site <;> simp (config := {decide := true}) [Site.path, Site.arguments, Site.branch, Site.child,
    Site.destination, Site.operand, Site.other, Child.entryOffset, stackAddress, dataEvents, Op.accesses,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem Entry.linked_child_entry {s u : CPU} {pre : List (List Access)} (h : Entry s) (site : Site)
    (first : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + BitVec.ofNat 64 site.argumentOffset) :
    Replay (images s.pc) u (observations site.path u) (site.calledState u) ∧
      CallOperands site s.pc u (site.calledState u) := by
  have checked : checkFragment (images s.pc) .verify site.argumentOffset site.path = true := by
    cases site <;> exact Site.checked _
  exact ⟨wrapper_replay checked pc (first.keeps_code h.loaded) (first.keeps_exec (h.executable .verify))
    (data_grants (by simp [site.no_data u])), site.operands s.pc u pc⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
