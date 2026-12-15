import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyRun
import ImportedProofs.Discv5ENRDecode.RISCV64.Frozen
import Proofs.Discv5IDVerifyRISCV64VerifierLoader

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Verifier

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Discv5.Imported.Secp256k1Verify.RISCV64
  (Entry CallableEntry images scope stack fetchRegion LiftTable CurveConstants source hash signature destination)
variable {s u v : CPU} {base : Addr} {image : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}

open Discv5.IDVerify.RISCV64 (verifierRegion VerifierResident verifier_resident_after_frame)
open Crypto.HMACSHA256 (stackRegion)

structure Mapped (base : Addr) (s : CPU) : Prop where
  resident : VerifierResident base s.mem
  grants : ∀ r, CodeGrants ((images base).bytes r) ((images base).address r) s
  fetch : ∀ r, s.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true
  read : Readable s.mem (verifierRegion base)
  fixed : ∀ p, (verifierRegion base).Contains p → s.mem.canWrite p 1 ≠ true

theorem Mapped.after (h : Mapped base s) (f : Frozen s u) (perm : SamePermission s u) :
    Mapped base u := by
  have cells := fun p hit => f p (h.fixed p hit)
  refine ⟨verifier_resident_after_frame h.resident h.read.valid
    (fun p hit => read8_of_cell p (cells p hit)) perm, ?_, ?_, ⟨h.read.valid, ?_⟩, ?_⟩
  · intro r
    exact ⟨(h.grants r).align, (sameExec perm _ _).trans (h.grants r).executable⟩
  · intro r
    exact (sameExec perm _ _).trans (h.fetch r)
  · intro a hit
    rw [(cells_permit _ _ (cells a hit)).1]; exact h.read.reads _ hit
  · intro a hit
    rw [(cells_permit _ _ (cells a hit)).2]; exact h.fixed _ hit

end Verifier

end Discv5.ENRDecode.RISCV64
