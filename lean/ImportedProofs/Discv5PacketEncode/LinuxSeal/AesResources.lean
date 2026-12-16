import ImportedProofs.Discv5PacketEncode.LinuxSeal.Resources
import Proofs.AES128CTR.RISCV64CtrRegions

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVAesResources.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm within_scope ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.AES128CTR.RISCV64 (Op CtrRoutine CtrNativeRun CodeExecutable CtrCodeLoaded CtrLiteralsLoaded
  ctr_certificates scheduled_transfer_preserves_system)
open Crypto.Keccak256 (byteLength)

theorem Serial.keeps_read {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) (p : Addr) (n : Nat) (readable : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction run with
  | nil => exact readable
  | @step s out op off tail _ _ _ _ _ _ ih => exact ih (op.keeps_read s p n readable)

theorem Serial.keeps_write {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) (p : Addr) (n : Nat) (writable : s.mem.canWrite p n = true) :
    out.mem.canWrite p n = true := by
  rw [Arm64.Memory.canWrite, allPerm_eq_of_perm run.keeps_permission]
  exact writable

theorem Serial.keeps_unwritable {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) (p : Addr) (stable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s out op off tail _ _ _ _ grant _ ih =>
    exact (ih (by rw [op.permissions]; exact stable)).trans (op.protected_cell s p grant.permitted stable)

theorem aes_aligned {base : Addr} (call : Invocation base) : (aesBase base).toNat % 2 = 0 := by
  unfold aesBase
  rw [BitVec.sub_eq_add_neg]
  exact aligned_offset _ (2 ^ 64 - 192) 2 (by decide) call.aligned (by decide)

theorem Serial.keeps_cipher {base : Addr} (call : Invocation base) {out : CPU} {events : List (List Access)}
    (run : Serial base call.cpu events out) : CtrCodeLoaded (aesBase base) out.mem := by
  refine ⟨?_, ?_⟩
  · intro r i fits
    have stable := run.keeps_unwritable _ (call.cipherCode.readOnly r i fits)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ stable)).trans (call.cipherCode.bytes r i fits)
  · intro r i fits
    rw [run.keeps_permission]
    exact call.cipherCode.readOnly r i fits

theorem Serial.keeps_constants {base : Addr} (call : Invocation base) {out : CPU} {events : List (List Access)}
    (run : Serial base call.cpu events out) : CtrLiteralsLoaded (aesBase base) out.mem := by
  refine ⟨fun i => (read8_of_cell _ (run.keeps_unwritable _ (call.constants.immutable i))).trans (call.constants.bytes i),
    fun i => by rw [run.keeps_permission]; exact call.constants.immutable i⟩

theorem aes_fetch {base : Addr} (call : Invocation base) {s : CPU}
    (placement : ∀ r : CtrRoutine, UserCode r.bytes (r.address (aesBase base)) s.mem) : CodeExecutable (aesBase base) s := by
  intro r
  have aligned : (r.address (aesBase base)).toNat % 2 = 0 := by
    apply aligned_offset _ r.offset 2 (by decide) (aes_aligned call)
    cases r <;> decide +kernel
  refine ⟨aligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fits
  exact (allPerm_true_iff _ _ _ _).mp (placement r).executable i (by omega)

end Discv5.PacketSeal.RISCV64
