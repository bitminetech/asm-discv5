import Proofs.AES128GCMAE.RISCVWrapper

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVSerial.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (DecodedBytes byteLength)

/-- The virtual text and two-byte fetch suffix are mapped and executable.
    The parent supplies the Linux translation and physical memory grants. -/
structure UserCode (chunks : List (Array UInt8)) (start : Addr) (m : Arm64.Memory) : Prop where
  executable : m.canExec start (byteLength chunks + 2) = true

structure SiteGrants (s : CPU) (op : Op) (off : Nat) : Prop where
  even : off % 2 = 0
  fits : off + op.width ≤ byteLength instructions
  permitted : (op.accesses s).all (Access.permitted s.mem) = true

inductive Serial (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Serial base s [] s
  | step {s out : CPU} {op : Op} {off : Nat} {tail : List (List Access)}
      (decoded : DecodedBytes decodeChunk Op.width instructions 0 off op)
      (pc : s.pc = base + BitVec.ofNat 64 off)
      (loaded : Code base s)
      (placement : UserCode instructions base s.mem)
      (operands : SiteGrants s op off)
      (rest : Serial base (op.step s) tail out) :
    Serial base s (op.accesses s :: tail) out

theorem Serial.append {base : Addr} {s t out : CPU} {first last : List (List Access)}
    (before : Serial base s first t) (after : Serial base t last out) :
    Serial base s (first ++ last) out := by
  induction before with
  | nil => exact after
  | step decoded pc loaded place operands _ ih => exact .step decoded pc loaded place operands (ih after)

theorem Serial.keeps_code {base location : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) {bytes : List (Array UInt8)}
    (loaded : Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) location bytes)
    (readonly : ∀ i < byteLength bytes, (s.mem.perm (location + BitVec.ofNat 64 i)).x = true) :
    Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (t.mem.read8 p)) location bytes := by
  induction run with
  | nil => exact loaded
  | @step s out op off later _ _ _ _ grants _ ih =>
    apply ih
    · intro i hi
      let addr := location + BitVec.ofNat 64 i
      have safe : ((s.mem.perm addr).w && !(s.mem.perm addr).x) = false := by simp [addr, readonly i hi]
      exact (congrArg UInt8.ofBitVec (read8_of_cell addr (op.protected_cell s addr grants.permitted safe))).trans (loaded i hi)
    · intro i hi
      rw [op.permissions]
      exact readonly i hi

theorem Serial.keeps_permission {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (addr : Addr) : t.mem.perm addr = s.mem.perm addr := by
  induction run with
  | nil => rfl
  | @step s out op off later _ _ _ _ _ _ ih => exact ih.trans (op.permissions s addr)

end Discv5.PacketSeal.RISCV64
