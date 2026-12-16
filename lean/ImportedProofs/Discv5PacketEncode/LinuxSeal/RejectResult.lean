import ImportedProofs.Discv5PacketEncode.LinuxSeal.BoundaryTiming

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVRejectResult.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Reference (gcmRequired gcmAE)

set_option maxRecDepth 11500 in
theorem Serial.keeps_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  have checked : instructions.all (fun bytes => match decodeChunk bytes with
    | none => true
    | some op => decide (op.registerTarget ≠ some r)) = true := by
    rcases platform with rfl | rfl <;> decide +kernel
  induction run with
  | nil => rfl
  | @step s out op off rest site _ _ _ _ _ ih =>
    have selected : site.bytes ∈ instructions := by
      exact (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have untouched := List.all_eq_true.mp checked _ selected
    rw [site.decoded] at untouched
    exact ih.trans (op.keeps_register s r (of_decide_eq_true untouched))

end Discv5.PacketSeal.RISCV64
