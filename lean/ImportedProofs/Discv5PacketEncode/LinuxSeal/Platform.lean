import ImportedProofs.Discv5PacketEncode.LinuxSeal.PathResources
import ImportedProofs.Discv5PacketEncode.LinuxSeal.RejectResult
import Proofs.AES128GHASH.RISCV64.MemoryFragment

/- Adapted from asm-crypto 0e78dcddb1b557574bd8c871eae3ee90ba2c0b91,
   Proofs/AES128GCMAE/RISCVPlatform.lean, for the PacketEncode Linux user-mode proof. -/
namespace Discv5.PacketSeal.RISCV64

open Crypto.AES128GCMAE.RISCV64 hiding Invocation Environment SamePublic Result

open Crypto.RISCV64 (Addr CPU Access Reg)
open AES128GHASH.RV64 (GhashOp Replay loaded decodeAt imageBytes decodeGhash fetch execMask)
open Crypto.Poly1305.RISCV64 (CodeGrants)

private def hash_writes (op : GhashOp) (r : Reg) : Bool :=
  match op with
  | .aes scalar => scalar.registerTarget == some r
  | .mask => r == 30#5

set_option maxRecDepth 12000 in
private theorem hash_instruction_platform {off : Nat} {op : GhashOp}
    (decoded : decodeAt off = some op) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    hash_writes op r = false := by
  have checked : imageBytes.all (fun chunk => (decodeGhash chunk).all (fun decoded => !hash_writes decoded r)) = true := by
    rcases platform with rfl | rfl <;> decide +kernel
  obtain ⟨site⟩ := AES128GHASH.RV64.declared_site decoded
  have scanned := congrArg (site.bytes ∈ ·) site.partition
  have inside : site.bytes ∈ imageBytes := scanned.mpr (List.mem_append_right _ List.mem_cons_self)
  have matchOp := List.all_eq_true.mp checked _ inside
  rw [site.decoded] at matchOp
  simpa only [Option.all_some, Bool.not_eq_true'] using matchOp

private theorem hash_step_platform (op : GhashOp) (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5)
    (unchanged : hash_writes op r = false) : (op.step s).reg r = s.reg r := by
  cases op with
  | aes scalar =>
    apply scalar.keeps_register
    exact beq_eq_false_iff_ne.mp unchanged
  | mask =>
    rcases platform with rfl | rfl <;>
      simp (config := {decide := true}) only [GhashOp.step, execMask, Crypto.RISCV64.reg_put,
        Crypto.RISCV64.reg_advance, if_false]

set_option maxRecDepth 12000 in
private theorem hash_platform {base : Addr} {s out : CPU} {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events out) (code : loaded base s) (grants : CodeGrants imageBytes base s)
    (r : Reg) (platform : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step start out op seq seen fetched allowed _ ih =>
    let off := (start.pc - base).toNat
    have decoded : decodeAt off = some op := by
      cases atPC : decodeAt off with
      | none =>
        change (decodeAt off).bind _ = some op at fetched
        rw [atPC] at fetched; cases fetched
      | some expected =>
        have cursor : start.pc = base + BitVec.ofNat 64 off := (Crypto.ARM64.Imported.address_reconstruct _ _).symm
        have check := AES128GHASH.RV64.fetch_loaded code cursor (BitVec.isLt _) atPC
        exact check.symm.trans fetched
    exact (ih (AES128GHASH.RV64.code_loaded_after code grants allowed)
      (AES128GHASH.RV64.code_grants_after grants op)).trans
      (hash_step_platform op start r platform (hash_instruction_platform decoded r platform))

theorem NativePath.keeps_platform {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction path with
  | done => rfl
  | wrapper run _ _ ih => exact ih.trans (run.keeps_platform r h)
  | aes run _ code _ _ ih => exact ih.trans (run.keeps_platform_register code r h)
  | hash run _ code fetch _ _ ih => exact ih.trans (hash_platform run code fetch r h)

end Discv5.PacketSeal.RISCV64
