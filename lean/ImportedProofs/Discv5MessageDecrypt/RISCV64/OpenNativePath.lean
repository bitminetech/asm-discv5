import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenEarlyCall
import Proofs.AES128GCMAD.RISCVNativePath

namespace Discv5.MessageDecrypt.RISCV64.Open

open Crypto.AES128GCMAD.RISCV64 (aesBase hashBase)
open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (SailPath scheduled_hash_path)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ChunkCodePlacement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope permitted_access_borrow)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrNativeRun CtrCodeLoaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open AES128GHASH.RV64 (GhashOp Replay imageBytes)

inductive NativePath {base : Addr} (call : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : NativePath call s [] s
  | wrapper {s mid out : CPU} {head tail : List (List Access)}
      (run : OpenSerial base s head mid) (perms : ScopedPermissions call.scope s.mem)
      (next : NativePath call mid tail out) : NativePath call s (head ++ tail) out
  | aes {s mid out : CPU} {head tail : List (List Access)}
      (run : CtrNativeRun (aesBase base) s head mid) (perms : ScopedPermissions call.scope s.mem)
      (code : CtrCodeLoaded (aesBase base) s.mem)
      (next : NativePath call mid tail out) : NativePath call s (head ++ tail) out
  | hash {s mid out : CPU} {ops : List GhashOp} {head tail : List (List Access)}
      (run : Replay (hashBase base) s ops head mid) (perms : ScopedPermissions call.scope s.mem)
      (code : AES128GHASH.RV64.loaded (hashBase base) s)
      (fetch : CodeGrants imageBytes (hashBase base) s)
      (next : NativePath call mid tail out) : NativePath call s (head ++ tail) out

theorem NativePath.append {base : Addr} {call : Invocation base} {s t out : CPU} {front back : List (List Access)}
    (earlier : NativePath call s front t) (later : NativePath call t back out) : NativePath call s (front ++ back) out := by
  induction earlier with
  | done => exact later
  | wrapper run perms _ ih => rw [List.append_assoc]; exact .wrapper run perms (ih later)
  | aes run perms code _ ih => rw [List.append_assoc]; exact .aes run perms code (ih later)
  | hash run perms code fetch _ ih => rw [List.append_assoc]; exact .hash run perms code fetch (ih later)

theorem NativePath.borrowed_accesses {base : Addr} {call : Invocation base} {s out : CPU} {events : List (List Access)}
    (run : NativePath call s events out) : ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a) := by
  induction run with
  | done => simp
  | wrapper ran perms _ ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (fun before => ran.borrowed_accesses perms e before) (ih e)
  | aes ran perms _ _ ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (fun before => ran.borrowed_accesses perms e before) (ih e)
  | hash ran perms _ _ _ ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (fun before => ran.borrowed_accesses perms e before) (ih e)

end Discv5.MessageDecrypt.RISCV64.Open
