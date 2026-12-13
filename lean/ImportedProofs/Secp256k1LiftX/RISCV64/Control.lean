import ImportedProofs.Secp256k1LiftX.RISCV64.WrapperView
import Proofs.X25519Invert.RISCV64Platform

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Loaded Replay Images)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem decoded_of_fetch {base : Addr} {s : CPU} {r : Routine} {op : Op}
    (code : Loaded (images base) s.mem) (fetched : (images base).fetch r s = some op) :
    (images base).decode r (s.pc - (images base).address r).toNat = some op := by
  let off := (s.pc - (images base).address r).toNat
  cases decoded : (images base).decode r off with
  | none =>
    change ((images base).decode r off).bind _ = some op at fetched
    simp [decoded] at fetched
  | some expected =>
    have pc : s.pc = (images base).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    exact (Images.fetch_loaded code pc (BitVec.isLt _) decoded).symm.trans fetched

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem preserves_platform (r : Routine) (reg : Reg) (reserved : reg = 3#5 ∨ reg = 4#5) :
    r.bytes.all (fun data => match r.decoder data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true := by
  rcases reserved with rfl | rfl <;> cases r <;> decide +kernel

theorem platform_registers {base : Addr} {s t : CPU} {events : List (List Access)}
    (replay : Replay (images base) s events t) (code : Loaded (images base) s.mem)
    (reg : Reg) (reserved : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg := by
  induction replay with
  | nil => rfl
  | @step s t r op tail fetched safe _ ih =>
    obtain ⟨site⟩ := (images base).decoded_bytes (decoded_of_fetch code fetched)
    have member : site.bytes ∈ (images base).bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
      (List.mem_append_right _ List.mem_cons_self)
    have tested := List.all_eq_true.mp (preserves_platform r reg reserved) site.bytes member
    change (match (images base).decoder r site.bytes with
      | none => true
      | some value => decide (value.registerTarget ≠ some reg)) = true at tested
    rw [site.decoded] at tested
    exact (ih (code.after_step safe)).trans (op.keeps_register s reg (of_decide_eq_true tested))

theorem fetch_inside {base : Addr} {s : CPU} {r : Routine} {op : Op}
    (valid : (fetchRegion base r).Valid)
    (fetched : (images base).fetch r s = some op) : (fetchRegion base r).Contains s.pc := by
  unfold Images.fetch at fetched
  obtain ⟨decodedOp, decoded, _⟩ := Option.bind_eq_some_iff.mp fetched
  let off := (s.pc - (images base).address r).toNat
  have limit := (images base).decode_extent decoded
  have pc : s.pc = (images base).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  rw [pc]
  exact caller_region_contains_offset _ valid off (by
    change off < byteLength ((images base).bytes r) + 2
    omega)

end Discv5.Imported.Secp256k1LiftX.RISCV64
