import ImportedProofs.Secp256k1Verify.RISCV64.PointGeometry
import ImportedProofs.Secp256k1Verify.RISCV64.Borrow

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem fetch_slice {s : CPU} (r : Image) :
    fetchRegion s.pc r = regionSlice (linked s) (imageOffset r) (fetchRegion s.pc r).bytes := by
  unfold fetchRegion
  rw [image_address]
  rfl

theorem Entry.fetch_valid {s : CPU} (c : Entry s) (r : Image) : (fetchRegion s.pc r).Valid := by
  rw [fetch_slice r]
  exact regionSlice_valid _ _ _ c.imageRead.extent (image_fits _ _)

theorem Entry.fetch_region_inside {s : CPU} (c : Entry s) (r : Image) (p : Addr)
    (hit : (fetchRegion s.pc r).Contains p) : (linked s).Contains p := by
  rw [fetch_slice r] at hit
  exact regionSlice_inside _ _ _ c.imageRead.extent (image_fits _ _) _ hit

theorem CallableEntry.exec_after {s out : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre out) (r : Image) :
    out.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true := by
  rw [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm past.keeps_permissions]
  exact c.fetch r

theorem Entry.frame_height {s u out : CPU} (h : Entry s) {site : Site}
    (sp : u.reg 2 = s.reg 2 - 944#64) (call : CallOperands site s.pc u out) :
    992 ≤ (out.reg 2).toNat ∧ (out.reg 2).toNat % 16 = 0 := by
  have initial := h.room
  have hroom : 944 ≤ (s.reg 2).toNat := by omega
  have exactBase := frame_base_end (s.reg 2) 944 hroom
  have align := h.aligned
  rw [call.stack, sp]
  exact ⟨by omega, by omega⟩

theorem Entry.link_even_after {s u out : CPU} (h : Entry s) (site : Site)
    (call : CallOperands site s.pc u out) : (out.reg 1).toNat % 2 = 0 := by
  rw [call.link, BitVec.toNat_add]
  have even := (h.executable .verify).align
  change s.pc.toNat % 2 = 0 at even
  have offset : (BitVec.ofNat 64 (site.offset + 4)).toNat % 2 = 0 := by cases site <;> decide
  omega

theorem Entry.return_before_fetch {s : CPU} (h : Entry s) (r : Image) {offset : Nat}
    (before : offset < imageOffset r) : ¬ (fetchRegion s.pc r).Contains (s.pc + BitVec.ofNat 64 offset) := by
  have ext := h.imageRead.extent
  change s.pc.toNat + 0x1988 ≤ 2 ^ 64 at ext
  have fit := image_fits s.pc r
  have baseValue (n : Nat) (limit : n < 0x1988) :
      (s.pc + BitVec.ofNat 64 n).toNat = s.pc.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have totalPositive : 2 ≤ (fetchRegion s.pc r).bytes := by
    change 2 ≤ Crypto.Keccak256.byteLength ((images s.pc).bytes r) + 2
    omega
  have regionBase : (fetchRegion s.pc r).base = s.pc + BitVec.ofNat 64 (imageOffset r) := image_address _ _
  intro hit
  have head := hit.1
  rw [regionBase, baseValue offset (by omega), baseValue (imageOffset r) (by omega)] at head
  omega

end Discv5.Imported.Secp256k1Verify.RISCV64
