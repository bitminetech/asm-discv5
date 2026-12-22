import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import ImportedProofs.Secp256k1Sign.WhoUserStoreRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Discv5.RISCV64.LinuxRAM (LinuxMapping ReadAt mappedBytes)
open Discv5.Reseed.RISCV64 (readView readView_bytes)
open Crypto.ARM64.Imported (allPerm_true_iff)

def mirror (s : RegisterMachine) : Memory :=
  ⟨fun a => s.mem[a.toNat]?.map fun byte => (some ⟨true,true,false,false,true⟩,byte)⟩

theorem mirrored (s : RegisterMachine) : RAMAgrees (mirror s) s := by
  intro a h
  change s.mem[a.toNat]? = some _
  cases cell : s.mem[a.toNat]? <;>
    simp [mirror, Arm64.Memory.perm, Arm64.Memory.read8, cell] at h ⊢

theorem bytesOf (s : RegisterMachine) (a : Addr) (map : LinuxMapping) (n : Nat)
    (agree : ∀ j < n, s.mem[(a + BitVec.ofNat 64 j).toNat]? =
      some (map.byteAt (a + BitVec.ofNat 64 j))) :
    mappedBytes map a n = mappedBytes (readView (mirror s) (fun _ => True) (fun _ => True)) a n := by
  match n with
  | 0 => rfl
  | 1 =>
    have h := agree 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    simp [mappedBytes, readView, mirror, Arm64.Memory.read8, h]
  | k + 2 =>
    have head := agree 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at head
    have tail := bytesOf s (a + 1#64) map (k + 1) (by
      intro j hj
      rw [BitVec.add_assoc, show 1#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (1 + j) from
        (BitVec.ofNat_add 1 j).symm]
      exact agree _ (by omega))
    simp only [mappedBytes]
    rw [tail]
    simp [readView, mirror, Arm64.Memory.read8, head]

theorem read {s : RegisterMachine} {a : Addr} {n : Nat} {x : MemoryAccessType mem_payload}
    (b : Board s) (span : Within a n) (aligned : a.toNat % n = 0) (access : Scalar x)
    (map : LinuxMapping) (agree : ∀ j < n, s.mem[(a + BitVec.ofNat 64 j).toNat]? =
      some (map.byteAt (a + BitVec.ofNat 64 j))) :
    ReadAt map s a a n x := by
  refine ⟨translate _ _ _ access b, ?_⟩
  rw [bytesOf s a map n agree, readView_bytes]
  apply mem_read_user _ _ _ _ _ span.1 b (accessGrant b span aligned access) (devices b span).1 (mirrored s)
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  simp only [mirror, Arm64.Memory.perm, agree j hj]
  rfl

end Discv5.RISCV64.UserRAM
