import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Secp256k1PointAffine.RISCV64.Wrapper

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Images)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.X25519.Invert.RISCV64 (Op)

private theorem packed_size_even {chunk : Array UInt8} (packed : ChunkPacked chunk) :
    chunk.size % 2 = 0 := by
  unfold ChunkPacked at packed
  rw [packed]
  split <;> decide

private theorem even_image_beforeEven {xs : List (Array UInt8)}
    (sizes : ∀ chunk ∈ xs, chunk.size % 2 = 0) : byteLength xs % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons c tail ih =>
    have h := sizes c List.mem_cons_self
    have rest := ih (fun chunk seen => sizes chunk (List.mem_cons_of_mem _ seen))
    simp only [byteLength, List.flatMap_cons, List.length_append, Array.length_toList] at rest ⊢
    omega

private theorem reachable_fetch {base : Addr} {r : Image} {s : CPU} {op : Op}
    (cert : UserCertificates (familyAt base)) (fetched : (familyAt base).fetch r s = some op) :
    let off := (s.pc - (familyAt base).address r).toNat
    off % 2 = 0 ∧ off + 2 ≤ byteLength ((familyAt base).bytes r) := by
  let images := familyAt base
  let off := (s.pc - images.address r).toNat
  unfold Images.fetch at fetched
  obtain ⟨localOp, decoded, _⟩ := Option.bind_eq_some_iff.mp fetched
  obtain ⟨site⟩ := images.decoded_bytes decoded
  have beforeEven (chunk) (member : chunk ∈ site.before) : chunk.size % 2 = 0 :=
    packed_size_even (cert.packed r chunk (site.partition.symm ▸ List.mem_append_left _ member))
  have before : off = byteLength site.before := by simpa using site.address
  have member : site.bytes ∈ images.bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed := cert.packed r _ member
  have two : 2 ≤ site.bytes.size := by
    unfold ChunkPacked at packed
    rw [packed]
    split <;> decide
  have extent := images.decode_extent decoded
  change off % 2 = 0 ∧ off + 2 ≤ byteLength (images.bytes r)
  exact ⟨before ▸ even_image_beforeEven beforeEven, Nat.le_trans (Nat.add_le_add_left (site.size ▸ two) _) extent⟩

private theorem family_address_even (base : Addr) (aligned : base.toNat % 2 = 0) (r : Image) :
    ((familyAt base).address r).toNat % 2 = 0 := by
  cases r
  · exact aligned
  · change (powBase base).toNat % 2 = 0
    simp only [powBase, exponentiateOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [multiply_address]
    simp only [mulBase, multiplyOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem user_fetch_window {base : Addr} {r : Image} {s : CPU} {op : Op}
    (cert : UserCertificates (familyAt base)) (fetched : (familyAt base).fetch r s = some op)
    (aligned : base.toNat % 2 = 0)
    (executable : s.mem.canExec (codeRegion base r).base (codeRegion base r).bytes = true) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true := by
  let off := (s.pc - (familyAt base).address r).toNat
  have pc : s.pc = (familyAt base).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  obtain ⟨even, fits⟩ := reachable_fetch cert fetched
  have baseEven := family_address_even base aligned r
  rw [pc]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro j size
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp executable (off + j) (by
      change off + j < byteLength ((familyAt base).bytes r) + 2
      omega)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
