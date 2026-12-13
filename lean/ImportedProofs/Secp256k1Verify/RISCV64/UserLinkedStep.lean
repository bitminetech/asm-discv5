import ImportedProofs.Secp256k1Verify.RISCV64.Replay
import ImportedProofs.Secp256k1LiftX.RISCV64.UserFetchWindow
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserFetchWindow
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserFetchWindow
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointMul.RISCV64.UserFetchWindow
import ImportedProofs.Secp256k1PointMul.RISCV64.UserCertificates

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open LeanRV64D
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def fetchRegion (base : Addr) (image : Image) : Region :=
  ⟨(images base).address image, byteLength ((images base).bytes image) + 2⟩

private theorem size_even (chunk : Array UInt8) (present : chunk ∈ instructions) :
    chunk.size % 2 = 0 := by
  have packed := wrapper_chunk_packed chunk present
  unfold ChunkPacked at packed
  rw [packed]
  split <;> decide

private theorem bytes_even {chunks : List (Array UInt8)}
    (inside : ∀ chunk ∈ chunks, chunk ∈ instructions) : byteLength chunks % 2 = 0 := by
  induction chunks with
  | nil => rfl
  | cons c rest ih =>
    have even := size_even c (inside c List.mem_cons_self)
    have tail := ih (fun chunk hit => inside chunk (List.mem_cons_of_mem _ hit))
    simp only [byteLength, List.flatMap_cons, List.length_append, Array.length_toList] at tail ⊢
    omega

theorem wrapper_window {base : Addr} {s : CPU} {op : Op}
    (fetched : (wrapperImage base).fetch () s = some op)
    (aligned : base.toNat % 2 = 0)
    (executable : s.mem.canExec base (byteLength instructions + 2) = true) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true := by
  let off := (s.pc - base).toNat
  have pc : s.pc = base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  unfold Images.fetch at fetched
  obtain ⟨localOp, d, _⟩ := Option.bind_eq_some_iff.mp fetched
  obtain ⟨site⟩ := (wrapperImage base).decoded_bytes d
  have before : off = byteLength site.before := by
    simpa only [Nat.zero_add] using site.address
  have partition : instructions = site.before ++ site.bytes :: site.after := site.partition
  have even : off % 2 = 0 := before ▸ bytes_even (fun c hit =>
    partition.symm ▸ List.mem_append_left _ hit)
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed := wrapper_chunk_packed _ member
  have two : 2 ≤ site.bytes.size := by
    unfold ChunkPacked at packed
    rw [packed]
    split <;> decide
  have limit : off + localOp.width ≤ byteLength instructions := (wrapperImage base).decode_extent d
  have fits : off + 2 ≤ byteLength instructions := Nat.le_trans (Nat.add_le_add_left (site.size ▸ two) _) limit
  rw [pc]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro j size
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp executable (off + j) (by omega)

private theorem add_base_even {base : Addr} (aligned : base.toNat % 2 = 0)
    (off : Nat) (even : off % 2 = 0) : (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_address_even {base : Addr} (aligned : base.toNat % 2 = 0)
    (r : Secp256k1PointAdd.RISCV64.Image) :
    ((Secp256k1PointAdd.RISCV64.familyAt base).address r).toNat % 2 = 0 := by
  cases r with
  | wrapper => exact aligned
  | child operation => exact add_base_even aligned _ (by cases operation <;> decide)

private theorem multiply_address_even {base : Addr} (aligned : base.toNat % 2 = 0)
    (r : Secp256k1PointMul.RISCV64.Image) :
    ((Secp256k1PointMul.RISCV64.familyAt base).address r).toNat % 2 = 0 := by
  cases r with
  | wrapper => exact aligned
  | add part => exact add_address_even (add_base_even aligned _ (by decide)) part
  | double part =>
    have shifted := add_base_even aligned Secp256k1PointMul.RISCV64.doubleOffset (by decide)
    cases part with
    | wrapper => exact shifted
    | child operation => exact add_base_even shifted _ (by cases operation <;> decide)

theorem linked_user_window {base : Addr} {r : Image} {s : CPU} {op : Op}
    (fetched : (images base).fetch r s = some op) (aligned : base.toNat % 2 = 0)
    (executable : s.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true := by
  cases r with
  | verify => exact wrapper_window fetched aligned executable
  | lift routine =>
    exact Secp256k1LiftX.RISCV64.user_fetch_window
      (Secp256k1LiftX.RISCV64.user_certificates (base + 0x750#64)) fetched
      (add_base_even aligned 0x750 (by decide)) executable
  | multiply part =>
    exact Secp256k1PointMul.RISCV64.user_fetch_window
      (Secp256k1PointMul.RISCV64.user_certificates (base + 0xa20#64)) fetched
      (multiply_address_even (add_base_even aligned 0xa20 (by decide)) part) executable
  | add part =>
    exact Secp256k1PointAdd.RISCV64.user_fetch_window
      (Secp256k1PointAdd.RISCV64.user_certificates (base + 0xb80#64)) fetched
      (add_address_even (add_base_even aligned 0xb80 (by decide)) part) executable
  | affine part =>
    exact Secp256k1PointAffine.RISCV64.user_fetch_window
      (Secp256k1PointAffine.RISCV64.affine_user_certificates (base + 0x1010#64)) fetched
      (add_base_even aligned 0x1010 (by decide)) executable

set_option maxRecDepth 60000 in
theorem linked_user_step {base : Addr} {r : Image} {s : CPU} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (code : Loaded (images base) s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (fetched : (images base).fetch r s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
  cases r with
  | verify =>
    exact wrapper_user_step (loaded_wrapper code) view profile nextProfile fetch data fetched even executable allowed
  | lift routine =>
    exact Secp256k1LiftX.RISCV64.user_lift_step
      (loaded_lift code) view profile nextProfile fetch data fetched even executable allowed
  | multiply part =>
    exact Secp256k1PointMul.RISCV64.user_step
      (Secp256k1PointMul.RISCV64.user_certificates (base + 0xa20#64))
      (loaded_multiply code) view profile nextProfile fetch data fetched even executable allowed
  | add part =>
    exact Secp256k1PointAdd.RISCV64.user_double_step
      (Secp256k1PointAdd.RISCV64.user_certificates (base + 0xb80#64))
      (loaded_add code) view profile nextProfile fetch data fetched even executable allowed
  | affine part =>
    exact Secp256k1PointAffine.RISCV64.user_affine_step
      (Secp256k1PointAffine.RISCV64.affine_user_certificates (base + 0x1010#64))
      (loaded_affine code) view profile nextProfile fetch data fetched even executable allowed

end Discv5.Imported.Secp256k1Verify.RISCV64
