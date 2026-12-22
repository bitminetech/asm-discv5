import ImportedProofs.Secp256k1Sign.InitCertificatesRISCV64
namespace Discv5.Init.RISCV64.Expand

open Crypto.Secp256k1.Decompress.RISCV64
open Crypto.Secp256k1
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (affine_projected_user)


open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)


open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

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

private theorem reachable_fetch {ι : Type} {family : Images ι} {r : ι} {s : CPU} {op : Op}
    (cert : UserCertificates family) (fetched : family.fetch r s = some op) :
    let off := (s.pc - family.address r).toNat
    off % 2 = 0 ∧ off + 2 ≤ byteLength (family.bytes r) := by
  let images := family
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

theorem family_address_even (base : Addr) (aligned : base.toNat % 2 = 0) (r : Image) :
    ((imagesAt base).address r).toNat % 2 = 0 := by
  have next (a : Addr) (n : Nat) (ha : a.toNat % 2 = 0) (hn : n % 2 = 0) :
      (a + BitVec.ofNat 64 n).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  cases r with
  | main => exact aligned
  | lift child =>
    cases child with
    | wrapper => exact next _ _ aligned (by decide)
    | power => exact next _ _ (next _ _ aligned (by decide)) (by decide)
    | field k =>
      cases k with
      | mul => exact next _ _ (next _ _ (next _ _ aligned (by decide)) (by decide)) (by decide)
      | add | sub => exact next _ _ (next _ _ aligned (by decide)) (by decide)
  | affine child =>
    cases child with
    | wrapper => exact next _ _ aligned (by decide)
    | leaf k =>
      cases k with
      | power => exact next _ _ (next _ _ aligned (by decide)) (by decide)
      | multiply => exact next _ _ (next _ _ (next _ _ aligned (by decide)) (by decide)) (by decide)

theorem linked_user_window {ι : Type} {family : Images ι} {r : ι} {s : CPU} {op : Op}
    (cert : UserCertificates family) (fetched : family.fetch r s = some op)
    (aligned : ∀ r, (family.address r).toNat % 2 = 0)
    (executable : s.mem.canExec (family.address r) (byteLength (family.bytes r) + 2) = true) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true := by
  let off := (s.pc - family.address r).toNat
  have pc : s.pc = family.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  obtain ⟨even, fits⟩ := reachable_fetch cert fetched
  have baseEven := aligned r
  rw [pc]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro j size
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp executable (off + j) (by
      omega)

set_option maxRecDepth 60000 in
theorem linked_user_step {ι : Type} {family : Images ι} {r : ι} {s : CPU} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (cert : UserCertificates family) (loaded : Loaded family s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (fetched : family.fetch r s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
  let images := family
  let off := (s.pc - images.address r).toNat
  have atPC : s.pc = images.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  have d : ∃ localOp, images.decode r off = some localOp := by
    unfold Images.fetch at fetched
    obtain ⟨found, h, _⟩ := Option.bind_eq_some_iff.mp fetched
    exact ⟨found, h⟩
  obtain ⟨localOp, h⟩ := d
  have same : localOp = op := Option.some.inj ((images.fetch_loaded loaded atPC
    (s.pc - images.address r).isLt h).symm.trans fetched)
  subst localOp
  obtain ⟨site⟩ := images.decoded_bytes h
  have member : site.bytes ∈ images.bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have code := loaded.bytes r
  have certificate := cert.decoder r m profile _ (DecodedBytes.live_chunk site code).1
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code atPC
    (cert.packed r _ member) certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ :=
    affine_projected_user view even (cert.valid r _ _ member site.decoded) nextProfile data
      (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.Init.RISCV64.Expand
