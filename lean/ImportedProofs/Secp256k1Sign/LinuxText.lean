import ImportedProofs.Secp256k1Sign.LinuxMacRun
import ImportedProofs.Secp256k1Sign.LinuxRetire

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent codeEnd image callerImage)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.Secp256k1 Crypto.Secp256k1.Sign
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength CodeLoaded)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldImage)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq caller_region_contains_offset)
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000

/-- The virtual mappings need no physical board address restriction. -/
structure Mapping {I : Type} (imgs : Images I) (initial : CPU) : Prop where
  aligned : ∀ r, (imgs.address r).toNat % 2 = 0
  executable : ∀ r, initial.mem.canExec (imgs.address r) (byteLength (imgs.bytes r) + 2) = true

structure LinuxText (base : Addr) (initial : CPU) : Prop where
  parent : Mapping (program base) initial
  product : Mapping (PointMul.RISCV64.imagesAt (base + destination .multiply)) initial
  inverse : Mapping (PointAffine.RISCV64.imagesAt (base + destination .affine)) initial
  field : ∀ j, (∃ b, (scalarAt j).right = some b) →
    (fieldAddr base j).toNat % 2 = 0 ∧
    initial.mem.canExec (fieldAddr base j) (byteLength (fieldImage (fieldKind j)) + 2) = true
  shaFits : (callerImage (shaAddress (base + destination .mac))).Valid
  shaAligned : (shaAddress (base + destination .mac)).toNat % 8 = 0

structure Live (base : Addr) (s : CPU) : Prop where
  loaded : ImagesLoaded base s
  field : ∀ j, (∃ b, (scalarAt j).right = some b) →
    CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (fieldAddr base j) (fieldImage (fieldKind j))
  digest : EntrySailText (base + destination .mac) s
  immutable : ∀ p, linkedText base p → ((s.mem.perm p).w && !(s.mem.perm p).x) = false

variable {base : Addr} {s t initial : CPU} {scope : BorrowScope}

private theorem retain {I : Type} {imgs : Images I} (code : Loaded imgs s.mem)
    (eq : ∀ p, padded imgs p → t.mem.cells p = s.mem.cells p) : Loaded imgs t.mem := by
  have cells (r : I) (j : Nat) (h : j < byteLength (imgs.bytes r) + 2) := eq _ ⟨r,j,h,rfl⟩
  constructor
  · intro r i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells r i (by omega)))).trans (code.bytes r i hi)
  · intro r i hi
    simpa only [Arm64.Memory.perm,cells r i (by omega)] using code.readOnly r i hi

private theorem retain_digest {a : Addr} (h : EntrySailText a s) (fits : (callerImage (shaAddress a)).Valid)
    (eq : ∀ p, linkedCode a p ∨ hmacSailPaddedText a p → t.mem.cells p = s.mem.cells p) :
    EntrySailText a t := by
  have shaFits : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
  have cells (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      t.mem.cells (shaAddress a + BitVec.ofNat 64 j) = s.mem.cells (shaAddress a + BitVec.ofNat 64 j) :=
    eq _ (.inl (.inl (caller_region_contains_offset (callerImage (shaAddress a)) fits j hj)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    exact (read8_of_cell _ (cells j hj)).trans (h.shaLoaded j hj)
  · intro j hj
    simpa only [Arm64.Memory.perm,cells j hj] using h.shaReadOnly j hj
  · exact (canExec_cells_eq _ _ _ _ (fun j hj => cells j (Nat.lt_of_lt_of_le hj shaFits))).trans h.shaExec
  · intro r family
    exact (canExec_cells_eq _ _ _ _ (fun j hj =>
      eq _ (.inr ⟨r,family,j,hj,rfl⟩))).trans (h.localExec r family)
  · intro r family j
    exact (read8_of_cell _ (eq _ (.inr ⟨r,family,r.image.size + j.val,by omega,rfl⟩))).trans (h.suffix r family j)

theorem Live.after {c : Nested base} (h : Live base s) (loan : Loan c scope)
    (placement : LinuxText base initial) (pres : KeepsText scope s t) : Live base t := by
  have eq (p) (hp : linkedText base p) :=
    pres p (loan.held p (.inl (.inl hp))) (h.immutable p hp)
  refine ⟨⟨retain h.loaded.parent (fun p hp => eq p (.inr (.inr (.inl hp)))),
    retain h.loaded.product (fun p hp => eq p (.inr (.inr (.inr (.inl hp))))),
    retain h.loaded.inverse (fun p hp => eq p (.inr (.inr (.inr (.inr (.inl hp))))))⟩, ?_,
    retain_digest h.digest placement.shaFits (fun p hp =>
      eq p (hp.elim Or.inl (fun x => .inr (.inl x)))), ?_⟩
  · intro j active i hi
    have cells := eq (fieldAddr base j + BitVec.ofNat 64 i)
      (.inr (.inr (.inr (.inr (.inr ⟨j,active,i,by omega,rfl⟩)))))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cells)).trans (h.field j active i hi)
  · intro p hp
    simpa only [Arm64.Memory.perm,eq p hp] using h.immutable p hp

end Discv5.IDSign.RISCV64.Linux
