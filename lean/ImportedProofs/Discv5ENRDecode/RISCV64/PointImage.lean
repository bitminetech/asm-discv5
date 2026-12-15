import ImportedProofs.Discv5ENRDecode.RISCV64.PointRun
import ImportedProofs.Discv5ENRDecode.RISCV64.Frozen

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace Point

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Discv5.Imported.Secp256k1Decompress.RISCV64
  (Entry CallableEntry images scope stack fetchRegion LiftTable image_fits image_address)
variable {s u v : CPU} {base : Addr} {image : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}

def text (base : Addr) : Region := ⟨base, 0x2b58⟩

structure Mapped (base : Addr) (s : CPU) : Prop where
  loaded : Loaded (images base) s.mem
  grants : ∀ r, CodeGrants ((images base).bytes r) ((images base).address r) s
  fetch : ∀ r, s.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true
  table : LiftTable {s with pc := base}
  inverse : (readLimbs s.mem (base + 0x2b18#64)).value = Discv5.Imported.Secp256k1PointAffine.inverseExponent
  read : Readable s.mem (text base)
  fixed : ∀ p, (text base).Contains p → s.mem.canWrite p 1 ≠ true

theorem Mapped.after (h : Mapped base s) (f : Frozen s u) (perm : SamePermission s u) :
    Mapped base u := by
  have extent := h.read.valid
  have cells := fun p hit => f p (h.fixed p hit)
  have limbs (offset : Nat) (fit : offset + 32 ≤ 0x2b58) :
      (readLimbs u.mem (base + BitVec.ofNat 64 offset)).value =
        (readLimbs s.mem (base + BitVec.ofNat 64 offset)).value :=
    congrArg (fun x => x.value) (read_limbs_of_agreement s.mem u.mem (regionSlice (text base) offset 32)
      (regionSlice_valid _ _ _ extent fit) (by change 32 ≤ 32; decide)
      (fun p hit => cells p (regionSlice_inside _ _ _ extent fit p hit)))
  have word := read_word_of_agreement s.mem u.mem (text base) extent cells 0x29e8
    (by change 0x29e8 + 8 ≤ 0x2b58; decide)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, (limbs 0x2b18 (by decide)).trans h.inverse, ⟨extent, ?_⟩, ?_⟩
  · intro r i hi
    have hit : (text base).Contains ((images base).address r + BitVec.ofNat 64 i) := by
      have fit := image_fits base r
      have lt : i < (fetchRegion base r).bytes := by change i < byteLength ((images base).bytes r) + 2; omega
      rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ extent _ (by change _ < 0x2b58; omega)
    change UInt8.ofBitVec (u.mem.read8 _) = _
    rw [read8_of_cell _ (cells _ hit)]
    exact h.loaded.bytes r i hi
  · intro r i hi
    change ((u.mem.perm _).w && !(u.mem.perm _).x) = false
    rw [← perm]
    exact h.loaded.readOnly r i hi
  · intro r
    exact ⟨(h.grants r).align, (sameExec perm _ _).trans (h.grants r).executable⟩
  · intro r
    exact (sameExec perm _ _).trans (h.fetch r)
  · exact ⟨(limbs 0x29c8 (by decide)).trans h.table.modulus,
      (congrArg BitVec.toNat word).trans h.table.inverse,
      (limbs 0x2a10 (by decide)).trans h.table.r2, (limbs 0x2af8 (by decide)).trans h.table.seven,
      (limbs 0x29f0 (by decide)).trans h.table.one, (limbs 0x2b38 (by decide)).trans h.table.exponent⟩
  · intro a hit
    rw [(cells_permit _ _ (cells a hit)).1]; exact h.read.reads _ hit
  · intro a hit
    rw [(cells_permit _ _ (cells a hit)).2]; exact h.fixed _ hit

end Point

end Discv5.ENRDecode.RISCV64
