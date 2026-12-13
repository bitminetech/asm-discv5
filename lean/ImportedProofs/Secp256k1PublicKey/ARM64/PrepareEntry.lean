import ImportedProofs.Secp256k1PublicKey.ARM64.PrepareMemory
import ImportedProofs.Secp256k1PublicKey.ARM64.EntryMemory

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1PointAdd.ARM64 (Readable Writable read_block write_block)

def localFrame (s : State) : Region := stackRegion s.sp 384
def generatorXYTable (base : Addr) : Region := ⟨base + 0x1c18#64, 64⟩
def generatorZTable (base : Addr) : Region := ⟨base + 0x1b70#64, 32⟩

structure PrepareEntry (base : Addr) (s : State) : Prop where
  localWritable : Writable (localFrame s) s.mem
  xyValid : (generatorXYTable base).Valid
  xyReadable : Readable (generatorXYTable base) s.mem
  zValid : (generatorZTable base).Valid
  zReadable : Readable (generatorZTable base) s.mem

theorem PrepareEntry.resources {base : Addr} {s t : State}
    (entry : EntryMemory base s) (extra : PrepareEntry base s)
    (dispatched : Dispatched base s t) (accepted : validScalar (Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x0)).value) :
    PrepareResources t := by
  have aligned : t.spAligned = true := by
    change (t.sp &&& 15#64 == 0#64) = true
    rw [dispatched.stack]
    exact beq_iff_eq.mpr (mask_aligned _ (stackRegion_aligned _ 384 entry.aligned (by decide) entry.available))
  have pc : t.pc = base + 0x74#64 := by
    rw [dispatched.pc, if_pos accepted]
  have stackValid : (localFrame s).Valid := stackRegion_valid _ _ entry.available
  have localWrite : Writable (localFrame s) t.mem := by
    intro p within
    rw [dispatched.memory]
    exact (writeWords_canWrite _ _ _ 12 _ _).trans (extra.localWritable p within)
  have carryRead (r : Region) (readable : Readable r s.mem) : Readable r t.mem := by
    intro p within
    rw [dispatched.memory]
    exact writeWords_canRead _ _ _ 12 _ _ (readable p within)
  have slots (off : Nat) (fits : off + 32 ≤ 384) :
      WriteBlock t.mem (t.sp + BitVec.ofNat 64 off) := by
    rw [dispatched.stack]
    exact write_block stackValid localWrite off fits
  refine ⟨aligned, ?_, ?_, ?_, ?_, slots 32 (by decide), slots 64 (by decide), slots 96 (by decide)⟩
  · simpa using slots 0 (by decide)
  · rw [pc]
    have h := read_block extra.xyValid (carryRead _ extra.xyReadable) 0 (by change 0 + 32 ≤ 64; decide)
    simpa [generatorXYTable, BitVec.add_assoc] using h
  · rw [pc]
    have h := read_block extra.xyValid (carryRead _ extra.xyReadable) 32 (by change 32 + 32 ≤ 64; decide)
    simpa [generatorXYTable, BitVec.add_assoc] using h
  · rw [pc]
    have h := read_block extra.zValid (carryRead _ extra.zReadable) 0 (by change 0 + 32 ≤ 32; decide)
    simpa [generatorZTable, BitVec.add_assoc] using h

end Discv5.Imported.Secp256k1PublicKey.ARM64
