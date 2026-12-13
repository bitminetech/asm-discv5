import ImportedProofs.Secp256k1Verify.X86_64.PointGeometry
import Proofs.P256ModPow.X86Memory
import Proofs.KzgFrFromDigest.Encoding

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement written_limbs written_outside)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem write_limbs_view (m : Mem) (p : Val) (w : Words) :
    byteView (writeLimbs m p w) = writeWords (byteView m) p (outputWord w) 4 := by
  simp only [writeLimbs, byteView_write64, writeWords, outputWord]
  rw [BitVec.add_zero]

theorem read_written_scalar (m : Mem) (p : Val) (w : Words) :
    readLimbs (writeLimbs m p w) p = w := written_limbs p w (write_limbs_view m p w)

theorem Entry.scalar_store_frame {s : Cpu} {a : Authority} (h : Entry s a)
    (m : Mem) (off : Nat) (w : Words) (p : Val) (space : off + 32 ≤ 888)
    (away : ¬ (pointSlot s off 32).Contains p) :
    (writeLimbs m ((pointSlot s off 32).base) w).read p = m.read p := by
  have fit : 920 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1808; omega
  exact written_outside _ (regionSlice_valid _ _ _ h.stackRead.extent fit)
    (by change 32 ≤ 32; decide) w (write_limbs_view m _ w) p away

theorem digest_preserved (before after : Mem) (region : Region) (valid : region.Valid) (off : Nat)
    (fits : off + 32 ≤ region.bytes) (stable : ∀ p, region.Contains p → after.read p = before.read p) :
    digestWords (byteView after) (region.base + BitVec.ofNat 64 off) =
      digestWords (byteView before) (region.base + BitVec.ofNat 64 off) := by
  simp only [digestWords, ← reverse_load_word, ← byteView_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [read_word_of_agreement _ _ _ valid stable off (by omega),
    read_word_of_agreement _ _ _ valid stable (off+8) (by omega),
    read_word_of_agreement _ _ _ valid stable (off+16) (by omega),
    read_word_of_agreement _ _ _ valid stable (off+24) (by omega)]

end Discv5.Imported.Secp256k1Verify.X86_64
