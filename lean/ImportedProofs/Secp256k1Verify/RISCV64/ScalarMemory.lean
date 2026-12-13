import ImportedProofs.Secp256k1Verify.RISCV64.PointGeometry
import Proofs.P256ModPow.RISCVProductProgress
import Proofs.KzgFrFromDigest.Encoding

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.RISCV64 (read_word_of_agreement)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem read_written_scalar (m : Memory) (p : Addr) (w : Words) :
    readLimbs (writeLimbs m p w) p = w := by
  have first := writeWords_word m p (wordAt w) 4 0 (by decide) (by decide)
  have second := writeWords_word m p (wordAt w) 4 1 (by decide) (by decide)
  have third := writeWords_word m p (wordAt w) 4 2 (by decide) (by decide)
  have fourth := writeWords_word m p (wordAt w) 4 3 (by decide) (by decide)
  change (writeWords m p (wordAt w) 4).read64 (p + 0#64) = w.low at first
  rw [BitVec.add_zero] at first
  unfold readLimbs writeLimbs
  rw [first, second, third, fourth]
  cases w
  rfl

theorem Entry.scalar_store_frame {s : CPU} (h : Entry s) (m : Memory) (off : Nat) (w : Words)
    (p : Addr) (space : off + 32 ≤ 944) (away : ¬ (pointSlot s off 32).Contains p) :
    (writeLimbs m (pointSlot s off 32).base w).cells p = m.cells p := by
  have fit : 992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  exact writeWords_outside _ _ _ 4 p (caller_outside_delta _ (regionSlice_valid _ _ _ h.stackRead.extent fit) p away)

theorem digest_preserved (before after : Memory) (region : Region) (valid : region.Valid) (off : Nat)
    (fits : off + 32 ≤ region.bytes) (stable : ∀ p, region.Contains p → after.cells p = before.cells p) :
    digestWords after (region.base + BitVec.ofNat 64 off) =
      digestWords before (region.base + BitVec.ofNat 64 off) := by
  simp only [digestWords, ← reverse_load_word, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [read_word_of_agreement _ _ _ valid stable off (by omega),
    read_word_of_agreement _ _ _ valid stable (off+8) (by omega),
    read_word_of_agreement _ _ _ valid stable (off+16) (by omega),
    read_word_of_agreement _ _ _ valid stable (off+24) (by omega)]

end Discv5.Imported.Secp256k1Verify.RISCV64
