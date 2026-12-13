import ImportedProofs.Secp256k1Verify.X86_64.PrepareGrants
import ImportedProofs.Secp256k1Verify.X86_64.CallView

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 byteView_read)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView load_stack_word)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem Entry.copy_frame {s : Cpu} {a : Authority} (h : Entry s a)
    (u : Mem) (dest n : Nat) (words : Nat → Val) (fits : dest + 8*n ≤ 888)
    (p : Val) (away : ¬ (pointSlot s dest (8*n)).Contains p) :
    (writes u (pointSlot s dest (8*n)).base words n).read p = u.read p := by
  have extent := regionSlice_valid (stack s) (920 + dest) (8*n) h.stackRead.extent
    (by change _ ≤ 1808; omega)
  have delta := caller_outside_delta _ extent p away
  rw [← byteView_read, ← byteView_read, writes_byteView]
  exact Crypto.ARM64.Imported.read8_of_cell p (writeWords_outside _ _ _ _ _ delta)

theorem Entry.copied_local_word {s u : Cpu} {a : Authority} (h : Entry s a)
    (m : Mem) (dest image n i : Nat) (fits : image + 8*n ≤ 0x1998)
    (index : i+4 ≤ n) (stable : ∀ p, (linked s).Contains p → m.read p = s.mem.read p)
    (memory : u.mem = writes m (pointSlot s dest (8*n)).base
      (fun j => m.readSize .q (s.rip + BitVec.ofNat 64 (image + 8*j))) n) :
    localWord s u (dest + 8*i) = (readLimbs s.mem (s.rip + BitVec.ofNat 64 (image+8*i))).value := by
  have word (j : Nat) (bound : j < n) :
      u.mem.readSize .q ((pointSlot s dest (8*n)).base + BitVec.ofNat 64 (8*j)) =
        s.mem.readSize .q (s.rip + BitVec.ofNat 64 (image+8*j)) := by
    rw [memory, Nat.mul_comm 8 j, load_stack_word _ _ _ _ _ bound (by omega)]
    rw [Nat.mul_comm j 8]
    exact read_word_of_agreement s.mem m (linked s) h.image.extent stable (image+8*j)
      (by change _ ≤ 0x1998; omega)
  have target (d : Nat) : (pointSlot s (dest+8*i) 32).base + BitVec.ofNat 64 (8*d) =
      (pointSlot s dest (8*n)).base + BitVec.ofNat 64 (8*(i+d)) := by
    simp only [point_slot_base, BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  have src (d : Nat) : s.rip + BitVec.ofNat 64 (image+8*i) + BitVec.ofNat 64 (8*d) =
      s.rip + BitVec.ofNat 64 (image+8*(i+d)) := by
    simp only [BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  have atWord (d : Nat) (small : d < 4) :
      u.mem.readSize .q ((pointSlot s (dest+8*i) 32).base + BitVec.ofNat 64 (8*d)) =
        s.mem.readSize .q (s.rip + BitVec.ofNat 64 (image+8*i) + BitVec.ofNat 64 (8*d)) := by
    rw [target, src]
    exact word (i+d) (by omega)
  have d0 := atWord 0 (by decide)
  norm_num only at d0
  simp only [BitVec.add_zero] at d0
  unfold localWord readLimbs
  rw [d0, atWord 1 (by decide), atWord 2 (by decide), atWord 3 (by decide)]

end Discv5.Imported.Secp256k1Verify.X86_64
