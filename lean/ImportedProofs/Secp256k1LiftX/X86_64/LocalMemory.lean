import ImportedProofs.Secp256k1LiftX.X86_64.FieldCall

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModAdd.X86_64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Mul.X86_64 (writes_byteView)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldMemory)

theorem limbs_at_writes {m : Mem} {initial : Arm64.Memory} {base : Val} {value : Words}
    (formed : byteView m = writeLimbs initial base value) :
    readLimbs m base = value := by
  have word (i : Nat) (within : i < 4) :
      m.readSize .q (base + BitVec.ofNat 64 (8 * i)) = wordAt value i := by
    rw [byteView_read64, formed]
    exact writeWords_word _ _ _ 4 i within (by decide)
  cases value
  simp only [readLimbs]
  have q0 := word 0 (by decide)
  have q1 := word 1 (by decide)
  have q2 := word 2 (by decide)
  have q3 := word 3 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero, wordAt] at q0 q1 q2 q3
  rw [q0, q1, q2, q3]

theorem field_readback {s t : Cpu} {op words} (h : FieldEffect op s t words) :
    readLimbs t.mem (s.regs.get .rdi) = words := limbs_at_writes h.memory

theorem local_readback {s t : Cpu} {off words len} (h : LocalWrite s t off words len) :
    readLimbs t.mem (s.regs.get .rsp + off) = words := by
  apply limbs_at_writes (initial := byteView s.mem)
  rw [h.memory, writes_byteView]
  rfl

theorem limbs_unchanged {m n : Mem} {p : Val}
    (same : ∀ i < 32, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    readLimbs m p = readLimbs n p := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      m.readSize .q (p + BitVec.ofNat 64 off) = n.readSize .q (p + BitVec.ofNat 64 off) := by
    unfold Mem.readSize
    apply Mem.readN_congr
    intro i inside
    have hi : i < 8 := inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)
  have q0 := word 0 (by decide)
  simp only [BitVec.add_zero] at q0
  unfold readLimbs
  rw [q0, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside)
open Crypto.X86_64 (byteView_write64)

theorem Called.keeps_byte {site : CallSite} {base : Val} {s t : Cpu}
    (h : Called site base s t) (p : Val)
    (apart : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) : t.mem.read p = s.mem.read p := by
  change (byteView t.mem).read8 p = (byteView s.mem).read8 p
  rw [h.memory, byteView_write64]
  exact read8_of_cell p (write64_cells_outside _ _ _ _ apart)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem field_keeps_byte {s t : Cpu} {op words} (h : FieldEffect op s t words) (p : Val)
    (result : 32 ≤ (p - s.regs.get .rdi).toNat)
    (scratch : op = .mul → 48 ≤ (p - savedBase s).toNat) : t.mem.read p = s.mem.read p := by
  change (byteView t.mem).read8 p = (byteView s.mem).read8 p
  rw [h.memory]
  have same := read8_of_cell p (writeWords_outside (fieldMemory op s) (s.regs.get .rdi) (wordAt words) 4 p result)
  refine same.trans ?_
  cases op
  · change (pushedMemory s 6).read p = s.mem.read p
    exact (congrArg (fun m : Mem => m.read p) (frame_saved_memory .entry s).symm).trans
      (frame_saved_outside .entry s p (scratch rfl))
  · exact read8_of_cell p (writeWords_outside _ _ _ 4 p result)
  · exact read8_of_cell p (writeWords_outside _ _ _ 4 p result)

end Discv5.Imported.Secp256k1LiftX.X86_64
