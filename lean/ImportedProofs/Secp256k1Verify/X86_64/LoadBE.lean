import ImportedProofs.Secp256k1Verify.X86_64.Replay
import Proofs.KzgFrFromDigest.X86Entry

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.P256.ModAdd (Words)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def readBE4 (base : GPR) (off : Nat) (highWidth : Nat) : List Instr :=
  [loadWord .r11 base (BitVec.ofNat 64 off) highWidth, ⟨.bswap .q .r11, 3⟩,
   loadWord .r10 base (BitVec.ofNat 64 (off + 8)) 4, ⟨.bswap .q .r10, 3⟩,
   loadWord .r9 base (BitVec.ofNat 64 (off + 16)) 4, ⟨.bswap .q .r9, 3⟩,
   loadWord .r8 base (BitVec.ofNat 64 (off + 24)) 4, ⟨.bswap .q .r8, 3⟩]

def words (s : Cpu) : Words :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

theorem read_r_code : checkPath 0x3b (readBE4 .r14 0 3) = true := by decide +kernel
theorem read_s_code : checkPath 0xa9 (readBE4 .r14 32 4) = true := by decide +kernel
theorem read_hash_code : checkPath 0x11f (readBE4 .r13 0 4) = true := by decide +kernel

private theorem swap_effect (s : Cpu) (d : GPR) (live : s.ms = none) :
    step ⟨.bswap .q d, 3⟩ s = {s with
      regs := s.regs.set d (Arm64.rev64 (s.regs.get d)),
      rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word]

structure LoadedWords (s t : Cpu) (base : GPR) (off highWidth : Nat) : Prop where
  value : words t = digestWords (byteView s.mem) (s.regs.get base + BitVec.ofNat 64 off)
  rip : t.rip = s.rip + BitVec.ofNat 64 (highWidth + 24)
  mem : t.mem = s.mem
  live : t.ms = s.ms
  other : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r

set_option linter.unusedSimpArgs false in
theorem read_be {s : Cpu} (live : s.ms = none) (base : GPR) (off highWidth : Nat)
    (nine : base ≠ .r9) (ten : base ≠ .r10) (eleven : base ≠ .r11) :
    LoadedWords s (execute (readBE4 base off highWidth) s) base off highWidth := by
  simp only [readBE4, execute, List.foldl_cons, List.foldl_nil]
  rw [load_word_effect _ .r11 _ _ _ live]
  rw [swap_effect _ .r11 (by exact live)]
  rw [load_word_effect _ .r10 _ _ _ (by exact live)]
  rw [swap_effect _ .r10 (by exact live)]
  rw [load_word_effect _ .r9 _ _ _ (by exact live)]
  rw [swap_effect _ .r9 (by exact live)]
  rw [load_word_effect _ .r8 _ _ _ (by exact live)]
  rw [swap_effect _ .r8 (by exact live)]
  constructor
  · simp [words, digestWords, ← reverse_load_word, byteView_read64, BitVec.ofNat_add, BitVec.add_assoc,
      Regs.get_set_same, Regs.get_set_ne, Ne.symm nine, Ne.symm ten, Ne.symm eleven]
  · simp only [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  · rfl
  · rfl
  · intro r a b c d
    simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

end Discv5.Imported.Secp256k1Verify.X86_64
