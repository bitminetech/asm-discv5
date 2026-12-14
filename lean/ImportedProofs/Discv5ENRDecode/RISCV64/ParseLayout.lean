import ImportedProofs.Discv5ENRDecode.RISCV64.ParseGrant
import ImportedProofs.Discv5RLPDecode.RISCV64
import RlpProofs.Word

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Rlp.Layout (WordAt ByteListAt Sized word_byte write_word_at)

variable {linked : LinkedImage} {s t : CPU} {size : Nat} {input : ByteList}

def tableRegion (s : CPU) : Region := ⟨s.reg 11 + 480#64, 9624⟩
def parseRequest (s : CPU) (input : ByteList) (admitted : 0 < input.bytes.size ∧ input.bytes.size ≤ 300) :
    Discv5.RLPDecode.Invocation where
  site := .enr
  encoded := inputBuffer s input
  items := tableRegion s
  bytes := input.bytes
  offset := input.offset
  admitted := admitted
  capacity := rfl
  messageDescriptor := by intro h; cases h

theorem Buffers.table_valid (b : Buffers s input size) (enough : 10240 ≤ size) :
    (tableRegion s).Valid :=
  regionSlice_valid _ 480 9624 b.scratch.valid (by change 480 + 9624 ≤ size; omega)

theorem Buffers.table_inside (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∀ a, (tableRegion s).Contains a → (scratchBuffer s size).Contains a :=
  regionSlice_inside _ 480 9624 b.scratch.valid (by change 480 + 9624 ≤ size; omega)

theorem Buffers.input_fits (b : Buffers s input size) : input.size < 2^64 := by
  have fit : (s.reg 10).toNat + input.size ≤ 2^64 := b.record.valid
  by_contra over
  have atOutput : (outputBuffer s).Contains (s.reg 12) :=
    ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 3208)⟩
  apply b.inputOutput _ ⟨?_, atOutput⟩
  change (s.reg 10).toNat ≤ (s.reg 12).toNat ∧ (s.reg 12).toNat < (s.reg 10).toNat + input.size
  have := (s.reg 12).isLt
  omega

theorem word_from_read (m : Memory) (a : Addr) (off n : Nat) (fit : n < 2^64)
    (eq : m.read64 (a + BitVec.ofNat 64 off) = BitVec.ofNat 64 n) : WordAt m.read8 a off n := by
  refine ⟨fit, ?_⟩
  intro k
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← Crypto.HMACSHA256.ARM64.read64_byte, eq, word_byte _ _ fit]

theorem parser_outside (args : ParserArgs linked s input t)
    (b : Buffers s input size) (enough : 10240 ≤ size) {a : Addr}
    (apart : ¬(tableRegion s).Contains a) :
    t.mem.cells a = (cleared (zeroStart linked s)).mem.cells a := by
  have outside : 9624 ≤ (a - (s.reg 11 + 480#64)).toNat :=
    caller_outside_delta _ (b.table_valid enough) _ apart
  rw [args.memory]
  exact write64_cells_outside _ _ _ _ (by omega)

theorem parser_input (args : ParserArgs linked s input t)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (call : AtZero linked s (zeroStart linked s)) :
    ByteListAt t.mem.read8 (inputBuffer s input) input.offset input.bytes := by
  have bytes := b.bytes.preserved b.inputLayout (Nat.le_refl _) b.record.valid
    (after := t.mem) (fun a h =>
      (parser_outside args b enough (fun hit => b.inputScratch a ⟨h, b.table_inside enough a hit⟩)).trans
      (zero_input call b h))
  obtain ⟨header, align, extent, payload⟩ := b.inputLayout
  refine ⟨⟨⟨b.record.valid, b.arguments 10 (by simp), Nat.le_trans (by decide : 8 ≤ 24) b.header_fits,
      word_from_read _ _ _ _ b.input_fits ?_⟩, header, align, ?_,
      word_from_read _ _ _ _ (lt_of_le_of_lt extent b.input_fits) bytes.offset,
      word_from_read _ _ _ _ b.data_fits bytes.count⟩, ?_⟩
  · rw [BitVec.add_zero]; exact bytes.size
  · change input.offset + 1 * input.bytes.size ≤ input.size
    omega
  · intro i
    simpa only [getElem!_pos input.bytes i.val i.isLt] using bytes.bytes i

theorem parser_sized (args : ParserArgs linked s input t)
    (b : Buffers s input size) (enough : 10240 ≤ size) :
    Sized t.mem.read8 (tableRegion s) := by
  refine ⟨b.table_valid enough, ?_, by change 8 ≤ 9624; decide, ?_⟩
  · have aligned := b.arguments 11 (by simp)
    change (s.reg 11 + 480#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change ((s.reg 11).toNat + 480) % 2^64 % 8 = 0
    omega
  · rw [args.memory]
    simpa only [BitVec.add_zero] using
      write_word_at (cleared (zeroStart linked s)).mem (s.reg 11 + 480#64) 0 9624 (by decide)

end Discv5.ENRDecode.RISCV64
