import ImportedProofs.Discv5ENRDecode.RISCV64.Sequence

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Rlp.Reference (Record recordAt WellFormed)

variable {s u v : CPU} {linked : LinkedImage} {rows : Array Record} {size : Nat} {input : ByteList}

def wireAddr (s : CPU) (input : ByteList) (i : Nat) :=
  s.reg 10 + BitVec.ofNat 64 (input.offset + i)

structure Wire (s u : CPU) (input : ByteList) : Prop where
  read : ∀ i, i < input.bytes.size → u.mem.canRead (wireAddr s input i) 1 = true
  bytes : ∀ i, i < input.bytes.size → u.mem.read8 (wireAddr s input i) = input.bytes.data[i]!.toBitVec

theorem Buffers.wire_inside (b : Buffers s input size) {i : Nat} (fit : i < input.bytes.size) :
    (inputBuffer s input).Contains (wireAddr s input i) := by
  obtain ⟨_, _, _, bound⟩ := b.inputLayout
  exact caller_region_contains_offset _ b.record.valid (input.offset + i) (by change _ < input.size; omega)

theorem Parsed.wire (p : Parsed linked s input size u)
    (call : AtZero linked s (zeroStart linked s)) : Wire s u input := by
  have zeroOutside {i : Nat} (h : i < input.bytes.size) :
      u.mem.cells (wireAddr s input i) = s.mem.cells (wireAddr s input i) := by
    have inside := p.buffers.wire_inside h
    rw [p.kept _ (fun hit => p.buffers.inputScratch _ ⟨inside,hit⟩)]
    exact zero_input call p.buffers inside
  constructor
  · intro i h
    rw [(cells_permit _ _ (zeroOutside h)).1]
    exact p.buffers.record.reads _ (p.buffers.wire_inside h)
  · intro i h
    rw [read8_of_cell _ (zeroOutside h)]
    have stored := p.buffers.bytes.bytes ⟨i,h⟩
    simpa only [getElem!_pos input.bytes i h, getElem!_pos input.bytes.data i h] using stored

theorem Wire.keep (w : Wire s u input) (mem : v.mem = u.mem) : Wire s v input :=
  ⟨by rw [mem]; exact w.read, by rw [mem]; exact w.bytes⟩

theorem Wire.local_store (w : Wire s u input) (b : Buffers s input size)
    (d : Nat) (value : Addr) (fit : d + 8 ≤ 128)
    (mem : v.mem = u.mem.write64 (frameBase s + BitVec.ofNat 64 d) value) : Wire s v input := by
  constructor
  · intro i h
    rw [mem]
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (w.read i h)
  · intro i h
    rw [mem, read8_of_cell _ (b.local_outside fit u.mem value _
      (fun hit => b.inputStack _ ⟨b.wire_inside h, hit⟩))]
    exact w.bytes i h

theorem sequence_address (s : CPU) (input : ByteList) (rows : Array Record) :
    seqPointer s input rows = wireAddr s input (recordAt rows 2).offset := by
  rw [seqPointer, wireAddr, BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add]

theorem sequence_range (wf : WellFormed rows input.bytes) (hi : 2 < rows.size)
    (kind : (recordAt rows 2).kind = .bytes) :
    (recordAt rows 2).offset + (recordAt rows 2).length ≤ input.bytes.size := by
  have valid := (wf.record 2 hi).2.2
  rw [kind] at valid
  exact valid.2

end Discv5.ENRDecode.RISCV64
