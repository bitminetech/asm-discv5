import ImportedProofs.Discv5ENRDecode.RISCV64.LoadRun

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
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Discv5.LoadBE.RISCV64 (byteLoan inputBytes)
open Crypto.HMACSHA256 (regionSlice_valid)

theorem wire_shift (s : CPU) (input : ByteList) (j i : Nat) :
    wireAddr s input j + BitVec.ofNat 64 i = wireAddr s input (j + i) := by
  rw [wireAddr, wireAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem Buffers.wire_range (b : Buffers s input size) {j n : Nat} (fit : j + n ≤ input.bytes.size) :
    (byteLoan (wireAddr s input j) n).Valid := by
  obtain ⟨_, _, _, bounds⟩ := b.inputLayout
  exact regionSlice_valid _ (input.offset + j) n b.record.valid (by change _ ≤ input.size; omega)

theorem Wire.can_load (w : Wire s u input) {j n : Nat} (fit : j + n ≤ input.bytes.size) :
    ∀ i < n, u.mem.canRead (wireAddr s input j + BitVec.ofNat 64 i) 1 = true := by
  intro i hi
  rw [wire_shift]
  exact w.read _ (by omega)

theorem Wire.loaded (w : Wire s u input) (layout : TranslatedMemory)
    {j n : Nat} (fit : j + n ≤ input.bytes.size) :
    inputBytes (loadMap layout u) (wireAddr s input j) n =
      (List.range n).map (fun i => input.bytes.data[j + i]!) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [inputBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
    change UInt8.ofBitVec (u.mem.read8 (wireAddr s input j)) ::
      inputBytes _ (wireAddr s input j + BitVec.ofNat 64 1) n = _
    rw [w.bytes j (by omega), wire_shift, ih (j := j + 1) (by omega)]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one]

def rowBytes (wire : ByteArray) (row : Record) :=
  (List.range row.length).map fun i => wire.data[row.offset + i]!

def sequenceNumber (wire : ByteArray) (rows : Array Record) :=
  Discv5.LoadBE.reference (rowBytes wire (recordAt rows 2))

theorem Wire.sequence (w : Wire s u input) (layout : TranslatedMemory)
    (wf : WellFormed rows input.bytes) (shape : sequenceShape input.bytes rows)
    (ptr : u.reg 10 = seqPointer s input rows) :
    Discv5.LoadBE.reference (inputBytes (loadMap layout u) (u.reg 10) (seqLen rows)) =
      sequenceNumber input.bytes rows := by
  rw [ptr, sequence_address, seqLen, w.loaded layout (sequence_range wf shape.1.1 shape.1.2)]
  rfl

end Discv5.ENRDecode.RISCV64
