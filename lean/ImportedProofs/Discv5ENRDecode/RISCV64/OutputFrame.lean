import ImportedProofs.Discv5ENRDecode.RISCV64.EnterLoad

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

open Crypto.ARM64.Imported (caller_region_write caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

def WritesOutput (s u v : CPU) : Prop :=
  ∀ a, ¬(outputBuffer s).Contains a → v.mem.cells a = u.mem.cells a

theorem Buffers.write_output (b : Buffers s input size) (perms : SamePermission s u) (d : Nat)
    (fit : d + 8 ≤ 3208) (alignment : d % 8 = 0) :
    (Access.write (s.reg 12 + BitVec.ofNat 64 d) .double).permitted u.mem = true := by
  have w := caller_region_write _ _ b.output.valid b.output.writes d 8 fit
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  constructor
  · have aligned := b.arguments 12 (by decide)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have stable (a : Addr) (n : Nat) : u.mem.canWrite a n = s.mem.canWrite a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih =>
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm] at ih ⊢
        rw [ih, perms]
    rw [stable]
    exact w

theorem Buffers.write_output_frame (b : Buffers s input size) (d : Nat) (value : Addr)
    (fit : d + 8 ≤ 3208)
    (mem : v.mem = u.mem.write64 (s.reg 12 + BitVec.ofNat 64 d) value) :
    WritesOutput s u v := by
  intro a away
  have sep := caller_outside_delta _ (regionSlice_valid _ d 8 b.output.valid fit) a
    fun hit => away (regionSlice_inside _ d 8 b.output.valid fit a hit)
  rw [mem]
  exact write64_cells_outside _ _ _ _ sep

theorem WritesOutput.exit (h : WritesOutput s u v) (b : Buffers s input size)
    (saved : ExitFrame s u) (sp : v.reg 2 = frameBase s) : ExitFrame s v := by
  have cells (i : Nat) (hi : i < 13) (j : Nat) (hj : j < 8) :
      v.mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) =
        u.mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) := by
    apply h
    intro hit
    apply b.outputStack _ ⟨hit, b.saved_stack _ ?_⟩
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add, ← saved_base]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ b.saved_valid _
      (by change 8 * i + j < 104; omega)
  refine ⟨sp, ?_, ?_⟩
  · intro i hi
    exact (Crypto.ARM64.Imported.entry_read64_cells _ _ _ (cells i hi)).trans (saved.values i hi)
  · intro i hi
    have prior := saved.reads i hi
    simp only [Access.permitted, Width.bytes] at prior ⊢
    rw [canRead_same_cells _ _ _ _ (cells i hi)]
    exact prior

theorem WritesOutput.table (h : WritesOutput s u v) (b : Buffers s input size)
    (enough : 10240 ≤ size) (table : Table s u rows) : Table s v rows := by
  have cells (a : Addr) (hit : (tableRegion s).Contains a) : v.mem.cells a = u.mem.cells a :=
    h _ (fun w => b.scratchOutput _ ⟨b.table_inside enough a hit, w⟩)
  refine ⟨table.contents.transport ?_, table.access.valid, ?_⟩
  · exact fun a hit => (read8_of_cell _ (cells a hit)).symm
  · intro a hit
    rw [(cells_permit _ _ (cells a hit)).1]
    exact table.access.reads _ hit

theorem WritesOutput.wire (h : WritesOutput s u v) (b : Buffers s input size)
    (w : Wire s u input) : Wire s v input := by
  have cells (i : Nat) (hi : i < input.bytes.size) :
      v.mem.cells (wireAddr s input i) = u.mem.cells (wireAddr s input i) :=
    h _ (fun hit => b.inputOutput _ ⟨b.wire_inside hi, hit⟩)
  constructor
  · intro i hi
    rw [(cells_permit _ _ (cells i hi)).1]
    exact w.read i hi
  · exact fun i hi => (read8_of_cell _ (cells i hi)).trans (w.bytes i hi)

end Discv5.ENRDecode.RISCV64
