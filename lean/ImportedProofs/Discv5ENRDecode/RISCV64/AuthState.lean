import ImportedProofs.Discv5ENRDecode.RISCV64.AuthFrame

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
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

theorem AuthFrame.exit (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size)
    (saved : ExitFrame s u) (sp : v.reg 2 = frameBase s) : ExitFrame s v := by
  have cells (i : Nat) (hi : i < 13) (j : Nat) (hj : j < 8) :
      v.mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) =
        u.mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) := h.localCell b enough (8 * i) (by omega) j hj
  refine ⟨sp, ?_, ?_⟩
  · intro i hi
    exact (Crypto.ARM64.Imported.entry_read64_cells _ _ _ (cells i hi)).trans (saved.values i hi)
  · intro i hi
    have prior := saved.reads i hi
    simp only [Access.permitted, Width.bytes] at prior ⊢
    rw [canRead_same_cells _ _ _ _ (cells i hi)]
    exact prior

theorem AuthFrame.table (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size)
    (table : Table s u rows) : Table s v rows := by
  have cells (a : Addr) (hit : (tableRegion s).Contains a) : v.mem.cells a = u.mem.cells a :=
    h _ (fun w => b.scratchStack _ ⟨b.table_inside enough a hit, b.children _ w⟩)
      (fun w => by
        have sep := regionSlices_disjoint _ 0 480 480 9624 b.scratch.valid (by decide)
          (by change _ ≤ size; omega)
        have eq : regionSlice (scratchBuffer s size) 0 480 = authSpace s := by
          simp [regionSlice, scratchBuffer, authSpace]
        rw [eq] at sep
        exact sep _ ⟨w, hit⟩)
      (fun w => b.scratchOutput _ ⟨b.table_inside enough a hit, b.identifier _ w⟩)
  refine ⟨table.contents.transport ?_, table.access.valid, ?_⟩
  · exact fun a hit => (read8_of_cell _ (cells a hit)).symm
  · intro a hit
    rw [(cells_permit _ _ (cells a hit)).1]
    exact table.access.reads _ hit

theorem AuthFrame.wire (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size)
    (w : Wire s u input) : Wire s v input := by
  have cells (i : Nat) (hi : i < input.bytes.size) :
      v.mem.cells (wireAddr s input i) = u.mem.cells (wireAddr s input i) :=
    h _ (fun hit => b.inputStack _ ⟨b.wire_inside hi, b.children _ hit⟩)
      (fun hit => b.inputScratch _ ⟨b.wire_inside hi, b.auth enough _ hit⟩)
      (fun hit => b.inputOutput _ ⟨b.wire_inside hi, b.identifier _ hit⟩)
  constructor
  · intro i hi
    rw [(cells_permit _ _ (cells i hi)).1]
    exact w.read i hi
  · exact fun i hi => (read8_of_cell _ (cells i hi)).trans (w.bytes i hi)


theorem Frozen.resident (f : Frozen s v) (image : Resident linked s) (perm : SamePermission s v) :
    Resident linked v := by
  refine ⟨?_, (sameExec perm _ _).trans image.executable⟩
  intro i hi
  have inside : i < fetchExtent := by rw [image_extent] at hi; exact hi
  have exec := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) _ _).mp image.executable i inside
  exact (read8_of_cell _ (f _ (fun hit => write_excludes_exec _ hit exec))).trans (image.loaded i hi)

theorem AuthFrame.restore (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size)
    (state : ScanState linked s input rows u) (entry : Resident linked s)
    (perm : SamePermission s v) (reads : KeepsReads u v) (cur : Cursor s v input rows) :
    ScanState linked s input rows v := by
  have f := h.protected b enough state.frozen
  refine ⟨⟨f.resident entry perm, cur, h.table b enough state.reading.data⟩, h.wire b enough state.wire,
    h.exit b enough state.frame cur.stack, f, ?_, ⟨b.output.valid, fun p hit => reads p (state.reads.reads p hit)⟩,
    fun p prior => reads p (state.permissions p prior)⟩
  intro d fit align
  have old := state.locals d fit align
  simp only [Access.permitted, Width.bytes] at old ⊢
  rw [canRead_same_cells _ _ _ _ (h.localCell b enough d fit)]
  exact old

end Discv5.ENRDecode.RISCV64
