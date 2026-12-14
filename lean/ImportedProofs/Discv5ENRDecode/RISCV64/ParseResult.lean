import ImportedProofs.Discv5ENRDecode.RISCV64.ParseFrame
import ImportedProofs.Discv5ENRDecode.PortablePrefix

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
open Crypto.Baseline (Region)
open Rlp.Layout (ItemsAt)
open Rlp.Reference (Record)
open Discv5.RLPDecode (Invocation)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m out : RegisterMachine}
  {s t u : CPU} {linked : LinkedImage} {size : Nat} {input : ByteList}
  {ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300}
  {peers : List (Option (PeerWrite layout ram))}

theorem ParseRun.semantic (run : ParseRun layout ram linked s input ok m t peers out u)
    (after : VirtualState layout out u) (observed : ∀ a, (tableRegion s).Contains a → layout.observed a) :
    (parseRequest s input ok).resultAt u.mem.read8 (u.reg 10).toNat := by
  have result := run.result
  rw [after.regs.gprs, Option.getD_some] at result
  unfold Invocation.resultAt at result ⊢
  split at result
  · exact result
  · exact ⟨result.1, result.2.1.transport (fun a ha => after.ram a (observed a ha)), result.2.2⟩

theorem ParseRun.intact (run : ParseRun layout ram linked s input ok m t peers out u)
    (args : ParserArgs linked s input t) (b : Buffers s input size) (enough : 10240 ≤ size)
    {a : Addr} (apart : ¬(scratchBuffer s size).Contains a) :
    u.mem.cells a = (cleared (zeroStart linked s)).mem.cells a := by
  have away : ¬(tableRegion s).Contains a := fun hit => apart (b.table_inside enough a hit)
  exact (run.cells away).trans (parser_outside args b enough away)

theorem ParseRun.resident (run : ParseRun layout ram linked s input ok m t peers out u)
    (image : Resident linked t) (b : Buffers s input size) (enough : 10240 ≤ size)
    (entryImage : Resident linked s) : Resident linked u := by
  obtain ⟨_, path, _⟩ := run.native
  refine ⟨?_, (sameExec (parser_permissions path) _ _).trans image.executable⟩
  intro i hi
  have inside : i < fetchExtent := by rw [image_extent] at hi; exact hi
  have exec := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) _ _).mp entryImage.executable i inside
  have apart : ¬(tableRegion s).Contains (linkedAddress linked + BitVec.ofNat 64 i) :=
    fun hit => write_excludes_exec _ (b.scratch.writes _ (b.table_inside enough _ hit)) exec
  exact (Crypto.ARM64.Imported.read8_of_cell _ (run.cells apart)).trans (image.loaded i hi)

theorem ParseRun.exit_frame (run : ParseRun layout ram linked s input ok m t peers out u)
    (args : ParserArgs linked s input t) (b : Buffers s input size) (enough : 10240 ≤ size)
    (call : AtZero linked s (zeroStart linked s)) : ExitFrame s u := by
  have cells (i : Nat) (hi : i < 13) (j : Nat) (hj : j < 8) :
      u.mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) =
        (cleared (zeroStart linked s)).mem.cells (frameBase s + slot i + BitVec.ofNat 64 j) := by
    apply run.intact args b enough
    intro hit
    apply b.scratchStack _ ⟨hit, b.saved_stack _ ?_⟩
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add, ← saved_base]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ b.saved_valid _
      (by change 8 * i + j < 104; omega)
  have saved := zero_frame call b
  refine ⟨(run.kept 2 (by decide)).trans args.stack, ?_, ?_⟩
  · intro i hi
    exact (Crypto.ARM64.Imported.entry_read64_cells _ _ _ (cells i hi)).trans (saved.values i hi)
  · intro i hi
    have prior := saved.reads i hi
    simp only [Access.permitted, Width.bytes] at prior ⊢
    rw [canRead_same_cells _ _ _ _ (cells i hi)]
    exact prior

theorem ParseRun.table_read (run : ParseRun layout ram linked s input ok m t peers out u)
    (args : ParserArgs linked s input t) (b : Buffers s input size) (enough : 10240 ≤ size)
    (call : AtZero linked s (zeroStart linked s)) :
    Readable u.mem (tableRegion s) := by
  refine ⟨b.table_valid enough, ?_⟩
  intro a hit
  have live := b.table_inside enough a hit
  rw [run.edits, args.memory]
  apply edits_read
  apply Crypto.ARM64.Imported.canRead_write64
  rw [(cells_permit _ _ (zero_scratch call b live)).1]
  exact b.scratch.reads a live

end Discv5.ENRDecode.RISCV64
