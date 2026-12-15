import ImportedProofs.Discv5ENRDecode.RISCV64.PairWalk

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


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

variable {prev : Option Record} {flags : Addr}

def BlankOutput (s : CPU) (mem : Memory) :=
  ∀ a, (outputBuffer s).Contains a → mem.read8 a = 0

theorem AtZero.output_cells (call : AtZero linked s t) (b : Buffers s input size)
    (a : Addr) (hit : (outputBuffer s).Contains a) :
    (cleared t).mem.cells a = (s.mem.write8 a 0).cells a := by
  have inside : (zeroRegion t).Contains a := by rw [call.area]; exact hit
  have clear : (clearMemory t).cells a = (t.mem.write8 a 0).cells a := if_pos inside
  have away := b.saved_outside (a := a) (fun h => b.outputStack a ⟨hit, h⟩)
  rw [call.memory] at clear
  change (clearMemory t).cells a = _
  rw [clear]
  simp [Arm64.Memory.write8, Arm64.Memory.rawPerm, away]

theorem Parsed.blank (p : Parsed linked s input size u) (call : AtZero linked s (zeroStart linked s)) :
    BlankOutput s u.mem ∧ Readable u.mem (outputBuffer s) := by
  have b := p.buffers
  have frame (a : Addr) (hit : (outputBuffer s).Contains a) :
      u.mem.cells a = (s.mem.write8 a 0).cells a :=
    (p.kept a (fun h => b.scratchOutput a ⟨h, hit⟩)).trans (call.output_cells b a hit)
  refine ⟨?_, b.output.valid, ?_⟩
  · intro a hit
    rw [Crypto.ARM64.Imported.read8_of_cell _ (frame a hit)]
    simp
  · intro a hit
    rw [(cells_permit _ _ (frame a hit)).1]
    apply Crypto.ARM64.Imported.canRead_write8
    exact b.output.reads a hit

theorem Parsed.ready (p : Parsed linked s input size u) (call : AtZero linked s (zeroStart linked s))
    (reading : Reading linked s input rows v) (frame : ExitFrame s v)
    (mem : v.mem = savedSignature s u.mem) :
    ScanState linked s input rows v ∧ BlankOutput s v.mem := by
  obtain ⟨blank, reads⟩ := p.blank call
  refine ⟨⟨reading, (p.wire call).local_store p.buffers 120 _ (by decide) mem, frame,
    (p.frozen call).local_store p.buffers 120 (by decide) _ mem,
    (p.local_reads call).store _ _ mem, by rw [mem]; exact reads.store64 _ _, p.permissions.store mem⟩, ?_⟩
  intro a hit
  have keep := p.buffers.local_outside (d := 120) (by decide) u.mem (rowBase s 1) a
    (fun h => p.buffers.outputStack a ⟨hit,h⟩)
  rw [mem, savedSignature, Crypto.ARM64.Imported.read8_of_cell _ keep]
  exact blank a hit

end Discv5.ENRDecode.RISCV64
