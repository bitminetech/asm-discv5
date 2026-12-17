import ImportedProofs.Discv5NodesRecord.ARM64Front
import ImportedProofs.Discv5OnAddNode.ARM64DecoderRegs

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {t : State}
    {e : FrontLoad d s images} {f : FrontLoad d t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}

open Discv5.OnAddNode (observeBytes observe_succ)
open Discv5.ENRDecode.ARM64 (DecoderLayout)
open Discv5.Bucket.ARM64 (write64_bytes stack)
open Discv5.Zero.ARM64 (Within)

theorem write_bytes {m n : Memory} {p : Address} (dst : Address) (data : List (BitVec 8))
    (same : m.read8 p = n.read8 p ∨ Within dst data.length p) :
    (m.writeBytes dst data).read8 p = (n.writeBytes dst data).read8 p := by
  induction data generalizing m n dst with
  | nil => exact same.resolve_right (by rintro ⟨i,h,_⟩; cases h)
  | cons x xs ih =>
    apply ih
    by_cases eq : p = dst
    · subst p
      left
      simp only [Memory.read8,Memory.write8,if_true]
    rcases same with h | inside
    · left
      simpa only [Memory.read8,Memory.write8,if_neg eq] using h
    · have region : Within dst (1+xs.length) p := by simpa only [List.length_cons,Nat.add_comm 1] using inside
      rcases Within.split region with hit | tail
      · obtain ⟨i,hi,loc⟩ := hit
        have z : i = 0 := by omega
        exact False.elim (eq (by simpa [z] using loc))
      · exact Or.inr tail

theorem write_word {m n : Memory} {p : Address} (dst value : Address)
    (same : m.read8 p = n.read8 p ∨ Within dst 8 p) :
    (m.write64 dst value).read8 p = (n.write64 dst value).read8 p := by
  rw [write64_bytes,write64_bytes]
  exact write_bytes _ _ same

theorem Front.payload (a : Front e ba ea u) :
    a.b.mem = (preparedMemory l d.lengthWord (spilled s)).writeBytes d.recordData.base
      (d.wire.data.toList.map UInt8.toBitVec) := by
  obtain ⟨last,path,ret,_,mem,_⟩ := Copy.ARM64.wholeCall a.copyEntry.cursor rfl
  have eq (m : Memory) (addr : Address) (n : Nat) :
      Copy.ARM64.readBytes m addr n = observeBytes m.read8 addr n := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih =>
      rw [Copy.ARM64.readBytes, observe_succ, ih]
      rfl
  rw [OnAddNode.ARM64.Paired.same_return a.copied.1 a.copied.2.1 path ret,mem,eq,
    Copy.ARM64.size,a.copySite.len,Descriptor.lengthWord,d.source_count e.valid,
    a.copySite.src,a.copySite.dst,show observeBytes a.a.mem.read8 d.inputSpan.base d.wire.size =
      d.wire.data.toList.map UInt8.toBitVec from a.copySite.event,a.copySite.memory]
  rfl

open Discv5.Copy.ARM64 (writeBytes_outside)
open Discv5.OnAddNode.ARM64 (retained)

theorem Front.staged (a : Front e ba ea u) : StageBytes d s u.mem := by
  intro p hit
  have sep := decoder_regions e.valid
  have noDec := sep.recordScratch p
  have imm : ¬(deployment l s images).scope.exclusive p := by
    rintro (st|⟨_,sc|out⟩)
    · exact sep.recordStack p ⟨hit,st⟩
    · exact noDec ⟨hit,sc⟩
    · exact sep.recordOutput p ⟨hit,out⟩
  have frame := (retained a.ran.1).2.2 p imm
  rw [a.cpuAt,a.activation] at frame
  have post : u.mem.cells p = a.b.mem.cells p := by
    refine frame.trans ?_
    change (a.b.mem.write64 l.decoder.base 10240).cells p = a.b.mem.cells p
    rw [write64_bytes]
    apply writeBytes_outside
    rintro ⟨i,hi,rfl⟩
    exact noDec ⟨hit,Layout.decoder_header e.valid hi⟩
  have saved : ¬(stack s).Contains p := by
    rw [saved_region e.header]
    exact fun k => e.valid.workspaceStack p ((Layout.record_inside e.valid).2 p hit)
      ((Layout.stack_partition e.valid).1.2 p k)
  have before : (spilled s).read8 p = s.mem.read8 p := by
    rw [Memory.read8,Memory.read8,spilled_cells e.header.save saved]
  have same : u.mem.read8 p = a.b.mem.read8 p := by rw [Memory.read8,Memory.read8,post]
  rw [same,a.payload,afterCopy]
  apply write_bytes
  left
  unfold preparedMemory
  exact write_word _ _ (.inl (write_word _ _ (.inl (write_word _ _ (.inl before)))))

end Discv5.NodesRecord.ARM64
