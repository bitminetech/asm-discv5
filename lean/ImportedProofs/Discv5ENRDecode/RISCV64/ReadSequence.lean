import ImportedProofs.Discv5ENRDecode.RISCV64.ScanInitial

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

def sequenceScript (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) :=
  [Segment.parent (enterPlan linked), .load (seqPointer s input rows) (seqLen rows)]

theorem ScanState.read_sequence (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (wf : WellFormed rows input.bytes) (shape : sequenceShape input.bytes rows)
    (pc : u.pc = linkedAddress linked + 214#64) (seq : SequenceArgs s u input rows)
    (time : peers.length = ticks (sequenceScript linked s input rows)) :
    ∃ out v, ScanPath layout ram linked start s m peers (sequenceScript linked s input rows) out v ∧
      ScanState linked s input rows v ∧ v.mem = u.mem ∧ v.pc = linkedAddress linked + 222#64 ∧
      (v.reg 10#5).toNat = sequenceNumber input.bytes rows := by
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_ticks peers (enterPlan linked).steps (7 * seqLen rows + 4)
    (by simpa [sequenceScript, ticks, Segment.steps] using time)
  obtain ⟨first, reading, mem, ptr, args⟩ := state.reading.enter pc seq env.buffers state.wire wf shape
  obtain ⟨middle, path⟩ := first.scan env.platform here hl
  have grants := env.load path.live (state.frozen.same mem) args (ptr.trans (sequence_address s input rows))
    (sequence_range wf shape.1.1 shape.1.2)
  obtain ⟨final, run, live, result⟩ := load_schedule args grants env.platform path.live hr
  have second : ScanPath layout ram linked start s middle rp
      [.load (seqPointer s input rows) (seqLen rows)] final (loadResult (enterLoad linked u) (seqLen rows)) := by
    rw [← ptr]; exact ⟨.load hr path.live.view run, live⟩
  have saved := args.shape.2.trans mem
  exact ⟨_, _, path.append second, state.same (reading.loaded args) saved, saved,
    args.shape.1.trans (by cases linked <;> rfl), result.trans ((state.wire.keep mem).sequence layout wf shape ptr)⟩

def scanMemory (s : CPU) (input : ByteList) (rows : Array Record) (mem : Memory) :=
  mem.write64 (s.reg 12 + 72#64) (BitVec.ofNat 64 (sequenceNumber input.bytes rows))

theorem ScanState.start_scan (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (shape : sequenceShape input.bytes rows) (pc : u.pc = linkedAddress linked + 222#64)
    (result : (u.reg 10#5).toNat = sequenceNumber input.bytes rows)
    (time : peers.length = ticks [.parent (plan222 linked s)]) :
    ∃ out v, ScanPath layout ram linked start s m peers [.parent (plan222 linked s)] out v ∧
      ScanState linked s input rows v ∧ LoopAt linked s v input rows 3 0 0 none ∧
      v.mem = scanMemory s input rows u.mem := by
  rw [single_parent] at time
  obtain ⟨step, begun, mem⟩ := state.reading.publish env.buffers env.enough pc state.wire state.frame
    here.perms result
  obtain ⟨out, path⟩ := step.scan env.platform here time
  have frame := env.buffers.write_output_frame 72 _ (by decide) mem
  refine ⟨_, _, path, state.output env.buffers begun.reading frame
    (by rw [mem]; exact state.reads.store64 _ _), ⟨begun.pc, begun.index, begun.pairCount, begun.fields,
      begun.previous, shape.1.1, by decide⟩, ?_⟩
  rw [mem, scanMemory, ← result, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Discv5.ENRDecode.RISCV64
