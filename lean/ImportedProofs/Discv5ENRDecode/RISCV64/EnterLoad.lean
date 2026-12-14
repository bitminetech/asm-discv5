import ImportedProofs.Discv5ENRDecode.RISCV64.SequenceReference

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

variable {site n : Nat}

theorem Reading.same (r : Reading linked s input rows u) (cur : Cursor s v input rows)
    (mem : v.mem = u.mem) : Reading linked s input rows v :=
  ⟨⟨by rw [mem]; exact r.image.loaded, by rw [mem]; exact r.image.executable⟩, cur, r.data.keep mem⟩

theorem Reading.call (r : Reading linked s input rows u) (site : Nat) :
    Reading linked s input rows (callState linked site u) := by
  refine r.same ?_ rfl
  apply r.cursor.keep
  intro x hx
  apply (call_state linked site u).2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Reading.loaded (r : Reading linked s input rows u) (a : LoadArgs linked site n u) :
    Reading linked s input rows (loadResult u n) := by
  apply r.same _ a.shape.2
  apply r.cursor.keep
  intro x hx
  refine load_kept u n x ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


def enterLoad (linked : LinkedImage) (u : CPU) :=
  callState linked 218 (Block.at214.out linked u)

def enterPlan (linked : LinkedImage) :=
  Plan.join (plan214 linked) ⟨1, fetchGranules (callPC linked 218) 4⟩

theorem Reading.enter (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 214#64) (args : SequenceArgs s u input rows)
    (b : Buffers s input size) (w : Wire s u input) (wf : WellFormed rows input.bytes)
    (shape : sequenceShape input.bytes rows) :
    let child := enterLoad linked u
    Follows linked u (enterPlan linked) child ∧ Reading linked s input rows child ∧
      child.mem = u.mem ∧ child.reg 10 = seqPointer s input rows ∧
      LoadArgs linked 218 (seqLen rows) child := by
  have run := ready214 r.image pc
  obtain ⟨next, mem, ptr, count⟩ := values214 linked u
  have there := r.next run (r.cursor.at214 linked) mem
  have callpc : (Block.at214.out linked u).pc = callPC linked 218 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  have path : Follows linked (Block.at214.out linked u)
      ⟨1, fetchGranules (callPC linked 218) 4⟩ (enterLoad linked u) :=
    (call_run there.image (by decide) callpc).1
  obtain ⟨dest, link, kept, same⟩ := call_state linked 218 (Block.at214.out linked u)
  have passed := there.call 218
  have pointer : (enterLoad linked u).reg 10 = seqPointer s input rows :=
    (kept 10 (by decide)).trans (ptr.trans args.pointer)
  have fit := sequence_range wf shape.1.1 shape.1.2
  have bytes := w.keep (same.trans mem)
  refine ⟨(run.path214 pc).thenPath path, passed, same.trans mem, pointer, .inl rfl,
    dest.trans (LoadSite.dest (.inl rfl) linked), link, ?_, (kept 11 (by decide)).trans
      (count.trans args.count), shape.2.1, ?_, ?_⟩
  · change ((callState linked 218 _).reg 2#5).toNat % 16 = 0
    rw [passed.cursor.stack]; exact b.frame_aligned
  · rw [pointer, sequence_address]; exact b.wire_range fit
  · rw [pointer, sequence_address]; exact bytes.can_load fit

end Discv5.ENRDecode.RISCV64
