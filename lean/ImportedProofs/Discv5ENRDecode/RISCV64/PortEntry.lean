import ImportedProofs.Discv5ENRDecode.RISCV64.ActionRegs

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

theorem Cursor.at594 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at594.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept594 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at726 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at726.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept726 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan594 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 594#64) 2 ++
    fetchGranules (linkedAddress linked + 596#64) 2⟩

def plan726 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 726#64) 2 ++
    fetchGranules (linkedAddress linked + 728#64) 2⟩


def jalPlan (linked : LinkedImage) (site : Nat) : Plan :=
  ⟨1, fetchGranules (callPC linked site) 4⟩

theorem Reading.port_call (r : Reading linked s input rows u) (atSite : LoadSite site)
    (pc : u.pc = callPC linked site) (b : Buffers s input size) (w : Wire s u input)
    (fit : value.offset + value.length ≤ input.bytes.size) (valid : canonicalPort input.bytes value)
    (ptr : u.reg 10 = payloadStart s input value) (len : u.reg 11 = BitVec.ofNat 64 value.length) :
    let child := callState linked site u
    Follows linked u (jalPlan linked site) child ∧ Reading linked s input rows child ∧
      ScanKept u child ∧ child.reg 10 = payloadStart s input value ∧
      LoadArgs linked site value.length child := by
  have member : site ∈ externalCallSites := by
    rcases atSite with rfl | rfl | rfl <;> decide
  obtain ⟨dest, link, k, mem⟩ := call_state linked site u
  have passed := r.call site
  have pointer := (k 10 (by decide)).trans ptr
  refine ⟨(call_run r.image member pc).1, passed, callKept linked site u, pointer,
    atSite, dest.trans (atSite.dest linked), link, ?_, (k 11 (by decide)).trans len,
    valid.1.trans (by decide), ?_, ?_⟩
  · change ((callState linked site _).reg 2#5).toNat % 16 = 0
    rw [passed.cursor.stack]; exact b.frame_aligned
  · rw [pointer]; exact b.wire_range fit
  · rw [pointer]; exact (w.keep mem).can_load fit

theorem Reading.enter594 (r : Reading linked s input rows u) (f : FieldAt linked s u input key value)
    (b : Buffers s input size) (valid : canonicalPort input.bytes value)
    (pc : u.pc = linkedAddress linked + 594#64) :
    let child := callState linked 598 (Block.at594.out linked u)
    Follows linked u (plan594 linked +++ jalPlan linked 598) child ∧
      Reading linked s input rows child ∧ ScanKept u child ∧ child.reg 10 = payloadStart s input value ∧
      LoadArgs linked 598 value.length child := by
  have run := ready594 r.image pc
  obtain ⟨next, mem, ptr, len⟩ := values594 linked u
  have first : Follows linked u (plan594 linked) (Block.at594.out linked u) := by
    apply run.follows rfl
    rw [trace594, pc]; simp [plan594, BitVec.add_assoc]
  have saved : ScanKept u (Block.at594.out linked u) :=
    ⟨mem, kept594 linked u 23 (by decide) (by decide),
    kept594 linked u 24 (by decide) (by decide),
    kept594 linked u 25 (by decide) (by decide), kept594 linked u 26 (by decide) (by decide)⟩
  have there := r.next run (r.cursor.at594 linked) mem
  have callpc : (Block.at594.out linked u).pc = callPC linked 598 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  obtain ⟨last, child, kept, arg, args⟩ := there.port_call (.inr (.inl rfl)) callpc b (f.wire.keep mem)
    f.valFit valid (ptr.trans f.ptr) (len.trans f.len)
  exact ⟨first.thenPath last, child, saved.trans kept, arg, args⟩

theorem Reading.enter726 (r : Reading linked s input rows u) (f : FieldAt linked s u input key value)
    (b : Buffers s input size) (valid : canonicalPort input.bytes value)
    (pc : u.pc = linkedAddress linked + 726#64) :
    let child := callState linked 730 (Block.at726.out linked u)
    Follows linked u (plan726 linked +++ jalPlan linked 730) child ∧
      Reading linked s input rows child ∧ ScanKept u child ∧ child.reg 10 = payloadStart s input value ∧
      LoadArgs linked 730 value.length child := by
  have run := ready726 r.image pc
  obtain ⟨next, mem, ptr, len⟩ := values726 linked u
  have first : Follows linked u (plan726 linked) (Block.at726.out linked u) := by
    apply run.follows rfl
    rw [trace726, pc]; simp [plan726, BitVec.add_assoc]
  have saved : ScanKept u (Block.at726.out linked u) :=
    ⟨mem, kept726 linked u 23 (by decide) (by decide),
    kept726 linked u 24 (by decide) (by decide),
    kept726 linked u 25 (by decide) (by decide), kept726 linked u 26 (by decide) (by decide)⟩
  have there := r.next run (r.cursor.at726 linked) mem
  have callpc : (Block.at726.out linked u).pc = callPC linked 730 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  obtain ⟨last, child, kept, arg, args⟩ := there.port_call (.inr (.inr rfl)) callpc b (f.wire.keep mem)
    f.valFit valid (ptr.trans f.ptr) (len.trans f.len)
  exact ⟨first.thenPath last, child, saved.trans kept, arg, args⟩

end Discv5.ENRDecode.RISCV64
