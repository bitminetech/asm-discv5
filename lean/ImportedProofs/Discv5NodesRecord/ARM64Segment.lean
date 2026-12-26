import ImportedProofs.Discv5NodesRecord.Footprint
import ImportedProofs.Discv5NodesRecord.ARM64Returned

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

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.Bucket.ARM64 (stack)
open Discv5.OnAddNode (SpanIn)

set_option maxHeartbeats 3300000
def savedSlots (s : State) : List (Address × Nat) :=
  [((stack s).base,16),
      ((stack s).base + BitVec.ofNat 64 16,16),
      ((stack s).base + BitVec.ofNat 64 32,16),
      ((stack s).base + BitVec.ofNat 64 48,16),
      ((stack s).base + BitVec.ofNat 64 64,16),
      ((stack s).base + BitVec.ofNat 64 80,16)]

theorem saved_inside (e : Entry l s images) :
    ∀ item ∈ savedSlots s, SpanIn l.stack item := by
  have outer := (Layout.stack_partition e.valid).1
  rw [← saved_region e.header] at outer
  have saved := outer
  simp only [savedSlots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact (SpanIn.start saved.1 (by decide : 16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 16) saved.1 (by decide : 16+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 32) saved.1 (by decide : 32+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 48) saved.1 (by decide : 48+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 64) saved.1 (by decide : 64+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 80) saved.1 (by decide : 80+16 ≤ 96)).includeIn outer

def fetchOf (s : State) (i : Site) :=
  if i.val = 0 then s.pc else sitePC s.pc i


structure Safe (l : Layout) (s : State) (xs : List Access) : Prop where
  fetch : ∀ ev ∈ xs, SpanIn (callerCode s) (ev.pc,4) ∧ s.mem.canExec ev.pc 4 = true
  read : ∀ x ∈ xs.filterMap Access.read, WrapperRead l x
  write : ∀ x ∈ xs.filterMap Access.write, WrapperWrite l x

theorem Safe.block (e : Entry l s images) {xs : List Access}
    (sites : List Site) (reads writes : List (Address × Nat))
    (pcs : xs.map Access.pc = sites.map (fetchOf s))
    (inputs : xs.filterMap Access.read = reads) (outputs : xs.filterMap Access.write = writes)
    (rs : ∀ x ∈ reads, WrapperRead l x) (ws : ∀ x ∈ writes, WrapperWrite l x) :
    Safe l s xs := by
  refine ⟨?_,inputs.symm ▸ rs,outputs.symm ▸ ws⟩
  intro ev hit
  have mem := List.mem_map_of_mem (f := Access.pc) hit
  rw [pcs] at mem
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  have pc : fetchOf s i = sitePC s.pc i := by
    unfold fetchOf
    split
    · rename_i zero
      simp only [sitePC,zero,Nat.mul_zero,BitVec.add_zero]
    · rfl
  rw [← eq,pc]
  refine ⟨?_,(e.header.save.callerImage i).2.1⟩
  let k : Nat := i.val
  exact SpanIn.offset (r := callerCode s) (i := 4 * k) e.header.save.callerCodeValid
    (by change 4 * k + 4 ≤ 476; have h : k < 119 := i.isLt; omega)

theorem Safe.append {xs ys : List Access} (a : Safe l s xs) (b : Safe l s ys) :
    Safe l s (xs ++ ys) := by
  constructor <;> simp only [List.filterMap_append,List.forall_mem_append]
  · exact ⟨a.fetch,b.fetch⟩
  · exact ⟨a.read,b.read⟩
  · exact ⟨a.write,b.write⟩

theorem Safe.nil : Safe l s [] := by constructor <;> simp

end Discv5.NodesRecord.ARM64
