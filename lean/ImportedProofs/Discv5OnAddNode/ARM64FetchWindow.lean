import ImportedProofs.Discv5OnAddNode.ARM64Footprint

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : State} {images : Binding}


def History.sitesSeen : History → List Site
  | .oversized => [0,1,2,3,4,5,6,7,8,9,10,11,37,38,39,40,41,42,43]
  | .rejected _ _ => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,37,38,39,40,41,42,43]
  | .routed _ _ _ => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]

def fetchOf (s : State) (i : Site) :=
  if i.val = 0 then s.pc else sitePC s.pc i

theorem fetch_sequence (history : History) :
    (history.wrapper l s).map Access.pc = history.sitesSeen.map (fetchOf s) := by
  cases history <;> rfl

theorem wrapper_fetch (e : Entry l s images) (history : History) :
    ∀ ev ∈ history.wrapper l s, SpanIn (callerCode s) (ev.pc,4) ∧ s.mem.canExec ev.pc 4 = true := by
  intro ev hit
  have mem := List.mem_map_of_mem (f := Access.pc) hit
  rw [fetch_sequence] at mem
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
    (by change 4 * k + 4 ≤ 176; have h : k < 44 := i.isLt; omega)

end Discv5.OnAddNode.ARM64
