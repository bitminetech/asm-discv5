import ImportedProofs.Discv5NodesRecord.Footprint
import ImportedProofs.Discv5NodesRecord.X86_64Returned

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.NodeAdd.X86_64 (spillAddress)
open Discv5.OnAddNode (SpanIn)

set_option maxHeartbeats 3300000
def savedSlots (s : Cpu) : List (Address × Nat) :=
  [(spillAddress s 1,8),
      (spillAddress s 2,8),
      (spillAddress s 3,8),
      (spillAddress s 4,8),
      (spillAddress s 5,8),
      (spillAddress s 6,8)]

theorem saved_inside (e : Entry l s mode) :
    ∀ item ∈ savedSlots s, SpanIn l.stack item := by
  have outer := (Layout.stack_partition e.valid).1
  rw [← saved_region e.header] at outer

  simp only [savedSlots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 1) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 2) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 3) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 4) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 5) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 6) (by decide) (by decide) hi)

def fetchOf (s : Cpu) (i : Site) :=
  (sitePC s.rip i,(instructionAt i).len)

private theorem instruction_limit : ∀ j : Site, offsets[j.val]! + (instructionAt j).len ≤ Image.x86_64.length := by decide +kernel


structure Safe (l : Layout) (s : Cpu) (xs : List Access) : Prop where
  fetch : ∀ ev ∈ xs, SpanIn (callerCode s) (ev.pc,ev.length)
  read : ∀ x ∈ xs.filterMap Access.read, WrapperRead l x
  write : ∀ x ∈ xs.filterMap Access.write, WrapperWrite l x

theorem Safe.block (e : Entry l s mode) {xs : List Access}
    (sites : List Site) (reads writes : List (Address × Nat))
    (pcs : xs.map (fun ev : Access => (ev.pc,ev.length)) = sites.map (fetchOf s))
    (inputs : xs.filterMap Access.read = reads) (outputs : xs.filterMap Access.write = writes)
    (rs : ∀ x ∈ reads, WrapperRead l x) (ws : ∀ x ∈ writes, WrapperWrite l x) :
    Safe l s xs := by
  refine ⟨?_,inputs.symm ▸ rs,outputs.symm ▸ ws⟩
  intro ev hit
  have mem := List.mem_map_of_mem (f := (fun ev : Access => (ev.pc,ev.length))) hit
  rw [pcs] at mem
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  change fetchOf s i = (ev.pc,ev.length) at eq
  rw [← eq]
  exact SpanIn.offset e.header.save.codeValid (instruction_limit i)

theorem Safe.append {xs ys : List Access} (a : Safe l s xs) (b : Safe l s ys) :
    Safe l s (xs ++ ys) := by
  constructor <;> simp only [List.filterMap_append,List.forall_mem_append]
  · exact ⟨a.fetch,b.fetch⟩
  · exact ⟨a.read,b.read⟩
  · exact ⟨a.write,b.write⟩

theorem Safe.nil : Safe l s [] := by constructor <;> simp

end Discv5.NodesRecord.X86_64
