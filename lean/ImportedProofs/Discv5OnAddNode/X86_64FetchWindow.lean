import ImportedProofs.Discv5OnAddNode.X86_64Footprint

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout}


def History.sitesSeen : History → List Site
  | .oversized => [0,1,2,3,4,5,6,7,8,9,10,11,31,32,33,34,35,36,37,38]
  | .rejected _ _ => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,31,32,33,34,35,36,37,38]
  | .routed _ _ _ => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]

def fetchOf (s : Cpu) (i : Site) :=
  (sitePC s.rip i,(instructionAt i).len)

theorem fetch_sequence (history : History) :
    (history.wrapper l s).map (fun ev => (ev.pc,ev.length)) = history.sitesSeen.map (fetchOf s) := by
  cases history <;> rfl

theorem wrapper_fetch (e : Entry l s mode) (history : History) :
    ∀ ev ∈ history.wrapper l s, SpanIn (callerCode s) (ev.pc,ev.length) ∧
      ∀ k < ev.length, e.grants.exec (ev.pc + BitVec.ofNat 64 k) ∧ canonical (ev.pc + BitVec.ofNat 64 k) = true := by
  intro ev hit
  have mem := List.mem_map_of_mem (f := fun a => (a.pc,a.length)) hit
  rw [fetch_sequence] at mem
  obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
  have limit : ∀ j : Site, offsets[j.val]! + (instructionAt j).len ≤ Image.x86_64.length := by decide +kernel
  have within : SpanIn (callerCode s) (ev.pc,ev.length) := by
    change fetchOf s i = (ev.pc,ev.length) at eq
    rw [← eq]
    exact SpanIn.offset e.header.save.codeValid (limit i)
  exact ⟨within,fun k hk => e.code _ (within k hk)⟩

end Discv5.OnAddNode.X86_64
