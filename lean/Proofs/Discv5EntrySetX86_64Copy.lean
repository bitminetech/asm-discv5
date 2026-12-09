import Proofs.Discv5EntrySetX86_64Scalar
import Proofs.Discv5CopyX86_64

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.Copy.X86_64 (readBytes writeBytes callTrace kept afterCall)

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

abbrev CheckedCopy := Equal Discv5.Copy.X86_64.requirements

def linked (s : Cpu) (caller : Address) (site : Site) : Cpu :=
  let ret := sitePC caller site + 5#64
  {s with rip := copyTarget caller, regs := s.regs.set .rsp (s.regs.rsp - 8#64), mem := s.mem.writeN (s.regs.rsp - 8#64) ret 8}

private theorem linked_opcode (base : Address) {i : Site} (site : CopySite i) :
    ∃ delta, instructionAt i = ⟨.call (.rel delta),5⟩ ∧
      sitePC base i+5#64+delta = copyTarget base := by
  rcases site with rfl | rfl | rfl
  · exact ⟨-5412#64, call_sites.1, shift_target base⟩
  · exact ⟨-5473#64, call_sites.2.1, key_target base⟩
  · exact ⟨-5493#64, call_sites.2.2, value_target base⟩

theorem call_step {g : Grants} {initial s : Cpu} {i : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (site : CopySite i) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip i,5,none,some (s.regs.rsp-8#64,8)⟩] (linked s initial.rip i) := by
  obtain ⟨d,opcode,address⟩ := linked_opcode initial.rip site
  refine retire_at entry cursor ?_ ?_
  · have atTarget : canonical (copyTarget initial.rip) = true := by
      have inside : (copyCode initial).Contains (copyTarget initial.rip) := by
        have bound := entry.textValid (copyCode initial) (by simp [codeRegions])
        have member := offset_in (r:=copyCode initial) bound (i:=0) (by change 0 < 9; decide)
        change (copyCode initial).Contains (copyTarget initial.rip+0#64) at member
        rwa [BitVec.add_zero] at member
      exact (entry.textGranted (copyCode initial) (by simp [codeRegions]) _ inside).2
    have near : canonical (s.rip+BitVec.ofNat 64 5+d) := by
      rw [cursor.pc]
      exact address.symm ▸ atTarget
    rw [opcode, step_call_rel d cursor.live near, cursor.pc]
    simp only [linked, Regs.get, Mem.writeSize, Size.bytes]
    rw [address]
    rfl
  · rw [opcode]
    change (⟨s.rip,5,none,some (s.regs.rsp-8#64,8)⟩ : Access) = _
    rw [cursor.pc]

theorem linked_return (s : Cpu) (base : Address) (i : Site) :
    Discv5.Copy.X86_64.continuation (linked s base i) = sitePC base i+5#64 := by
  simp only [Discv5.Copy.X86_64.continuation, linked, Regs.set, Mem.readSize, Size.bytes]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem canonical_child {g : Grants} {v : Cpu} (entry : Discv5.Copy.X86_64.Entry g v) :
    Discv5.Copy.X86_64.Completed v (afterCall v)
      (callTrace v.rip v.regs.rdi v.regs.rsi v.regs.rsp v.regs.rdx.toNat) := by
  have returns := entry.canonicalReturn
  have outside (k : Nat) (hi : k ∈ Discv5.Copy.X86_64.offsets) :
      v.mem.readSize .q v.regs.rsp ≠ v.rip + BitVec.ofNat 64 k := by
    intro same
    have bound : k < (Discv5.Copy.X86_64.code v).size := by
      change k < 9
      simp [Discv5.Copy.X86_64.offsets] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    apply entry.externalReturn
    change (Discv5.Copy.X86_64.code v).Contains (v.mem.readSize .q v.regs.rsp)
    rw [same]
    exact offset_in entry.codeValid bound
  have engine := Discv5.Copy.X86_64.replay v entry.live entry.dfClear entry.loaded returns outside
    (fun i hi j hj same => entry.separateCode _ (offset_in entry.codeValid hj)
      (same.symm ▸ offset_in entry.destinationValid hi))
    (fun i hi j hj same => entry.separateStack _ (offset_in entry.stackValid hj)
      (same.symm ▸ offset_in entry.destinationValid hi))
    (fun i hi j hj same => entry.separate _ (offset_in entry.sourceValid hj)
      (same.symm ▸ offset_in entry.destinationValid hi))
  exact ⟨engine,rfl⟩

theorem call_copy {g : Grants} {initial s : Cpu} {i : Site} (checked : CheckedCopy)
    (entry : Entry g initial) (cursor : Cursor initial.rip i s) (site : CopySite i)
    (loan : Discv5.Copy.X86_64.Entry g (linked s initial.rip i)) :
    ∃ t copied, Replay initial.rip (continuation initial) s
      (.caller ⟨sitePC initial.rip i,5,none,some (s.regs.rsp-8#64,8)⟩ :: copied.map Event.copy) t ∧
      t.rip = sitePC initial.rip i + 5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      t.mem = writeBytes (linked s initial.rip i).mem s.regs.rdi (readBytes (linked s initial.rip i).mem s.regs.rsi s.regs.rdx.toNat) ∧
      kept t = kept (linked s initial.rip i) ∧
      copied = callTrace (copyTarget initial.rip) s.regs.rdi s.regs.rsi (s.regs.rsp-8#64) s.regs.rdx.toNat := by
  let v := linked s initial.rip i
  obtain ⟨⟨t,copied,native,live,_⟩,_,_⟩ := checked.termination g v loan
  have checkedRun := canonical_child loan
  obtain ⟨same, traces⟩ := Discv5.Copy.X86_64.Retires.unique native.1 checkedRun.1 native.2 checkedRun.2
  have step := call_step entry cursor site
  have entered : Replay initial.rip (continuation initial) v (copied.map Event.copy) t := by
    simpa only [List.append_nil] using Replay.copy i site rfl (linked_return s initial.rip i) native (.done t)
  refine ⟨t,copied,step.append entered,native.2.trans (linked_return s initial.rip i),live,?_,?_,
    (checked.abi g v t copied loan native).1,traces⟩
  · have abi := (checked.abi g v t copied loan native).2.1
    change t.regs.rsp = s.regs.rsp - 8#64 + 8#64 at abi
    simpa only [BitVec.sub_add_cancel] using abi
  · rw [same]
    rfl

end Discv5.EntrySet.X86_64
