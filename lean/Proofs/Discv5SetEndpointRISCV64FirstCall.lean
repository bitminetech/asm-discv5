import Proofs.Discv5SetEndpointRISCV64Table
import Equal.Discv5EntrySetRISCV64

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def FirstLoans (s : Machine) (base : Address) (u : Machine) (ipv6 : Bool) : Prop :=
  Discv5.EntrySet.RISCV64.keyLoan u = literalRegion base (if ipv6 then expectedIP6 else expectedIP) ∧
  Discv5.EntrySet.RISCV64.valueLoan u = ⟨endpointAddress s + 16#64,if ipv6 then 16 else 4⟩

theorem ipv4_first_child {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (saved : SavedPresent u)
    (pc : u.regs.get? .PC = some (entrySetPC base))
    (ret : u.regs.get? .x1 = some (resumePC base 62))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4)
    (memory : u.mem = (spillMemory p s 13).mem) :
    ∃ t trace, Replay p base (link s) u (trace.map Event.entrySet) t ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧
      t.regs.get? .PC = some (resumePC base 62) ∧ t.regs.get? .x2 = u.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr u i) ∧
      trace.length ≤ 14504 := by
  have ready := child_ipv4_entry entry frame saved pc ret sp state key keySize value valueSize memory
  obtain ⟨t,trace,done,bound,_⟩ := _root_.RISCV64.discv5_entry_set.equal.termination p u (entrySetPC base) ready
  have abi := _root_.RISCV64.discv5_entry_set.equal.abi p u (entrySetPC base) t trace ready done
  have result := _root_.RISCV64.discv5_entry_set.equal.reference.1 p u (entrySetPC base) t trace ready done
  have linkEq : link u = resumePC base 62 := by simp [link,ret]
  have returned : t.regs.get? .PC = some (resumePC base 62) := by simpa [linkEq] using abi.1
  have inside : entrySetPC base ≠ link s := by
    intro same
    apply entry.linkOutside
    refine ⟨entryCode base,by simp [codeRegions],?_⟩
    rw [← same]
    change (entrySetPC base).toNat ≤ (entrySetPC base).toNat ∧
      (entrySetPC base).toNat < (entrySetPC base).toNat + 256
    omega
  refine ⟨t,trace,?_,done,result,returned,abi.2.1,abi.2.2,bound⟩
  simpa using (Replay.entrySet 62 (by decide) pc inside ret ready done returned (Replay.done t))

theorem ipv4_child_return_frame {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access}
    (frame : Frame p s u)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (ready : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace) : Frame p s t := by
  have safety := _root_.RISCV64.discv5_entry_set.equal.memorySafety p u (entrySetPC base) t trace ready done
  have effects := _root_.RISCV64.discv5_entry_set.equal.effects p u (entrySetPC base) t trace ready done
  have kept : Kept u t := ⟨fun r h => effects.1.registers r h,effects.1.tags,effects.1.effects,
    effects.1.cycles,effects.1.choices⟩
  have child := Discv5.EntrySet.RISCV64.byte_result_universal ready _root_.RISCV64.discv5_copy.equal done
  refine ⟨⟨frame.stable.1.trans kept,frame.stable.2.trans safety.2.1⟩,?_,frame.present.trans child.2.1.present⟩
  intro physical outside
  have childOutside : ¬Discv5.EntrySet.RISCV64.OwnsWrite p u physical := by
    intro owns
    obtain ⟨a,write,eq⟩ := owns
    exact outside ⟨a,child_write_inside sp state write,eq.symm⟩
  exact (effects.2 physical childOutside).trans (frame.outside physical outside)

theorem ipv4_after_first_call {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ u t pretrace child, Replay p base (link s) s (pretrace ++ child.map Event.entrySet) t ∧
      Frame p s u ∧ FirstLoans s base u false ∧ u.mem = (spillMemory p s 13).mem ∧ u.regs.get? .x10 = some (stateAddress s) ∧ Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) ∧
      Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t child ∧
      Discv5.EntrySet.RISCV64.Result p u t ∧ Cursor p s base 27 t ∧ SavedPresent t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ child.length ≤ 14504 := by
  obtain ⟨pretrace,u,path,frame,present,pc,ret,r9,r18,r22,state,key,keySize,value,valueSize,sp,memory⟩ :=
    ipv4_enters_entry_set entry family4
  have ready := child_ipv4_entry entry frame present pc ret sp state key keySize value valueSize memory
  obtain ⟨t,child,childPath,done,result,returned,stack,saved,bound⟩ :=
    ipv4_first_child entry frame present pc ret sp state key keySize value valueSize memory
  have frame' := ipv4_child_return_frame frame sp state ready done
  have pc' : t.regs.get? .PC = some (sitePC base 27) := by
    simpa [resumePC,sitePC,siteAt,sites] using returned
  have stack' : t.regs.get? .x2 = some (localStack s).base := stack.trans sp
  have r9' : t.regs.get? .x9 = some (stateAddress s) := by
    have h := saved 2 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r9] using h
  have r18' : t.regs.get? .x18 = some (endpointAddress s) := by
    have h := saved 3 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r18] using h
  have r22' : t.regs.get? .x22 = some 0 := by
    have h := saved 7 (by decide)
    simpa [Discv5.Bucket.RISCV64.savedGpr,r22] using h
  have present' : SavedPresent t := by
    intro i fit
    obtain ⟨value,known⟩ := present i fit
    exact ⟨value,(saved i fit).trans known⟩
  exact ⟨u,t,pretrace,child,path.append childPath,frame,⟨child_ipv4_key key keySize,child_ipv4_value value valueSize⟩,memory,state,ready,done,result,⟨frame',pc',stack'⟩,present',r9',r18',r22',bound⟩

end Discv5.SetEndpoint.RISCV64
