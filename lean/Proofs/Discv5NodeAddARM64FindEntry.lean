import Proofs.Discv5NodeAddARM64Geometry
import Proofs.Discv5NodeFindARM64Run

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece piece_valid)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem StackFrame.findImage {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    Discv5.NodeFind.ARM64.ImageLoaded (childPC s.pc .find) m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.findImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.childWord entry .find (by simp [codeRegions]) (by
    change 4*i.val+4≤128; have := i.isLt; omega)).trans word

theorem find_to_equal (base : Address) :
    Discv5.NodeFind.ARM64.target (childPC base .find) = childPC base .equal := by
  unfold Discv5.NodeFind.ARM64.target childPC
  rw [BitVec.sub_sub]
  rfl

theorem find_code_apart {s : State} (entry : Entry s enr) :
    (childCode s .equal).Disjoint (childCode s .find) := by
  intro a left right
  have lower := entry.below
  change (s.pc-8672#64).toNat≤a.toNat ∧ a.toNat<(s.pc-8672#64).toNat+44 at left
  change (s.pc-864#64).toNat≤a.toNat ∧ a.toNat<(s.pc-864#64).toNat+128 at right
  rw [BitVec.toNat_sub_of_le (by change 8672≤s.pc.toNat; omega)] at left
  rw [BitVec.toNat_sub_of_le (by change 864≤s.pc.toNat; omega)] at right
  change s.pc.toNat-8672≤a.toNat ∧ a.toNat<s.pc.toNat-8672+44 at left
  change s.pc.toNat-864≤a.toNat ∧ a.toNat<s.pc.toNat-864+128 at right
  omega

theorem find_table {s u : State} (entry : Entry s enr) (phase : SelfPhase s u enr) :
    Discv5.NodeFind.ARM64.table (findLinked s u) = tableBase s := by
  unfold Discv5.NodeFind.ARM64.table Discv5.NodeFind.ARM64.context
  change u.mem.read64 (scratchBase s+8#64)+2096#64 = _
  rw [phase.frame.statePointer entry]
  rfl


theorem find_slot_address (s : State) (i : Nat) :
    Discv5.NodeFind.ARM64.slotAddress (tableBase s) i = slotAddress (view s) i := by
  change tableBase s+BitVec.ofNat 64 (i*448) = tableBase s+BitVec.ofNat 64 (448*i)
  rw [Nat.mul_comm i 448]

theorem find_entry {s u : State} (entry : Entry s enr) (phase : SelfPhase s u enr) :
    Discv5.NodeFind.ARM64.Entry (findLinked s u) := by
  let v := findLinked s u
  have frame : StackFrame s v.mem := phase.frame
  have admitted : (scratch s).Valid := entry.readValid _ (by simp [readRegions])
  have enrExtent : (enrInput s).Valid := entry.readValid _ (by simp [readRegions])
  have stackEq : Discv5.NodeFind.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.NodeFind.ARM64.stack
    rw [child_stack_base (show v.sp = privateSP s from phase.sp)]
  have scratchEq : Discv5.NodeFind.ARM64.contextLoan v = piece (scratch s) 8 8 := rfl
  have tab := find_table entry phase
  have tableEq : Discv5.NodeFind.ARM64.tableLoan v = tableLoan s := by
    unfold Discv5.NodeFind.ARM64.tableLoan
    rw [tab]
    rfl
  have callerEq : Discv5.NodeFind.ARM64.callerCode v = childCode s .find := rfl
  have calleeEq : Discv5.NodeFind.ARM64.calleeCode v = childCode s .equal := by
    unfold Discv5.NodeFind.ARM64.calleeCode
    change (⟨Discv5.NodeFind.ARM64.target (childPC s.pc .find),44⟩ : Region) = _
    rw [find_to_equal]
    rfl
  have ret : Discv5.NodeFind.ARM64.returnPC v = sitePC s.pc 25 := site_edge _ 24 25 4#64 (by decide)
  have edge : 7808 ≤ (childPC s.pc .find).toNat := by
    have lower := entry.below
    unfold childPC
    rw [BitVec.toNat_sub_of_le (by change 864≤s.pc.toNat; omega)]
    change 7808≤s.pc.toNat-864
    omega
  refine {
    running := phase.cursor.running
    callerImage := frame.findImage entry
    calleeImage := ?_
    callerValid := callerEq.symm ▸ entry.textValid _ (by simp [codeRegions])
    calleeValid := calleeEq.symm ▸ entry.textValid _ (by simp [codeRegions])
    calleeBelow := edge
    separateCode := ?_
    stackLower := ?_
    stackAligned := phase.sp.symm ▸ local_aligned entry
    stackRead := ?_
    stackWrite := ?_
    contextValid := ?_
    needleValid := ?_
    tableValid := ?_
    tableNonzero := tab.symm ▸ table_nonzero entry
    contextRead := ?_
    needleRead := ?_
    markerRead := ?_
    identifierRead := ?_
    stackCaller := ?_
    stackCallee := ?_
    stackContext := ?_
    stackNeedle := ?_
    stackTable := ?_
    returnOutside := ?_
    returnAligned := ret.symm ▸ (entry.ownImage 25).1
    returnExecutable := ?_
  }
  · change Discv5.Model.ByteEqual.ARM64.ImageLoaded (Discv5.NodeFind.ARM64.target (childPC s.pc .find)) v.mem
    rw [find_to_equal]
    exact frame.equalImage entry
  · rw [callerEq,calleeEq]
    exact find_code_apart entry
  · change 96≤u.sp.toNat
    rw [phase.sp,privateSP,BitVec.toNat_sub_of_le (by have := entry.stackLower; change 128≤s.sp.toNat; omega)]
    change 96≤s.sp.toNat-128
    have := entry.stackLower
    omega
  · rw [stackEq]
    exact fun _ fit => StackFrame.childStackRead entry phase.lowerStack fit
  · rw [stackEq]
    have original : s.mem.canWrite (stack s).base 96 = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using split_grant entry 0 96 (by decide)
    unfold Memory.canWrite
    have perms (a : Address) (n : Nat) :
        v.mem.allPerm (fun p => p.w && !p.x) a n = s.mem.allPerm (fun p => p.w && !p.x) a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => simp only [Memory.allPerm,frame.perms,ih]
    rw [perms]
    exact original
  · change (scratchBase s).toNat+16≤2^64
    change (scratchBase s).toNat+32≤2^64 at admitted
    omega
  · change (enrBase s).toNat+32≤2^64
    change (enrBase s).toNat+128≤2^64 at enrExtent
    omega
  · change (v.mem.read64 (scratchBase s+8#64)).toNat + 2096 + 442 * 448 ≤ 2^64
    rw [frame.statePointer entry]
    exact entry.tableExtent
  · exact frame.loanRead entry (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s) 8 8 (by change 8+8≤32; decide)
  · intro i hi
    exact frame.loanRead entry (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s) i 1
      (by change i+1≤128; change i<32 at hi; omega)
  · intro i fit
    rw [tab,find_slot_address]
    exact frame.nodeRead entry (i:=i) (off:=104) (width:=1) fit (by decide)
  · intro i fit _ j hj
    rw [tab,find_slot_address]
    change v.mem.canRead (slotAddress (view s) i+0#64+BitVec.ofNat 64 j) 1 = true
    rw [BitVec.add_zero]
    exact frame.nodeRead entry fit (by change j+1≤448; omega)
  · rw [callerEq,stackEq]
    exact child_stack_disjoint entry _ (by simp [codeRegions]) (by
      intro h; have := congrArg Region.size h; change 128=224 at this; omega)
  · rw [calleeEq,stackEq]
    exact child_stack_disjoint entry _ (by simp [codeRegions]) (by
      intro h; have := congrArg Region.size h; change 44=224 at this; omega)
  · rw [scratchEq,stackEq]
    intro a inChild inStack
    have cv := child_stack_disjoint entry (scratch s) (by simp [readRegions]) (scratch_not_stack s)
    apply cv a _ inStack
    have bound := admitted
    change (scratchBase s).toNat+32≤2^64 at bound
    change (scratchBase s+8#64).toNat ≤ a.toNat ∧ a.toNat < (scratchBase s+8#64).toNat+8 at inChild
    rw [BitVec.toNat_add,show (8#64).toNat=8 from rfl,Nat.mod_eq_of_lt (by omega)] at inChild
    change (scratchBase s).toNat≤a.toNat ∧ a.toNat<(scratchBase s).toNat+32
    omega
  · rw [stackEq]
    intro a hasLoan hasStack
    apply child_stack_disjoint entry (enrInput s) (by simp [readRegions]) (enr_not_stack s) a _ hasStack
    change (enrBase s).toNat≤a.toNat ∧ a.toNat<(enrBase s).toNat+32 at hasLoan
    change (enrBase s).toNat≤a.toNat ∧ a.toNat<(enrBase s).toNat+128
    omega
  · rw [tableEq,stackEq]
    exact child_stack_disjoint entry _ (by simp [readRegions]) (table_not_stack s)
  · rw [callerEq,calleeEq,ret]
    exact ⟨child_before_wrapper entry .find 25,child_before_wrapper entry .equal 25⟩
  · rw [ret,frame.exec]
    exact (entry.ownImage 25).2.1

end Discv5.NodeAdd.ARM64
