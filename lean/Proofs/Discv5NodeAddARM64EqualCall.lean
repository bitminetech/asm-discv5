import Proofs.Discv5NodeAddARM64ReadLoans

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.EntrySet.ARM64 (piece piece_valid)

set_option maxRecDepth 9500
set_option maxHeartbeats 2000000

theorem child_before_wrapper {s : State} (entry : Entry s enr) (kind : Child) (i : Site) :
    ¬(childCode s kind).Contains (sitePC s.pc i) := by
  intro h
  have lower := entry.below
  have gap : childExtent kind ≤ (childOffset kind).toNat := by cases kind <;> decide
  have up : (childOffset kind).toNat ≤ 8768 := by cases kind <;> decide
  have extent : s.pc.toNat+444≤2^64 := entry.textValid (callerCode s) (by simp [codeRegions])
  have site : (sitePC s.pc i).toNat = s.pc.toNat + 4*i.val := by
    have := i.isLt
    unfold sitePC
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*i.val<2^64),
      Nat.mod_eq_of_lt (by omega : s.pc.toNat + 4*i.val < 2^64)]
  change (childPC s.pc kind).toNat ≤ _ ∧ (sitePC s.pc i).toNat < (childPC s.pc kind).toNat+childExtent kind at h
  rw [site,childPC,BitVec.toNat_sub_of_le (Nat.le_trans up lower)] at h
  omega

theorem StackFrame.childWord {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    (kind : Child) (member : childCode s kind ∈ codeRegions s) {off : Nat} (fit : off+4 ≤ childExtent kind) :
    m.read32 (childPC s.pc kind+BitVec.ofNat 64 off) = s.mem.read32 (childPC s.pc kind+BitVec.ofNat 64 off) := by
  apply read32_agrees
  intro j hj
  apply frame.outside
  intro writable
  have different : childCode s kind ≠ stack s := by
    intro eq
    have width := congrArg Region.size eq
    change childExtent kind=224 at width
    cases kind <;> contradiction
  have hit : (childCode s kind).Contains (childPC s.pc kind+BitVec.ofNat 64 off+BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in (entry.textValid _ member) (by change off+j<childExtent kind; omega)
  exact entry.stackSeparate _ (List.mem_append_right _ member) different _ writable hit

theorem StackFrame.equalImage {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (childPC s.pc .equal) m := by
  intro i hi
  obtain ⟨aligned,executable,word⟩ := entry.equalImage i hi
  refine ⟨aligned,(frame.exec _ _).trans executable,?_⟩
  exact (frame.childWord entry .equal (by simp [codeRegions]) (by
    change 4*i+4≤44; change i<11 at hi; omega)).trans word

def localKey (s : State) : Region := piece (stateHeader s) 72 32
def remoteKey (s : State) : Region := piece (enrInput s) 0 32

def equalArgs (initial s : State) : State :=
  let a := writeAt s 9 (stateBase initial) (sitePC initial.pc 15)
  let b := writeAt a 0 (localKey initial).base (sitePC initial.pc 16)
  let c := writeAt b 1 (enrBase initial) (sitePC initial.pc 17)
  writeAt c 2 32#64 (sitePC initial.pc 18)

def equalLinked (initial s : State) : State :=
  linked initial (equalArgs initial s) 18 (childPC initial.pc .equal)

theorem equal_setup {s u : State} (entry : Entry s enr) (ep : EndpointPhase s u enr)
    (available : u.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) u [marked s 13,.caller ⟨sitePC s.pc 14,some (scratchBase s+8#64,8),none⟩,
        marked s 15,marked s 16,marked s 17,marked s 18] (equalLinked s u) := by
  obtain ⟨branched,selected⟩ := ep.cursor.zeroBranch (yes:=104) (no:=14) entry 0 364#64 rfl (by decide) (by decide)
  change ¬u.readReg64 (.gpr 0) = 0#64 at available
  rw [if_neg available] at branched selected
  let v := u.setPC (sitePC s.pc 14)
  have frame : StackFrame s v.mem := ep.frame
  have context : v.readReg64 (.gpr 28) = scratchBase s := ep.header
  have allow : v.mem.canRead (v.readReg64 (.gpr 28)+8#64) 8 = true := by
    rw [context]
    exact frame.loanRead entry (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s) 8 8 (by change 8+8≤32; decide)
  have input : v.mem.read64 (v.readReg64 (.gpr 28)+8#64) = stateBase s := by
    rw [context]
    exact frame.statePointer entry
  obtain ⟨first,c1⟩ := Cursor.load (s:=v) (j:=15) entry selected 9 28 8#64 (by decide) allow rfl (by decide)
  rw [input] at first c1
  obtain ⟨second,c2⟩ := c1.add (j:=16) entry 0 (.gpr 9) 72 rfl (by decide)
  have arg := ep.enrPointer
  obtain ⟨third,c3⟩ := c2.move (j:=17) entry 1 19 (by decide) rfl (by decide)
  have remote : (writeAt (writeAt v 9 (stateBase s) (sitePC s.pc 15)) 0
      ((writeAt v 9 (stateBase s) (sitePC s.pc 15)).readReg64 (.gpr 9)+(72 : BitVec 12).zeroExtend 64)
      (sitePC s.pc 16)).readReg64 (.gpr 19) = enrBase s := by
    rw [Discv5.Model.NodeCount.ARM64.write_other _ 0 19 _ _ (by decide),
      Discv5.Model.NodeCount.ARM64.write_other _ 9 19 _ _ (by decide)]
    exact arg
  rw [remote] at third c3
  obtain ⟨fourth,c4⟩ := c3.literal (j:=18) entry 2 32 (by decide) rfl (by decide)
  have target := (call_destination s.pc (i:=18) (callee:=.equal) (delta:=-8744#64) (by decide)).2.2
  have fifth := c4.link entry (-8744#64) _ rfl target
  rw [context] at first
  exact branched.append (first.append (second.append (third.append (fourth.append fifth))))

end Discv5.NodeAdd.ARM64
