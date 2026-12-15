import Proofs.Discv5ShellReceiveMacOSArm64Poll
import Proofs.Discv5ShellReceiveMacOSArm64RegistrationFailure

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

def afterPair (s : State) : Nat :=
  if s.mem.read16 (s.sp+206) ≠ 0 ∨ s.mem.read16 (s.sp+214) = 1 then 147 else 97

def DispatchAccess (s : State) (o : Observation) :=
  (o.read = none ∨ o.read = some (s.sp+206,2) ∨ o.read = some (s.sp+214,2)) ∧ o.write = none

theorem pair_dispatch_access (h : Active c s) (pc : s.pc = sitePC c.base 92)
    (fd : s.mem.canRead (s.sp+206) 2 = true) (q : s.mem.canRead (s.sp+214) 2 = true) :
    let t := dispatch c.base s
    ∃ tr, tr.length ≤ 5 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      t.pc = sitePC c.base (afterPair s) ∧
      t.readReg64 (.gpr 22) = (s.mem.read16 (s.sp+206)).zeroExtend 64 ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ ∀ o ∈ tr, DispatchAccess s o := by
  have dest : (dispatch c.base s).pc = sitePC c.base (afterPair s) := by
    rw [dispatch_target _ _ h.aligned fd q,pc]
    unfold afterPair
    split <;> simp [sitePC,BitVec.add_assoc,BitVec.reduceAdd]
  let w := s.mem.read16 (s.sp+206)
  let a := (s.writeReg .W32 (.gpr 22) (w.zeroExtend 64)).advancePC
  have first := h.step pc loadSocket (by decide) (by decide +kernel)
  unfold loadSocket at first
  rw [load_halfword _ _ _ _ h.aligned fd] at first
  have reg : a.readReg64 (.gpr 22) = w.zeroExtend 64 := by
    simp [a,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,
      RegFile.write,RegFile.read,BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  have test : (linkedProgram c.base).evalInst checkSocket a =
      a.setPC (if w = 0 then s.pc + 8 else s.pc + 220) := by
    have low : a.readReg .W32 (.gpr 22) = w.zeroExtend 64 := by
      change ((a.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 = _
      rw [reg]; simp [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
    change (if (a.readReg .W32 (.gpr 22) == 0#64) != true then _ else _) = _
    rw [low]
    have equiv : w.zeroExtend 64 = 0#64 ↔ w = 0#16 := by
      constructor
      · intro eq
        have low16 := congrArg (BitVec.truncate 16) eq
        simpa [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le] using low16
      · intro eq
        rw [eq]; decide
    by_cases zero : w = 0
    · rw [if_neg (by simp [equiv.mpr zero]),if_pos zero]
      change a.setPC (s.pc + 4 + 4) = _
      rw [BitVec.add_assoc]; rfl
    · rw [if_pos (by simp [equiv]; exact zero),if_neg zero]
      change a.setPC (s.pc + 4 + 216) = _
      rw [BitVec.add_assoc]; rfl
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have second := ha.step (show a.pc = sitePC c.base 93 from advance pc)
    checkSocket (by decide) (by decide +kernel)
  rw [test] at second
  dsimp only
  suffices ∃ tr, tr.length ≤ 5 ∧ Segment c.base c.stop s tr (dispatch c.base s) ∧
      Active c (dispatch c.base s) ∧ Frame s (dispatch c.base s) ∧
      (dispatch c.base s).readReg64 (.gpr 22) = w.zeroExtend 64 ∧
      (dispatch c.base s).readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ ∀ o ∈ tr, DispatchAccess s o by
    obtain ⟨tr,n,p,l,f,r,b,safe⟩ := this
    exact ⟨tr,n,p,l,f,dest,r,b,safe⟩
  unfold dispatch loadSocket
  dsimp only
  rw [load_halfword _ _ _ _ h.aligned fd,test]
  by_cases ready : w ≠ 0
  · rw [if_pos ready,if_neg ready]
    rw [if_neg ready] at second
    refine ⟨_,by simp,first.append second,
      h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,reg,rfl,?_⟩
    intro o m
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨.inr (.inl rfl),rfl⟩
    · exact ⟨.inl rfl,rfl⟩
  have empty := Classical.not_not.mp ready
  rw [if_neg ready,if_pos empty]
  rw [if_pos empty] at second
  let b := a.setPC (s.pc+8)
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 94 := by
    change s.pc + 8 = _
    rw [pc]; simp [sitePC,BitVec.add_assoc,BitVec.reduceAdd]
  have third := hb.step nb loadQueue (by decide) (by decide +kernel)
  unfold loadQueue at third ⊢
  have access : b.mem.canRead (b.sp+214) 2 = true := q
  rw [load_halfword c.base b _ _ hb.aligned access] at third ⊢
  let d := (b.writeReg .W32 (.gpr 9) ((b.mem.read16 (b.sp+214)).zeroExtend 64)).advancePC
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base 95 := advance nb
  have fourth := hd.step nd compareQueue (by decide) (by decide +kernel)
  let e := (linkedProgram c.base).evalInst compareQueue d
  have he : Active c e := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have ne : e.pc = sitePC c.base 96 := advance nd
  have fifth := he.step ne checkQueue (by decide) (by decide +kernel)
  have path := (((first.append second).append third).append fourth).append fifth
  refine ⟨_,by simp,path,?_⟩
  change (Active c (if ConditionHolds .EQ e.pstate then e.setPC (e.pc+204) else e.advancePC)) ∧ _
  generalize eq : (linkedProgram c.base).evalInst checkQueue e = last
  change (if ConditionHolds .EQ e.pstate then e.setPC (e.pc+204) else e.advancePC) = last at eq
  rw [← eq]
  have safe : ∀ o ∈ [observe loadSocket s,observe checkSocket a,observe loadQueue b,
      observe compareQueue d,observe checkQueue e], DispatchAccess s o := by
    intro o m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inr (.inl rfl),rfl⟩
    · exact ⟨.inl rfl,rfl⟩
    · exact ⟨.inr (.inr rfl),rfl⟩
    all_goals exact ⟨.inl rfl,rfl⟩
  split <;> exact ⟨h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live,⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,reg,rfl,safe⟩

theorem pair_dispatch (h : Active c s) (pc : s.pc = sitePC c.base 92)
    (fd : s.mem.canRead (s.sp+206) 2 = true) (q : s.mem.canRead (s.sp+214) 2 = true) :
    let t := dispatch c.base s
    ∃ tr, tr.length ≤ 5 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧ Frame s t ∧
      t.pc = sitePC c.base (afterPair s) ∧
      t.readReg64 (.gpr 22) = (s.mem.read16 (s.sp+206)).zeroExtend 64 ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  obtain ⟨tr,n,path,live,f,pos,ready,err,_⟩ := pair_dispatch_access h pc fd q
  exact ⟨tr,n,path,live,f,pos,ready,err⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
