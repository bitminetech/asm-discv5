import Proofs.Discv5ShellNowARM64SystemCall
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot_second saveOrder savedBytes saved_pair write_bytes_preserves_read)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

set_option maxHeartbeats 1000000

def saveMem (s : State) : Memory := s.mem.writeBytes (stack s) (savedBytes s 4)

theorem saved_values (s : State) {k : Nat} (bound : k < 4) :
    (saveMem s).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    (saveMem s).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  let adjusted : State := {s with sp := stack s + 96#64}
  have sameBase : (Discv5.Bucket.ARM64.stack adjusted).base = stack s := by
    change stack s + 96#64 - 96#64 = _
    exact BitVec.add_sub_cancel _ _
  have sameSaved : savedBytes adjusted 4 = savedBytes s 4 := rfl
  have values := saved_pair adjusted 4 (by decide) bound
  dsimp only at values
  rw [sameBase, sameSaved] at values
  have slots : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases slots with rfl | rfl | rfl | rfl <;> exact values

theorem saved_read {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (off width : Nat) (fit : off + width ≤ 64) :
    (saveMem s).canRead (stack s + BitVec.ofNat 64 off) width = true := by
  apply write_bytes_preserves_read
  exact canRead_slice s.mem (stack s) off width 64 fit entry.stackRead

theorem start_restore {target : Target} {api : Address} {s : State} (c : Completion)
    (entry : Entry target api s) :
    (summary target api c s).mem = saveMem s ∧ (summary target api c s).sp = stack s ∧
      (summary target api c s).status = .Running := by
  cases target <;> exact ⟨rfl,rfl,entry.running⟩

end Discv5.ShellNow.ARM64.System
