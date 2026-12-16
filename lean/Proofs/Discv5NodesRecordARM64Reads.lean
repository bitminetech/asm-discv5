import Proofs.Discv5NodesRecordARM64Eager
import Proofs.Discv5NodesRecordARM64EmitPlatform
import Proofs.Discv5NodesRecordARM64Counter
import Proofs.Discv5NodeAddARM64EndpointRun

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes write_bytes_preserves_read pushed savedBytes)

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

/-- All previously readable spans remain readable, including spans crossing a write. -/
def Reads (m n : Memory) : Prop :=
  ∀ a w, m.canRead a w = true → n.canRead a w = true

namespace Reads

theorem refl (m : Memory) : Reads m m := fun _ _ h => h

theorem trans {m n k : Memory} (h : Reads m n) (g : Reads n k) : Reads m k :=
  fun a w r => g a w (h a w r)

theorem bytes (m : Memory) (p : Address) (bs : List (BitVec 8)) : Reads m (m.writeBytes p bs) :=
  fun a w h => write_bytes_preserves_read m p a bs w h

theorem word (m : Memory) (p v : Address) : Reads m (m.write64 p v) := by
  rw [write64_bytes]
  exact bytes _ _ _

theorem grants {m n : Memory} (same : ∀ a, n.perm a = m.perm a)
    (eager : ∀ a, m.isLazyFree a = false → n.isLazyFree a = false)
    : Reads m n := by
  intro addr size read
  have preserve (a : Address) (k : Nat) (h : m.allNoLazyFree a k = true) :
      n.allNoLazyFree a k = true := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Memory.allNoLazyFree] at h
      have pair := Bool.and_eq_true_iff.mp h
      rw [Memory.allNoLazyFree]
      simp [eager a (by simpa using pair.1),ih _ pair.2]
  rw [Memory.canRead,same_grant same]
  unfold Memory.canRead at read
  obtain ⟨grant,ready⟩ := Bool.and_eq_true_iff.mp read
  exact Bool.and_eq_true_iff.mpr ⟨grant,preserve _ _ ready⟩


theorem copy {u v : State} {trace} (entry : Copy.ARM64.Entry u)
    (done : Copy.ARM64.Completed u v trace) : Reads u.mem v.mem := by
  obtain ⟨last,path,ret,_,mem,_⟩ := Copy.ARM64.wholeCall entry.cursor rfl
  rw [copy_exit done.1 done.2.1 path ret,mem]
  exact bytes _ _ _

theorem endpoint {u v : State} {events} (entry : ENREndpoint.ARM64.Entry u)
    (done : ENREndpoint.ARM64.Completed u v events) : Reads u.mem v.mem :=
  NodeAdd.ARM64.endpoint_readable entry done

theorem find {u v : State} {trace} (proof : CandidateFind.ARM64.CheckedCompare)
    (entry : CandidateFind.ARM64.Entry u) (done : CandidateFind.ARM64.Completed u v trace) :
    Reads u.mem v.mem := by
  rw [(CandidateFind.ARM64.post proof entry done).2.1.memory]
  exact bytes _ _ _

theorem count (l : Layout) (base n : Address) (u : State) :
    Reads u.mem (counted l base n u).mem :=
  word u.mem l.found.base (n+1#64)

open Discv5.Action.ARM64 in
theorem action (checked : Equal Action.ARM64.requirements)
    (zero : Equal Zero.ARM64.requirements) {actual : Nat} {s t : State}
    {trace : Action.ARM64.Transcript} (entry : Action.ARM64.Entry actual s)
    (run : Action.ARM64.Completed s t trace) : Reads s.mem t.mem := by
  obtain ⟨_,_,_,_,unique⟩ := checked.termination actual s entry
  obtain ⟨z,_,done,_,_,mem,_⟩ := canonical_run zero entry
  rw [(unique _ _ run).1,← (unique _ _ done).1,mem]
  have memory : (pushed s 6).mem = s.mem.writeBytes (frame s).base (savedBytes s 6) := by
    simp only [pushed, frame, Discv5.Bucket.ARM64.stack, State.setMem, State.setPC, State.writeReg64] <;> rfl
  unfold finalMemory
  split
  · unfold recordMemory cleared Zero.ARM64.fill Action.ARM64.counted
    rw [memory]
    simp only [write64_bytes]
    intro a w r
    repeat apply write_bytes_preserves_read
    exact r
  · rw [memory]
    exact bytes _ _ _

end Reads
end Discv5.NodesRecord.ARM64
