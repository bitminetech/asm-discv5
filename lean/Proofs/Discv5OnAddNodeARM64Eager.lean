import Proofs.Discv5OnAddNodeARM64CopyLoan
import Proofs.Discv5CopyARM64Replay

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (wholeCall Completed)
open Discv5.Bucket.ARM64 (write64_bytes)

theorem eager_bytes (m : Memory) (dst : Address) (data : List (BitVec 8)) (a : Address)
    (ready : m.isLazyFree a = false) : (m.writeBytes dst data).isLazyFree a = false := by
  induction data generalizing m dst with
  | nil => exact ready
  | cons x xs ih =>
    apply ih
    by_cases hit : a = dst
    · subst a
      simp only [Memory.isLazyFree,Memory.write8,if_true]
      cases m.rawPerm dst <;> rfl
    · simpa [Memory.isLazyFree,Memory.write8,hit] using ready

theorem eager_word (m : Memory) (dst : Address) (word : BitVec 64) (a : Address)
    (ready : m.isLazyFree a = false) : (m.write64 dst word).isLazyFree a = false := by
  rw [write64_bytes]
  exact eager_bytes _ _ _ _ ready

private theorem copy_exit {base stop : Address} {s u v : State} {events other}
    (path : Copy.ARM64.Replay base stop s events u) (ret : u.pc = stop)
    (alt : Copy.ARM64.Replay base stop s other v) (back : v.pc = stop) : u = v := by
  induction path generalizing v other with
  | done =>
    cases alt with
    | done => rfl
    | next _ pre _ _ => exact False.elim (pre ret)
  | next _ pre fetch _ ih =>
    cases alt with
    | done => exact False.elim (pre back)
    | next _ _ fetch' tail =>
      cases Option.some.inj (fetch.symm.trans fetch')
      exact ih ret tail back

theorem copy_eager {l : Layout} {s u v : State} {trace}
    (site : CopySite l s u) (entry : Copy.ARM64.Entry u) (done : Completed u v trace)
    (a : Address) (ready : s.mem.isLazyFree a = false) : v.mem.isLazyFree a = false := by
  obtain ⟨last,path,ret,_,mem,_⟩ := wholeCall entry.cursor rfl
  rw [copy_exit done.1 done.2.1 path ret,mem,site.memory]
  apply eager_bytes
  unfold preparedMemory
  exact eager_word _ _ _ _ (eager_word _ _ _ _ (eager_word _ _ _ _ (eager_bytes _ _ _ _ ready)))

end Discv5.OnAddNode.ARM64
