import Proofs.Discv5NodesRecordARM64ScanCompare
import Proofs.Discv5NodesRecordScanControl

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

def scanExit (found : Bool) : Site := if found then 73 else 112

def scanTrace (base : Address) : List Address → Bool → List Access
  | [], _ => countBranchTrace base
  | ptr :: more, found =>
    countBranchTrace base ++ (matchTrace base ptr ++
      (if more.isEmpty && found then [] else retryTrace base ++ scanTrace base more found))

theorem scan_bound (base : Address) (reads : List Address) (found : Bool) :
    (scanTrace base reads found).length ≤ 6 * reads.length + 1 := by
  induction reads with
  | nil => simp [scanTrace,countBranchTrace]
  | cons ptr more ih =>
    rw [scanTrace]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,
      countBranchTrace,matchTrace,retryTrace] <;> omega

def scanFrame (s : State) :=
  (s.mem,s.sp,s.readReg64 (.gpr 18),s.readReg64 (.gpr 20),s.readReg64 (.gpr 21),
    s.readReg64 (.gpr 22),s.readReg64 (.gpr 28),NodeFind.ARM64.keptMachine s)

theorem scan_run {initial s : State} {m : OnAddNode.Bytes} {needle n p : Address}
    {reads : List Address} {found : Bool} (entry : SaveEntry initial)
    (scan : Scan m needle n p reads found)
    (cursor : Cursor initial 67 s)
    (bytes : s.mem.read8 = m) (value : s.readReg64 .x0 = needle)
    (remaining : s.readReg64 (.gpr 10#5) = n) (pointer : s.readReg64 (.gpr 11) = p)
    (read : ∀ ptr ∈ reads, s.mem.canRead ptr 2 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (scanTrace initial.pc reads found) t ∧
      Cursor initial (scanExit found) t ∧ scanFrame t = scanFrame s := by
  induction scan generalizing s with
  | done ptr =>
    obtain ⟨one,cur⟩ := count_branch entry cursor
    rw [remaining,countTarget,if_neg (fun h => h rfl)] at cur
    exact ⟨_,one,cur,rfl⟩
  | @hit k ptr nonzero eq =>
    obtain ⟨one,cur⟩ := count_branch entry cursor
    rw [remaining,countTarget,if_pos (show k ≠ 0#64 from nonzero)] at cur
    have fetch : half s.mem.read8 ptr = half m ptr := by rw [bytes]
    obtain ⟨two,cmp⟩ := compare_run entry cur (ptr := ptr) (needle := needle)
      (word := half m ptr) pointer value (read ptr (by simp)) fetch
    rw [matchSite,if_pos eq] at cmp
    rw [scanTrace,if_pos (by rfl),List.append_nil]
    exact ⟨_,one.append two,cmp,rfl⟩
  | @step k ptr more result nonzero ne next ih =>
    obtain ⟨one,cur⟩ := count_branch entry cursor
    rw [remaining,countTarget,if_pos (show k ≠ 0#64 from nonzero)] at cur
    have fetch : half s.mem.read8 ptr = half m ptr := by rw [bytes]
    obtain ⟨two,cmp⟩ := compare_run entry cur (ptr := ptr) (needle := needle)
      (word := half m ptr) pointer value (read ptr (by simp)) fetch
    rw [matchSite,if_neg ne] at cmp
    obtain ⟨three,again⟩ := retry_run entry cmp (count := k) remaining
    obtain ⟨t,tail,finished,frame⟩ := ih again bytes value
      rfl rfl (fun a h => read a (List.mem_cons_of_mem _ h))
    rw [scanTrace,next.empty_misses,if_neg (by decide)]
    exact ⟨t,one.append (two.append (three.append tail)),finished,frame⟩

end Discv5.NodesRecord.ARM64
