import Proofs.Discv5NodesRecordX86_64ScanCompare
import Proofs.Discv5NodesRecordScanControl

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (decRegister)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

def scanExit (found : Bool) : Site := if found then 62 else 96

def scanTrace (base : Address) : List Address → Bool → List Access
  | [], _ => countBranchTrace base
  | ptr :: more, found =>
    countBranchTrace base ++ (matchTrace base ptr ++
      (if more.isEmpty && found then [] else retryTrace base ++ scanTrace base more found))

theorem scan_bound (base : Address) (reads : List Address) (found : Bool) :
    (scanTrace base reads found).length ≤ 8 * reads.length + 2 := by
  induction reads with
  | nil => simp [scanTrace,countBranchTrace]
  | cons ptr more ih =>
    rw [scanTrace]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,
      countBranchTrace,matchTrace,retryTrace] <;> omega

def scanFrame (s : Cpu) :=
  (s.mem,s.regs.rsp,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r15,NodeAdd.X86_64.platformState s)

theorem scan_run {initial s : Cpu} {m : OnAddNode.Bytes} {needle n p : Address}
    {reads : List Address} {found : Bool} (entry : SaveEntry initial) (exit : canonical (sitePC initial.rip 96) = true)
    (hitPC : canonical (sitePC initial.rip 62) = true) (back : canonical (sitePC initial.rip 54) = true)
    (scan : Scan m needle n p reads found)
    (cursor : Cursor initial 54 s)
    (bytes : s.mem.read = m) (value : s.regs.rax = needle)
    (remaining : s.regs.rcx = n) (pointer : s.regs.rdx = p) :
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial.rip reads found) t ∧
      Cursor initial (scanExit found) t ∧ scanFrame t = scanFrame s := by
  induction scan generalizing s with
  | done ptr =>
    obtain ⟨one,cur⟩ := count_branch entry cursor exit
    rw [remaining,countTarget,if_neg (fun h => h rfl)] at cur
    exact ⟨_,one,cur,rfl⟩
  | @hit k ptr nonzero eq =>
    obtain ⟨one,cur⟩ := count_branch entry cursor exit
    rw [remaining,countTarget,if_pos (show k ≠ 0#64 from nonzero)] at cur
    have fetch : half s.mem.read ptr = half m ptr := by rw [bytes]
    obtain ⟨two,cmp⟩ := compare_run entry cur (ptr := ptr) (needle := needle)
      (word := half m ptr) pointer value fetch hitPC
    rw [matchSite,if_pos eq] at cmp
    rw [scanTrace,if_pos (by rfl),List.append_nil]
    exact ⟨_,one.append two,cmp,rfl⟩
  | @step k ptr more result nonzero ne next ih =>
    obtain ⟨one,cur⟩ := count_branch entry cursor exit
    rw [remaining,countTarget,if_pos (show k ≠ 0#64 from nonzero)] at cur
    have fetch : half s.mem.read ptr = half m ptr := by rw [bytes]
    obtain ⟨two,cmp⟩ := compare_run entry cur (ptr := ptr) (needle := needle)
      (word := half m ptr) pointer value fetch hitPC
    rw [matchSite,if_neg ne] at cmp
    obtain ⟨three,again⟩ := retry_run entry cmp back
    obtain ⟨t,tail,finished,frame⟩ := ih again bytes value
      (congrArg (fun count : Address => count-1) remaining) rfl
    rw [scanTrace,next.empty_misses,if_neg (by decide)]
    exact ⟨t,one.append (two.append (three.append tail)),finished,frame⟩

end Discv5.NodesRecord.X86_64
