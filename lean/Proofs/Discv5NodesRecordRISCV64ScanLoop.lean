import Proofs.Discv5NodesRecordRISCV64ScanCompare
import Proofs.Discv5NodesRecordScanControl

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000


open Discv5.Bucket.RISCV64 (put_replace)

def scanExit (found : Bool) : SiteIndex := if found then 88 else 133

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

/-- Registers needed at the routing call in addition to the explicit caller arguments. -/
def spare (s : Machine) : List (Option Address) :=
  [s.regs.get? .x13,
   s.regs.get? .x14,
   s.regs.get? .x8,
   s.regs.get? .x9,
   s.regs.get? .x21,
   s.regs.get? .x22,
   s.regs.get? .x23,
   s.regs.get? .x24,
   s.regs.get? .x25,
   s.regs.get? .x27]

def Available (s : Machine) : Prop := none ∉ spare s

theorem Available.of_eq {s t : Machine} (h : Available s) (eq : spare t = spare s) : Available t := by
  unfold Available
  rw [eq]
  exact h

theorem Available.saved {s : Machine} (h : Available s) {ret req row buf work : Address}
    (link : s.regs.get? .x1 = some ret) (request : s.regs.get? .x18 = some req)
    (lookup : s.regs.get? .x19 = some row) (peer : s.regs.get? .x20 = some buf)
    (workspace : s.regs.get? .x26 = some work) :
    ∀ i < 13, ∃ value, savedGpr s i = some value := by
  have value (o : Option Address) (mem : o ∈ spare s) : ∃ v, o = some v := by
    cases o with
    | none => exact False.elim (h mem)
    | some v => exact ⟨v,rfl⟩
  intro i hi
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,link⟩
  · exact value (s.regs.get? .x8) (by simp [spare])
  · exact value (s.regs.get? .x9) (by simp [spare])
  · exact ⟨_,request⟩
  · exact ⟨_,lookup⟩
  · exact ⟨_,peer⟩
  · exact value (s.regs.get? .x21) (by simp [spare])
  · exact value (s.regs.get? .x22) (by simp [spare])
  · exact value (s.regs.get? .x23) (by simp [spare])
  · exact value (s.regs.get? .x24) (by simp [spare])
  · exact value (s.regs.get? .x25) (by simp [spare])
  · exact ⟨_,workspace⟩
  · exact value (s.regs.get? .x27) (by simp [spare])

theorem Available.temps {s : Machine} (h : Available s) :
    ∃ a b, s.regs.get? .x13 = some a ∧ s.regs.get? .x14 = some b := by
  cases a : s.regs.get? .x13 with
  | none => exact False.elim (h (by simp [spare,a]))
  | some v =>
    cases b : s.regs.get? .x14 with
    | none => exact False.elim (h (by simp [spare,b]))
    | some w => exact ⟨v,w,rfl,rfl⟩

theorem spare_abi {s t : Machine}
    (a3 : t.regs.get? .x13 = s.regs.get? .x13) (a4 : t.regs.get? .x14 = s.regs.get? .x14)
    (same : ∀ i < 13, savedGpr t i = savedGpr s i) :
    spare t = spare s := by
  unfold spare
  rw [a3,a4]
  apply congrArg (List.cons _)
  apply congrArg (List.cons _)
  exact congr (congrArg List.cons (same 1 (by decide))) (
    congr (congrArg List.cons (same 2 (by decide))) (
    congr (congrArg List.cons (same 6 (by decide))) (
    congr (congrArg List.cons (same 7 (by decide))) (
    congr (congrArg List.cons (same 8 (by decide))) (
    congr (congrArg List.cons (same 9 (by decide))) (
    congr (congrArg List.cons (same 10 (by decide))) (
    congr (congrArg List.cons (same 12 (by decide))) (rfl))))))))

/-- Registers that must survive every iteration before the local-ID check. -/
def scanFrame (s : Machine) :=
  (s.regs.get? .x2,s.regs.get? .x18,s.regs.get? .x19,s.regs.get? .x26,spare s)

private theorem count_frame (base k : Address) (s : Machine) :
    scanFrame (countBranch base k s) = scanFrame s := by
  unfold scanFrame spare countBranch branchState
  repeat rw [read_put_other _ _ _ _ (by decide)]

private theorem compare_frame (s : Machine) (base ptr word needle : Address) :
    scanFrame (compared s base ptr word needle) = scanFrame s := by
  unfold scanFrame spare compared branchState advanceData
  dsimp only
  repeat rw [read_put_other _ _ _ _ (by decide)]

private theorem retry_frame (s : Machine) (base k : Address) :
    scanFrame (retryState s base k) = scanFrame s := by
  unfold scanFrame spare retryState branchState advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]

theorem scan_run {p : Placement} {s : Machine} {base stop : Address}
    {m : OnAddNode.Bytes} {needle n ptr : Address} {reads : List Address} {found : Bool}
    (scan : Scan m needle n ptr reads found)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 82))
    (bytes : (view p s).byteAt = m) (value : s.regs.get? .x10 = some needle)
    (remaining : s.regs.get? .x6 = some n) (pointer : s.regs.get? .x7 = some ptr)
    (read : ∀ a ∈ reads, ∀ t, Kept s t → t.mem = s.mem → HalfRead p t a) :
    ∃ t, BodyReplay base stop s (scanTrace base reads found) t ∧
      t.regs.get? .PC = some (sitePC base (scanExit found)) ∧ Kept s t ∧ t.mem = s.mem ∧
      scanFrame t = scanFrame s := by
  induction scan generalizing s with
  | done ptr =>
    obtain ⟨one,first,cur⟩ := count_branch region pc remaining
    rw [countTarget,if_neg (fun h => h rfl)] at cur
    exact ⟨_,one,cur,first,rfl,count_frame _ _ _⟩
  | @hit k ptr nonzero eq =>
    obtain ⟨one,first,cur⟩ := count_branch region pc remaining
    rw [countTarget,if_pos (show k ≠ 0#64 from nonzero)] at cur
    let a := countBranch base k s
    have ready (t : Machine) (h : Kept a t) (mem : t.mem = a.mem) : Ready p t base stop :=
      region t (first.trans h) mem
    have a7 : a.regs.get? .x7 = some ptr := by
      unfold a countBranch branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      exact pointer
    have a10 : a.regs.get? .x10 = some needle := by
      unfold a countBranch branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      exact value
    have fetch : half (view p a).byteAt ptr = half m ptr := by
      change half (view p s).byteAt ptr = _
      rw [bytes]
    obtain ⟨two,second,cmp⟩ := compare_run ready cur a7 a10
      (read ptr (by simp) _ (kept_put first .nextPC _ rfl) rfl) fetch
    rw [matchSite,if_pos eq] at cmp
    rw [scanTrace,if_pos (by rfl),List.append_nil]
    exact ⟨_,one.append two,cmp,first.trans second,rfl,
      (compare_frame _ _ _ _ _).trans (count_frame _ _ _)⟩
  | @step k ptr more result nonzero ne next ih =>
    obtain ⟨one,first,cur⟩ := count_branch region pc remaining
    rw [countTarget,if_pos (show k ≠ 0#64 from nonzero)] at cur
    let a := countBranch base k s
    have ready (t : Machine) (h : Kept a t) (mem : t.mem = a.mem) : Ready p t base stop :=
      region t (first.trans h) mem
    have a7 : a.regs.get? .x7 = some ptr := by
      unfold a countBranch branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      exact pointer
    have a10 : a.regs.get? .x10 = some needle := by
      unfold a countBranch branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      exact value
    have fetch : half (view p a).byteAt ptr = half m ptr := by
      change half (view p s).byteAt ptr = _
      rw [bytes]
    obtain ⟨two,second,cmp⟩ := compare_run ready cur a7 a10
      (read ptr (by simp) _ (kept_put first .nextPC _ rfl) rfl) fetch
    rw [matchSite,if_neg ne] at cmp
    let b := compared a base ptr (half m ptr) needle
    have b6 : b.regs.get? .x6 = some k := by
      unfold b compared a countBranch branchState advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact remaining
    have keep := first.trans second
    obtain ⟨three,third,again⟩ := retry_run (p := p) (stop := stop)
      (fun t h mem => region t (keep.trans h) mem) cmp b6
    let c := retryState b base k
    have c10 : c.regs.get? .x10 = some needle := by
      unfold c retryState b compared branchState advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact a10
    have c6 : c.regs.get? .x6 = some (k-1) := by
      unfold c retryState branchState advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    have c7 : c.regs.get? .x7 = some (ptr+2) := by
      unfold c retryState b compared branchState advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    have kept := keep.trans third
    have cb : (view p c).byteAt = m := bytes
    obtain ⟨t,tail,finished,frame,mem,fixed⟩ := ih (fun u h eq => region u (kept.trans h) eq)
      again cb c10 c6 c7 (fun addr ok u h eq => read addr (List.mem_cons_of_mem _ ok) u (kept.trans h) eq)
    rw [scanTrace,next.empty_misses,if_neg (by decide)]
    exact ⟨t,one.append (two.append (three.append tail)),finished,kept.trans frame,mem,
      fixed.trans ((retry_frame _ _ _).trans ((compare_frame _ _ _ _ _).trans (count_frame _ _ _)))⟩

end Discv5.NodesRecord.RISCV64
