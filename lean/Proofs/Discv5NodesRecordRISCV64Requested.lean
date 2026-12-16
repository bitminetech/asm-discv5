import Proofs.Discv5NodesRecordRISCV64ScanLoop

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


theorem scan_start_frame (p : Placement) (s : Machine) (base req : Address) :
    scanFrame (scanStart p s base req) = scanFrame s := by
  unfold scanFrame spare scanStart
  dsimp only
  repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem requested_run {l : Layout} {q : Request} {r : ENRDecode.CheckedRecord}
    {p : Placement} {s : Machine} {base stop needle : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (request : s.regs.get? .x18 = some l.request.base)
    (arg : s.regs.get? .x10 = some needle)
    (count : ByteRead p (put s .nextPC (fallPC base 80)) (l.request.base+136#64))
    (halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
      ∀ t, Kept s t → t.mem = s.mem → HalfRead p t a)
    (result : DistanceScan l (view p s).byteAt q r needle) :
    ∃ reads t, let tr := scanStartTrace base l.request.base ++ scanTrace base reads (requested q (decodedId r))
      reads = distanceReads l q r ∧ BodyReplay base stop s tr t ∧ tr.length ≤ 21 ∧
      t.regs.get? .PC = some (sitePC base (scanExit (requested q (decodedId r)))) ∧ Kept s t ∧ t.mem = s.mem ∧
      scanFrame t = scanFrame s ∧ ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0 := by
  obtain ⟨reads,publicReads,scan,bound,permissions⟩ := result.scan
  obtain ⟨start,first,cur⟩ := scan_start region pc request count
  let a := scanStart p s base l.request.base
  have ready (t : Machine) (h : Kept a t) (m : t.mem = a.mem) : Ready p t base stop :=
    region t (first.trans h) m
  have value : a.regs.get? .x10 = some needle := by
    unfold a scanStart
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg
  have n : a.regs.get? .x6 = some (((view p s).byteAt (l.request.base+136)).zeroExtend 64) := by
    unfold a scanStart
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)
  have pointer : a.regs.get? .x7 = some (l.request.base+140) := advance_value _ _ _ _ (by decide)
  obtain ⟨t,run,done,frame,mem,fixed⟩ := scan_run scan ready cur rfl value n pointer
    (fun addr hit u h eq => halfwords addr (permissions addr hit).1 (permissions addr hit).2 u (first.trans h) eq)
  refine ⟨reads,t,publicReads,start.append run,?_,done,first.trans frame,mem,
    fixed.trans (scan_start_frame _ _ _ _),permissions⟩
  rw [List.length_append]
  have := scan_bound base reads (requested q (decodedId r))
  change 2 + _ ≤ 21
  omega

end Discv5.NodesRecord.RISCV64
