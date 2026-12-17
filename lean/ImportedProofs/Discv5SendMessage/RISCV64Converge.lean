import ImportedProofs.Discv5SendMessage.RISCV64Persist

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

theorem join_hit {base stop : Address}
    (v : l.Valid i) (code : Address → Prop)
    (hit : selected i = some j) (live : Live s l)
    (ptr : s.regs.get? .x19 = some (l.slot j).base)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 48)) :
    let t := matched base (l.slot j).base l.scratch.base s
    BodyReplay base stop s (matchedTrace base) t ∧
      t.regs.get? .PC = some (sitePC base 80) ∧ Live t l ∧ Routed t l i ∧
      DataSame l (ramView p s) (ramView p t) ∧ Preserved l code (ramView p s) (ramView p t) := by
  obtain ⟨path,_,dest⟩ := matched_run region pc ptr live.work
  refine ⟨path,dest,?_,hit_route (s := s) base l hit,
    DataSame.refl v (ramView p s),⟨.refl _ (Layout.saved_stack v).1,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  unfold matched branchState
  constructor
  all_goals
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact live.work
  · exact live.peer
  · exact live.endpoint
  · exact live.state
  · exact live.head
  · exact live.sp

theorem join_miss {base stop : Address}
    (v : l.Valid i) (code : Address → Prop)
    (miss : selected i = none) (live : Live s l)
    (ptr : s.regs.get? .x22 = some l.probeData.base)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 76)) :
    let t := unmatched base l.scratch.base l.probeData.base s
    BodyReplay base stop s (unmatchedTrace base) t ∧
      t.regs.get? .PC = some (sitePC base 80) ∧ Live t l ∧ Routed t l i ∧
      DataSame l (ramView p s) (ramView p t) ∧ Preserved l code (ramView p s) (ramView p t) := by
  obtain ⟨path,_,dest⟩ := unmatched_run region pc live.work ptr
  refine ⟨path,dest,?_,miss_route (s := s) base l miss,
    DataSame.refl v (ramView p s),⟨.refl _ (Layout.saved_stack v).1,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  unfold unmatched
  constructor
  all_goals
    repeat first

      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact live.work
  · exact live.peer
  · exact live.endpoint
  · exact live.state
  · exact live.head
  · exact live.sp

end Discv5.SendMessage.RISCV64
