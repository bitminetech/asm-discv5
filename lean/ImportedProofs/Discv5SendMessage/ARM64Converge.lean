import ImportedProofs.Discv5SendMessage.ARM64Persist

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

theorem join_hit {initial : State}
    (v : l.Valid i) (code : Address → Prop)
    (hit : selected i = some j) (live : Live s l)
    (ptr : s.readReg64 (.gpr 21) = (l.slot j).base)
    (entry : SaveEntry initial) (cur : Cursor initial 43 s) :
    let t := matched initial.pc s
    Replay initial.pc (continuation initial) s (matchedTrace initial.pc) t ∧
      Cursor initial 71 t ∧ Live t l ∧ Routed t l i ∧
      DataSame l s.mem t.mem ∧ Preserved l code s.mem t.mem := by
  obtain ⟨path,dest⟩ := matched_run entry cur
  refine ⟨path,dest,?_,hit_route (s := s) initial.pc hit ptr live.work,
    DataSame.refl v s.mem,⟨.refl _ (Layout.saved_stack v).1,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  exact ⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩

theorem join_miss {initial : State}
    (v : l.Valid i) (code : Address → Prop)
    (miss : selected i = none) (live : Live s l)
    (ptr : s.readReg64 (.gpr 24) = l.probeData.base)
    (entry : SaveEntry initial) (cur : Cursor initial 68 s) :
    let t := unmatched initial.pc s
    Replay initial.pc (continuation initial) s (unmatchedTrace initial.pc) t ∧
      Cursor initial 71 t ∧ Live t l ∧ Routed t l i ∧
      DataSame l s.mem t.mem ∧ Preserved l code s.mem t.mem := by
  obtain ⟨path,dest⟩ := unmatched_run entry cur
  refine ⟨path,dest,?_,miss_route (s := s) initial.pc miss ptr live.work,
    DataSame.refl v s.mem,⟨.refl _ (Layout.saved_stack v).1,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  exact ⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩

end Discv5.SendMessage.ARM64
