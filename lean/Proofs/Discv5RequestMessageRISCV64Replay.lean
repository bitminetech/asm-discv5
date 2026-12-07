import Models.Discv5RequestMessageRISCV64Replay
import Proofs.Discv5RequestMessageRISCV64Geometry

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)

theorem Replay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (first : Replay base stop s head t) (last : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction first with
  | done => exact last
  | caller site member pc inside fetched decoded retired _ ih =>
    exact .caller site member pc inside fetched decoded retired (ih last)
  | finish site member pc inside fetched decoded retired _ ih =>
    exact .finish site member pc inside fetched decoded retired (ih last)
  | header site member pc inside fetched decoded retired _ ih =>
    exact .header site member pc inside fetched decoded retired (ih last)
  | copy site member pc inside fetched decoded retired _ ih =>
    exact .copy site member pc inside fetched decoded retired (ih last)
  | store site member pc inside fetched decoded retired _ ih =>
    exact .store site member pc inside fetched decoded retired (ih last)
  | uint site member pc inside fetched decoded retired _ ih =>
    exact .uint site member pc inside fetched decoded retired (ih last)

theorem CallerReplay.raw {base stop : Address} {s t : Machine} {trace : List Access}
    (run : CallerReplay base stop s trace t) : Replay base stop s trace t := by
  induction run with
  | done => exact .done _
  | step site member pc inside fetched decoded retired _ ih =>
    exact .caller site member pc inside fetched decoded retired ih

theorem Replay.ofStore {base stop : Address} {s t : Machine} {trace : List StoreBE.RISCV64.Access}
    (run : StoreBE.RISCV64.Retires (storeTarget base) s trace t)
    (inside : ∀ a ∈ trace, a.pc ≠ stop) : Replay base stop s (trace.map storeAccess) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired _ _ ih =>
    exact .store site member pc (inside _ List.mem_cons_self) fetched decoded retired
      (ih (fun a seen => inside a (List.mem_cons_of_mem _ seen)))

theorem Replay.ofUInt {layout : StoreBE.RISCV64.Placement} {base stop : Address}
    {s t : Machine} {trace : List RLPUInt.RISCV64.Access}
    (run : RLPUInt.RISCV64.Retires layout (uintTarget base) s trace t)
    (inside : ∀ a ∈ trace, a.pc ≠ stop) : Replay base stop s (trace.map uintAccess) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired _ _ _ ih =>
    exact .uint site member pc (inside _ List.mem_cons_self) fetched decoded retired
      (ih (fun a seen => inside a (List.mem_cons_of_mem _ seen)))

theorem Replay.ofFinish {base stop resume : Address} {s t : Machine} {trace : List Access}
    (run : MsgFinish.RISCV64.Replay (finishTarget base) resume s trace t)
    (inside : ∀ a ∈ trace, a.pc ≠ stop) : Replay base stop s trace t := by
  induction run with
  | done => exact .done _
  | caller site member pc _ fetched decoded retired _ ih =>
    exact .finish site member pc (inside _ List.mem_cons_self) fetched decoded retired
      (ih (fun a seen => inside a (List.mem_cons_of_mem _ seen)))
  | header site member pc _ fetched decoded retired _ ih =>
    exact .header site member pc (inside _ List.mem_cons_self) fetched decoded retired
      (ih (fun a seen => inside a (List.mem_cons_of_mem _ seen)))
  | copy site member pc _ fetched decoded retired _ ih =>
    exact .copy site member pc (inside _ List.mem_cons_self) fetched decoded retired
      (ih (fun a seen => inside a (List.mem_cons_of_mem _ seen)))

end Discv5.RequestMessage.RISCV64
