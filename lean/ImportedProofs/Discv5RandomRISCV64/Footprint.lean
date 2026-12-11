import ImportedProofs.Discv5RandomRISCV64.Public

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (frame_widen PeerLocalPath ObservedPeerSHAPath)

set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

theorem allowsPeer.append_left {layout ordinary permitted}
    {a b : List (Option (Discv5.Reseed.RISCV64.PeerWrite layout ordinary))}
    (g : allowsPeer permitted (a ++ b)) : allowsPeer permitted a :=
  fun p h => g p (List.mem_append_left _ h)

theorem allowsPeer.append_right {layout ordinary permitted}
    {a b : List (Option (Discv5.Reseed.RISCV64.PeerWrite layout ordinary))}
    (g : allowsPeer permitted (a ++ b)) : allowsPeer permitted b :=
  fun p h => g p (List.mem_append_right _ h)

theorem ScheduledLocal.physical {layout ordinary linked base m history sites trace out permitted}
    (run : ScheduledLocal layout ordinary linked base m history sites trace out)
    (lease : ∀ a, layout.owned a → permitted a) (peers : allowsPeer permitted history) :
    RAMFrame permitted m out := by
  induction run with
  | nil => exact RAMFrame.refl _ _
  | cons _ _ _ _ _ frame _ _ ih =>
    exact ((peer_frame _ _ (allowsPeer.append_left peers)).trans (frame_widen frame lease)).trans
      (ih (fun peer h => peers peer (List.mem_cons_of_mem _ h)))

theorem local_physical {layout ordinary m history sites out permitted}
    (run : PeerLocalPath layout ordinary m history sites out)
    (lease : ∀ a, layout.owned a → permitted a) (peers : allowsPeer permitted history) :
    RAMFrame permitted m out := by
  induction run with
  | nil => exact RAMFrame.refl _ _
  | cons _ frame _ ih =>
    exact ((peer_frame _ _ (allowsPeer.append_left peers)).trans (frame_widen frame lease)).trans
      (ih (fun peer h => peers peer (List.mem_cons_of_mem _ h)))

theorem sha_physical {layout ordinary base m history ins trace out permitted}
    (run : ObservedPeerSHAPath layout ordinary base m history ins trace out)
    (lease : ∀ a, layout.owned a → permitted a) (peers : allowsPeer permitted history) :
    RAMFrame permitted m out := by
  induction run with
  | nil => exact RAMFrame.refl _ _
  | cons _ _ _ _ _ _ _ _ frame _ _ ih =>
    exact ((peer_frame _ _ (allowsPeer.append_left peers)).trans (frame_widen frame lease)).trans
      (ih (fun peer h => peers peer (List.mem_cons_of_mem _ h)))

theorem BlockRun.physical {layout ordinary p linked s plan m trace out final permitted}
    (run : BlockRun layout ordinary p linked s plan m trace out final)
    (lease : ∀ a, layout.owned a → permitted a) (peers : allowsPeer permitted plan.peers) :
    RAMFrame permitted m final := by
  unfold BlockSchedule.peers at peers
  have resume := allowsPeer.append_right peers
  have earlier := allowsPeer.append_left peers
  have copy := allowsPeer.append_right earlier
  have earlier := allowsPeer.append_left earlier
  have cj := allowsPeer.append_right earlier
  have earlier := allowsPeer.append_left earlier
  have args := allowsPeer.append_right earlier
  have earlier := allowsPeer.append_left earlier
  have sub := allowsPeer.append_right earlier
  have earlier := allowsPeer.append_left earlier
  have clamp := allowsPeer.append_right earlier
  have earlier := allowsPeer.append_left earlier
  have sha := allowsPeer.append_right earlier
  have earlier := allowsPeer.append_left earlier
  have sj := allowsPeer.append_right earlier
  have first := allowsPeer.append_left earlier
  cases run with
  | intro prepare _ _ enterSHA runSHA _ _ clamps subtract arguments enterCopy _ copyFrame _ _ tail _ =>
    exact ((((((((prepare.physical lease first).trans
      (local_physical enterSHA lease sj)).trans (sha_physical runSHA lease sha)).trans
      (clamps.physical lease clamp)).trans (local_physical subtract lease sub)).trans
      (arguments.physical lease args)).trans (local_physical enterCopy lease cj)).trans
      (copyFrame _ lease copy)).trans (tail.physical lease resume)

theorem LoopRun.physical {layout ordinary p linked s m history trace out final permitted}
    (run : LoopRun layout ordinary p linked s m history trace out final)
    (lease : ∀ a, layout.owned a → permitted a) (peers : allowsPeer permitted history) :
    RAMFrame permitted m final := by
  induction run with
  | zero _ guard => exact guard.physical lease peers
  | more _ block _ _ ih =>
    exact (block.physical lease (allowsPeer.append_left peers)).trans (ih (allowsPeer.append_right peers))

theorem WrapperRun.physical {layout ordinary p linked s m history trace final permitted}
    (run : WrapperRun layout ordinary p linked s m history trace final)
    (lease : ∀ a, layout.owned a → permitted a) (peers : allowsPeer permitted history) :
    RAMFrame permitted m final := by
  cases run with
  | intro enter _ loop _ leave =>
    have earlier := allowsPeer.append_left peers
    exact ((enter.physical lease (allowsPeer.append_left earlier)).trans
      (loop.physical lease (allowsPeer.append_right earlier))).trans
      (leave.physical lease (allowsPeer.append_right peers))

end Discv5.Random.RISCV64
