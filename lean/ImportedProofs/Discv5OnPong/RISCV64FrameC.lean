import ImportedProofs.Discv5OnPong.RISCV64Travel
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem travel_ipOrigin (base v11 v26 : Address) (s : Machine) :
    Travel s (ipOriginState base v11 v26 s) := by
  unfold ipOriginState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) (Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))))

theorem travel_selectPeer (base v10 word : Address) (s : Machine) :
    Travel s (selectPeerState base v10 word s) := by
  unfold selectPeerState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.advance _ _ _ _ (by decide)))

theorem travel_ipv4 (base : Address) (v : Address) (s : Machine) :
    Travel s (ipv4State base v s) := by
  unfold ipv4State
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_ipv6 (base : Address) (v : Address) (s : Machine) :
    Travel s (ipv6State base v s) := by
  unfold ipv6State
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_badPort (base pos : Address) (s : Machine) :
    Travel s (badPortState base pos s) := by
  unfold badPortState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_family (base : Address) (v : Address) (s : Machine) :
    Travel s (familyState base v s) := by
  unfold familyState
  exact Travel.trans (Travel.advance _ _ _ _ (by decide)) ((Travel.branch _ _))

theorem travel_six (base : Address) (s : Machine) :
    Travel s (sixState base s) := by
  unfold sixState
  exact (Travel.advance _ _ _ _ (by decide))

theorem travel_stale (base pos endAt : Address) (s : Machine) :
    Travel s (staleState base pos endAt s) := by
  unfold staleState
  exact (Travel.branch _ _)

end Discv5.OnPong.RISCV64
