import ImportedProofs.Discv5HandleMessage.RISCV64RouteAccess

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}


theorem tail_allowed (entry : SaveEntry p initial base) (v : l.Valid d)
    (decision : Decision) : Every (Allowed l base initial) (tailTrace base l decision) := by
  cases decision with
  | identified id rest target =>
    refine ((identifier_allowed entry v).append
      (handler_allowed entry target)).append ?_
    cases target with
    | none => exact .nil
    | some h => exact return_allowed entry h
  | _ => exact .nil

theorem tests_allowed (entry : SaveEntry p initial base) (v : l.Valid d)
    (decision : Decision) : Every (Allowed l base initial) (inspectedTrace base l decision) := by
  have field : Every (Allowed l base initial) (afterField base l decision) := by
    cases decision with
    | missing => exact missing_allowed entry
    | nested => exact kind_allowed entry v
    | _ => exact field_allowed entry v
  have seen := ((lookup_allowed (l := l) entry).append field).append
    (tail_allowed entry v decision)
  unfold inspectedTrace
  split <;> first | exact .nil | exact seen

theorem wrapper_allowed (entry : SaveEntry p initial base) (v : l.Valid d) (valid : (localStack initial).Valid)
    {m : Arm64.Memory} (input : Incoming l m plaintext offset) :
    Every (Allowed l base initial) (wrapper base initial l offset (reference plaintext.data.toList)) := by
  have start := prologue_allowed (l := l) entry valid
  have finish := restore_allowed (l := l) entry valid
  have root (decision : Decision) : Every (Allowed l base initial) (afterRoot base l decision) := by
    cases decision with
    | malformed => exact malformed_allowed entry
    | _ => exact (malformed_allowed entry).append (root_allowed entry v)
  rcases input.classify_input with ⟨_,short⟩ | ⟨tag,body,split,size,outcome⟩
  · rw [short]
    exact start.append ((header_allowed entry v).append finish)
  have room : offset+1 ≤ 1304 := by
    have := input.bounds
    have len := (input.unpack split).2.2
    omega
  have long := start.append ((body_allowed entry v room).append
    ((decoder_allowed entry v).append ((root (inspect tag body)).append
      ((tests_allowed entry v (inspect tag body)).append finish))))
  rw [outcome]
  unfold wrapper
  split
  · exact start.append ((header_allowed entry v).append finish)
  · exact long

end Discv5.HandleMessage.RISCV64
