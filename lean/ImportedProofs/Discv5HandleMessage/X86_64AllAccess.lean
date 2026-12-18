import ImportedProofs.Discv5HandleMessage.X86_64RouteAccess

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}


theorem tail_allowed (entry : SaveEntry initial) (v : l.Valid d) (valid : (localStack initial).Valid)
    (decision : Decision) : Every (Allowed l initial) (tailTrace initial l decision) := by
  cases decision with
  | identified id rest target =>
    refine ((identifier_allowed entry v valid).append
      (handler_allowed entry valid target)).append ?_
    cases target with
    | none => exact .nil
    | some h => exact return_allowed entry h
  | _ => exact .nil

theorem tests_allowed (entry : SaveEntry initial) (v : l.Valid d) (valid : (localStack initial).Valid)
    (decision : Decision) : Every (Allowed l initial) (inspectedTrace initial l decision) := by
  have field : Every (Allowed l initial) (afterField initial l decision) := by
    cases decision with
    | missing => exact missing_allowed entry
    | nested => exact kind_allowed entry v
    | _ => exact field_allowed entry v
  have seen := ((lookup_allowed (l := l) entry valid).append field).append
    (tail_allowed entry v valid decision)
  unfold inspectedTrace
  split <;> first | exact .nil | exact seen

theorem wrapper_allowed (entry : SaveEntry initial) (v : l.Valid d) (valid : (localStack initial).Valid)
    {m : Arm64.Memory} (input : Incoming l m plaintext offset) :
    Every (Allowed l initial) (wrapper initial l offset (reference plaintext.data.toList)) := by
  have start := prologue_allowed (l := l) entry valid
  have finish := restore_allowed (l := l) entry valid
  have root (decision : Decision) : Every (Allowed l initial) (afterRoot initial l decision) := by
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
  have long := start.append ((body_allowed entry v valid room).append
    ((decoder_allowed entry v valid).append ((root (inspect tag body)).append
      ((tests_allowed entry v valid (inspect tag body)).append finish))))
  rw [outcome]
  unfold wrapper
  split
  · exact start.append ((header_allowed entry v).append finish)
  · exact long

end Discv5.HandleMessage.X86_64
