import Equal.Discv5SendPacketARM64
import ImportedProofs.Discv5SendMessage.ARM64Fixed

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open PacketEncode.ARM64 (fixedRegs)

open Discv5.Action.ARM64 in
theorem action_fixed {actual} {t : State} {trace}
    (entry : Action.ARM64.Entry actual s) (run : Action.ARM64.Completed s t trace) :
    fixedRegs t = fixedRegs s := by
  have zero := ARM64.discv5_zero.equal
  have same {u tr} (path : Action.ARM64.Completed s u tr) := Action.ARM64.completed_unique zero entry (zero_entry entry)
      (fun _ _ => canonical_child entry) run path
  by_cases fits : size s ≤ available s
  · obtain ⟨child,ran,mem,pc,kept⟩ := zero_replay zero entry fits
    obtain ⟨write,ready⟩ := emit entry fits pc mem kept
    have forward := (prelude entry).append (reserve entry fits)
    have back := write.append (return_path entry ready)
    have path : Action.ARM64.Completed s (returned s (emitted s child)) (canonicalTrace s) := by
      rw [canonicalTrace,if_pos fits]
      exact .appended forward rfl rfl ran back (returned_pc _ _)
    rw [(same path).1]
    have fixed := congrArg fixedRegs kept
    exact fixed
  · have ready := reject_ready entry (Nat.lt_of_not_ge fits)
    have path : Action.ARM64.Completed s (returned s (afterCapacity s)) (canonicalTrace s) := by
      rw [canonicalTrace,if_neg fits]
      exact .rejected ((prelude entry).append (return_path entry ready)) (returned_pc _ _)
    rw [(same path).1]
    rfl

open Discv5.SendPacket.ARM64 in
theorem queue_fixed {actual} {t : State} {trace}
    (entry : SendPacket.ARM64.Entry actual s)
    (run : SendPacket.ARM64.Completed s t trace) :
    fixedRegs t = fixedRegs s := by
  have action := ARM64.discv5_action.equal
  have copy := ARM64.discv5_copy.equal
  obtain ⟨u,events,done,_,_,_,_,_,_,_,_,_,_,v,tr,acted,stable⟩ := run_with_platform action copy entry
  rw [(SendPacket.ARM64.completed_unique action copy entry run done).1]
  have child := action_fixed (action_caller entry) acted
  exact stable.trans child

end Discv5.SendMessage.ARM64
