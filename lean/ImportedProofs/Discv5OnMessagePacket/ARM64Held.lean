import ImportedProofs.Discv5OnMessagePacket.ARM64ChallengeEntry
import ImportedProofs.Discv5OnMessagePacket.Retained
import ImportedProofs.Discv5OnMessagePacket.ARM64Lookup

namespace Discv5.ChallengeFind.ARM64
open Arm64 Discv5.Baseline
open OnMessagePacket (ChallengeView challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice Pass)
open SendMessage (Layout)
open OnMessagePacket.ARM64 (Arguments challenge_map challenge_args)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

open OnMessagePacket (choice)
open OnMessagePacket.ARM64 (challenge_result)

open OnMessagePacket (saves saves_private Retained retained_outside retained_frame saves_inside
  callSP saveDepth Intact)
open PacketEncode (SameBytes)

theorem scan_saved {s t : State} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) s.mem)
    (ptr : s.sp = l.sp - 96#64)
    (frame : (∀ q, ¬WriteRegion s q → t.mem.cells q = s.mem.cells q)) :
    SameBytes s.mem t.mem (OnMessagePacket.saves l) := by
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  have base : s.sp = callSP l := by
    simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch,ptr]
  refine ⟨(saves_inside valid).1,?_⟩
  intro q dataQ
  have below : ¬(stack s).Contains q :=
    retained_outside valid (depth := 96) (by decide) base (.inr dataQ)
  have skip : ¬WriteRegion s q := by
    intro write
    rcases write with onStack | marked
    · exact below onStack
    · rcases marked with ⟨k,hk,hit⟩
      rw [sentLoan,sentAddress,addr] at hit
      exact saves_private valid dataQ (.inr (.inr ((marker_inside valid hk).2 q hit)))
  simp only [Memory.read8,frame q skip]

end Discv5.ChallengeFind.ARM64

namespace Discv5.OnMessagePacket.ARM64
open Discv5.SendMessage (Layout Lookup CodeSeparate)
open Discv5.SendMessage.ARM64 (packet_find_entry find_shape invoke_find FindArgs FindHost)
open Discv5.SessionFind.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)


set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {s : State} {code : Address → Prop}


theorem search_held {t : State} (v : l.Valid d)
    (ptr : s.sp = callSP l)
    (frame : (∀ addr, ¬(SessionFind.ARM64.stack s).Contains addr →
        t.mem.cells addr = s.mem.cells addr)) :
    Intact l s.mem t.mem ∧ SameBytes s.mem t.mem (OnMessagePacket.saves l) := by
  apply retained_frame v
  intro q dataQ
  have skip : ¬(SessionFind.ARM64.stack s).Contains q :=
    retained_outside v (depth := 96) (by decide) ptr dataQ
  simp only [Memory.read8,frame q skip]

end Discv5.OnMessagePacket.ARM64
