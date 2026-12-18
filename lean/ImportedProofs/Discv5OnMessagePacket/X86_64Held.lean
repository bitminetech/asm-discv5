import ImportedProofs.Discv5OnMessagePacket.X86_64ChallengeEntry
import ImportedProofs.Discv5OnMessagePacket.Retained
import ImportedProofs.Discv5OnMessagePacket.X86_64Lookup

namespace Discv5.ChallengeFind.X86_64
open X86 Discv5.Baseline
open Crypto.X86_64 (byteView)
open OnMessagePacket (ChallengeView challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice Pass)
open SendMessage (Layout)
open OnMessagePacket.X86_64 (Arguments challenge_map challenge_args)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

open OnMessagePacket (choice)
open OnMessagePacket.X86_64 (challenge_result)

open OnMessagePacket (saves saves_private Retained retained_outside retained_frame saves_inside
  callSP saveDepth Intact)
open PacketEncode (SameBytes)

theorem scan_saved {s t : Cpu} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) (byteView s.mem))
    (ptr : s.regs.rsp = l.sp - 64#64)
    (frame : (∀ q, ¬WriteRegion s q → t.mem.read q = s.mem.read q)) :
    SameBytes (byteView s.mem) (byteView t.mem) (saves l) := by
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  have base : s.regs.rsp = callSP l := by
    simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch,ptr]
  refine ⟨(saves_inside valid).1,?_⟩
  intro q dataQ
  have below : ¬(stack s).Contains q :=
    retained_outside valid (depth := 80) (by decide) base (.inr dataQ)
  have skip : ¬WriteRegion s q := by
    intro write
    rcases write with onStack | marked
    · exact below onStack
    · rcases marked with ⟨k,hk,hit⟩
      rw [sentLoan,sentAddress,addr] at hit
      exact saves_private valid dataQ (.inr (.inr ((marker_inside valid hk).2 q hit)))
  exact frame q skip

end Discv5.ChallengeFind.X86_64

namespace Discv5.OnMessagePacket.X86_64
open Discv5.SendMessage (Layout Lookup CodeSeparate)
open Discv5.SendMessage.X86_64 (packet_find_entry find_shape invoke_find FindArgs FindHost)
open Discv5.SessionFind.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)


set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {s : Cpu} {code : Address → Prop}


theorem search_held {t : Cpu} (v : l.Valid d)
    (ptr : s.regs.rsp = callSP l)
    (frame : (∀ addr, ¬(SessionFind.X86_64.stack s).Contains addr →
        t.mem.read addr = s.mem.read addr)) :
    Intact l (byteView s.mem) (byteView t.mem) ∧ SameBytes (byteView s.mem) (byteView t.mem) (saves l) := by
  apply retained_frame v
  intro q dataQ
  have skip : ¬(SessionFind.X86_64.stack s).Contains q :=
    retained_outside v (depth := 64) (by decide) ptr dataQ
  exact frame q skip

end Discv5.OnMessagePacket.X86_64
