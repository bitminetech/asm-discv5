import ImportedProofs.Discv5OnHandshake.X86_64ChallengeRun
import ImportedProofs.Discv5OnMessagePacket.Retained
import ImportedProofs.Discv5OnMessagePacket.ScanFrame

namespace Discv5.ChallengeFind.X86_64
open X86 Discv5.Baseline
open Crypto.X86_64 (byteView)
open OnHandshake (ChallengeView probe timestamp)
open OnMessagePacket (challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice)
open SendMessage (Layout)
open OnHandshake.X86_64 (ChallengeArgs challenge_map)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

open OnMessagePacket (choice)
open OnHandshake.X86_64 (challenge_result)

open OnMessagePacket (ScanFrame PacketData)

theorem handshake_frame {s t : Cpu} {l : Layout} {d : SendMessage.Input}
    {i : OnHandshake.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (args : ChallengeArgs l s)
    (data : ChallengeView l i (byteView s.mem))
    (ptr : s.regs.rsp = l.sp - 64#64)
    (frame : (∀ q, ¬WriteRegion s q → t.mem.read q = s.mem.read q)) :
    ScanFrame l (byteView s.mem) (byteView t.mem) := by
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  obtain ⟨lower,area⟩ := stack_slice valid s.regs.rsp 64 80 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have sub : ∀ q, (stack s).Contains q → l.stack.Contains q := area.2
  have changeArea (q : Address) (write : WriteRegion s q) :
      l.stack.Contains q ∨ ∃ k < 32, (marker l k).Contains q := by
    rcases write with onStack | ⟨k,hk,hit⟩
    · exact .inl (sub q onStack)
    · rw [sentLoan,sentAddress,addr] at hit
      exact .inr ⟨k,hk,hit⟩
  intro q dataQ below outside
  have skip : ¬WriteRegion s q := by
    intro write
    rcases changeArea q write with st | ⟨k,hk,hit⟩
    · exact below st
    · exact outside k hk hit
  exact frame q skip

open OnMessagePacket (saves saves_private Retained retained_outside retained_frame saves_inside
  callSP saveDepth Intact)
open PacketEncode (SameBytes)

theorem handshake_saved {s t : Cpu} {l : Layout} {d : SendMessage.Input}
    {i : OnHandshake.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (args : ChallengeArgs l s)
    (data : ChallengeView l i (byteView s.mem))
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
