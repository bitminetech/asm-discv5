import ImportedProofs.Discv5OnMessagePacket.X86_64ChallengeEntry
import ImportedProofs.Discv5OnMessagePacket.ScanFrame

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

open OnMessagePacket (ScanFrame PacketData)

theorem packet_frame {s t : Cpu} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) (byteView s.mem))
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

end Discv5.ChallengeFind.X86_64
