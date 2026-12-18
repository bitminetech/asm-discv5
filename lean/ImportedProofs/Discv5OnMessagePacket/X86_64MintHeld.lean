import ImportedProofs.Discv5OnMessagePacket.X86_64MintEntry
import ImportedProofs.Discv5OnMessagePacket.MintKeep

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline

open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.X86_64 (Arguments create_args)
open SendMessage (Layout)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

open OnMessagePacket (MintKeep callSP saveDepth retained_outside Retained)

theorem mint_held {t : Cpu} {s : Cpu}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .x86_64)
    (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (byteView s.mem))
    (ptr : s.regs.rsp = l.sp - 64#64)
    (frame : Frame s t.mem) :
    MintKeep l j (byteView s.mem) (byteView t.mem) := by
  obtain ⟨work,selected,state⟩ := create_args args data
  have write (q : Val) (h : (scope s 0).exclusive q) :
      MintWrite l j (childArea s.regs.rsp 728) q := by
    obtain ⟨span,mem,hit⟩ := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit
    · rw [slotLoan,selected] at hit
      exact .inr (.inl hit)
    · rw [counterBytes,counterAddress,state] at hit
      exact .inr (.inr hit)
  have base : s.regs.rsp = callSP l := by
    rw [ptr]
    simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  intro q h cell count
  have skip : ¬MintWrite l j (childArea s.regs.rsp 728) q := by
    rintro (st|out|ct)
    · exact retained_outside valid (depth := 728) (by decide) base h st
    · exact cell out
    · exact count ct
  exact frame q (fun out => skip (write _ (written_exclusive out)))

end Discv5.ChallengeNew.X86_64
