import ImportedProofs.Discv5OnMessagePacket.ARM64MintEntry
import ImportedProofs.Discv5OnMessagePacket.MintKeep

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)


open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.ARM64 (Arguments create_args)
open SendMessage (Layout)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

open OnMessagePacket (MintKeep callSP saveDepth retained_outside Retained)

theorem mint_held {t : State} {s : State}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .arm64)
    (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) s.mem)
    (ptr : s.sp = l.sp - 96#64)
    (frame : Frame s t.mem) :
    MintKeep l j s.mem t.mem := by
  obtain ⟨work,selected,state⟩ := create_args args data
  have write (q : Word) (h : (scope s 0).exclusive q) :
      MintWrite l j (childArea s.sp 704) q := by
    obtain ⟨span,mem,hit⟩ := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit
    · rw [slotLoan,selected] at hit
      exact .inr (.inl hit)
    · rw [counterBytes,counterAddress,state] at hit
      exact .inr (.inr hit)
  have base : s.sp = callSP l := by
    rw [ptr]
    simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  intro q h cell count
  have skip : ¬MintWrite l j (childArea s.sp 704) q := by
    rintro (st|out|ct)
    · exact retained_outside valid (depth := 704) (by decide) base h st
    · exact cell out
    · exact count ct
  exact read8_of_cell q (frame.kept q (fun out => skip (write _ (written_in_exclusive out))))

end Discv5.ChallengeNew.ARM64
