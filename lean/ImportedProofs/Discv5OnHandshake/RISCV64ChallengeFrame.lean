import ImportedProofs.Discv5OnHandshake.RISCV64ChallengeRun
import ImportedProofs.Discv5OnMessagePacket.Retained
import ImportedProofs.Discv5OnMessagePacket.ScanFrame

namespace Discv5.ChallengeFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.PacketEncode.RISCV64 (ramView)
open OnHandshake (ChallengeView probe timestamp)
open OnMessagePacket (challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice)
open SendMessage (Layout)
open OnHandshake.RISCV64 (ChallengeArgs challenge_map)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

open OnMessagePacket (choice)
open OnHandshake.RISCV64 (challenge_result)

open OnMessagePacket (ScanFrame PacketData)

theorem handshake_frame {p : Placement} {s t : Machine} {l : Layout} {d : SendMessage.Input}
    {i : OnHandshake.Input}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (args : ChallengeArgs l s)
    (data : ChallengeView l i (ramView p s))
    (regSP : s.regs.get? .x2 = some (l.sp - 112#64))
    (mapping : ∀ q, PacketData l q → ∀ b, l.stack.Contains b ∨ l.stateArea.Contains b →
      p.physical q = p.physical b → q = b)
    (frame : (∀ q, ¬OwnedPhysical p s q → t.mem[q.toNat]? = s.mem[q.toNat]?)) :
    ScanFrame l (ramView p s) (ramView p t) := by
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  have ptr : stackPointer s = l.sp - 112#64 := by rw [stackPointer,regSP]; rfl
  obtain ⟨lower,area⟩ := stack_slice valid (stackPointer s) 112 112 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have sub : ∀ q, (stack s).Contains q → l.stack.Contains q := area.2
  have changeArea (q : Address) (write : Written p s q) :
      l.stack.Contains q ∨ ∃ k < 32, (marker l k).Contains q := by
    rcases write with onStack | ⟨k,hk,hit⟩
    · exact .inl (sub q onStack)
    · rw [sentLoan,sentAddress,addr] at hit
      exact .inr ⟨k,hk,hit⟩
  intro q dataQ below outside
  have skip : ¬Written p s q := by
    intro write
    rcases changeArea q write with st | ⟨k,hk,hit⟩
    · exact below st
    · exact outside k hk hit
  have safe : ¬OwnedPhysical p s (p.physical q) := by
    rintro ⟨b,write,eq⟩
    have same : q = b := mapping q dataQ b (by
      rcases changeArea b write with st | ⟨k,hk,hit⟩
      · exact .inl st
      · exact .inr ((marker_inside valid hk).2 b hit)) eq
    exact skip (same.symm ▸ write)
  exact congrArg (fun z => Option.getD z 0) (frame _ safe)

open OnMessagePacket (saves saves_private Retained retained_outside retained_frame saves_inside
  callSP saveDepth Intact)
open PacketEncode (SameBytes)

theorem handshake_saved {p : Placement} {s t : Machine} {l : Layout} {d : SendMessage.Input}
    {i : OnHandshake.Input}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (args : ChallengeArgs l s)
    (data : ChallengeView l i (ramView p s))
    (regSP : s.regs.get? .x2 = some (l.sp - 112#64))
    (mapping : ∀ q, (saves l).Contains q → ∀ b, l.stack.Contains b ∨ l.stateArea.Contains b →
      p.physical q = p.physical b → q = b)
    (frame : (∀ q, ¬OwnedPhysical p s q → t.mem[q.toNat]? = s.mem[q.toNat]?)) :
    SameBytes (ramView p s) (ramView p t) (saves l) := by
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  have ptr : stackPointer s = l.sp - 112#64 := by rw [stackPointer,regSP]; rfl
  obtain ⟨lower,area⟩ := stack_slice valid (stackPointer s) 112 112 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have sub : ∀ q, (stack s).Contains q → l.stack.Contains q := area.2
  have changeArea (q : Address) (write : Written p s q) :
      l.stack.Contains q ∨ ∃ k < 32, (marker l k).Contains q := by
    rcases write with onStack | ⟨k,hk,hit⟩
    · exact .inl (sub q onStack)
    · rw [sentLoan,sentAddress,addr] at hit
      exact .inr ⟨k,hk,hit⟩
  have base : (stackPointer s) = callSP l := by
    simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch,ptr]
  refine ⟨(saves_inside valid).1,?_⟩
  intro q dataQ
  have below : ¬(stack s).Contains q :=
    retained_outside valid (depth := 112) (by decide) base (.inr dataQ)
  have skip : ¬Written p s q := by
    intro write
    rcases write with onStack | marked
    · exact below onStack
    · rcases marked with ⟨k,hk,hit⟩
      rw [sentLoan,sentAddress,addr] at hit
      exact saves_private valid dataQ (.inr (.inr ((marker_inside valid hk).2 q hit)))
  have safe : ¬OwnedPhysical p s (p.physical q) := by
    rintro ⟨b,write,eq⟩
    have same : q = b := mapping q dataQ b (by
      rcases changeArea b write with st | ⟨k,hk,hit⟩
      · exact .inl st
      · exact .inr ((marker_inside valid hk).2 b hit)) eq
    exact skip (same.symm ▸ write)
  exact congrArg (fun z => Option.getD z 0) (frame _ safe)

end Discv5.ChallengeFind.RISCV64
