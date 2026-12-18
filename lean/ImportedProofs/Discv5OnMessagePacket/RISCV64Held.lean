import ImportedProofs.Discv5OnMessagePacket.RISCV64ChallengeEntry
import ImportedProofs.Discv5OnMessagePacket.Retained
import ImportedProofs.Discv5OnMessagePacket.RISCV64Lookup

namespace Discv5.ChallengeFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.PacketEncode.RISCV64 (ramView)
open OnMessagePacket (ChallengeView challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice Pass)
open SendMessage (Layout)
open OnMessagePacket.RISCV64 (Arguments challenge_map challenge_args)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

open OnMessagePacket (choice)
open OnMessagePacket.RISCV64 (challenge_result)

open OnMessagePacket (saves saves_private Retained retained_outside retained_frame saves_inside
  callSP saveDepth Intact)
open PacketEncode (SameBytes)

theorem scan_saved {p : Placement} {s t : Machine} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) (ramView p s))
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

namespace Discv5.OnMessagePacket.RISCV64
open Discv5.SendMessage (Layout Lookup CodeSeparate)
open Discv5.SendMessage.RISCV64 (packet_find_entry find_shape invoke_find FindArgs FindHost)
open Discv5.SessionFind.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)


set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {p : Placement} {s : Machine} {code : Address → Prop}


theorem search_held {t : Machine} (v : l.Valid d)
    (ptr : SessionFind.RISCV64.stackPointer s = callSP l)
    (mapping : ∀ q, Retained l q → ∀ b, l.stack.Contains b →
      p.physical q = p.physical b → q = b)
    (frame : (∀ addr, ¬OwnedPhysical p s addr →
        t.mem[addr.toNat]? = s.mem[addr.toNat]?)) :
    Intact l (ramView p s) (ramView p t) ∧ SameBytes (ramView p s) (ramView p t) (saves l) := by
  apply retained_frame v
  intro q dataQ
  have skip : ¬(SessionFind.RISCV64.stack s).Contains q :=
    retained_outside v (depth := 112) (by decide) ptr dataQ
  have safe : ¬OwnedPhysical p s (p.physical q) := by
    rintro ⟨b,write,eq⟩
    have same := mapping q dataQ b ((local_slice v (depth := 112) (by decide) ptr).2.2 _ write) eq
    exact skip (same.symm ▸ write)
  exact congrArg (fun z => Option.getD z 0) (frame _ safe)

end Discv5.OnMessagePacket.RISCV64
