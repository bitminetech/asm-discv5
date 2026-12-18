import ImportedProofs.Discv5OnMessagePacket.RISCV64ChallengeEntry
import Equal.Discv5ChallengeFindRISCV64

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

theorem packet_completed {p : Placement} {base resume : Address} {s : Machine} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) (ramView p s))
    (pc : s.regs.get? .PC = some base)
    (regSP : s.regs.get? .x2 = some (l.sp - 112#64))
    (ra : s.regs.get? .x1 = some resume)
    (aligned : (stackPointer s).toNat % 16 = 0)
    (host : PacketHost l p s base) : Entry p s base ∧
    ∃ t es, Completed base s t es ∧ es.length ≤ 20000 ∧
      t.regs.get? .x10 = some (choice l (pass.result i)) ∧
      ABI s t ∧
      (∀ e ∈ es, Granted p s base e) ∧
      (∀ q, ¬OwnedPhysical p s q → t.mem[q.toNat]? = s.mem[q.toNat]?) ∧
      ∀ k < 32, (ramView p t).read64 ((challengeSlot l k).base + 64) = pass.sent i k := by
  have entry := packet_entry valid arch args data pc regSP ra aligned host
  obtain ⟨t,es,run,bound,_⟩ := RISCV64.discv5_challenge_find.equal.termination p s base entry
  obtain ⟨res,changes⟩ := RISCV64.discv5_challenge_find.equal.reference p s t base es entry run
  have abi := RISCV64.discv5_challenge_find.equal.abi p s t base es entry run
  obtain ⟨grant,frame⟩ := RISCV64.discv5_challenge_find.equal.memorySafety p s t base es entry run
  obtain ⟨selected,update⟩ := challenge_result args data
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  rw [selected] at res
  refine ⟨entry,t,es,run,bound,res,abi,grant,frame,?_⟩
  intro k hk
  have changed := changes k hk
  rw [sentAddress,addr,← Discv5.PacketEncode.RISCV64.view_word] at changed
  exact changed.trans (update k hk)

end Discv5.ChallengeFind.RISCV64
