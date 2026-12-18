import ImportedProofs.Discv5OnMessagePacket.X86_64ChallengeEntry
import Equal.Discv5ChallengeFindX86_64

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

theorem packet_completed {authority : Authority} {s : Cpu} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) (byteView s.mem))
    (live : s.ms = none) (df : s.flags.df = false)
    (ptr : s.regs.rsp = l.sp - 64#64)
    (aligned : s.regs.rsp.toNat % 16 = 8)
    (host : PacketHost l authority s) : Entry authority s ∧
    ∃ t es, Completed s t es ∧ es.length ≤ 19998 ∧
      t.regs.rax = choice l (pass.result i) ∧
      ABI s t ∧
      (∀ e ∈ es, Granted authority s e) ∧
      (∀ q, ¬WriteRegion s q → t.mem.read q = s.mem.read q) ∧
      ∀ k < 32, (byteView t.mem).read64 ((challengeSlot l k).base + 64) = pass.sent i k := by
  have entry := packet_entry valid arch args data live df ptr aligned host
  obtain ⟨t,es,run,bound,_⟩ := X86_64.discv5_challenge_find.equal.termination authority s entry
  obtain res := X86_64.discv5_challenge_find.equal.reference authority s t es entry run
  have abi := X86_64.discv5_challenge_find.equal.abi authority s t es entry run
  obtain ⟨grant,frame,changes⟩ := X86_64.discv5_challenge_find.equal.memorySafety authority s t es entry run
  obtain ⟨selected,update⟩ := challenge_result args data
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  rw [selected] at res
  refine ⟨entry,t,es,run,bound,res,abi,grant,frame,?_⟩
  intro k hk
  have changed := changes k hk
  rw [sentAddress,addr,Crypto.X86_64.byteView_read64] at changed
  exact changed.trans (update k hk)

end Discv5.ChallengeFind.X86_64
