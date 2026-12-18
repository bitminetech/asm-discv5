import ImportedProofs.Discv5OnHandshake.ARM64ChallengeEntry
import ImportedProofs.Discv5OnMessagePacket.ARM64ChallengeEntry
import Equal.Discv5ChallengeFindARM64

namespace Discv5.ChallengeFind.ARM64
open Arm64 Discv5.Baseline
open OnHandshake (ChallengeView probe timestamp)
open OnMessagePacket (challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice)
open SendMessage (Layout)
open OnHandshake.ARM64 (ChallengeArgs challenge_map)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

open OnMessagePacket (choice)
open OnHandshake.ARM64 (challenge_result)

theorem handshake_completed {s : State} {l : Layout} {d : SendMessage.Input}
    {i : OnHandshake.Input}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (args : ChallengeArgs l s)
    (data : ChallengeView l i s.mem)
    (live : s.status = .Running) (ptr : s.sp = l.sp - 96#64)
    (aligned : s.sp.toNat % 16 = 0)
    (host : PacketHost l s) : Entry s ∧
    ∃ t es, Completed s t es ∧ es.length ≤ 15519 ∧
      t.readReg64 .x0 = choice l (probe i) ∧
      (t.pc = returnPC s ∧ t.sp = s.sp ∧ keptMachine t = keptMachine s ∧
       ∀ r, preservedRegister r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ e ∈ es, Granted s e) ∧
      (∀ q, ¬WriteRegion s q → t.mem.cells q = s.mem.cells q) ∧
      (∀ q, t.mem.perm q = s.mem.perm q) ∧
      ∀ k < 32, t.mem.read64 ((challengeSlot l k).base + 64) = timestamp i k := by
  have entry := handshake_entry valid arch args data live ptr aligned host
  obtain ⟨t,es,run,bound,_⟩ := ARM64.discv5_challenge_find.equal.termination s entry
  obtain res := ARM64.discv5_challenge_find.equal.reference s t es entry run
  have abi := ARM64.discv5_challenge_find.equal.abi s t es entry run
  obtain ⟨grant,frame,changes,perms⟩ := ARM64.discv5_challenge_find.equal.memorySafety s t es entry run
  obtain ⟨selected,update⟩ := challenge_result args data
  obtain ⟨_,_,_,_,_,addr,_⟩ := challenge_map args data
  rw [selected] at res
  refine ⟨entry,t,es,run,bound,res,abi,grant,frame,perms,?_⟩
  intro k hk
  have changed := changes k hk
  rw [sentAddress,addr] at changed
  exact changed.trans (update k hk)

end Discv5.ChallengeFind.ARM64
