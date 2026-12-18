import ImportedProofs.Discv5OnMessagePacket.ARM64MintEntry
import Equal.Discv5ChallengeNewARM64

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline


open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.ARM64 (Arguments create_args)
open SendMessage (Layout)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

open OnMessagePacket (MintSource Recorded fresh)
open OnMessagePacket.ARM64 (create_record)

theorem packet_completed {s : State} {sha : Word} {calls : Random.ARM64.BranchWords}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .arm64) (hj : j < 32)
    (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) s.mem)
    (live : s.status = .Running)
    (ptr : s.sp = l.sp - 96#64) (aligned : s.sp.toNat % 16 = 0)
    (values : MintSource l i s.mem) (target : i.endpoint.wellFormed)
    (host : PacketHost l s sha calls) :
    Entry s sha calls ∧
    ∃ t es, Completed s t es ∧ t.pc = s.readReg64 .lr ∧ ModeledCPUABI s t ∧
      Frame s t.mem ∧ (∀ e ∈ es, CallAccess (scope s sha) (observedAccessEvent e)) ∧
      Recorded t.mem.read8 (challengeSlot l j).base (fresh i) ∧
      t.mem.read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
      t.mem.read64 (l.state + 144) = i.counter+2 := by
  have entry := packet_entry valid arch hj args data live ptr aligned host
  obtain ⟨t,es,run,_⟩ := ARM64.discv5_challenge_new.equal.termination sha calls s entry
  have answer := (ARM64.discv5_challenge_new.equal.reference sha calls s t es entry run).1
  obtain ⟨link,abi⟩ := ARM64.discv5_challenge_new.equal.abi sha calls s t es entry run
  obtain ⟨frame,safe⟩ := ARM64.discv5_challenge_new.equal.memorySafety sha calls s t es entry run
  exact ⟨entry,t,es,run,link,abi,frame,safe,create_record args data values target answer⟩

end Discv5.ChallengeNew.ARM64
