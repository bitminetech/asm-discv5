import ImportedProofs.Discv5OnMessagePacket.X86_64MintEntry
import Equal.Discv5ChallengeNewX86_64

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline

open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.X86_64 (Arguments create_args)
open SendMessage (Layout)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

open OnMessagePacket (MintSource Recorded fresh)
open OnMessagePacket.X86_64 (create_record)
open Crypto.X86_64

theorem packet_completed {s : Cpu} {sha : Val} {d : UInt32} {authority : Authority}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .x86_64) (hj : j < 32)
    (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (byteView s.mem))
    (live : s.ms = none) (forward : s.flags.df = false)
    (ptr : s.regs.rsp = l.sp - 64#64) (aligned : s.regs.rsp.toNat % 16 = 8)
    (values : MintSource l i (byteView s.mem)) (target : i.endpoint.wellFormed)
    (host : PacketHost l s sha d authority) :
    Entry s sha d authority ∧
    ∃ t es, Completed s sha d t es ∧ ABI s t ∧ Frame s t.mem ∧
      (∀ e ∈ es, CallAccess (scope s sha) (publicAccess e)) ∧
      Recorded (byteView t.mem).read8 (challengeSlot l j).base (fresh i) ∧
      (byteView t.mem).read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
      (byteView t.mem).read64 (l.state + 144) = i.counter+2 := by
  have entry := packet_entry valid arch hj args data live forward ptr aligned host
  obtain ⟨t,es,run,_⟩ := X86_64.discv5_challenge_new.equal.termination sha d authority s entry
  have answer := (X86_64.discv5_challenge_new.equal.reference sha d authority s t es entry run).1
  have abi := X86_64.discv5_challenge_new.equal.abi sha d authority s t es entry run
  obtain ⟨frame,safe⟩ := X86_64.discv5_challenge_new.equal.memorySafety sha d authority s t es entry run
  exact ⟨entry,t,es,run,abi,frame,safe,create_record args data values target answer⟩

end Discv5.ChallengeNew.X86_64
