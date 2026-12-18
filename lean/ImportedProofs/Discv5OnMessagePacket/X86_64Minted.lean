import ImportedProofs.Discv5OnMessagePacket.X86_64MintEntry
import Equal.Discv5ChallengeNewX86_64

import ImportedProofs.Discv5OnMessagePacket.X86_64MintRun
import ImportedProofs.Discv5OnMessagePacket.X86_64MintHeld
import ImportedProofs.Discv5OnMessagePacket.X86_64Scans
import ImportedProofs.Discv5OnMessagePacket.X86_64Children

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

open OnMessagePacket (MintKeep Retained)
open OnMessagePacket.X86_64 (AtChild Resume mint_back)
open PacketEncode.X86_64 (fixedRegs)

theorem packet_mint {base : BitVec 64} {s : Cpu} {sha : Val} {d : UInt32} {authority : Authority}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .x86_64) (hj : j < 32)
    (call : AtChild base l (challengeSlot l j).base .create s)
    (data : ChallengeView l i (afterProbe i) (byteView s.mem))
    (values : MintSource l i (byteView s.mem)) (target : i.endpoint.wellFormed)
    (host : PacketHost l s sha d authority) :
    Entry s sha d authority ∧
    ∃ t es, Completed s sha d t es ∧ ABI s t ∧ Frame s t.mem ∧
      (∀ e ∈ es, CallAccess (scope s sha) (publicAccess e)) ∧
      Recorded (byteView t.mem).read8 (challengeSlot l j).base (fresh i) ∧
      (byteView t.mem).read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
      (byteView t.mem).read64 (l.state + 144) = i.counter+2 ∧
      Resume base l (challengeSlot l j).base .create t ∧
      MintKeep l j (byteView s.mem) (byteView t.mem) ∧ fixedRegs t = fixedRegs s := by
  obtain ⟨entry,t,es,run,abi,frame,safe,record,stamp,counter⟩ :=
    packet_completed valid arch hj call.args.2.1 data call.live call.forward (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) values target host
  refine ⟨entry,t,es,run,abi,frame,safe,record,stamp,counter,
    (mint_back abi).resume arch call,
    mint_held (t := t) valid arch call.args.2.1 data (call.ptr arch) frame,?_⟩
  exact abi.2.2.2.2

end Discv5.ChallengeNew.X86_64
