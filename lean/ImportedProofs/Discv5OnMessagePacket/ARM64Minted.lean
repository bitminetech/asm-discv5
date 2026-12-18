import ImportedProofs.Discv5OnMessagePacket.ARM64MintEntry
import Equal.Discv5ChallengeNewARM64

import ImportedProofs.Discv5OnMessagePacket.ARM64MintRun
import ImportedProofs.Discv5OnMessagePacket.ARM64MintHeld
import ImportedProofs.Discv5OnMessagePacket.ARM64Scans
import ImportedProofs.Discv5OnMessagePacket.ARM64Children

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

open OnMessagePacket (MintKeep Retained)
open OnMessagePacket.ARM64 (AtChild Resume mint_back)
open PacketEncode.ARM64 (fixedRegs)

theorem packet_mint {base : BitVec 64} {s : State} {sha : Word} {calls : Random.ARM64.BranchWords}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .arm64) (hj : j < 32)
    (call : AtChild base l (challengeSlot l j).base .create s)
    (data : ChallengeView l i (afterProbe i) s.mem)
    (values : MintSource l i s.mem) (target : i.endpoint.wellFormed)
    (host : PacketHost l s sha calls) :
    Entry s sha calls ∧
    ∃ t es, Completed s t es ∧ t.pc = s.readReg64 .lr ∧ ModeledCPUABI s t ∧
      Frame s t.mem ∧ (∀ e ∈ es, CallAccess (scope s sha) (observedAccessEvent e)) ∧
      Recorded t.mem.read8 (challengeSlot l j).base (fresh i) ∧
      t.mem.read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
      t.mem.read64 (l.state + 144) = i.counter+2 ∧
      Resume base l (challengeSlot l j).base .create t ∧
      MintKeep l j s.mem t.mem ∧ fixedRegs t = fixedRegs s := by
  obtain ⟨entry,t,es,run,link,abi,frame,safe,record,stamp,counter⟩ :=
    packet_completed valid arch hj call.args.2.1 data call.live (call.ptr arch)
      (by rw [call.sp]; exact call.aligned) values target host
  refine ⟨entry,t,es,run,link,abi,frame,safe,record,stamp,counter,
    (mint_back run abi).resume arch call,
    mint_held (t := t) valid arch call.args.2.1 data (call.ptr arch) frame,?_⟩
  exact Prod.ext abi.vectors (Prod.ext abi.fpsr
    (Prod.ext abi.threadPointer (congrFun abi.nonvolatile 0)))

end Discv5.ChallengeNew.ARM64
