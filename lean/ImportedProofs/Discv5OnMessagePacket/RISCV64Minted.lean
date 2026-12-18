import ImportedProofs.Discv5OnMessagePacket.RISCV64MintEntry
import Equal.Discv5ChallengeNewRISCV64
import ImportedProofs.Discv5OnMessagePacket.RISCV64Serial

import ImportedProofs.Discv5OnMessagePacket.RISCV64MintRun
import ImportedProofs.Discv5OnMessagePacket.RISCV64MintHeld
import ImportedProofs.Discv5OnMessagePacket.RISCV64Scans
import ImportedProofs.Discv5OnMessagePacket.RISCV64Children
import ImportedProofs.Discv5OnMessagePacket.RISCV64MintFixed
import ImportedProofs.Discv5OnMessagePacket.RISCV64Projection

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.NodeFind (slotCount slotSize)

open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.RISCV64 (Arguments reply_args)
open SendMessage (Layout)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

open OnMessagePacket (MintSource Recorded fresh)
open OnMessagePacket.RISCV64 (create_record)
open Discv5.Reseed.RISCV64 (NativeABI)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open PacketEncode.RISCV64 (ramView)

open OnMessagePacket (MintKeep Retained)
open OnMessagePacket.RISCV64 (AtChild Resume mint_back Projection)
open PacketEncode.RISCV64 (fixedRegs)

theorem packet_mint {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {copy : Discv5.Copy.RISCV64.Placement} {store : Discv5.StoreBE.RISCV64.Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .riscv64) (hj : j < 32)
    (call : AtChild (MessageDecrypt.RISCV64.callerAddress linked) l (challengeSlot l j).base .create m)
    (data : ChallengeView l i (afterProbe i) (Discv5.PacketEncode.RISCV64.ramView p m))
    (proj : Projection p l layout m s)
    (seen : ∀ q, Retained l q → layout.observed q)
    (values : MintSource l i (ramView p m)) (target : i.endpoint.wellFormed)
    (host : PacketHost l layout ordinary p copy store linked s m) :
    Context layout ordinary p copy store linked s m ∧
    ∃ t es, CompletedCall (layout := layout) (ordinary := ordinary) (fun _ => none) s m t es ∧
      es.length ≤ budget ∧ NativeABI m t ∧ SystemRegistersAgree m t ∧
      RAMFrame layout.owned m t ∧ RAMFrame ordinary m t ∧
      (∀ u (r : Recording (layout := layout) (ordinary := ordinary) (fun _ => none)
        p copy store linked s m t es u), Safe r) ∧
      Recorded (ramView p t).read8 (challengeSlot l j).base (fresh i) ∧
      (ramView p t).read64 ((challengeSlot l j).base + 64) = i.now+1 ∧
      (ramView p t).read64 (l.state + 144) = i.counter+2 ∧
      Resume (MessageDecrypt.RISCV64.callerAddress linked) l (challengeSlot l j).base .create t ∧
      MintKeep l j (ramView p m) (ramView p t) ∧ fixedRegs t = fixedRegs m := by
  obtain ⟨pc,sp,_⟩ := proj.regs call
  have ptr : s.reg 2 = l.sp - 112#64 := by
    rw [sp]
    simp [OnMessagePacket.callSP,OnMessagePacket.saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  obtain ⟨entry,t,es,run,limit,abi,sys,frame,ram,safe,record,stamp,counter⟩ :=
    packet_completed valid arch hj call.args.2.1 data proj.native (pc.trans (mint_link linked))
      ptr (by rw [sp]; exact call.aligned) values target host
  exact ⟨entry,t,es,run,limit,abi,sys,frame,ram,safe,record,stamp,counter,
    (mint_back abi).resume arch call,mint_held valid arch call.args.2.1 data proj.native
      ptr host seen frame,run.fixed entry proj.native⟩

end Discv5.ChallengeNew.RISCV64
