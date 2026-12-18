import ImportedProofs.Discv5OnMessagePacket.RISCV64MintEntry
import Equal.Discv5ChallengeNewRISCV64
import ImportedProofs.Discv5OnMessagePacket.RISCV64Serial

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

theorem mint_link (linked : LinkedImage) :
    OnMessagePacket.RISCV64.childPC (MessageDecrypt.RISCV64.callerAddress linked) .challenge_new =
      wrappedAddress linked := by
  cases linked <;> decide +kernel

theorem packet_completed {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {copy : Discv5.Copy.RISCV64.Placement} {store : Discv5.StoreBE.RISCV64.Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .riscv64) (hj : j < 32)
    (args : Arguments l.scratch.base (challengeSlot l j).base m .create)
    (data : ChallengeView l i (afterProbe i) (Discv5.PacketEncode.RISCV64.ramView p m))
    (native : VirtualState layout m s) (pc : s.pc = wrappedAddress linked)
    (ptr : (s.reg 2) = l.sp - 112#64) (aligned : (s.reg 2).toNat % 16 = 0)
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
      (ramView p t).read64 (l.state + 144) = i.counter+2 := by
  have entry := packet_entry valid arch hj args data native pc ptr aligned host
  obtain ⟨t,es,run,limit,_⟩ :=
    (RISCV64.discv5_challenge_new.equal.termination layout ordinary p copy store linked s m (fun _ => none) entry).1
  have answer := (RISCV64.discv5_challenge_new.equal.reference.2 layout ordinary p copy store linked s m
    (fun _ => none) t es entry run).1
  obtain ⟨abi,sys⟩ := RISCV64.discv5_challenge_new.equal.abi layout ordinary p copy store linked s m
    (fun _ => none) t es entry run
  have frame := RISCV64.discv5_challenge_new.equal.memorySafety.2 layout ordinary p copy store linked s m t es entry run
  obtain ⟨_,ram,_,safe⟩ := RISCV64.discv5_challenge_new.equal.memorySafety.1
    layout ordinary p copy store linked s m (fun _ => none) t es entry run
  exact ⟨entry,t,es,run,limit,abi,sys,frame,ram,safe,
    create_record args data values target answer⟩

end Discv5.ChallengeNew.RISCV64
