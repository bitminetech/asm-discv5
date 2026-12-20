import ImportedProofs.Secp256k1Sign.ResumeRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope privateStack)
open Discv5.Imported.Secp256k1Sign.Supplier (status)

variable {child last : RegisterMachine} {c : Nested (signAddress linked)}
    {schedule : MemorySchedule scope.protected} {events : List (List Access)} {out : CPU}



structure Post (layout : TranslatedMemory) (s after : CPU) : Prop where
  abi : WrapperReturnABI s after
  s8 : after.reg 24 = s.reg 24
  s9 : after.reg 25 = s.reg 25
  code : after.reg 10 = BitVec.ofNat 64 (status (reference (inputs s)))
  failure : (reference (inputs s)).toOption = none → ∀ i : Fin 64,
    after.mem.read8 (s.reg 14 + BitVec.ofNat 64 i.val) = s.mem.read8 (s.reg 14 + BitVec.ofNat 64 i.val)
  success : ∀ b, reference (inputs s) = .ok b → b.size = 64 ∧ ∀ i : Fin b.size,
    after.mem.read8 (s.reg 14 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec
  frame : ∀ p, layout.observed p → ¬ (stack s).Contains p → ¬ (output s).Contains p →
    after.mem.read8 p = s.mem.read8 p
  permissions : SamePermission s after

def suffixPeers (linked : LinkLayout) (env : Nat → Option (PeerWrite layout ordinary))
    (tick : Nat) (before out : CPU) (events : List (List Access)) :=
  peerWindow env (signBodyTick linked before tick + events.length) (TailBlock linked out).length

structure Complete (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (entered last done : RegisterMachine)
    (s before out : CPU) (events : List (List Access)) : Prop where
  suffix : ScheduledLocal layout ordinary linked (linkedAddress linked) last
    (suffixPeers linked env tick before out events) (TailBlock linked out)
    (wrapperObservations out (TailBlock linked out)) done
  view : VirtualState layout done (exitState (translate out))
  system : SystemRegistersAgree entered done
  metadata : RAMFrame ordinary entered done
  returned : Post layout s (exitState (translate out))

theorem Prefix.finish
    (h : Prefix layout ordinary linked env tick entered m previous final s domain challenge ephemeral before prior)
    (call : AtCall layout ordinary linked env tick entered final child scope s before prior c)
    (body : Body layout ordinary linked env tick entered child last schedule s before prior c events out)
    (loader : SignLoader layout linked s scope) (tail : TailLoader layout linked s)
    (platform : PeerPlatform layout ordinary entered s)
    (visible : ∀ p, (output s).Contains p → layout.observed p)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    ∃ done, Complete layout ordinary linked env tick entered last done s before out events := by
  obtain ⟨first,second⟩ := h.tail_grants call body loader tail
  obtain ⟨done,run,view,sys,metadata,exit⟩ :=
    tail_run platform body.view body.system body.rights body.metadata
      (body.run.2.1.pc.trans call.site.link) first second (suffixPeers linked env tick before out events)
      (peerWindow_length ..)
  obtain ⟨abi,s8,s9⟩ := h.abi call loader body even tail.saved
  obtain ⟨code,fail,ok⟩ := h.result call loader body visible
  have mem := exit.memory.trans (status_effect out).2.2.1
  refine ⟨done,run,view,body.system.trans sys,body.metadata.trans metadata,abi,s8,s9,code,fail,ok,?_,?_⟩
  · rw [mem]
    exact h.outside call body loader
  · intro p
    rw [mem]
    exact body.rights p

end Discv5.IDSign.RISCV64
