import ImportedProofs.Secp256k1Sign.BoundaryRISCV64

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


structure AtCall (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (entered final child : RegisterMachine)
    (scope : BorrowScope) (s before prior : CPU) (c : Nested (signAddress linked)) : Prop where
  issue : Dispatch layout ordinary linked env tick final child before prior
  site : Site linked s c.cpu
  call : Launch linked (linkedAddress linked) prior (inputs s) c
  loan : Loan c scope
  live : Linux.Live (signAddress linked) c.cpu
  view : VirtualState layout child c.cpu
  system : SystemRegistersAgree entered child
  metadata : RAMFrame ordinary entered child

theorem Prefix.enter (h : Prefix layout ordinary linked env tick entered m previous final s
    domain challenge ephemeral before prior) (loader : SignLoader layout linked s scope)
    (platform : PeerPlatform layout ordinary entered s) :
    ∃ child c, AtCall layout ordinary linked env tick entered final child scope s before prior c := by
  obtain ⟨c,cpu,pos,call,loan,live⟩ := h.launch loader
  obtain ⟨child,issue⟩ := h.dispatch loader platform
  exact ⟨child,c,issue,pos,call,loan,live,by rw [cpu];exact issue.view,
    h.hash.state.system.trans issue.system,h.hash.state.frame.trans issue.metadata⟩

variable {child : RegisterMachine} {c : Nested (signAddress linked)}
    {schedule : MemorySchedule scope.protected}

def AtCall.context (h : AtCall layout ordinary linked env tick entered final child scope s before prior c)
    (loader : SignLoader layout linked s scope) (platform : PeerPlatform layout ordinary entered s)
    (rights : ∀ n q, SamePermission q (q.write (schedule.advance n q))) :
    Linux.Context c schedule layout ordinary child :=
  ⟨entered,s,h.loan,loader.code.placement,h.live,rights,loader.protectedBytes,
    platform,h.view,h.system,h.site.permissions,h.metadata⟩

structure Body (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (entered child last : RegisterMachine)
    {scope : BorrowScope} (schedule : MemorySchedule scope.protected) (s before prior : CPU)
    (c : Nested (signAddress linked)) (events : List (List Access)) (out : CPU) : Prop where
  run : Scheduled c schedule (signBodyTick linked before tick) events out
  native : ∃ asts, Linux.Trace (signAddress linked) layout ordinary child
      (peerWindow env (signBodyTick linked before tick) events.length) events asts last ∧
    PeerLocalPath layout ordinary child (peerWindow env (signBodyTick linked before tick) events.length) asts last ∧
    asts.length = events.length ∧ asts.length ≤ Crypto.Secp256k1.Sign.RISCV64.instructionBudget (signAddress linked)
  view : VirtualState layout last out
  system : SystemRegistersAgree entered last
  metadata : RAMFrame ordinary entered last
  rights : SamePermission s out
  returned : Resumed (linkedAddress linked) prior (inputs s) c out

theorem AtCall.body (h : AtCall layout ordinary linked env tick entered final child scope s before prior c)
    (loader : SignLoader layout linked s scope) (platform : PeerPlatform layout ordinary entered s)
    (rights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    {events out} (run : Scheduled c schedule (signBodyTick linked before tick) events out) :
    ∃ last, Body layout ordinary linked env tick entered child last schedule s before prior c events out := by
  obtain ⟨last,asts,trace,path,length,bound,view,system,ram,perm⟩ :=
    (h.context loader platform rights).retired run
      (peerWindow env (signBodyTick linked before tick) events.length) (peerWindow_length ..)
  exact ⟨last,run,⟨asts,trace,path,length,bound⟩,view,h.system.trans system,
    h.metadata.trans ram,perm,h.call.resumed run.2.1⟩

end Discv5.IDSign.RISCV64
