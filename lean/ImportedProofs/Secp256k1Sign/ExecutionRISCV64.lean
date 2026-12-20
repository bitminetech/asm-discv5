import ImportedProofs.Secp256k1Sign.PublicPrefixRISCV64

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


open Discv5.Copy.RISCV64 (Placement)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Discv5.Reseed.RISCV64 (nativeObservation)
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

def report (linked : LinkLayout) (early : List Access) (prior out : CPU) (events : List (List Access)) :=
  early ++ wrapperObservations prior (Edge.sign.arguments linked) ++ edgeFetch linked .sign ++
    events.flatten.flatMap nativeObservation ++ wrapperObservations out (TailBlock linked out)

def steps (linked : LinkLayout) (before out : CPU) (tick : Nat) (events : List (List Access)) :=
  signBodyTick linked before tick - tick + events.length + (TailBlock linked out).length

structure Start (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (entered : RegisterMachine)
    (s : CPU) (scope : BorrowScope) where
  m : RegisterMachine
  previous : RegisterMachine
  final : RegisterMachine
  domain : CPU
  challenge : CPU
  ephemeral : CPU
  before : CPU
  prior : CPU
  child : RegisterMachine
  c : Nested (signAddress linked)
  pre : Prefix layout ordinary linked env tick entered m previous final s domain challenge ephemeral before prior
  issued : AtCall layout ordinary linked env tick entered final child scope s before prior c

theorem Resources.start {p : Placement}
    (r : Resources layout ordinary p entered linked s scope)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    Nonempty (Start layout ordinary linked env tick entered s scope) := by
  obtain ⟨m,previous,final,domain,challenge,ephemeral,before,prior,pre⟩ := r.prefix env tick
  obtain ⟨child,c,issued⟩ := pre.enter r.signer r.copies.platform
  exact ⟨m,previous,final,domain,challenge,ephemeral,before,prior,child,c,pre,issued⟩

variable {schedule : MemorySchedule scope.protected}
    {a : Start layout ordinary linked env tick entered s scope}

structure Finish (a : Start layout ordinary linked env tick entered s scope)
    (schedule : MemorySchedule scope.protected) (events : List (List Access))
    (out : CPU) (done : RegisterMachine) : Prop where
  run : ∃ last, Body layout ordinary linked env tick entered a.child last schedule s
    a.before a.prior a.c events out ∧ Complete layout ordinary linked env tick entered last done s a.before out events
  grants : FetchForBlock out (statusSites linked (decide (out.reg 10 = 4)))
  pc : out.pc = linkedAddress linked + 0x68#64
  sp : out.reg 2 = frameSP s

theorem Start.finish {p : Placement} {events out}
    (a : Start layout ordinary linked env tick entered s scope)
    (r : Resources layout ordinary p entered linked s scope)
    (rights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (scheduled : Scheduled a.c schedule (signBodyTick linked a.before tick) events out) :
    ∃ done, Finish a schedule events out done := by
  obtain ⟨last,body⟩ := a.issued.body r.signer r.copies.platform rights scheduled
  obtain ⟨done,completed⟩ := a.pre.finish a.issued body r.signer r.tail r.copies.platform r.visible r.even
  exact ⟨done,⟨last,body,completed⟩,(a.pre.tail_grants a.issued body r.signer r.tail).1,
    scheduled.2.1.pc.trans a.issued.site.link, scheduled.2.1.stack.trans a.issued.site.sp⟩

def Execution (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (entered : RegisterMachine)
    (s : CPU) {scope : BorrowScope} (schedule : MemorySchedule scope.protected)
    (trace : List Access) (cost : Nat) (done : RegisterMachine) (after : CPU) : Prop :=
  ∃ (a : Start layout ordinary linked env tick entered s scope), ∃ early events out,
    a.pre.Seen early ∧ Finish a schedule events out done ∧
    trace = report linked early a.prior out events ∧ cost = steps linked a.before out tick events ∧
    after = exitState (translate out)

theorem Execution.post {trace cost done after}
    (h : Execution layout ordinary linked env tick entered s schedule trace cost done after) :
    VirtualState layout done after ∧ SystemRegistersAgree entered done ∧ RAMFrame ordinary entered done ∧
    Post layout s after := by
  obtain ⟨a,_,_,_,_,fin,_,_,rfl⟩ := h
  obtain ⟨_,_,run⟩ := fin.run
  exact ⟨run.view,run.system,run.metadata,run.returned⟩

end Discv5.IDSign.RISCV64
