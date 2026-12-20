import ImportedProofs.Secp256k1Sign.RecordChangeEarlyRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

variable {snapshot : List Copy.RISCV64.Access} {tick : Nat} {ep : Bool}
    {caller call : RegisterMachine} {event : EntrySet.Entry}

abbrev UpdateTrace := Sum (List EntrySet.RISCV64.Access) (List SetEndpoint.RISCV64.Event)

def editTick (snap : List Copy.RISCV64.Access) :=
  Segment.enter.code.length + 1 + snap.length

def editedTick (snap : List Copy.RISCV64.Access) (tr : UpdateTrace) :=
  editTick snap + Segment.select.code.length +
    match tr with
    | .inl xs => Segment.entry.code.length + 1 + xs.length
    | .inr xs => Segment.endpoint.code.length + 1 + xs.length

structure ChildTrace where
  snapshot : List Copy.RISCV64.Access
  setter : UpdateTrace
  signing : Option (List Access)
  last : TailTrace

inductive Updated (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (n out : RegisterMachine) (t v : CPU) (x : Input) (sk : Vector UInt8 32)
    (snapshot : List Copy.RISCV64.Access) : Request → UpdateTrace → Prop where
  | entry {k tr rc item}
      (steps : SetterSteps r (editTick snapshot) n t .entry .entry k)
      (entered : Running r k (toEntry r.initial.pc t))
      (run : EntryRound b r.initial t k out x item sk rc tr)
      (bound : tr.length ≤ 14504)
      (result : v = projection layout out (toEntry r.initial.pc t)) :
      Updated r b n out t v x sk snapshot (.entry item) (.inl tr)
  | endpoint {k tr rc req} (kind : req.endpoint = true)
      (steps : SetterSteps r (editTick snapshot) n t .endpoint .endpoint k)
      (entered : Running r k (toEndpoint r.initial.pc t))
      (run : EndpointRound b r.initial t k out x req sk rc tr)
      (bound : tr.length ≤ 29089)
      (result : v = projection layout out (toEndpoint r.initial.pc t)) :
      Updated r b n out t v x sk snapshot req (.inr tr)

def Transaction (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (final : RegisterMachine) (f : CPU) (states : Journey CPU) (calls : ChildTrace) :=
  NativeReceipt r x req sk key buffer capacity used final f states ∧
    Entered r m ∧ ∃ n out t v, Saved p r.initial m n calls.snapshot ∧
      t = projection layout n (saveCall r.initial) ∧ Running r n t ∧
      Updated r b n out t v x sk calls.snapshot req calls.setter ∧ Running r out v ∧
      let time := editedTick calls.snapshot calls.setter
      match calls.signing with
      | some tr => SignedCompletion d n out time t v calls.snapshot final f states tr calls.last
      | none => ∃ events, calls.last = .inl events ∧ EarlyCompletion d out time t v final f states events

structure PrefixRun (_d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (n out : RegisterMachine) (t v : CPU) (snapshot : List Copy.RISCV64.Access)
    (setter : UpdateTrace) : Prop where
  entered : Entered r m
  save : Saved p r.initial m n snapshot
  first : t = projection layout n (saveCall r.initial)
  beginRun : Running r n t
  set : Updated r b n out t v x sk snapshot req setter
  cpu : Running r out v

variable {d : Ticket l r b m x req sk key live keep buffer actual capacity used}
  {setter : UpdateTrace} {final : RegisterMachine} {f : CPU} {states : Journey CPU}

theorem PrefixRun.signed {tr tail} (h : PrefixRun d n out t v snapshot setter)
    (done : SignedCompletion d n out (editedTick snapshot setter) t v snapshot final f states tr tail) :
    Transaction d final f states ⟨snapshot,setter,some tr,tail⟩ :=
  ⟨done.1,h.entered,n,out,t,v,h.save,h.first,h.beginRun,h.set,h.cpu,done⟩

theorem PrefixRun.short {events} (h : PrefixRun d n out t v snapshot setter)
    (done : EarlyCompletion d out (editedTick snapshot setter) t v final f states events) :
    Transaction d final f states ⟨snapshot,setter,none,.inl events⟩ :=
  ⟨done.1,h.entered,n,out,t,v,h.save,h.first,h.beginRun,h.set,h.cpu,events,rfl,done⟩

end Discv5.RecordChange.RISCV64
