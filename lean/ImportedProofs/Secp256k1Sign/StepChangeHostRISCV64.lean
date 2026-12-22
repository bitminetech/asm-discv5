import ImportedProofs.Secp256k1Sign.StepChangeData
import ImportedProofs.Secp256k1Sign.StepChangeFrameRISCV64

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

/-- The handler receives the triggering request from Step. Its state, frame
and nested call grants are provided at the actual call boundary. -/
structure StepHost (l : LinkLayout) (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  provision : Provision r b m live keep buffer actual capacity used
  save : SaveGrant layout p r.initial m
  physical : b.physical = p.physical
  data : StateInput r.initial.mem (rootPtr r.initial) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  extent : covers live (r.initial.reg 11) req.extent
  stack : ∀ i < req.extent, Outside r.initial (r.initial.reg 11 + BitVec.ofNat 64 i)
  visible : ∀ i < req.extent, layout.observed (r.initial.reg 11 + BitVec.ofNat 64 i)
  journal : ∀ i < 1544, layout.observed (tmpPtr r.initial + BitVec.ofNat 64 i)
  apart : ∀ q, live q → ∀ j < 1544, p.physical q ≠ p.physical (tmpPtr r.initial + BitVec.ofNat 64 j)
  val : key.val = ofBytesBE sk.toList
  access : EventAccess r req.endpoint
  scope : BorrowScope
  build : BuildAssets l layout p r.entered (Change.next x req.writes) r.initial live keep scope
  protect : ∀ u, BuildSite r.initial u live →
    ∀ q, r.reads q → scope.protected q ∧ ¬footprint (statePtr u) (workPtr u) q
  environment : ∀ a : NestedBuild l layout p (Change.next x req.writes), a.scope = scope → a.Environment
  peers : ∀ a sc, (environment a sc).peers = r.schedule
  setter : Opening layout b p r.initial m x req sk live →
    SetterAssets r b m x req sk live keep

def StepHost.ticket (h : StepHost l r b m x req sk key live keep buffer actual capacity used)
    (input : EventData r.initial.mem.read8 r.initial.mem.read64 (r.initial.reg 11) req) :
    Ticket l r b m x req sk key live keep buffer actual capacity used :=
  ⟨h.provision,
    ⟨h.save, h.physical, input, h.data, h.order, h.extent, h.stack, h.visible, h.journal, h.apart⟩,
    h.val,
    h.access,
    h.scope,
    h.build,
    h.protect,
    h.environment,
    h.peers⟩

theorem StepHost.loans (h : StepHost l r b m x req sk key live keep buffer actual capacity used)
    (input : EventData r.initial.mem.read8 r.initial.mem.read64 (r.initial.reg 11) req) :
    SetterAssets r b m x req sk live keep :=
  h.setter (h.ticket input).op

end Discv5.RecordChange.RISCV64
