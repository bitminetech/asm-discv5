import ImportedProofs.Secp256k1Sign.RecordChangeEntryPairRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointPairRISCV64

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

def SetterAssets (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (m : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) :=
  match req with
  | .entry item => EntryAssets r b m x item sk live keep
  | .ipv4 ip port => EndpointAssets r b m x (.ipv4 ip port) sk live keep
  | .ipv6 ip port => EndpointAssets r b m x (.ipv6 ip port) sk live keep

theorem Ticket.transactions {r' : Runtime layout p.ordinary} {m' : RegisterMachine} {other : Vector UInt8 32}
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (d' : Ticket l r' b m' x req other alt more also buffer actual capacity used)
    (eq : SameCall r.initial r'.initial) (release : Release x req sk other)
    (enter : Entered r m) (enter' : Entered r' m')
    (a : SetterAssets r b m x req sk live keep) (a' : SetterAssets r' b m' x req other more also) :
    ∃ f g u u' states states' calls,
      Transaction d f u states calls ∧ Transaction d' g u' states' calls := by
  cases req with
  | entry item => exact d.entry_pair d' eq release enter enter' a a'
  | ipv4 ip port => exact d.endpoint_pair d' eq release enter enter' a a'
  | ipv6 ip port => exact d.endpoint_pair d' eq release enter enter' a a'

structure Caller (l : LinkLayout) (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (actual capacity used : Nat) : Prop where
  entry : Admitted r
  resources : ∀ m, Running r m (saveCall r.initial) →
    ∃ live keep, Nonempty (Ticket l r b m x req sk key live keep buffer actual capacity used) ∧
      SetterAssets r b m x req sk live keep

def Execution (l : LinkLayout) (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (actual capacity used : Nat) (final : RegisterMachine)
    (v : CPU) (states : Journey CPU) (calls : ChildTrace) :=
  ∃ m live keep, ∃ d : Ticket l r b m x req sk key live keep buffer actual capacity used,
    SetterAssets r b m x req sk live keep ∧ Transaction d final v states calls

theorem Caller.execute_pair {r' : Runtime layout p.ordinary} {other : Vector UInt8 32}
    (one : Caller l r b x req sk key buffer actual capacity used)
    (two : Caller l r' b x req other alt buffer actual capacity used)
    (eq : SameCall r.initial r'.initial) (release : Release x req sk other) :
    ∃ f g u u' states states' calls,
      Execution l r b x req sk key buffer actual capacity used f u states calls ∧
      Execution l r' b x req other alt buffer actual capacity used g u' states' calls := by
  obtain ⟨m,enter⟩ := one.entry.enter
  obtain ⟨m',enter'⟩ := two.entry.enter
  obtain ⟨_,_,⟨d⟩,a⟩ := one.resources m enter.1
  obtain ⟨_,_,⟨d'⟩,a'⟩ := two.resources m' enter'.1
  obtain ⟨f,g,u,u',states,states',calls,left,right⟩ :=
    d.transactions d' eq release enter enter' a a'
  exact ⟨f,g,u,u',states,states',calls,⟨m,_,_,d,a,left⟩,m',_,_,d',a',right⟩

theorem Execution.result {states calls}
    (run : Execution l r b x req sk key buffer actual capacity used out v states calls) :
    NativeReceipt r x req sk key buffer capacity used out v states ∧ key.val = ofBytesBE sk.toList := by
  obtain ⟨_,_,_,d,_,done⟩ := run
  exact ⟨done.1,d.val⟩

end Discv5.RecordChange.RISCV64
