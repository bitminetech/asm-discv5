import ImportedProofs.Secp256k1Sign.RecordChangeTransactARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.ARM64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

open Discv5.Copy.ARM64 (Observation)
open Discv5.EmitRecord.ARM64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)

variable {other : Vector UInt8 32}

theorem Ticket.entry_pair
    (p : Ticket l base s x (Request.entry event) sk key live keep buffer actual capacity used)
    (d : Ticket l base u x (Request.entry event) other alt more also buffer actual capacity used)
    (eq : SameCall s u) (release : Release x (Request.entry event) sk other)
    (a : Recovery.EntryFallback s x event sk live keep)
    (b : Recovery.EntryFallback u x event other more also) :
    ∃ f f' states states' calls,
      Transaction p f states calls ∧ Transaction d f' states' calls := by
  obtain ⟨t,z,w,v,snapshot,tr,left,right,bound,_⟩ := entry_rounds eq a.openCall b.openCall
  have first : Updated s t w x sk snapshot (Request.entry event) (.inl tr) :=
    .entry left bound
  have second : Updated u z v x other snapshot (Request.entry event) (.inl tr) :=
    .entry right bound
  cases bad : full x (Request.entry event).writes with
  | false =>
    exact p.late d eq release left.save right.save first second
      (a.prepare_call left bad) (b.prepare_call right bad)
  | true =>
    obtain ⟨declined,grant⟩ := a.establish left bad
    obtain ⟨declined',grant'⟩ := b.establish right bad
    obtain ⟨f,f',events,run,run',_⟩ :=
      Recovery.failed_pair used eq declined declined' grant grant' left.decision.ordered p.val d.val
    obtain ⟨post,valid⟩ := a.returned p.provision.fullLoan p.provision.sub left bad run used p.val
    obtain ⟨post',valid'⟩ := b.returned d.provision.fullLoan d.provision.sub right bad run' used d.val
    exact ⟨f,f',_,_,_,p.early left.save first bad grant run post valid,
      d.early right.save second bad grant' run' post' valid'⟩

theorem Ticket.endpoint_pair
    (p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (d : Ticket l base u x req other alt more also buffer actual capacity used)
    (eq : SameCall s u) (release : Release x req sk other)
    (a : Recovery.EndpointFallback s x req sk live keep)
    (b : Recovery.EndpointFallback u x req other more also) :
    ∃ f f' states states' calls,
      Transaction p f states calls ∧ Transaction d f' states' calls := by
  obtain ⟨t,z,w,v,snapshot,tr,left,right,bound,_⟩ := endpoint_rounds eq a.openCall b.openCall
  have first : Updated s t w x sk snapshot req (.inr tr) :=
    .endpoint a.openCall.endpoint left bound
  have second : Updated u z v x other snapshot req (.inr tr) :=
    .endpoint b.openCall.endpoint right bound
  cases bad : full x req.writes with
  | false =>
    exact p.late d eq release left.save right.save first second
      (a.prepare_call left bad) (b.prepare_call right bad)
  | true =>
    obtain ⟨declined,grant⟩ := a.establish left bad
    obtain ⟨declined',grant'⟩ := b.establish right bad
    obtain ⟨f,f',events,run,run',_⟩ :=
      Recovery.failed_pair used eq declined declined' grant grant' left.decision.ordered p.val d.val
    obtain ⟨post,valid⟩ := a.returned p.provision.fullLoan p.provision.sub left bad run used p.val
    obtain ⟨post',valid'⟩ := b.returned d.provision.fullLoan d.provision.sub right bad run' used d.val
    rw [← a.openCall.endpoint] at grant grant' run run' valid valid'
    exact ⟨f,f',_,_,_,p.early left.save first bad grant run post valid,
      d.early right.save second bad grant' run' post' valid'⟩

def SetterAssets (s : State) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (live keep : Address → Prop) :=
  match req with
  | .entry e => Recovery.EntryFallback s x e sk live keep
  | .ipv4 ip port => Recovery.EndpointFallback s x (.ipv4 ip port) sk live keep
  | .ipv6 ip port => Recovery.EndpointFallback s x (.ipv6 ip port) sk live keep

theorem Ticket.transactions
    (p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (d : Ticket l base u x req other alt more also buffer actual capacity used)
    (eq : SameCall s u) (release : Release x req sk other)
    (a : SetterAssets s x req sk live keep) (b : SetterAssets u x req other more also) :
    ∃ f f' states states' calls,
      Transaction p f states calls ∧ Transaction d f' states' calls := by
  cases req with
  | entry e => exact p.entry_pair d eq release a b
  | ipv4 ip port => exact p.endpoint_pair d eq release a b
  | ipv6 ip port => exact p.endpoint_pair d eq release a b

end Discv5.RecordChange.ARM64
