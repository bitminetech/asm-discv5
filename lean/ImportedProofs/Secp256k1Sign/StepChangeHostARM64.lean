import ImportedProofs.Secp256k1Sign.StepChangeData
import ImportedProofs.Secp256k1Sign.StepChangeFrameARM64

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

/-- The handler receives the triggering request from Step. Its state, frame
and nested call grants are provided at the actual call boundary. -/
structure StepHost (l : LinkLayout) (base : Address) (s : State)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  provision : Provision l base s live keep buffer actual capacity used
  save : SaveGrant s
  data : StateInput s.mem (rootPtr s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  extent : covers live (s.readReg64 .x1) req.extent
  code : ∀ q, (s.mem.perm q).x = true → live q
  stack : ∀ q, live q → 96 ≤ (q - (s.sp - 96)).toNat
  journalApart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j
  fits : (rootPtr s).toNat + 2096 ≤ 2^64
  fallback : Recovery.Fallback s live keep
  val : key.val = ofBytesBE sk.toList
  environment : ∀ a : NestedBuild l base (Change.next x req.writes), a.scope = provision.scope → a.Environment
  tick : Nat
  setter : Opening s x req sk live →
    SetterAssets s x req sk live keep

def StepHost.ticket (h : StepHost l base s x req sk key live keep buffer actual capacity used)
    (input : EventData s.mem.read8 s.mem.read64 (s.readReg64 .x1) req) :
    Ticket l base s x req sk key live keep buffer actual capacity used :=
  ⟨h.provision,
    ⟨h.save, input, h.data, h.order, h.extent, h.code, h.stack, h.journalApart, h.fits⟩,
    h.fallback,
    h.val,
    h.environment,
    h.tick⟩

theorem StepHost.loans (h : StepHost l base s x req sk key live keep buffer actual capacity used)
    (input : EventData s.mem.read8 s.mem.read64 (s.readReg64 .x1) req) :
    SetterAssets s x req sk live keep :=
  h.setter (h.ticket input).op

end Discv5.RecordChange.ARM64
