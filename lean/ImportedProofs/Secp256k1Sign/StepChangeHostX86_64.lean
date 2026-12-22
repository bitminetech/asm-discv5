import ImportedProofs.Secp256k1Sign.StepChangeData
import ImportedProofs.Secp256k1Sign.StepChangeFrameX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.X86_64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop} {g : EmitRecord.X86_64.Grants}

open Discv5.Copy.X86_64 (Observation)
open Discv5.EmitRecord.X86_64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)
variable {c : Copy.X86_64.Grants}

open Crypto.HMACSHA256.X86_64 (savedBase)

/-- The handler receives the triggering request from Step. Its state, frame
and nested call grants are provided at the actual call boundary. -/
structure StepHost (l : LinkLayout) (base : Address) (c : Copy.X86_64.Grants) (g : EmitRecord.X86_64.Grants)
    (s : Cpu)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  provision : Provision l base c g s live keep buffer actual capacity used
  save : SaveGrant c s
  data : StateInput (byteView s.mem) (rootPtr s) x sk
  order : x.entries.Pairwise SetEndpoint.KeyBefore
  extent : covers live s.regs.rsi req.extent
  stack : ∀ q, live q → 48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat
  journalApart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j
  fits : (rootPtr s).toNat + 2096 ≤ 2^64
  fallback : Recovery.Fallback c s live keep
  val : key.val = ofBytesBE sk.toList
  environment : ∀ a : NestedBuild l base (Change.next x req.writes), a.scope = provision.scope → a.Environment
  tick : Nat
  setter : Opening c s x req sk live →
    SetterAssets c s x req sk live keep

def StepHost.ticket (h : StepHost l base c g s x req sk key live keep buffer actual capacity used)
    (input : EventData s.mem.read (s.mem.readSize .q) s.regs.rsi req) :
    Ticket l base c g s x req sk key live keep buffer actual capacity used :=
  ⟨h.provision,
    ⟨h.save, input, h.data, h.order, h.extent, h.stack, h.journalApart, h.fits⟩,
    h.fallback,
    h.val,
    h.environment,
    h.tick⟩

theorem StepHost.loans (h : StepHost l base c g s x req sk key live keep buffer actual capacity used)
    (input : EventData s.mem.read (s.mem.readSize .q) s.regs.rsi req) :
    SetterAssets c s x req sk live keep :=
  h.setter (h.ticket input).op

end Discv5.RecordChange.X86_64
