import ImportedProofs.Secp256k1Sign.RecordChangeTicketX86_64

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

variable {other : Vector UInt8 32} {k : Copy.X86_64.Grants}

abbrev UpdateTrace := Sum (List EntrySet.X86_64.Event) (List SetEndpoint.X86_64.Event)

inductive Updated (c : Copy.X86_64.Grants) (s t w : Cpu) (x : Input) (sk : Vector UInt8 32)
    (snapshot : List Observation) : Request → UpdateTrace → Prop where
  | entry {e tr} (run : EntryRound c s t w x e sk snapshot tr) (bound : tr.length ≤ 6500) :
      Updated c s t w x sk snapshot (.entry e) (.inl tr)
  | endpoint {req tr} (kind : req.endpoint = true)
      (run : EndpointRound c s t w x req sk snapshot tr) (bound : tr.length ≤ 13200) :
      Updated c s t w x sk snapshot req (.inr tr)

structure ChildTrace where
  snapshot : List Observation
  setter : UpdateTrace
  signing : Option Report
  last : TailTrace

def Transaction (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (f : Cpu) (states : Journey Cpu) (calls : ChildTrace) : Prop :=
  Receipt s f states x req sk key buffer capacity used ∧
  ∃ t w, Updated c s t w x sk calls.snapshot req calls.setter ∧
    match calls.signing with
    | some tr => SignedCompletion p t w f calls.snapshot states tr calls.last
    | none => full x req.writes = true ∧ states = fullJourney s t w f req.endpoint ∧
        Recovery.Grant c s.rip (afterSetter req.endpoint w) ∧
        ∃ events, calls.last = .inl events ∧ Recovery.Restored s.rip (afterSetter req.endpoint w) f events

theorem Ticket.early {snapshot setter events}
    (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (save : Saved s t snapshot) (set : Updated c s t w x sk snapshot req setter)
    (bad : full x req.writes = true)
    (grant : Recovery.Grant c s.rip (afterSetter req.endpoint w))
    (run : Recovery.Restored s.rip (afterSetter req.endpoint w) v events)
    (post : RolledBack s t v p.provision.backup x req sk key used)
    (valid : (fullJourney s t w v req.endpoint).Valid (Positioned (addresses s))
      req.endpoint (route x req sk)) :
    Transaction p v (fullJourney s t w v req.endpoint) ⟨snapshot,setter,none,.inl events⟩ := by
  have receipt := post.receipt valid p.op.data p.val p.provision.assets.room
    (p.op.start save).2 p.provision.span p.provision.saved
  exact ⟨receipt,t,w,set,bad,rfl,grant,events,rfl,run⟩

theorem Ticket.late {snapshot setter}
    (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (d : Ticket l base k g u x req other alt more also buffer actual capacity used)
    (eq : SameCall s u) (release : Release x req sk other)
    (left : Saved s t snapshot) (right : Saved u z snapshot)
    (first : Updated c s t w x sk snapshot req setter)
    (second : Updated k u z v x other snapshot req setter)
    (h : PreparedCall s t w x req sk live keep)
    (j : PreparedCall u z v x req other more also) :
    ∃ f f' states states' calls,
      Transaction p f states calls ∧ Transaction d f' states' calls := by
  obtain ⟨f,f',states,states',tr,tail,one,two⟩ := p.signed_pair d eq release left right h j
  exact ⟨f,f',states,states',⟨snapshot,setter,some tr,tail⟩,⟨one.1,t,w,first,one⟩,two.1,z,v,second,two⟩

end Discv5.RecordChange.X86_64
