import ImportedProofs.Secp256k1Sign.RecordChangeProvisionX86_64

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

structure Ticket (l : LinkLayout) (base : Address) (c : Copy.X86_64.Grants) (g : EmitRecord.X86_64.Grants)
    (s : Cpu)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  provision : Provision l base c g s live keep buffer actual capacity used
  op : Opening c s x req sk live
  fallback : Recovery.Fallback c s live keep
  val : key.val = ofBytesBE sk.toList
  environment : ∀ a : NestedBuild l base (Change.next x req.writes), a.scope = provision.scope → a.Environment
  tick : Nat

variable {other : Vector UInt8 32} {k : Copy.X86_64.Grants}
    {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}
    {d : Ticket l base k g u x req other alt more also buffer actual capacity used}

def SignedCompletion (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (t w f : Cpu) (snapshot : List Observation) (states : Journey Cpu) (tr : Report)
    (tail : TailTrace) : Prop :=
  Receipt s f states x req sk key buffer capacity used ∧
  ∃ (a : NestedBuild l base (Change.next x req.writes)) (sc : a.scope = p.provision.scope)
      (r : ReturnResources g s t x req a key live keep buffer actual capacity used), ∃ y xs,
    a.key = sk ∧ r.snapshot = snapshot ∧ AtBuild s t w x req a live keep ∧
    SignedRun s w x req a capacity used (p.environment a sc) p.tick y tr xs ∧
    Installed p.provision.exec s.rip (execute RecordBuild.X86_64.leave y) ∧
    LastCall (w := w) r y f states tail

theorem Ticket.signed_pair {snapshot}
    (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (d : Ticket l base k g u x req other alt more also buffer actual capacity used)
    (eq : SameCall s u) (release : Release x req sk other)
    (left : Saved s t snapshot) (right : Saved u z snapshot)
    (h : PreparedCall s t w x req sk live keep)
    (j : PreparedCall u z v x req other more also) :
    ∃ f f' states states' tr tail,
      SignedCompletion p t w f snapshot states tr tail ∧
      SignedCompletion d z v f' snapshot states' tr tail := by
  obtain ⟨a,secret,sc,first,r,rfl⟩ := p.provision.resources p.op p.fallback left p.val h
  obtain ⟨b,secondKey,sc',second,r',saved⟩ := d.provision.resources d.op d.fallback right d.val j
  have publicRelease : Release x req a.key b.key := by rw [secret,secondKey];exact release
  obtain ⟨_,y,y',tr,xs,ys,one,two⟩ := first.pair second eq
    (p.environment a sc) (d.environment b sc') p.tick d.tick p.provision.assets.room publicRelease
  obtain ⟨f,f',states,states',tail,result,result'⟩ :=
    first.settle_pair second one two r r' eq publicRelease
  have receipt := result.2
  have receipt' := result'.2
  rw [secret] at receipt
  rw [secondKey] at receipt'
  exact ⟨f,f',states,states',tr,tail,⟨receipt,a,sc,r,y,xs,secret,rfl,first,one,
    first.installed one p.provision.installed p.provision.text,result.1⟩,
    ⟨receipt',b,sc',r',y',ys,secondKey,saved,second,two,
    second.installed two d.provision.installed d.provision.text,result'.1⟩⟩

end Discv5.RecordChange.X86_64
