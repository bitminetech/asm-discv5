import ImportedProofs.Secp256k1Sign.RecordChangeOutgoingX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeCompleteX86_64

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

def untouched (v : Cpu) (q : Address) :=
  ¬LocalWrite v q ∧ ¬(actionBytes v).Contains q ∧ ¬(usedWord v).Contains q

structure OutputAssets (g : EmitRecord.X86_64.Grants) (s : Cpu)
    (live keep stack : Address → Prop) (buffer : Address) (actual capacity used : Nat) : Prop where
  context : Change.Context live (s.regs.rdi) buffer
  header : Change.Header (byteView s.mem).read64 (s.regs.rdi) (rootPtr s) buffer capacity used
  room : 328 ≤ capacity - 24 - used
  held : ∀ q, live q → keep q
  saved : ∀ q, stack q → keep q
  target : canonical (s.rip - BitVec.ofNat 64 (distance .emit)) = true
  failPC : canonical (s.rip + 128) = true
  back : canonical (s.rip + 152) = true
  apart : ∀ i < 2096, 8 ≤ (rootPtr s + BitVec.ofNat 64 i - (s.regs.rsp - 56 - 8)).toNat
  push : ∀ q, keep q → 8 ≤ (q - (s.regs.rsp - 56 - 8)).toNat
  reserve : ∀ u, PublishSite s u live buffer capacity used →
    ((byteView u.mem).read64 (rootPtr s + 184)).toNat ≤ 300 →
    EmitAccess g actual u ∧
    (∀ i < 2096, untouched u (stateAddress u + BitVec.ofNat 64 i)) ∧
    ∀ q, stack q → untouched u q

theorem AtBuild.issue {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (assets : OutputAssets g s live keep stack buffer actual capacity used)
    (ok : route x req a.key = .published) (val : key.val = ofBytesBE a.key.toList) :
    let u := publishCall y
    ∃ pub : Publication g actual u, Issued g actual s u x req a.key key buffer used pub ∧
      Retained stack t.mem.read u.mem.read ∧
      ∀ q, stack q → untouched u q := by
  obtain ⟨ready,site,kept⟩ := h.output run ok assets.context assets.header assets.held
    assets.target assets.failPC assets.apart assets.push
  obtain ⟨bs,_,yes,small,same,_⟩ := ready.resume.2 rfl
  have encoded := cached yes same small
  have size : ((byteView (publishCall y).mem).read64 (rootPtr s + 184)).toNat ≤ 300 :=
    (congrArg BitVec.toNat encoded.word).trans_le (encoded.size.trans_le small)
  obtain ⟨access,sep,off⟩ := assets.reserve _ site size
  obtain ⟨pub,issued⟩ := ready.issue access h.prepared.ordered h.prepared.valid val assets.room sep
  exact ⟨pub,issued,kept.restrict assets.saved,off⟩

end Discv5.RecordChange.X86_64
