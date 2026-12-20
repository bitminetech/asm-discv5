import ImportedProofs.Secp256k1Sign.RecordChangeOutgoingARM64

import ImportedProofs.Secp256k1Sign.RecordChangeCompleteARM64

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

def untouched (v : State) (q : Address) :=
  ¬LocalWrite v q ∧ ¬(actionBytes v).Contains q ∧ ¬(usedWord v).Contains q

structure OutputAssets (s : State)
    (live keep stack : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  context : Change.Context live (s.readReg64 .x0) buffer
  header : Change.Header s.mem.read64 (s.readReg64 .x0) (rootPtr s) buffer capacity used
  room : 328 ≤ capacity - 24 - used
  held : ∀ q, live q → keep q
  saved : ∀ q, stack q → keep q
  access : Address → Prop
  stackRead : covers access (s.sp - 96) 96
  reserve : ∀ u, PublishSite s u live buffer capacity used →
    (u.mem.read64 (rootPtr s + 184)).toNat ≤ 300 →
    AccessFrame access s.mem u.mem →
    EmitAccess actual u ∧
    (∀ i < 2096, untouched u (stateAddress u + BitVec.ofNat 64 i)) ∧
    ∀ q, stack q → untouched u q

theorem AtBuild.issue {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (assets : OutputAssets s live keep stack buffer actual capacity used)
    (regions : ∀ q, assets.access q → reborrow a q)
    (ok : route x req a.key = .published) (val : key.val = ofBytesBE a.key.toList) :
    let u := publishCall y
    ∃ pub : Publication actual u, Issued actual s u x req a.key key buffer used pub ∧
      Retained stack t.mem.read8 u.mem.read8 ∧
      AccessFrame assets.access s.mem u.mem ∧
      ∀ q, stack q → untouched u q := by
  obtain ⟨ready,site,rights,kept⟩ := h.output run ok assets.context assets.header assets.held
  have frame : AccessFrame assets.access s.mem (publishCall y).mem :=
    ⟨fun q hq => rights.perm q (regions q hq),
      fun p k span => rights.read p k (fun j hj => regions _ (span j hj))⟩
  obtain ⟨bs,_,yes,small,same,_⟩ := ready.resume.2 rfl
  have encoded := cached yes same small
  have size : ((publishCall y).mem.read64 (rootPtr s + 184)).toNat ≤ 300 :=
    (congrArg BitVec.toNat encoded.word).trans_le (encoded.size.trans_le small)
  obtain ⟨access,sep,off⟩ := assets.reserve _ site size frame
  obtain ⟨pub,issued⟩ := ready.issue access h.prepared.ordered h.prepared.valid val assets.room sep
  exact ⟨pub,issued,kept.restrict assets.saved,frame,off⟩

end Discv5.RecordChange.ARM64
