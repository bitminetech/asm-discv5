import ImportedProofs.Secp256k1Sign.RecordChangeOutgoingRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeCompleteRISCV64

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
    {a : NestedBuild l layout p (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.RISCV64 (privatePhysical outputPhysical stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

def untouched (b : Bucket.RISCV64.Placement) (v : RegisterMachine) (q : Address) :=
  ¬privatePhysical b v (b.physical q) ∧ ¬outputPhysical b v (b.physical q)

structure OutputAssets (layout : TranslatedMemory) (b : Bucket.RISCV64.Placement) (m : RegisterMachine) (s : CPU)
    (live keep stack : Address → Prop) (buffer : Address) (actual capacity used : Nat) : Prop where
  context : Change.Context live (s.reg 10) buffer
  header : Change.Header s.mem.read64 (s.reg 10) (rootPtr s) buffer capacity used
  room : 328 ≤ capacity - 24 - used
  held : ∀ q, live q → keep q
  saved : ∀ q, stack q → keep q
  physical : ∀ q, b.physical q = layout.backing q
  seen : ∀ q, live q → layout.observed q
  state : ∀ i < 2096, layout.observed (rootPtr s + BitVec.ofNat 64 i)
  count : covers layout.observed (buffer + 16) 8
  output : covers layout.observed (buffer + BitVec.ofNat 64 (24 + used)) 328
  reserve : ∀ u n, PublishSite s u live buffer capacity used →
    (u.mem.read64 (rootPtr s + 184)).toNat ≤ 300 →
    VirtualState layout n u → SystemRegistersAgree m n → RAMFrame b.ordinary m n →
    EmitAccess b actual n (s.pc + RecordChange.RISCV64.relative .emit) ∧
    (∀ i < 2096, untouched b n (stateAddress b n + BitVec.ofNat 64 i)) ∧
    ∀ q, stack q → untouched b n q

theorem AtBuild.issue {e : a.Environment} {tick y tr last}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y last tr)
    (assets : OutputAssets layout b m s live keep stack buffer actual capacity used)
    (view : VirtualState layout n (publishCall s.pc y))
    (sys : SystemRegistersAgree m n) (ram : RAMFrame b.ordinary m n)
    (ok : route x req a.key = .published) (val : key.val = ofBytesBE a.key.toList) :
    let u := publishCall s.pc y
    ∃ pub : Publication b (s.pc + RecordChange.RISCV64.relative .emit) actual n, Issued b (s.pc + RecordChange.RISCV64.relative .emit) actual s n x req a.key key buffer used pub ∧
      Retained stack t.mem.read8 u.mem.read8 ∧
      ∀ q, stack q → untouched b n q := by
  obtain ⟨ready,site,kept⟩ := h.output run ok assets.context assets.header assets.held
  obtain ⟨bs,_,yes,small,same,_⟩ := ready.resume.2 rfl
  have encoded := cached yes same small
  have size : ((publishCall s.pc y).mem.read64 (rootPtr s + 184)).toNat ≤ 300 :=
    (congrArg BitVec.toNat encoded.word).trans_le (encoded.size.trans_le small)
  obtain ⟨access,sep,off⟩ := assets.reserve _ n site size view sys ram
  obtain ⟨pub,issued⟩ := ready.issue rfl view assets.physical (by rw [ready.arg];exact assets.context)
    assets.seen assets.state access h.prepared.ordered h.prepared.valid val assets.room sep
  exact ⟨pub,issued,kept.restrict assets.saved,off⟩

end Discv5.RecordChange.RISCV64
