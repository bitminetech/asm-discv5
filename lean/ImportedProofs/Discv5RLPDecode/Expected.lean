import ImportedProofs.Discv5RLPDecode.Reference
import RlpProofs.Baseline

namespace Discv5.RLPDecode

open Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference
open EthLib.Serialization.Rlp (decode)

/-- Both discv5 callers initialize the output extent only. The ENR input can
use any admissible ByteList offset. The message input excludes the type byte
and has a newly written descriptor at the start of the 1304-byte allocation. -/
structure Invocation where
  site : Site
  encoded : Region
  items : Region
  offset : Nat
  bytes : ByteArray
  admitted : site.admits bytes
  capacity : items.bytes = site.itemsSize
  messageDescriptor : site = .message → encoded.bytes = 1304 ∧ offset = 24

def Invocation.call (i : Invocation) : Call :=
  .decode i.encoded i.items i.offset i.bytes

def Invocation.resultAt (i : Invocation) (mem : Memory) (status : Nat) : Prop :=
  match reference i.site i.bytes with
  | .error failure => status = failure.code ∧ status ≠ 0 ∧
      (∀ value, decode i.bytes ≠ .ok value)
  | .ok records => status = 0 ∧ ItemsAt mem i.items 24 records ∧
      WellFormed records i.bytes ∧ decode i.bytes = .ok (itemAt records i.bytes 0)

def Invocation.samePublic (i j : Invocation) : Prop :=
  i.site = j.site ∧ i.encoded = j.encoded ∧ i.items = j.items ∧
    i.offset = j.offset ∧ i.bytes = j.bytes

/-- The incoming region grants include padding. The decoder's admissible
reads exclude encoded padding and any pre-call contents of the record table
beyond its size. Failure invalidates the record table, while the input and
the output capacity remain available to the caller. -/
structure Equal {S : Type} (target : Target S) : Prop where
  execution :
    ∀ i : Invocation, ∀ p a initial peer,
      Entry target .decode i.call p a initial →
      Preserves (p.footprint i.call) peer →
      ∃ final events,
        target.run p a peer (2048 * (1 + i.bytes.size)) initial = some (final, events) ∧
        target.returned p initial final ∧
        i.resultAt (target.memory final) (target.status final) ∧
        events.length ≤ 2048 * (1 + i.bytes.size) ∧
        SafeTrace i.call p a [] events ∧
        target.callsAndEffects .decode initial events ∧
        target.timing initial events ∧ target.disclosures i.call initial final events ∧
        (∀ addr, i.encoded.Contains addr → target.memory final addr = target.memory initial addr) ∧
        (∀ addr, p.code.Contains addr → target.memory final addr = target.memory initial addr)
  frame :
    ∀ i : Invocation, ∀ p a initial final events,
      Entry target .decode i.call p a initial →
      target.run p a (fun _ m => m) (2048 * (1 + i.bytes.size)) initial = some (final, events) →
      ∀ addr, ¬ p.stack.Contains addr → ¬ i.items.Contains addr →
        target.memory final addr = target.memory initial addr
  publicTrace :
    ∀ i j : Invocation, ∀ p a initial other peer peerOther final otherFinal events otherEvents,
      Entry target .decode i.call p a initial → Entry target .decode j.call p a other →
      i.samePublic j → Preserves (p.footprint i.call) peer → Preserves (p.footprint j.call) peerOther →
      target.run p a peer (2048 * (1 + i.bytes.size)) initial = some (final, events) →
      target.run p a peerOther (2048 * (1 + j.bytes.size)) other = some (otherFinal, otherEvents) →
      events = otherEvents ∧ target.status final = target.status otherFinal
  publicOutput :
    ∀ i j : Invocation, ∀ p a initial other peer peerOther final otherFinal events otherEvents,
      Entry target .decode i.call p a initial → Entry target .decode j.call p a other →
      i.samePublic j → Preserves (p.footprint i.call) peer → Preserves (p.footprint j.call) peerOther →
      target.run p a peer (2048 * (1 + i.bytes.size)) initial = some (final, events) →
      target.run p a peerOther (2048 * (1 + j.bytes.size)) other = some (otherFinal, otherEvents) →
      ∀ addr, i.items.Contains addr → target.memory initial addr = target.memory other addr →
        target.memory final addr = target.memory otherFinal addr

end Discv5.RLPDecode
