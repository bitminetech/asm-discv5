import ImportedProofs.Discv5NodesRecord.ARM64Staging
import ImportedProofs.Discv5NodesRecord.ARM64FilterCost

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

structure Calls {l : Layout} (d : Descriptor l) (s : State) (images : Binding) where
  e : FrontLoad d s images
  g : AdmitLoad l s
  w : WriteLoad d s

/-- Only the length is needed on an oversized item. The remaining
    grants are used after the authenticated-record size guard. -/
structure ListGrant {l : Layout} (d : Descriptor l) (s : State) (images : Binding) where
  readLength : s.mem.canRead (l.item.base+16#64) 8 = true
  length : s.mem.read64 (l.item.base+16#64) = d.length
  load : d.wire.size ≤ 300 → Calls d s images

structure Entry (l : Layout) (s : State) (images : Binding) where
  valid : l.Valid
  header : HeaderEntry l s
  request : Request
  init : Initial l (reader s) request
  item : Option (Descriptor l)
  bytes : item = none → ∃ b, l.descriptor = .bytes b
  list : ∀ d, item = some d → ListGrant d s images

inductive History (l : Layout) where
  | bytes
  | large (d : Descriptor l)
  | rejected (d : Descriptor l) (copied : List Copy.ARM64.Observation) (events : List InstructionObservation)
  | checked (d : Descriptor l) (copied : List Copy.ARM64.Observation) (events : List InstructionObservation)
      (r : ENRDecode.CheckedRecord) (history : FilterHistory)

/-- A returned call consists of the wrapper's machine steps interleaved
    with each linked child at its actual registers and memory. -/
inductive Run (e : Entry l s images) : History l → State → Prop where
  | bytes {t} (kind : e.item = none)
      (body : Replay s.pc (continuation s) s (prefixTrace l s ++ finishTrace s) t) : Run e .bytes t
  | large {d t} (kind : e.item = some d) (big : 300 < (total d.length).toNat)
      (body : Replay s.pc (continuation s) s (inspectTrace l s d.length ++ finishTrace s) t) : Run e (.large d) t
  | rejected {d bytes events u t} (kind : e.item = some d) (small : d.wire.size ≤ 300)
      (first : Front ((e.list d kind).load small).e bytes events u)
      (bad : u.readReg64 .x0 ≠ 0#64) (body : Replay s.pc (continuation s) u (selectTrace s.pc ++ finishTrace s) t) :
      Run e (.rejected d bytes events) t
  | checked {d bytes events u z t r history} (kind : e.item = some d) (small : d.wire.size ≤ 300)
      (first : Front ((e.list d kind).load small).e bytes events u)
      (branch : Replay s.pc (continuation s) u (selectTrace s.pc ++ endpointTrace s.pc) z)
      (stable : Unchanged l (reader z) (reader s)) (endpoint : EndpointSite d s z r)
      (visit : let c := (e.list d kind).load small
        FilterRun r e.request c.g c.w z history t) :
      Run e (.checked d bytes events r history) t

theorem terminate (e : Entry l s images) : ∃ history t, Run e history t := by
  cases kind : e.item with
  | none =>
    obtain ⟨b,bytes⟩ := e.bytes kind
    obtain ⟨t,path,_⟩ := short_bytes e.valid e.header bytes
    exact ⟨_,t,.bytes kind path⟩
  | some d =>
    let item := e.list d kind
    by_cases small : d.wire.size ≤ 300
    · let c := item.load small
      obtain ⟨bytes,events,u,⟨first⟩⟩ := front c.e small
      rcases first.resumed.dispatch c.e first.staged with
        ⟨z,r,branch,stable,endpoint⟩ | ⟨t,path,bad,_⟩
      · obtain ⟨history,t,visit⟩ := endpoint.filter_run c.e c.g c.w e.init stable
        exact ⟨_,t,.checked kind small first branch stable endpoint visit⟩
      · exact ⟨_,t,.rejected kind small first bad path⟩
    · have big : 300 < (total d.length).toNat := by
        rw [d.size e.valid]
        exact Nat.lt_of_not_ge small
      obtain ⟨t,path,_⟩ := short_large e.valid e.header item.readLength item.length big
      exact ⟨_,t,.large kind big path⟩

end Discv5.NodesRecord.ARM64
