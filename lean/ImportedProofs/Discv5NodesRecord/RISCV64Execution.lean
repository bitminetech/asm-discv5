import ImportedProofs.Discv5NodesRecord.RISCV64FilterCost

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

structure Calls {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  e : FrontLoad d p base s linked
  g : AdmitLoad l p base s
  w : WriteLoad d p base s

/-- Only the length is needed on an oversized item. The remaining
    grants are used after the authenticated-record size guard. -/
structure ListGrant {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length
  load : d.wire.size ≤ 300 → Calls d p base s linked

structure Entry (l : Layout) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  valid : l.Valid
  header : HeaderEntry l p s base
  separate : ∀ a b, FixedByte l a → (stack s).Contains b → p.physical a ≠ p.physical b
  request : Request
  init : Initial l (reader p s) request
  item : Option (Descriptor l)
  bytes : item = none → ∃ b, l.descriptor = .bytes b
  list : ∀ d, item = some d → ListGrant d p base s linked

inductive History (l : Layout) where
  | bytes
  | large (d : Descriptor l)
  | rejected (d : Descriptor l) (copied : List Copy.RISCV64.Access) (events : Trace)
  | checked (d : Descriptor l) (copied : List Copy.RISCV64.Access) (events : Trace)
      (r : ENRDecode.CheckedRecord) (history : FilterHistory)

/-- A returned call consists of the wrapper's machine steps interleaved
    with each linked child at its actual registers and memory. -/
inductive Run (e : Entry l p base s linked) : History l → Machine → Prop where
  | bytes {t} (kind : e.item = none)
      (body : BodyReplay base (link s) s (prefixTrace l s base ++ exitTrace s base) t) : Run e .bytes t
  | large {d t} (kind : e.item = some d) (big : 300 < (total d.length).toNat)
      (body : BodyReplay base (link s) s (inspectTrace l s base d.length ++ exitTrace s base) t) : Run e (.large d) t
  | rejected {d bytes events u t} (kind : e.item = some d) (small : d.wire.size ≤ 300)
      (first : Front ((e.list d kind).load small).e bytes events u)
      (bad : ∃ status, u.regs.get? .x10 = some status ∧ status ≠ 0#64) (body : BodyReplay base (link s) u (selectTrace base ++ exitTrace s base) t) :
      Run e (.rejected d bytes events) t
  | checked {d bytes events u z t r history} (kind : e.item = some d) (small : d.wire.size ≤ 300)
      (first : Front ((e.list d kind).load small).e bytes events u)
      (branch : BodyReplay base (link s) u (selectTrace base ++ endpointTrace base) z)
      (stable : Unchanged l (reader p z) (reader p s)) (endpoint : EndpointSite d p base s z r)
      (visit : let c := (e.list d kind).load small
        FilterRun r e.request c.g c.w z history t) :
      Run e (.checked d bytes events r history) t

theorem terminate (e : Entry l p base s linked) : ∃ history t, Run e history t := by
  cases kind : e.item with
  | none =>
    obtain ⟨b,bytes⟩ := e.bytes kind
    obtain ⟨t,path,_⟩ := short_bytes e.valid e.header e.separate bytes
    exact ⟨_,t,.bytes kind path⟩
  | some d =>
    let item := e.list d kind
    by_cases small : d.wire.size ≤ 300
    · let c := item.load small
      obtain ⟨bytes,events,u,⟨first⟩⟩ := front c.e small
      rcases first.resumed.dispatch c.e c.g.distinct c.g.separate c.g.aligned with
        ⟨z,r,branch,stable,endpoint⟩ | ⟨t,path,bad,_⟩
      · obtain ⟨history,t,visit⟩ := endpoint.filter_run c.e c.g c.w e.init stable
        exact ⟨_,t,.checked kind small first branch stable endpoint visit⟩
      · exact ⟨_,t,.rejected kind small first bad path⟩
    · have big : 300 < (total d.length).toNat := by
        rw [d.size e.valid]
        exact Nat.lt_of_not_ge small
      obtain ⟨t,path,_⟩ := short_large e.valid e.header e.separate item.length big
      exact ⟨_,t,.large kind big path⟩

end Discv5.NodesRecord.RISCV64
