import ImportedProofs.Discv5NodesRecord.X86_64FilterCost

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

structure Calls {l : Layout} (d : Descriptor l) (s : Cpu) (mode : LinkLayout) where
  e : FrontLoad d s mode
  g : AdmitLoad l s
  w : WriteLoad d s

/-- Only the length is needed on an oversized item. The remaining
    grants are used after the authenticated-record size guard. -/
structure ListGrant {l : Layout} (d : Descriptor l) (s : Cpu) (mode : LinkLayout) where
  short : canonical (sitePC s.rip 21) = true
  length : s.mem.readSize .q (l.item.base+16#64) = d.length
  load : d.wire.size ≤ 300 → Calls d s mode

structure Entry (l : Layout) (s : Cpu) (mode : LinkLayout) where
  valid : l.Valid
  header : HeaderEntry l s
  request : Request
  init : Initial l (reader s) request
  item : Option (Descriptor l)
  bytes : item = none → ∃ b, l.descriptor = .bytes b
  list : ∀ d, item = some d → ListGrant d s mode

inductive History (l : Layout) where
  | bytes
  | large (d : Descriptor l)
  | rejected (d : Descriptor l) (copied : List Copy.X86_64.Observation) (events : List Observation)
  | checked (d : Descriptor l) (copied : List Copy.X86_64.Observation) (events : List Observation)
      (r : ENRDecode.CheckedRecord) (history : FilterHistory)

/-- A returned call consists of the wrapper's machine steps interleaved
    with each linked child at its actual registers and memory. -/
inductive Run (e : Entry l s mode) : History l → Cpu → Prop where
  | bytes {t} (kind : e.item = none)
      (body : Replay s.rip (continuation s) s (prefixTrace l s ++ finishTrace s) t) : Run e .bytes t
  | large {d t} (kind : e.item = some d) (big : 300 < (total d.length).toNat)
      (body : Replay s.rip (continuation s) s (inspectTrace l s d.length ++ finishTrace s) t) : Run e (.large d) t
  | rejected {d bytes events u t} (kind : e.item = some d) (small : d.wire.size ≤ 300)
      (first : Front ((e.list d kind).load small).e bytes events u)
      (bad : u.regs.rax ≠ 0#64) (body : Replay s.rip (continuation s) u (selectTrace s.rip ++ finishTrace s) t) :
      Run e (.rejected d bytes events) t
  | checked {d bytes events u z t r history} (kind : e.item = some d) (small : d.wire.size ≤ 300)
      (first : Front ((e.list d kind).load small).e bytes events u)
      (branch : Replay s.rip (continuation s) u (selectTrace s.rip ++ endpointTrace l s.rip) z)
      (stable : Unchanged l (reader z) (reader s)) (endpoint : EndpointSite d s z r)
      (visit : let c := (e.list d kind).load small
        FilterRun r e.request c.g c.w z history t) :
      Run e (.checked d bytes events r history) t

theorem terminate (e : Entry l s mode) : ∃ history t, Run e history t := by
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
      rcases first.resumed.dispatch c.e c.g.exit c.g.endpointPC with
        ⟨z,r,branch,stable,endpoint⟩ | ⟨t,path,bad,_⟩
      · obtain ⟨history,t,visit⟩ := endpoint.filter_run c.e c.g c.w e.init stable
        exact ⟨_,t,.checked kind small first branch stable endpoint visit⟩
      · exact ⟨_,t,.rejected kind small first bad path⟩
    · have big : 300 < (total d.length).toNat := by
        rw [d.size e.valid]
        exact Nat.lt_of_not_ge small
      obtain ⟨t,path,_⟩ := short_large e.valid e.header item.short item.length big
      exact ⟨_,t,.large kind big path⟩

end Discv5.NodesRecord.X86_64
