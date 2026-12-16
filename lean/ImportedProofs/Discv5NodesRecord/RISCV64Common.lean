import ImportedProofs.Discv5NodesRecord.RISCV64Wrapper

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


variable {e : Entry l p base s linked} {f : Entry l p base t linked} {w : Machine}

private theorem resume_front {ca : FrontLoad d p base s linked} {ba : List Copy.RISCV64.Access} {ea : Trace}
    (a : Front ca ba ea u) {tr : Trace} {last : Machine} {cpu : CPU}
    (bound : tr.steps ≤ decoderBound linked)
    (path : a.lane.Scheduled 0 tr last cpu) (done : Finished a.lane last cpu) :
    Nonempty (Front ca ba tr last) := by
  obtain ⟨entry⟩ := a.decodeEntry
  have site : DecodeSite d p base s a.lane.start := by rw [a.cpuAt]; exact a.decodeSite
  have resumed := decoder_resume site ca.valid a.small ca.decoder entry a.ram a.mapping path done
  exact ⟨⟨a.a,a.b,a.start,a.activation,a.small,a.before,a.copySite,a.copyEntry,a.copied,
    a.copyCount,a.next,a.decodeSite,a.lane,cpu,a.cpuAt,a.decodeEntry,a.zeroSlot,a.ram,a.idle,
    a.mapping,path,done,bound,resumed⟩⟩

def History.decoder : History l → Option Trace
  | .bytes | .large _ => none
  | .rejected _ _ events | .checked _ _ events _ _ => some events

theorem PairedTrace.same {ha hb : History l} (pair : PairedTrace e f ha hb)
    (common : ha.decoder = hb.decoder) : ha = hb := by
  cases pair with
  | bytes | large => rfl
  | rejected | checked =>
    simp only [History.decoder,Option.some.injEq] at common
    cases common
    rfl

private theorem finish_front {kind : e.item = some d} {small : d.wire.size ≤ 300}
    {bs : List Copy.RISCV64.Access} {events : Trace}
    (first : Front ((e.list d kind).load small).e bs events u) :
    ∃ h t, Run e h t ∧ h.decoder = some events := by
  let c := (e.list d kind).load small
  rcases first.resumed.dispatch c.e c.g.distinct c.g.separate c.g.aligned with
    ⟨z,r,branch,stable,endpoint⟩ | ⟨t,path,bad,_⟩
  · obtain ⟨history,t,visit⟩ := endpoint.filter_run c.e c.g c.w e.init stable
    exact ⟨_,t,.checked kind small first branch stable endpoint visit,rfl⟩
  · exact ⟨_,t,.rejected kind small first bad path,rfl⟩

private theorem finish_pair (same : SameInput e f)
    {ka : e.item = some d} {kb : f.item = some d} {small : d.wire.size ≤ 300}
    {bs : List Copy.RISCV64.Access} {ea eb : Trace}
    (a : Front ((e.list d ka).load small).e bs ea u) (b : Front ((f.list d kb).load small).e bs eb w)
    (paired : PairedCall a b) :
    ∃ history left right, Run e history left ∧ Run f history right ∧
      Complete e history left ∧ Complete f history right ∧
      History.wrapper s base e.request history = History.wrapper t base f.request history := by
  obtain ⟨tr,_,_,_,_,bound,path,done,path',done'⟩ := paired
  obtain ⟨left⟩ := resume_front a bound path done
  obtain ⟨right⟩ := resume_front b bound path' done'
  obtain ⟨ha,x,one,hx⟩ := finish_front left
  obtain ⟨hb,y,two,hy⟩ := finish_front right
  have pair := pair_runs same one two
  cases pair.same (hx.trans hy.symm)
  exact ⟨_,x,y,one,two,one.correct,two.correct,pair.wrapper same⟩

/-- A shared history includes every nested observation and the actual
    bounded executions from both input machines. -/
theorem common_history (same : SameInput e f) :
    ∃ history left right, Run e history left ∧ Run f history right ∧
      Complete e history left ∧ Complete f history right ∧
      History.wrapper s base e.request history = History.wrapper t base f.request history := by
  obtain ⟨ha,x,one⟩ := terminate e
  obtain ⟨hb,y,two⟩ := terminate f
  have pair := pair_runs same one two
  have wrapper := pair.wrapper same
  cases pair with
  | bytes | large => exact ⟨_,x,y,one,two,one.correct,two.correct,wrapper⟩
  | rejected _ _ _ a b paired | checked _ _ _ a b paired =>
    exact finish_pair same a b paired

end Discv5.NodesRecord.RISCV64
