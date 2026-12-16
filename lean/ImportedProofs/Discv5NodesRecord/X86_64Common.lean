import ImportedProofs.Discv5NodesRecord.X86_64Wrapper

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


variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

private theorem resume_front {ca : FrontLoad d s mode} {ba : List Copy.X86_64.Observation} {ea : List Observation}
    (a : Front ca ba ea u) {tr : List Observation} {last : Cpu}
    (path : a.decoder.Completed tr last)
    (done : SerialResult (deployment l s mode).scope a.decoder.cpu last a.decoder.wire tr) :
    Nonempty (Front ca ba tr last) := by
  have site : DecodeSite d s a.decoder.cpu := by rw [a.cpuAt]; exact a.decodeSite
  have resumed := decoder_resume site ca.valid ca.header a.small a.wire path done
  exact ⟨⟨a.a,a.b,a.start,a.activation,a.small,a.before,a.copySite,a.copyEntry,a.copied,
    a.copyCount,a.next,a.decodeSite,a.decoder,a.cpuAt,a.offset,a.wire,a.authorities,
    path,by rw [← a.cpuAt,← a.wire]; exact done,resumed⟩⟩

def History.decoder : History l → Option (List Observation)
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
    {bs : List Copy.X86_64.Observation} {events : List Observation}
    (first : Front ((e.list d kind).load small).e bs events u) :
    ∃ h t, Run e h t ∧ h.decoder = some events := by
  let c := (e.list d kind).load small
  rcases first.resumed.dispatch c.e c.g.exit c.g.endpointPC with
    ⟨z,r,branch,stable,endpoint⟩ | ⟨t,path,bad,_⟩
  · obtain ⟨history,t,visit⟩ := endpoint.filter_run c.e c.g c.w e.init stable
    exact ⟨_,t,.checked kind small first branch stable endpoint visit,rfl⟩
  · exact ⟨_,t,.rejected kind small first bad path,rfl⟩

private theorem finish_pair (same : SameInput e f)
    {ka : e.item = some d} {kb : f.item = some d} {small : d.wire.size ≤ 300}
    {bs : List Copy.X86_64.Observation} {ea eb : List Observation}
    (a : Front ((e.list d ka).load small).e bs ea u) (b : Front ((f.list d kb).load small).e bs eb w)
    (paired : PairedCall a b) :
    ∃ history left right, Run e history left ∧ Run f history right ∧
      Complete e history left ∧ Complete f history right ∧
      History.wrapper s e.request history = History.wrapper t f.request history := by
  obtain ⟨tr,_,_,path,done,path',done'⟩ := paired
  obtain ⟨left⟩ := resume_front a path done
  obtain ⟨right⟩ := resume_front b path' done'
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
      History.wrapper s e.request history = History.wrapper t f.request history := by
  obtain ⟨ha,x,one⟩ := terminate e
  obtain ⟨hb,y,two⟩ := terminate f
  have pair := pair_runs same one two
  have wrapper := pair.wrapper same
  cases pair with
  | bytes | large => exact ⟨_,x,y,one,two,one.correct,two.correct,wrapper⟩
  | rejected _ _ _ a b paired | checked _ _ _ a b paired =>
    exact finish_pair same a b paired

end Discv5.NodesRecord.X86_64
