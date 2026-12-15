import ImportedProofs.Discv5OnAddNode.X86_64Public

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}

private theorem resume_front (a : Front e ba ea u) {tr : List Observation} {last : Cpu}
    (path : a.decoder.Completed tr last)
    (done : SerialResult (deployment l s mode).scope a.decoder.cpu last a.decoder.wire tr) :
    Nonempty (Front e ba tr last) := by
  have site : DecodeSite l s a.decoder.cpu := by rw [a.cpuAt]; exact a.decodeSite
  have resumed := decoder_resume site e.valid e.header a.small a.wire path done
  exact ⟨⟨a.a,a.b,a.start,a.setup,a.activation,a.small,a.before,a.copySite,a.copyEntry,a.copied,
    a.copyCount,a.next,a.decodeSite,a.decoder,a.cpuAt,a.offset,a.wire,a.authorities,
    path,by rw [← a.cpuAt,← a.wire]; exact done,resumed⟩⟩

theorem PairedTrace.same {ha hb : History} (paired : PairedTrace e f ha hb)
    (decoded : ha.decoder = hb.decoder) : ha = hb := by
  cases paired with
  | oversized => rfl
  | rejected | routed =>
    simp only [History.decoder,Option.some.injEq] at decoded
    cases decoded
    rfl

/-- Replay both decoders with a common observation tree and use their own
    returned machines to finish both native wrappers. -/
theorem common_history (same : SameInput e f) :
    ∃ history left right, Complete e history left ∧ Complete f history right ∧
      history.wrapper l s = history.wrapper l t := by
  rcases lt_or_ge 300 l.wire.size with large | small
  · obtain ⟨ha,x,first⟩ := complete e
    obtain ⟨hb,y,second⟩ := complete f
    have big {v : Cpu} {g : Entry l v mode} {h : History} {z : Cpu}
        (run : Run g h z) : h = .oversized := by
      cases run with
      | oversized => rfl
      | rejected a | routed a => exact False.elim ((Nat.not_lt.mpr a.small) large)
    cases big first.run
    cases big second.run
    exact ⟨_,x,y,first,second,wrapper_trace e f same.pc _⟩
  obtain ⟨_,_,_,⟨a⟩⟩ := front e small
  obtain ⟨_,_,_,⟨b⟩⟩ := front f small
  obtain ⟨tr,_,_,path,done,path',done'⟩ :=
    decoder_trace a b same.regs same.pc same.caller same.point same.verify
  obtain ⟨left⟩ := resume_front a path done
  obtain ⟨right⟩ := resume_front b path' done'
  obtain ⟨ha,x,one,hx⟩ := finish_front left
  obtain ⟨hb,y,two,hy⟩ := finish_front right
  have comparison := pair_runs same one.run two.run
  have eq := comparison.same (hx.trans hy.symm)
  subst hb
  exact ⟨ha,x,y,one,two,wrapper_trace e f same.pc _⟩



end Discv5.OnAddNode.X86_64
