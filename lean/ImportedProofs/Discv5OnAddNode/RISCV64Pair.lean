import ImportedProofs.Discv5OnAddNode.RISCV64Public

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : Entry l p base s linked} {f : Entry l p base t linked}
    {ba bb : List Copy.RISCV64.Access} {ea eb : Trace} {u w : Machine}

private theorem resume_front (a : Front e ba ea u) {tr : Trace} {last : Machine} {cpu : CPU}
    (bound : tr.steps ≤ decoderBound linked)
    (path : a.lane.Scheduled 0 tr last cpu) (done : Finished a.lane last cpu) :
    Nonempty (Front e ba tr last) := by
  obtain ⟨entry⟩ := a.decodeEntry
  have site : DecodeSite l p base s a.lane.start := by rw [a.cpuAt]; exact a.decodeSite
  have resumed := decoder_resume site e.valid a.small e.decoder entry a.ram a.mapping path done
  exact ⟨⟨a.a,a.b,a.start,a.setup,a.activation,a.small,a.before,a.copySite,a.copyEntry,a.copied,
    a.copyCount,a.next,a.decodeSite,a.lane,cpu,a.cpuAt,a.decodeEntry,a.zeroSlot,a.ram,a.idle,
    a.mapping,path,done,bound,resumed⟩⟩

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
      history.wrapper l s base = history.wrapper l t base := by
  rcases lt_or_ge 300 l.wire.size with large | small
  · obtain ⟨ha,x,first⟩ := complete e
    obtain ⟨hb,y,second⟩ := complete f
    have big {v : Machine} {g : Entry l p base v linked} {h : History} {z : Machine}
        (run : Run g h z) : h = .oversized := by
      cases run with
      | oversized => rfl
      | rejected a | routed a => exact False.elim ((Nat.not_lt.mpr a.small) large)
    cases big first.run
    cases big second.run
    exact ⟨_,x,y,first,second,wrapper_trace e f _⟩
  obtain ⟨_,_,_,⟨a⟩⟩ := front e small
  obtain ⟨_,_,_,⟨b⟩⟩ := front f small
  obtain ⟨tr,_,_,_,_,bound,path,done,path',done'⟩ := decoder_trace a b same.regs
  obtain ⟨left⟩ := resume_front a bound path done
  obtain ⟨right⟩ := resume_front b bound path' done'
  obtain ⟨ha,x,one,hx⟩ := finish_front left
  obtain ⟨hb,y,two,hy⟩ := finish_front right
  have comparison := pair_runs same one.run two.run
  have eq := comparison.same (hx.trans hy.symm)
  subst hb
  exact ⟨ha,x,y,one,two,wrapper_trace e f _⟩

end Discv5.OnAddNode.RISCV64
