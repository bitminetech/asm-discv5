import ImportedProofs.Discv5NodesSend.X86_64Safe

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {u w v : Cpu} {k : Nat} {rec : Record} {d : Round}

theorem private_state {q : Address} (hit : l.stateArea.Contains q) : privateByte l q :=
  .inr (.inr (.inr (.inl hit)))

namespace RecordArgs
variable (h : RecordArgs l rec s) {q : Address}
include h

theorem context_inside (g : Space l i r code)
    (hit : (Discv5.Requirements.ResultRecord.X86_64.contextExtent s).Contains q) : privateByte l q := by
  apply private_scratch
  rw [Discv5.Requirements.ResultRecord.X86_64.contextExtent,h.work] at hit
  have room := g.inner.valid.room
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.scratch.base.toNat + 16 := hit.2
  omega

theorem state_inside (hit : (Discv5.Requirements.ResultRecord.X86_64.stateExtent s).Contains q) : privateByte l q := by
  apply private_state
  rw [Discv5.Requirements.ResultRecord.X86_64.stateExtent,h.state] at hit
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.state.toNat + 492 := hit.2
  change q.toNat < l.state.toNat + 245392
  omega

theorem slot_inside (nz : Discv5.Model.ResultRecord.X86_64.selected s ≠ 0#64)
    (hit : (Discv5.Requirements.ResultRecord.X86_64.slotExtent s).Contains q) : privateByte l q := by
  rw [Discv5.Requirements.ResultRecord.X86_64.slotExtent,h.selector] at hit
  rw [h.selector] at nz
  exact private_state ((h.lease.slot nz).2 _ hit)

end RecordArgs

def RecordSafe (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Address → Prop) (s : Cpu)
    (xs : List Discv5.Model.ResultRecord.X86_64.Observation) : Prop :=
  (∀ read ∈ xs.filterMap Prod.snd, Discv5.Requirements.ResultRecord.X86_64.ReadAllowed (recordAuthority auth) s read ∧
    match read with
      | .input q n => ∀ j < n, privateByte l (q + BitVec.ofNat 64 j)
      | .returnWord q => ∀ j < 8, privateByte l (q + BitVec.ofNat 64 j)) ∧
  ∀ ev ∈ xs, ∃ site : Fin 9, ev.1 = Discv5.Model.ResultRecord.X86_64.sitePC s.rip site ∧
      ∀ i < (Discv5.Model.ResultRecord.X86_64.instructionAt site).len, code (ev.1 + BitVec.ofNat 64 i) ∧
        auth.executable (ev.1 + BitVec.ofNat 64 i) ∧ canonical (ev.1 + BitVec.ofNat 64 i) = true

theorem safe_record (h : Entry auth r c initial) (path : CopiedAt auth l r initial k rec d s u w)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    RecordSafe auth l code (recordCall initial.rip (picked initial.rip rec.selector s)) d.record := by
  have text := h.recordText _ _ _ path.selected fit item
  have args := path.recordArgs
  have o := h.env.origin
  obtain ⟨reads,fetch,_⟩ := (links.record.memorySafety (recordAuthority auth) (recordCall initial.rip (picked initial.rip rec.selector s)) path.recordEntry).2 _ _ path.recordRun
  constructor
  · intro read hit
    have ok := reads read hit
    refine ⟨ok,?_⟩
    cases read with
    | input q n =>
      intro j hj
      have loc := ok.2.2
      split at loc
      · exact loc.elim (fun t => args.context_inside o.space (t j hj)) (fun t => args.state_inside (t j hj))
      · exact args.slot_inside (by assumption) (loc j hj)
    | returnWord q =>
      intro j hj
      have loc := ok.2.1 j hj
      rw [Discv5.Requirements.ResultRecord.X86_64.stackExtent,Discv5.Model.ResultRecord.X86_64.stack,args.sp] at loc
      exact private_stack (.inl (return_in o.space o.arch loc))
  · intro ev hit
    obtain ⟨j,pc,grant⟩ := fetch ev hit
    exact ⟨j,pc,fun n hn => ⟨text _ (grant n hn).1,(grant n hn).2⟩⟩

end Discv5.NodesSend.X86_64
