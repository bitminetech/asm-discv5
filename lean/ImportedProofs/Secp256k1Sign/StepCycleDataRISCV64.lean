import ImportedProofs.Secp256k1Sign.StepGeometryRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {root actions : Word} {buf : OnDatagram.Buffers} {u : CPU}

inductive ResumeData (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) :
    Option Command → CPU → ReadRows → Prop where
  | skip : ResumeData l base buf s none s []
  | called {c v} (run : Called l base buf s c v)
      (back : BackRun l base c v (loopHead base v)) :
      ResumeData l base buf s (some c) (loopHead base v)
        ([[]] ++ cursorData ((backCode c).map ordinary) v)

theorem Selected.resume_data (h : Selected l base sp work t s node b p n e es)
    (run : EventReturn l base buf s (dispatch node b e) u) :
    ResumeData l base buf s (dispatch node b e) u (continueRows (base+444) s.pc) := by
  cases eq : dispatch node b e with
  | none =>
    rw [eq] at run
    cases run
    rw [h.skip_rows eq]
    exact .skip
  | some c =>
    rw [eq] at run
    cases run with
    | @call _ v called back =>
      rw [h.continuation eq v]
      exact .called called back

inductive CycleData (l : LinkLayout) (base root work actions : Word) :
    CPU → List (Option Command) → CPU → List ReadRows → Prop where
  | stop {s} (ran : Polled l base s (poll s)) :
      CycleData l base root work actions s [] (poll s) [cursorData (loopCode.map ordinary) s]
  | more {s t u cmd cmds rows tail}
      (one : Crossing l base root work actions s cmd t)
      (back : ResumeData l base (buffers root work actions (poll s)) (issueEvent (poll s)) cmd t rows)
      (rest : CycleData l base root work actions t cmds u tail) :
      CycleData l base root work actions s (cmd :: cmds) u
        ((cursorData (loopCode.map ordinary) s ++ (cursorData (dispatchOps (poll s)) (poll s) ++ rows)) :: tail)

theorem Tour.data (h : Tour l base sp root work actions node b s p n es t) :
    CycleData l base root work actions s (es.map (dispatch node b)) t
      ((tourSchedule base sp work (s.reg 23) node b n es).map iterationRows) := by
  induction h with
  | stop before test _ last =>
    have log := CycleData.stop (root := root) (work := work) (actions := actions) test
    rw [← before.last_rows,before.watch last] at log
    simpa only [tourSchedule,List.map_nil,List.map_cons,if_true] using log
  | @more s p n t u e es before after fixed returned choice one _ ih =>
    rw [returned,fixed] at ih
    have log := CycleData.more one (choice.resume_data one.result) ih
    rw [← before.next_rows (t := issueEvent (poll s)) after,before.watch after,
      choice.watch after,fixed] at log
    simpa only [tourSchedule,List.map_cons,List.cons_ne_nil,if_false] using log

end Discv5.Step.RISCV64
