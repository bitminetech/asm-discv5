import ImportedProofs.Secp256k1Sign.StepGeometryARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {root actions : Word} {buf : OnDatagram.Buffers} {u : State}

inductive ResumeData (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State) :
    Option Command → State → ReadRows → Prop where
  | skip : ResumeData l base buf s none s []
  | called {c v} (run : Called l base buf s c v)
      (back : BackRun l base c v (loopHead base v)) :
      ResumeData l base buf s (some c) (loopHead base v)
        (cursorData [branch l (commandEdge c)] s ++ cursorData (backCode c) v)

theorem Selected.resume_data (h : Selected l base sp work t s node b p n e es)
    (run : EventReturn l base buf s (dispatch node b e) u) :
    ResumeData l base buf s (dispatch node b e) u (continueRows (base+560) s.pc) := by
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
    State → List (Option Command) → State → List ReadRows → Prop where
  | stop {s} (ran : Polled l base s (poll s)) :
      CycleData l base root work actions s [] (poll s) [cursorData loopCode s]
  | more {s t u cmd cmds rows tail}
      (one : Crossing l base root work actions s cmd t)
      (back : ResumeData l base (buffers root work actions (poll s)) (issueEvent (poll s)) cmd t rows)
      (rest : CycleData l base root work actions t cmds u tail) :
      CycleData l base root work actions s (cmd :: cmds) u
        ((cursorData loopCode s ++ (cursorData (dispatchOps (poll s)) (poll s) ++ rows)) :: tail)

theorem Tour.data (h : Tour l base sp root work actions node b s p n es t) :
    CycleData l base root work actions s (es.map (dispatch node b)) t
      ((tourSchedule base sp work (limit s) node b n es).map iterationRows) := by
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

end Discv5.Step.ARM64
