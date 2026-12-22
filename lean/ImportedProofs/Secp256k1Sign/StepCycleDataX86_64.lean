import ImportedProofs.Secp256k1Sign.StepGeometryX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {root actions : Word} {buf : OnDatagram.Buffers} {u : Cpu}

inductive ResumeData (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu) :
    Option Command → Cpu → ReadRows → Prop where
  | skip : ResumeData l A base buf s none s []
  | called {c v} (run : Called l A base buf s c v)
      (back : BackRun l A base c v (loopHead base v)) :
      ResumeData l A base buf s (some c) (loopHead base v)
        (cursorData [branch l (commandEdge c)] s ++ cursorData (backCode c) v)

theorem Selected.resume_data (h : Selected l A base sp work t s node b p n e es)
    (run : EventReturn l A base buf s (dispatch node b e) u) :
    ResumeData l A base buf s (dispatch node b e) u (continueRows sp (base+610) s.rip) := by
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

inductive CycleData (l : LinkLayout) (A : Crypto.Baseline.Authority) (base root work actions : Word) :
    Cpu → List (Option Command) → Cpu → List ReadRows → Prop where
  | stop {s} (ran : Polled l A base s (poll s)) :
      CycleData l A base root work actions s [] (poll s) [cursorData loopCode s]
  | more {s t u cmd cmds rows tail}
      (one : Crossing l A base root work actions s cmd t)
      (back : ResumeData l A base (buffers root work actions (poll s)) (issueEvent (poll s)) cmd t rows)
      (rest : CycleData l A base root work actions t cmds u tail) :
      CycleData l A base root work actions s (cmd :: cmds) u
        ((cursorData loopCode s ++ (cursorData (dispatchOps (poll s)) (poll s) ++ rows)) :: tail)

theorem Tour.data (h : Tour l A base sp root work actions node b s p n es t) :
    CycleData l A base root work actions s (es.map (dispatch node b)) t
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

end Discv5.Step.X86_64
