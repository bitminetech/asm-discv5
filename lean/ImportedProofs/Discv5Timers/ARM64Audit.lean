import ImportedProofs.Discv5Timers.ARM64Pins

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

inductive Audit (c : Driver l i b allocated code initial) : Op → State → Event → State → Prop where
  | body {s t op} (inside : internal op) (restore : op = .leave → t.mem = s.mem) :
      Audit c op s (.body (localTrace initial l.scratch.base l.state i op)) t
  | retire (r : Fin 32) {s u t ys}
      (fromOp : Pinned l i code initial (.retire r.val) s)
      (args : Args l i allocated s (.retire r.val))
      (called : u = request_endCall initial.pc s)
      (data : Readable l code b i allocated u.mem (.retire r.val))
      (entry : RequestEnd.ARM64.Boundary (c.retire r u))
      (run : RequestEnd.ARM64.Execution (c.retire r u) ys t) :
      Audit c (.retire r.val) s (.retire (localTrace initial l.scratch.base l.state i (.retire r.val)) ys) t
  | ping (j : Nat) {s u t ys}
      (fromOp : Pinned l i code initial (.ping j) s)
      (args : Args l i allocated s (.ping j))
      (called : u = request_startCall initial.pc s)
      (data : Readable l code b i allocated u.mem (.ping j))
      (entry : RequestStart.ARM64.Boundary (c.ping j u))
      (run : RequestStart.ARM64.Execution (c.ping j u) ys t) :
      Audit c (.ping j) s (.ping (localTrace initial l.scratch.base l.state i (.ping j)) ys) t
  | start {s u t ys}
      (fromOp : Pinned l i code initial .start s)
      (args : Args l i allocated s .start)
      (called : u = lookup_startCall initial.pc s)
      (data : Readable l code b i allocated u.mem .start)
      (entry : LookupStart.ARM64.Boundary (c.start u))
      (run : LookupStart.ARM64.Execution (c.start u) ys t) :
      Audit c .start s (.start (localTrace initial l.scratch.base l.state i .start) ys) t
  | advance (k : Fin 4) {s u t ys}
      (fromOp : Pinned l i code initial (.advance k.val) s)
      (args : Args l i allocated s (.advance k.val))
      (called : u = lookup_advanceCall initial.pc s)
      (data : Readable l code b i allocated u.mem (.advance k.val))
      (entry : LookupAdvance.ARM64.Boundary (c.advance k u))
      (run : LookupAdvance.ARM64.Execution (c.advance k u) ys t) :
      Audit c (.advance k.val) s (.advance (localTrace initial l.scratch.base l.state i (.advance k.val)) ys) t

def Pass (c : Driver l i b allocated code initial) (op : Op) (s : State) (next : Option Op) :=
  Total (Step c) (Checked l code b i (fun v : State => v.mem) (Audit c)) op s (Inv l i allocated code initial next)

variable {next : Option Op}

theorem local_step (inside : internal op)
    (path : Replay initial.pc (continuation initial) s (localTrace initial l.scratch.base l.state i op) t)
    (restore : op = .leave → t.mem = s.mem)
    (effect : Effect l code b i op s.mem t.mem)
    (done : Inv l i allocated code initial next t) :
    Pass c op s next := by
  refine Total.single (Step.body inside path rfl) ?_ ⟨.body inside restore,effect⟩ done
  exact fun _ _ => local_unique inside path rfl

theorem read_step (inside : internal op) (silent : op.action i = none)
    (path : Replay initial.pc (continuation initial) s (localTrace initial l.scratch.base l.state i op) t)
    (memory : t.mem = s.mem)
    (done : Inv l i allocated code initial next t) :
    Pass c op s next := by
  apply local_step inside path (fun _ => memory) _ done
  unfold Effect
  rw [silent,memory_eq memory]
  exact fun _ _ => rfl


end Discv5.Timers.ARM64
