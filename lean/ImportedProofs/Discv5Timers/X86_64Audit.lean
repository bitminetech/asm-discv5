import ImportedProofs.Discv5Timers.X86_64Pins

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) : Op → Cpu → Event → Cpu → Prop where
  | body {s t op} (inside : internal op) (restore : op = .leave → t.mem = s.mem) :
      Audit auth c op s (.body (localTrace initial l.scratch.base l.state i op)) t
  | retire (r : Fin 32) {s u t ys}
      (fromOp : Pinned l i code initial (.retire r.val) s)
      (args : Args l i allocated s (.retire r.val))
      (called : u = request_endCall initial.rip s)
      (data : Readable l code b i allocated (byteView u.mem) (.retire r.val))
      (entry : RequestEnd.X86_64.Boundary auth (c.retire r u))
      (run : RequestEnd.X86_64.Execution (c.retire r u) ys t) :
      Audit auth c (.retire r.val) s (.retire (localTrace initial l.scratch.base l.state i (.retire r.val)) ys) t
  | ping (j : Nat) {s u t ys}
      (fromOp : Pinned l i code initial (.ping j) s)
      (args : Args l i allocated s (.ping j))
      (called : u = request_startCall initial.rip s)
      (data : Readable l code b i allocated (byteView u.mem) (.ping j))
      (entry : RequestStart.X86_64.Boundary auth (c.ping j u))
      (run : RequestStart.X86_64.Execution (c.ping j u) ys t) :
      Audit auth c (.ping j) s (.ping (localTrace initial l.scratch.base l.state i (.ping j)) ys) t
  | start {s u t ys}
      (fromOp : Pinned l i code initial .start s)
      (args : Args l i allocated s .start)
      (called : u = lookup_startCall initial.rip s)
      (data : Readable l code b i allocated (byteView u.mem) .start)
      (entry : LookupStart.X86_64.Boundary auth (c.start u))
      (run : LookupStart.X86_64.Execution (c.start u) ys t) :
      Audit auth c .start s (.start (localTrace initial l.scratch.base l.state i .start) ys) t
  | advance (k : Fin 4) {s u t ys}
      (fromOp : Pinned l i code initial (.advance k.val) s)
      (args : Args l i allocated s (.advance k.val))
      (called : u = lookup_advanceCall initial.rip s)
      (data : Readable l code b i allocated (byteView u.mem) (.advance k.val))
      (entry : LookupAdvance.X86_64.Boundary auth (c.advance k u))
      (run : LookupAdvance.X86_64.Execution (c.advance k u) ys t) :
      Audit auth c (.advance k.val) s (.advance (localTrace initial l.scratch.base l.state i (.advance k.val)) ys) t

def Pass (auth : MsgFinish.X86_64.Authority) (c : Driver l i b allocated code initial) (op : Op) (s : Cpu) (next : Option Op) :=
  Total (Step c) (Checked l code b i (fun v : Cpu => byteView v.mem) (Audit auth c)) op s (Inv l i allocated code initial next)

variable {auth : MsgFinish.X86_64.Authority} {next : Option Op}

theorem local_step (inside : internal op)
    (path : Replay initial.rip (continuation initial) s (localTrace initial l.scratch.base l.state i op) t)
    (restore : op = .leave → t.mem = s.mem)
    (effect : Effect l code b i op (byteView s.mem) (byteView t.mem))
    (done : Inv l i allocated code initial next t) :
    Pass auth c op s next := by
  refine Total.single (Step.body inside path rfl) ?_ ⟨.body inside restore,effect⟩ done
  exact fun _ _ => local_unique inside path rfl

theorem read_step (inside : internal op) (silent : op.action i = none)
    (path : Replay initial.rip (continuation initial) s (localTrace initial l.scratch.base l.state i op) t)
    (memory : t.mem = s.mem)
    (done : Inv l i allocated code initial next t) :
    Pass auth c op s next := by
  apply local_step inside path (fun _ => memory) _ done
  unfold Effect
  rw [silent,memory_eq memory]
  exact fun _ _ => rfl

def Canonical (initial : Cpu) := ∀ n : Site, canonical (sitePC initial.rip n) = true

end Discv5.Timers.X86_64
