import ImportedProofs.Discv5Timers.RISCV64Pins

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

inductive Audit (c : Driver p base l i b allocated code initial) : Op → Machine → Event → Machine → Prop where
  | body {s t op} (inside : internal op) (restore : op = .leave → t.mem = s.mem) :
      Audit c op s (.body (localTrace initial base l.scratch.base l.state i op)) t
  | retire (r : Fin 32) {s u t ys}
      (fromOp : Pinned p base l i code initial (.retire r.val) s)
      (args : Args l i allocated s (.retire r.val))
      (called : u = request_endCall s base l.scratch.base (request l r.val))
      (data : Readable l code b i allocated (ramView p u) (.retire r.val))
      (entry : RequestEnd.RISCV64.Boundary (c.retire r u))
      (run : RequestEnd.RISCV64.Execution (c.retire r u) ys t) :
      Audit c (.retire r.val) s (.retire (localTrace initial base l.scratch.base l.state i (.retire r.val)) ys) t
  | ping (j : Nat) {s u t ys}
      (fromOp : Pinned p base l i code initial (.ping j) s)
      (args : Args l i allocated s (.ping j))
      (called : u = request_startCall s base l.scratch.base (node l j))
      (data : Readable l code b i allocated (ramView p u) (.ping j))
      (entry : RequestStart.RISCV64.Boundary (c.ping j u))
      (run : RequestStart.RISCV64.Execution (c.ping j u) ys t) :
      Audit c (.ping j) s (.ping (localTrace initial base l.scratch.base l.state i (.ping j)) ys) t
  | start {s u t ys}
      (fromOp : Pinned p base l i code initial .start s)
      (args : Args l i allocated s .start)
      (called : u = lookup_startCall s base l.scratch.base l.state)
      (data : Readable l code b i allocated (ramView p u) .start)
      (entry : LookupStart.RISCV64.Boundary (c.start u))
      (run : LookupStart.RISCV64.Execution (c.start u) ys t) :
      Audit c .start s (.start (localTrace initial base l.scratch.base l.state i .start) ys) t
  | advance (k : Fin 4) {s u t ys}
      (fromOp : Pinned p base l i code initial (.advance k.val) s)
      (args : Args l i allocated s (.advance k.val))
      (called : u = lookup_advanceCall s base l.scratch.base (lookup l k.val))
      (data : Readable l code b i allocated (ramView p u) (.advance k.val))
      (entry : LookupAdvance.RISCV64.Boundary (c.advance k u))
      (run : LookupAdvance.RISCV64.Execution (c.advance k u) ys t) :
      Audit c (.advance k.val) s (.advance (localTrace initial base l.scratch.base l.state i (.advance k.val)) ys) t

def Pass (c : Driver p base l i b allocated code initial) (op : Op) (s : Machine) (next : Option Op) :=
  Total (Step c) (Checked l code b i (ramView p) (Audit c)) op s (Inv p base l i allocated code initial next)

variable {next : Option Op}

theorem local_step (inside : internal op)
    (path : BodyReplay base (link initial) s (localTrace initial base l.scratch.base l.state i op) t)
    (restore : op = .leave → t.mem = s.mem)
    (effect : Effect l code b i op (ramView p s) (ramView p t))
    (done : Inv p base l i allocated code initial next t) :
    Pass c op s next := by
  refine Total.single (Step.body inside path rfl) ?_ ⟨.body inside restore,effect⟩ done
  exact fun _ _ => local_unique inside path rfl

theorem read_step (inside : internal op) (silent : op.action i = none)
    (path : BodyReplay base (link initial) s (localTrace initial base l.scratch.base l.state i op) t)
    (memory : t.mem = s.mem)
    (done : Inv p base l i allocated code initial next t) :
    Pass c op s next := by
  apply local_step inside path (fun _ => memory) _ done
  unfold Effect
  rw [silent,memory_eq memory p]
  exact fun _ _ => rfl

def Guard (p : Placement) (base : Word) (initial s : Machine) :=
  ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)

end Discv5.Timers.RISCV64
