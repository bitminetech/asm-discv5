import ImportedProofs.Discv5OnAddNode.ARM64Front

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Each constructor retains the linked calls' actual observations. The
    surrounding native segments are determined by the instruction sites. -/
inductive History where
  | oversized
  | rejected (bytes : List Copy.ARM64.Observation) (events : List InstructionObservation)
  | routed (bytes : List Copy.ARM64.Observation) (events : List InstructionObservation) (nodes : List NodeAdd.ARM64.Event)

def History.wrapper (l : Layout) (s : State) : History → List Access
  | .oversized => prefixTrace l s ++ finishTrace s
  | .rejected _ _ => (prefixTrace l s ++ prepareTrace l s.pc) ++ invokeTrace l s.pc ++
      (selectTrace s.pc ++ finishTrace s)
  | .routed _ _ _ => (prefixTrace l s ++ prepareTrace l s.pc) ++ invokeTrace l s.pc ++
      (selectTrace s.pc ++ nodeTrace s.pc) ++ finishTrace s

def History.nested : History → Nat
  | .oversized => 0
  | .rejected bytes events => bytes.length + events.length
  | .routed bytes events nodes => bytes.length + events.length + nodes.length

def History.steps (l : Layout) (s : State) (history : History) :=
  (history.wrapper l s).length + history.nested

def Returned (s t : State) : Prop :=
  t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
    NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s ∧
    ∀ a, t.mem.perm a = s.mem.perm a

def Preserved (l : Layout) (s t : State) : Prop :=
  ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.cells a = s.mem.cells a

def Confined (l : Layout) (s t : State) : Prop :=
  ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → ¬l.table.Contains a →
    ¬l.timer.Contains a → t.mem.cells a = s.mem.cells a

variable {l : Layout} {s : State} {images : Binding}

/-- Control flow and native observations. None of the constructors
    prescribes the final table decision or the caller's result. -/
inductive Run (e : Entry l s images) : History → State → Prop where
  | oversized {t} (large : 300 < l.wire.size) (body : Replay s.pc (continuation s) s (prefixTrace l s ++ finishTrace s) t) : Run e .oversized t
  | rejected {bytes events u t} (first : Front e bytes events u)
      (bad : ¬(u.readReg64 .x0 = 0#64)) (body : Replay s.pc (continuation s) u (selectTrace s.pc ++ finishTrace s) t) :
      Run e (.rejected bytes events) t
  | routed {bytes events u b r w nodes t} (first : Front e bytes events u)
      (zero : u.readReg64 .x0 = 0#64) (branch : Replay s.pc (continuation s) u (selectTrace s.pc ++ nodeTrace s.pc) b)
      (call : Admitted l s b r) (entry : NodeAdd.ARM64.Entry b r.record)
      (child : NodeAdd.ARM64.Completed b w nodes) (restore : Replay s.pc (continuation s) w (finishTrace s) t) :
      Run e (.routed bytes events nodes) t

/-- Both ignored cases keep every byte outside the private scratch and stack.
    A routed record must be the authenticated event, and its linked return
    must be the one whose memory survives the wrapper's return. -/
def Matches (e : Entry l s images) (history : History) (t : State) : Prop :=
  match history with
  | .oversized | .rejected _ _ =>
    reference decompressKey verifySignature (NodeAdd.ARM64.view s) l.wire = .omit ∧ Preserved l s t
  | .routed bytes events nodes =>
    ∃ u b r w, Nonempty (Front e bytes events u) ∧ (u.readReg64 .x0 = 0#64) ∧
      Replay s.pc (continuation s) u (selectTrace s.pc ++ nodeTrace s.pc) b ∧ Admitted l s b r ∧
      NodeAdd.ARM64.Entry b r.record ∧ NodeAdd.ARM64.Completed b w nodes ∧
      NodeResult b w r.record (reference decompressKey verifySignature (NodeAdd.ARM64.view s) l.wire) ∧
      Replay s.pc (continuation s) w (finishTrace s) t ∧ t.mem = w.mem ∧ t.readReg64 .x0 = w.readReg64 .x0

theorem Preserved.confined {t : State} (same : Preserved l s t) : Confined l s t :=
  fun a work stack _ _ => same a work stack

theorem History.wrapper_bound (history : History) :
    (history.wrapper l s).length ≤ Target.arm64.wrapperSteps := by
  have count0 : (prefixTrace l s).length = 12 := by rfl
  have count1 : (prepareTrace l s.pc).length = 11 := by rfl
  have count2 : (invokeTrace l s.pc).length = 8 := by rfl
  have count3 : (selectTrace s.pc).length = 1 := by rfl
  have count4 : (nodeTrace s.pc).length = 5 := by rfl
  have count5 : (finishTrace s).length = 7 := by rfl
  cases history <;>
    simp only [wrapper,List.length_append,count0,count1,count2,count3,count4,count5] <;> decide

end Discv5.OnAddNode.ARM64
