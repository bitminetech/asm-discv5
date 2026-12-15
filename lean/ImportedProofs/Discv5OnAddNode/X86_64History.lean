import ImportedProofs.Discv5OnAddNode.X86_64Front

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Each constructor retains the linked calls' actual observations. The
    surrounding native segments are determined by the instruction sites. -/
inductive History where
  | oversized
  | rejected (bytes : List Copy.X86_64.Observation) (events : List Observation)
  | routed (bytes : List Copy.X86_64.Observation) (events : List Observation) (nodes : List Access)

def History.wrapper (l : Layout) (s : Cpu) : History → List Access
  | .oversized => prefixTrace l s ++ finishTrace s
  | .rejected _ _ => (prefixTrace l s ++ prepareTrace l s.rip l.saved.base) ++ invokeTrace l s.rip ++
      (selectTrace s.rip ++ finishTrace s)
  | .routed _ _ _ => (prefixTrace l s ++ prepareTrace l s.rip l.saved.base) ++ invokeTrace l s.rip ++
      (selectTrace s.rip ++ nodeTrace l s.rip) ++ finishTrace s

def History.nested : History → Nat
  | .oversized => 0
  | .rejected bytes events => bytes.length + events.length
  | .routed bytes events nodes => bytes.length + events.length + nodes.length

def History.steps (l : Layout) (s : Cpu) (history : History) :=
  (history.wrapper l s).length + history.nested

def Returned (s t : Cpu) : Prop :=
  t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
    Nonvolatile s t ∧ platformState t = platformState s

def Preserved (l : Layout) (s t : Cpu) : Prop :=
  ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → t.mem.read a = s.mem.read a

def Confined (l : Layout) (s t : Cpu) : Prop :=
  ∀ a, ¬l.workspace.Contains a → ¬l.stack.Contains a → ¬l.table.Contains a →
    ¬l.timer.Contains a → t.mem.read a = s.mem.read a

variable {l : Layout} {s : Cpu} {mode : LinkLayout}

/-- Control flow and native observations. None of the constructors
    prescribes the final table decision or the caller's result. -/
inductive Run (e : Entry l s mode) : History → Cpu → Prop where
  | oversized {t} (large : 300 < l.wire.size) (body : Replay s.rip (continuation s) s (prefixTrace l s ++ finishTrace s) t) : Run e .oversized t
  | rejected {bytes events u t} (first : Front e bytes events u)
      (bad : ¬(u.regs.rax = 0#64)) (body : Replay s.rip (continuation s) u (selectTrace s.rip ++ finishTrace s) t) :
      Run e (.rejected bytes events) t
  | routed {bytes events u b r w nodes t} (first : Front e bytes events u)
      (zero : u.regs.rax = 0#64) (branch : Replay s.rip (continuation s) u (selectTrace s.rip ++ nodeTrace l s.rip) b)
      (call : Admitted l e.grants s b r) (entry : NodeAdd.X86_64.Entry e.grants b r.record)
      (child : NodeAdd.X86_64.Completed b w nodes) (restore : Replay s.rip (continuation s) w (finishTrace s) t) :
      Run e (.routed bytes events nodes) t

/-- Both ignored cases keep every byte outside the private scratch and stack.
    A routed record must be the authenticated event, and its linked return
    must be the one whose memory survives the wrapper's return. -/
def Matches (e : Entry l s mode) (history : History) (t : Cpu) : Prop :=
  match history with
  | .oversized | .rejected _ _ =>
    reference decompressKey verifySignature (NodeAdd.X86_64.view s) l.wire = .omit ∧ Preserved l s t
  | .routed bytes events nodes =>
    ∃ u b r w, Nonempty (Front e bytes events u) ∧ (u.regs.rax = 0#64) ∧
      Replay s.rip (continuation s) u (selectTrace s.rip ++ nodeTrace l s.rip) b ∧ Admitted l e.grants s b r ∧
      NodeAdd.X86_64.Entry e.grants b r.record ∧ NodeAdd.X86_64.Completed b w nodes ∧
      NodeResult b w r.record (reference decompressKey verifySignature (NodeAdd.X86_64.view s) l.wire) ∧
      Replay s.rip (continuation s) w (finishTrace s) t ∧ t.mem = w.mem ∧ t.regs.rax = w.regs.rax

theorem Preserved.confined {t : Cpu} (same : Preserved l s t) : Confined l s t :=
  fun a work stack _ _ => same a work stack

theorem History.wrapper_bound (history : History) :
    (history.wrapper l s).length ≤ Target.x86_64.wrapperSteps := by
  have count0 : (prefixTrace l s).length = 12 := by rfl
  have count1 : (prepareTrace l s.rip l.saved.base).length = 8 := by rfl
  have count2 : (invokeTrace l s.rip).length = 5 := by rfl
  have count3 : (selectTrace s.rip).length = 2 := by rfl
  have count4 : (nodeTrace l s.rip).length = 4 := by rfl
  have count5 : (finishTrace s).length = 8 := by rfl
  cases history <;>
    simp only [wrapper,List.length_append,count0,count1,count2,count3,count4,count5] <;> decide

end Discv5.OnAddNode.X86_64
