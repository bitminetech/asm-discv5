import ImportedProofs.Discv5OnAddNode.RISCV64Front

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Each constructor retains the linked calls' actual observations. The
    surrounding native segments are determined by the instruction sites. -/
inductive History where
  | oversized
  | rejected (bytes : List Copy.RISCV64.Access) (events : Trace)
  | routed (bytes : List Copy.RISCV64.Access) (events : Trace) (nodes : List Access)

def History.wrapper (l : Layout) (s : Machine) (base : Address) : History → List Access
  | .oversized => prefixTrace l s base ++ exitTrace s base
  | .rejected _ _ => (prefixTrace l s base ++ prepareTrace l base) ++ invokeTrace l base ++
      (selectTrace base ++ exitTrace s base)
  | .routed _ _ _ => (prefixTrace l s base ++ prepareTrace l base) ++ invokeTrace l base ++
      (selectTrace base ++ nodeTrace base) ++ exitTrace s base

def History.nested : History → Nat
  | .oversized => 0
  | .rejected bytes events => bytes.length + events.steps
  | .routed bytes events nodes => bytes.length + events.steps + nodes.length

def History.steps (l : Layout) (s : Machine) (base : Address) (history : History) :=
  (history.wrapper l s base).length + history.nested

def Returned (p : Placement) (s t : Machine) : Prop :=
  Live p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    ∀ i < 13, savedGpr t i = savedGpr s i

def Preserved (l : Layout) (p : Placement) (s t : Machine) : Prop :=
  ∀ addr : Address, Away l p addr → t.mem[addr.toNat]? = s.mem[addr.toNat]?

def Confined (l : Layout) (p : Placement) (s t : Machine) : Prop :=
  ∀ a : Address, Away l p a → (∀ b, a = p.physical b → ¬l.table.Contains b ∧ ¬l.timer.Contains b) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}

/-- Control flow and native observations. None of the constructors
    prescribes the final table decision or the caller's result. -/
inductive Run (e : Entry l p base s linked) : History → Machine → Prop where
  | oversized {t} (large : 300 < l.wire.size) (body : BodyReplay base (link s) s (prefixTrace l s base ++ exitTrace s base) t) : Run e .oversized t
  | rejected {bytes events u t} (first : Front e bytes events u)
      (bad : ¬(u.regs.get? .x10 = some 0#64)) (body : BodyReplay base (link s) u (selectTrace base ++ exitTrace s base) t) :
      Run e (.rejected bytes events) t
  | routed {bytes events u b r w nodes t} (first : Front e bytes events u)
      (zero : u.regs.get? .x10 = some 0#64) (branch : BodyReplay base (link s) u (selectTrace base ++ nodeTrace base) b)
      (call : Admitted l p base s b r) (entry : NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record)
      (child : NodeAdd.RISCV64.Completed (childPC base .addNode) b w nodes) (restore : BodyReplay base (link s) w (exitTrace s base) t) :
      Run e (.routed bytes events nodes) t

/-- Both ignored cases keep every byte outside the private scratch and stack.
    A routed record must be the authenticated event, and its linked return
    must be the one whose memory survives the wrapper's return. -/
def Matches (e : Entry l p base s linked) (history : History) (t : Machine) : Prop :=
  match history with
  | .oversized | .rejected _ _ =>
    reference decompressKey verifySignature (NodeAdd.RISCV64.tableView p s) l.wire = .omit ∧ Preserved l p s t
  | .routed bytes events nodes =>
    ∃ u b r w, Nonempty (Front e bytes events u) ∧ (u.regs.get? .x10 = some 0#64) ∧
      BodyReplay base (link s) u (selectTrace base ++ nodeTrace base) b ∧ Admitted l p base s b r ∧
      NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧ NodeAdd.RISCV64.Completed (childPC base .addNode) b w nodes ∧
      NodeResult p b w r.record (reference decompressKey verifySignature (NodeAdd.RISCV64.tableView p s) l.wire) ∧
      BodyReplay base (link s) w (exitTrace s base) t ∧ t.mem = w.mem ∧ t.regs.get? .x10 = w.regs.get? .x10

theorem Preserved.confined {t : Machine} (same : Preserved l p s t) : Confined l p s t :=
  fun a outside _ => same a outside

theorem History.wrapper_bound (history : History) :
    (history.wrapper l s base).length ≤ Target.riscv64.wrapperSteps := by
  have count0 : (prefixTrace l s base).length = 19 := by rfl
  have count1 : (prepareTrace l base).length = 12 := by rfl
  have count2 : (invokeTrace l base).length = 11 := by rfl
  have count3 : (selectTrace base).length = 1 := by rfl
  have count4 : (nodeTrace base).length = 6 := by rfl
  have count5 : (exitTrace s base).length = 15 := by simp [exitTrace,restoreTrace]
  cases history <;>
    simp only [wrapper,List.length_append,count0,count1,count2,count3,count4,count5] <;> decide

end Discv5.OnAddNode.RISCV64
