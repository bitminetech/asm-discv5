import ImportedProofs.Discv5Timers.ARM64Stable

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

abbrev Returned := LookupAdvance.ARM64.Returned

def Retained (l : Layout) (code : Word → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (i : Input) (code : Word → Prop) (initial : State) (op : Op) (s : State) : Prop where
  pc : Cursor initial (position op) s
  sp : s.sp = top l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  frame : Retained l code (pushed initial 6).mem s.mem
  ptr : s.readReg64 (.gpr 19) = l.state
  clock : s.readReg64 (.gpr 22) = i.now

def RequestRow (l : Layout) (j : Nat) (s : State) :=
  s.readReg64 (.gpr 20) = request l j ∧ s.readReg64 (.gpr 21) = remaining 32 j

def LookupRow (l : Layout) (j : Nat) (s : State) :=
  s.readReg64 (.gpr 20) = lookup l j ∧ s.readReg64 (.gpr 21) = remaining 4 j

def Args (l : Layout) (i : Input) (allocated : Bool) (s : State) : Op → Prop
  | .check j | .nextRequest j => RequestRow l j s
  | .retire j => RequestRow l j s ∧ s.readReg64 (.gpr 2) = (i.request j).answered
  | .scan j => s.readReg64 (.gpr 20) = node l j ∧ s.readReg64 (.gpr 21) = remaining NodeFind.slotCount j ∧
      s.readReg64 (.gpr 23) = bestBefore i (l.state+2096) j
  | .testPeer => s.readReg64 (.gpr 23) = bestBefore i (l.state+2096) NodeFind.slotCount
  | .ping j => s.readReg64 (.gpr 23) = node l j
  | .pending j => s.readReg64 (.gpr 23) = node l j ∧ j < NodeFind.slotCount
  | .allocation j => s.readReg64 (.gpr 23) = node l j ∧
      j < NodeFind.slotCount ∧ ∃ answer : Word, s.readReg64 (.gpr 0) = answer ∧ (answer = 0 ↔ allocated = false)
  | .advance j | .nextLookup j => LookupRow l j s
  | _ => True

def Inv (l : Layout) (i : Input) (allocated : Bool) (code : Word → Prop) (initial : State) : Option Op → State → Prop
  | none, s => Returned initial s ∧ ∀ q, code q → s.mem.read8 q = initial.mem.read8 q
  | some .enter, s => s = initial
  | some op, s => Pinned l i code initial op s ∧ Args l i allocated s op

theorem active {op : Op} (ne : op ≠ .enter) :
    Inv l i allocated code initial (some op) s ↔ Pinned l i code initial op s ∧ Args l i allocated s op := by
  cases op <;> first | rfl | exact False.elim (ne rfl)

theorem memory_eq (e : t.mem = s.mem) : t.mem = s.mem := by
  rw [e]

theorem Pinned.move {next : Op} (h : Pinned l i code initial op s)
    (atPC : Cursor initial (position next) t) (safe : Stable s t)
    (sp : t.sp = s.sp) (ptr : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19))
    (clock : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)) (work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28))
    (keep : Retained l code s.mem t.mem) :
    Pinned l i code initial next t :=
  ⟨atPC,sp.trans h.sp,work.trans h.work,safe.fixed.trans h.fixed,
    fun q hit => (keep q hit).trans (h.frame q hit),ptr.trans h.ptr,clock.trans h.clock⟩

theorem Pinned.hold {next : Op} (h : Pinned l i code initial op s)
    (atPC : Cursor initial (position next) t) (safe : Stable s t) (g : Held s t) :
    Pinned l i code initial next t := by
  apply h.move atPC safe g.stackEq g.stateEq g.nowEq g.scratchEq
  rw [memory_eq g.memory]
  exact fun _ _ => rfl

theorem request_step (h : Pinned l i code initial (requestPoint j) s) (row : RequestRow l j s) :
    Inv l i allocated code initial (some (requestPoint j)) s := by
  by_cases lt : j < 32 <;>
    simp only [requestPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,row⟩
  · exact ⟨h,trivial⟩

theorem lookup_step (h : Pinned l i code initial (lookupPoint j) s) (row : LookupRow l j s) :
    Inv l i allocated code initial (some (lookupPoint j)) s := by
  by_cases lt : j < 4 <;>
    simp only [lookupPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,row⟩
  · exact ⟨h,trivial⟩

theorem peer_step (h : Pinned l i code initial (peerPoint j) s)
    (ptr : s.readReg64 (.gpr 20) = node l j) (count : s.readReg64 (.gpr 21) = remaining NodeFind.slotCount j)
    (winner : s.readReg64 (.gpr 23) = bestBefore i (l.state+2096) j) (le : j ≤ NodeFind.slotCount) :
    Inv l i allocated code initial (some (peerPoint j)) s := by
  by_cases lt : j < NodeFind.slotCount <;>
    simp only [peerPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,ptr,count,winner⟩
  · have eq : j = NodeFind.slotCount := by omega
    subst j
    exact ⟨h,winner⟩

end Discv5.Timers.ARM64
