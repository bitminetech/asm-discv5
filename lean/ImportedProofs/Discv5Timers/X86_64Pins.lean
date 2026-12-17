import ImportedProofs.Discv5Timers.X86_64Stable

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

abbrev Returned := LookupAdvance.X86_64.Returned

def Retained (l : Layout) (code : Word → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned (l : Layout) (i : Input) (code : Word → Prop) (initial : Cpu) (op : Op) (s : Cpu) : Prop where
  pc : Cursor initial (position op) s
  sp : s.regs.rsp = top l
  work : s.regs.r15 = l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  frame : Retained l code (byteView (frameState initial).mem) (byteView s.mem)
  ptr : s.regs.rbx = l.state
  clock : s.regs.r13 = i.now

def RequestRow (l : Layout) (j : Nat) (s : Cpu) :=
  s.regs.rbp = request l j ∧ s.regs.r12 = remaining 32 j

def LookupRow (l : Layout) (j : Nat) (s : Cpu) :=
  s.regs.rbp = lookup l j ∧ s.regs.r12 = remaining 4 j

def Args (l : Layout) (i : Input) (allocated : Bool) (s : Cpu) : Op → Prop
  | .check j | .nextRequest j => RequestRow l j s
  | .retire j => RequestRow l j s ∧ s.regs.rdx = (i.request j).answered
  | .scan j => s.regs.rbp = node l j ∧ s.regs.r12 = remaining NodeFind.slotCount j ∧
      s.regs.r14 = bestBefore i (l.state+2096) j
  | .testPeer => s.regs.r14 = bestBefore i (l.state+2096) NodeFind.slotCount
  | .ping j => s.regs.r14 = node l j
  | .pending j => s.regs.r14 = node l j ∧ j < NodeFind.slotCount
  | .allocation j => s.regs.r14 = node l j ∧
      j < NodeFind.slotCount ∧ ∃ answer : Word, s.regs.rax = answer ∧ (answer = 0 ↔ allocated = false)
  | .advance j | .nextLookup j => LookupRow l j s
  | _ => True

def Inv (l : Layout) (i : Input) (allocated : Bool) (code : Word → Prop) (initial : Cpu) : Option Op → Cpu → Prop
  | none, s => Returned initial s ∧ ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q
  | some .enter, s => s = initial
  | some op, s => Pinned l i code initial op s ∧ Args l i allocated s op

theorem active {op : Op} (ne : op ≠ .enter) :
    Inv l i allocated code initial (some op) s ↔ Pinned l i code initial op s ∧ Args l i allocated s op := by
  cases op <;> first | rfl | exact False.elim (ne rfl)

theorem memory_eq (e : t.mem = s.mem) : (byteView t.mem) = (byteView s.mem) := by
  rw [e]

theorem Pinned.move {next : Op} (h : Pinned l i code initial op s)
    (atPC : Cursor initial (position next) t) (safe : Stable s t)
    (sp : t.regs.rsp = s.regs.rsp) (ptr : t.regs.rbx = s.regs.rbx)
    (clock : t.regs.r13 = s.regs.r13) (work : t.regs.r15 = s.regs.r15)
    (keep : Retained l code (byteView s.mem) (byteView t.mem)) :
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
    (ptr : s.regs.rbp = node l j) (count : s.regs.r12 = remaining NodeFind.slotCount j)
    (winner : s.regs.r14 = bestBefore i (l.state+2096) j) (le : j ≤ NodeFind.slotCount) :
    Inv l i allocated code initial (some (peerPoint j)) s := by
  by_cases lt : j < NodeFind.slotCount <;>
    simp only [peerPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,ptr,count,winner⟩
  · have eq : j = NodeFind.slotCount := by omega
    subst j
    exact ⟨h,winner⟩

end Discv5.Timers.X86_64
