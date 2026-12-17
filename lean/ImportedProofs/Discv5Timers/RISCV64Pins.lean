import ImportedProofs.Discv5Timers.RISCV64Stable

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

abbrev Returned := LookupAdvance.RISCV64.Returned

def Retained (l : Layout) (code : Word → Prop) (m n : Arm64.Memory) :=
  ∀ q, borrow l code q → n.read8 q = m.read8 q

structure Pinned (p : Placement) (base : Word) (l : Layout) (i : Input) (code : Word → Prop) (initial : Machine) (op : Op) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base (position op))
  sp : s.regs.get? .x2 = some (top l)
  work : s.regs.get? .x26 = some (l.scratch.base)
  fixed : fixedRegs s = fixedRegs initial
  live : Known s
  frame : Retained l code (ramView p (pushState p initial base 13)) (ramView p s)
  ptr : s.regs.get? .x9 = some (l.state)
  clock : s.regs.get? .x20 = some (i.now)

def RequestRow (l : Layout) (j : Nat) (s : Machine) :=
  s.regs.get? .x18 = some (request l j) ∧ s.regs.get? .x19 = some (remaining 32 j)

def LookupRow (l : Layout) (j : Nat) (s : Machine) :=
  s.regs.get? .x18 = some (lookup l j) ∧ s.regs.get? .x19 = some (remaining 4 j)

def Args (l : Layout) (i : Input) (allocated : Bool) (s : Machine) : Op → Prop
  | .check j | .nextRequest j => RequestRow l j s
  | .retire j => RequestRow l j s ∧ s.regs.get? .x12 = some ((i.request j).answered)
  | .scan j => s.regs.get? .x18 = some (node l j) ∧ s.regs.get? .x19 = some (remaining NodeFind.slotCount j) ∧
      s.regs.get? .x21 = some (bestBefore i (l.state+2096) j)
  | .testPeer => s.regs.get? .x21 = some (bestBefore i (l.state+2096) NodeFind.slotCount)
  | .ping j => s.regs.get? .x21 = some (node l j)
  | .pending j => s.regs.get? .x21 = some (node l j) ∧ j < NodeFind.slotCount
  | .allocation j => s.regs.get? .x21 = some (node l j) ∧
      j < NodeFind.slotCount ∧ ∃ answer : Word, s.regs.get? .x10 = some (answer) ∧ (answer = 0 ↔ allocated = false)
  | .advance j | .nextLookup j => LookupRow l j s
  | _ => True

def Inv (p : Placement) (base : Word) (l : Layout) (i : Input) (allocated : Bool) (code : Word → Prop) (initial : Machine) : Option Op → Machine → Prop
  | none, s => Returned initial s ∧ ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q
  | some .enter, s => s = initial
  | some op, s => Pinned p base l i code initial op s ∧ Args l i allocated s op

theorem active {op : Op} (ne : op ≠ .enter) :
    Inv p base l i allocated code initial (some op) s ↔ Pinned p base l i code initial op s ∧ Args l i allocated s op := by
  cases op <;> first | rfl | exact False.elim (ne rfl)

theorem memory_eq (e : t.mem = s.mem) (p : Placement) : (ramView p t) = (ramView p s) := by
  unfold ramView view
  rw [e]

theorem Pinned.move {next : Op} (h : Pinned p base l i code initial op s)
    (atPC : t.regs.get? .PC = some (sitePC base (position next))) (safe : Stable s t)
    (sp : t.regs.get? .x2 = s.regs.get? .x2) (ptr : t.regs.get? .x9 = s.regs.get? .x9)
    (clock : t.regs.get? .x20 = s.regs.get? .x20) (work : t.regs.get? .x26 = s.regs.get? .x26)
    (keep : Retained l code (ramView p s) (ramView p t)) :
    Pinned p base l i code initial next t :=
  ⟨atPC,sp.trans h.sp,work.trans h.work,safe.fixed.trans h.fixed,safe.known h.live,
    fun q hit => (keep q hit).trans (h.frame q hit),ptr.trans h.ptr,clock.trans h.clock⟩

theorem Pinned.hold {next : Op} (h : Pinned p base l i code initial op s)
    (atPC : t.regs.get? .PC = some (sitePC base (position next))) (safe : Stable s t) (g : Held s t) :
    Pinned p base l i code initial next t := by
  apply h.move atPC safe g.stackEq g.stateEq g.nowEq g.scratchEq
  rw [memory_eq g.memory p]
  exact fun _ _ => rfl

theorem request_step (h : Pinned p base l i code initial (requestPoint j) s) (row : RequestRow l j s) :
    Inv p base l i allocated code initial (some (requestPoint j)) s := by
  by_cases lt : j < 32 <;>
    simp only [requestPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,row⟩
  · exact ⟨h,trivial⟩

theorem lookup_step (h : Pinned p base l i code initial (lookupPoint j) s) (row : LookupRow l j s) :
    Inv p base l i allocated code initial (some (lookupPoint j)) s := by
  by_cases lt : j < 4 <;>
    simp only [lookupPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,row⟩
  · exact ⟨h,trivial⟩

theorem peer_step (h : Pinned p base l i code initial (peerPoint j) s)
    (ptr : s.regs.get? .x18 = some (node l j)) (count : s.regs.get? .x19 = some (remaining NodeFind.slotCount j))
    (winner : s.regs.get? .x21 = some (bestBefore i (l.state+2096) j)) (le : j ≤ NodeFind.slotCount) :
    Inv p base l i allocated code initial (some (peerPoint j)) s := by
  by_cases lt : j < NodeFind.slotCount <;>
    simp only [peerPoint,lt,↓reduceIte] at h ⊢
  · exact ⟨h,ptr,count,winner⟩
  · have eq : j = NodeFind.slotCount := by omega
    subst j
    exact ⟨h,winner⟩

end Discv5.Timers.RISCV64
