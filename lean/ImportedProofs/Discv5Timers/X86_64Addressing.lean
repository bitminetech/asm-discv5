import ImportedProofs.Discv5Timers.Range
import ImportedProofs.Discv5Timers.X86_64Rules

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

variable {auth : MsgFinish.X86_64.Authority}



open SendMessage (Every Covers)

variable {q : Word}

def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (LookupStart.own l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
def Operand (l : Layout) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l op) : Covers (localByte l) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < e.length, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

theorem authorize (o : Start l i b allocated code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ Image.x86_64.length)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < Image.x86_64.length
  omega

theorem frame_access (o : Start l i b allocated code initial) (off w : Nat) (fit : off+w ≤ 64) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 64; omega)

theorem spill_access (o : Start l i b allocated code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (56-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 56#64 + _ = _
    have split : 56#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (56-n) := by
      rw [← BitVec.ofNat_add,show n+(56-n) = 56 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i b allocated code initial) : Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i b allocated code initial) :
    Operand l (some (top l-8#64,8)) := by
  intro k hk
  right; left
  have sub := o.envelope.link_inside o.arch
  exact sub.2 _ (mem_byte sub.1 hk)

theorem work_access (o : Start l i b allocated code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨_,data⟩ := o.context
  have room := data.space.valid.room
  exact mem_byte data.space.valid.scratch.1 (by omega)

theorem state_access {size : Nat} (area : Cell l q size) :
    Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (area.2 _ (mem_byte area.1 fit))))

theorem deadline_access (o : Start l i b allocated code initial) (off : Nat) (fit : off + 8 ≤ 245392) :
    Operand l (some (l.state + BitVec.ofNat 64 off,8)) := by
  obtain ⟨_,data⟩ := o.context
  exact state_access (cell data.space.valid off 8 fit (by decide))

theorem request_access (o : Start l i b allocated code initial) (lt : j < 32) (off size : Nat)
    (fit : off + size ≤ 152) (pos : 0 < size) :
    Operand l (some (request l j + BitVec.ofNat 64 off,size)) := by
  obtain ⟨_,data⟩ := o.context
  exact state_access (request_cell data.space.valid lt off size fit pos)

theorem node_access (o : Start l i b allocated code initial) (lt : j < NodeFind.slotCount) (off size : Nat)
    (fit : off + size ≤ 448) (pos : 0 < size) :
    Operand l (some (node l j + BitVec.ofNat 64 off,size)) := by
  obtain ⟨_,data⟩ := o.context
  exact state_access (node_cell data.space.valid lt off size fit pos)

end Discv5.Timers.X86_64
