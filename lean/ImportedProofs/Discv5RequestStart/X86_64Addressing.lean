import ImportedProofs.Discv5RequestStart.X86_64Rules
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (upper l).Contains q ∨ l.stack.Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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

theorem authorize (o : Start l i a code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 260)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 260
  omega

theorem frame_access (o : Start l i a code initial) (off w : Nat) (fit : off+w ≤ 64) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.upper_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 64; omega)

theorem spill_access (o : Start l i a code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (56-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 56#64 + _ = _
    have split : 56#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (56-n) := by
      rw [← BitVec.ofNat_add,show n+(56-n) = 56 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i a code initial) : Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i a code initial) :
    Operand l (some (l.sp+8#64-8#64,8)) := by
  rw [BitVec.add_sub_cancel]
  have sub := o.space.stackAt_in (off := 0) (n := 8) (by omega)
    (by rw [Layout.linkBytes,o.arch]; exact Nat.le_refl 8)
  have eq : (stackAt l 0 8).base = l.sp := BitVec.sub_zero _
  intro k hk
  right; left
  rw [← eq]
  exact sub.2 _ (mem_byte sub.1 hk)

theorem work_access (o : Start l i a code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have room := o.space.valid.room
  exact mem_byte o.space.valid.scratch.1 (by omega)

theorem slot_access (o : Start l i a code initial) {j : Nat} (fit : j < 32)
    (off width : Nat) (size : off+width ≤ 152) :
    Operand l (some ((record l j).base+BitVec.ofNat 64 off,width)) := by
  intro k hk
  right; right; right
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have r := record_inside o.space.valid fit
  exact r.2 _ (mem_byte r.1 (by change off+k < 152; omega))

theorem counter_access (o : Start l i a code initial) :
    Operand l (some (l.state+176,8)) := by
  intro k hk
  right; right; right
  have sub := counter_inside o.space.valid
  exact sub.2 _ (mem_byte sub.1 hk)


end Discv5.RequestStart.X86_64
