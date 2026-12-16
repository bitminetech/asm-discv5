import ImportedProofs.Discv5Reply.X86_64Pub

namespace Discv5.Reply.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) := (upper l).Contains q ∨ l.stack.Contains q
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

theorem authorize (o : Start l i r code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 56)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 56
  omega

theorem frame_access (o : Start l i r code initial) (off w : Nat) (fit : off+w ≤ 64) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.upper_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 64; omega)

theorem spill_access (o : Start l i r code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (56-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 56#64 + _ = _
    have split : 56#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (56-n) := by
      rw [← BitVec.ofNat_add,show n+(56-n) = 56 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i r code initial) : Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i r code initial) : Operand l (some ((stack initial).base - 8#64,8)) := by
  intro j hj
  apply Or.inr
  rw [o.sp]
  have top := o.space.valid.stackTop
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,o.arch]; rfl
  have low : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start o.space.valid (Nat.le_refl _)
  have n : l.stack.bytes = l.depth + l.linkBytes := rfl
  have fit := o.space.valid.stackRoom
  unfold Crypto.Baseline.Region.Contains
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

end Discv5.Reply.X86_64
