import ImportedProofs.Discv5SendMessage.Operands
import ImportedProofs.Discv5SendMessage.X86_64Labels

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)
variable {initial : Cpu} {c : Context l i code}

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < e.length, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

def Inspected (l : Layout) (code : Address → Prop) : Label → Prop
  | .body xs => Every (Authorized l code) xs
  | _ => True

theorem authorize (o : Origin c initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 367)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 367
  omega

theorem stack_access (o : Origin c initial) (n off w : Nat)
    (fit : n ≤ 80) (endAt : off + w ≤ n + 8) (pos : 0 < w) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 off,w)) := by
  rw [← o.sp]
  refine stack_operand o.v n off w ?_ ?_ pos
  · rw [Layout.depth_exact,o.a]
    exact fit.trans (by decide)
  · unfold Layout.linkBytes
    rw [o.a]
    exact endAt

theorem spill_access (o : Origin c initial) (n : Nat) (fit : n ≤ 80) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have h := stack_access o n 0 8 fit (by omega) (by decide)
  have eq : ∀ x : Address, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  rw [eq] at h
  exact h

theorem call_access (o : Origin c initial) :
    Operand l (some ((spillsArea l).base-8,8)) := by
  change Operand l (some (l.sp - 72#64 - 8#64,8))
  rw [o.sp,BitVec.sub_sub]
  exact spill_access o 80 (by decide)

theorem local_access (o : Origin c initial) (n : Nat) (fit : n ≤ 8) :
    Operand l (some ((spillsArea l).base+BitVec.ofNat 64 n,8)) := by
  unfold spillsArea
  rw [o.sp]
  exact stack_access o 72 n 8 (by decide) (by omega) (by decide)

end Discv5.SendMessage.X86_64
