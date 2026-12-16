import ImportedProofs.Discv5OnTalkReq.X86_64Pub

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Every Covers)

def localByte (l : Layout) (id : Id) (q : Address) :=
  (outer l).Contains q ∨ nested l q ∨ q = (OnTalkReq.destination l id)
def Operand (l : Layout) (id : Id) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l id (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l id op) : Covers (localByte l id) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (id : Id) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < e.length, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l id e.read
  write : Operand l id e.write

theorem authorize (o : Start l i id code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 57)
    (reads : Operand l id e.read) (writes : Operand l id e.write) : Authorized l id (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 57
  omega

theorem frame_access (o : Start l i id code initial) (off w : Nat) (fit : off+w ≤ 64) :
    Operand l id (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 64; omega)

theorem spill_access (o : Start l i id code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l id (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (56-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 56#64 + _ = _
    have split : 56#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (56-n) := by
      rw [← BitVec.ofNat_add,show n+(56-n) = 56 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i id code initial) : Operand l id (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l id (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i id code initial) : Operand l id (some ((stack initial).base - 8#64,8)) := by
  intro j hj
  right
  left
  left
  rw [o.sp]
  apply return_in o.space o.arch
  apply Bucket.X86_64.offset_in _ hj
  change (level l).toNat + 8 ≤ 2^64
  have hi := o.space.top
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,o.arch]; rfl
  rw [o.space.level_nat]
  omega

theorem byte_access (l : Layout) (id : Id) : Operand l id (some ((OnTalkReq.destination l id),1)) := by
  intro j hj
  right
  right
  have eq : j = 0 := by omega
  subst j
  exact BitVec.add_zero _

end Discv5.OnTalkReq.X86_64
