import ImportedProofs.Discv5LookupAdvance.X86_64Cost
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (outer l).Contains q ∨ (upper l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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

theorem authorize (o : Start l i peers d code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 246)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 246
  omega

theorem frame_access (o : Start l i peers d code initial) (off w : Nat) (fit : off+w ≤ 80) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 80; omega)

theorem spill_access (o : Start l i peers d code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (72-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 72#64 + _ = _
    have split : 72#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (72-n) := by
      rw [← BitVec.ofNat_add,show n+(72-n) = 72 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i peers d code initial) : Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i peers d code initial) :
    Operand l (some ((outer l).base-8#64,8)) := by
  have eq : (outer l).base = level l + 8#64 := by
    unfold outer Layout.linkBytes
    rw [o.arch]
    rfl
  rw [eq,BitVec.add_sub_cancel]
  intro k hk
  right; left
  have sub := link_inside o.envelope o.space o.arch
  exact sub.2 _ (mem_byte sub.1 hk)

theorem saved_index (o : Start l i peers d code initial) (off : Nat) (fit : off+8 ≤ 80) :
    Operand l (some ((outer l).base + BitVec.ofNat 64 off,8)) := by
  rw [o.parent]
  exact frame_access o off 8 fit

theorem index_access (o : Start l i peers d code initial) : Operand l (some ((outer l).base,8)) := by
  have h := saved_index o 0 (by decide)
  change Operand l (some ((outer l).base + 0#64,8)) at h
  rw [BitVec.add_zero] at h
  exact h

theorem work_access (o : Start l i peers d code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have room := o.space.valid.room
  exact mem_byte o.space.valid.scratch.1 (by omega)

theorem lookup_access (o : Start l i peers d code initial) (off : Nat) (fit : off+8 ≤ 56) :
    Operand l (some ((lookupArea l i.lookup).base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; right
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have r := lookup_inside o.space.valid i.lookup
  exact r.2 _ (mem_byte r.1 (by change off+k < 1848; omega))

theorem flag_access (o : Start l i peers d code initial) (j : Fin 16) :
    Operand l (some ((candidateArea l i.lookup j).base+104,8)) := by
  intro k hk
  right; right; right
  rw [← flag_base]
  have r := lookup_inside o.space.valid i.lookup
  have sub := (flag_in j r.1).trans r
  exact sub.2 _ (mem_byte sub.1 hk)

end Discv5.LookupAdvance.X86_64
