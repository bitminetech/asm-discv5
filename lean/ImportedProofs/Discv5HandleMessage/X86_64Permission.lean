import ImportedProofs.Discv5HandleMessage.X86_64Visibility

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 560000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open SendMessage (Every Covers)


/-- The entire directly addressed stack extent, including both x86 return slots. -/
def localStack (initial : Cpu) : Crypto.Baseline.Region := ⟨initial.regs.rsp - 64#64,72⟩

def localByte (l : Layout) (initial : Cpu) (q : Address) :=
  (localStack initial).Contains q ∨ l.scratch.Contains q

def Operand (l : Layout) (initial : Cpu) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l initial (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l initial op) :
    Covers (localByte l initial) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (initial : Cpu) (code : Address → Prop)
    (e : Access) : Prop where
  fetch : ∀ n < e.length, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l initial e.read
  write : Operand l initial e.write

theorem authorize (entry : SaveEntry initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 300)
    (reads : Operand l initial e.read) (writes : Operand l initial e.write) : Authorized l initial (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in entry.codeValid
  change offsets[k.val]!+n < 300
  omega

abbrev Allowed (l : Layout) (initial : Cpu) :=
  Authorized l initial (callerCode initial).Contains

theorem frame_access (valid : (localStack initial).Valid) (off w : Nat)
    (fit : off+w ≤ (localStack initial).bytes) :
    Operand l initial (some ((localStack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ (by omega)

theorem spill_access (valid : (localStack initial).Valid) (n : Nat) (fit : n ≤ 64) :
    Operand l initial (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (localStack initial).base + BitVec.ofNat 64 (64-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 64#64 + _ = _
    have split : 64#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (64-n) := by
      rw [← BitVec.ofNat_add,show n+(64-n) = 64 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access valid _ _ (by change _ ≤ 72; omega)

theorem call_access (valid : (localStack initial).Valid) :
    Operand l initial (some ((stack initial).base - 8#64,8)) := by
  change Operand l initial (some (initial.regs.rsp - 56#64 - 8#64,8))
  rw [BitVec.sub_sub]
  exact spill_access valid 64 (by decide)

theorem link_access (valid : (localStack initial).Valid) :
    Operand l initial (some (initial.regs.rsp,8)) := by
  have h := spill_access (l := l) valid 0 (by decide)
  rw [BitVec.sub_zero] at h
  exact h

end Discv5.HandleMessage.X86_64
