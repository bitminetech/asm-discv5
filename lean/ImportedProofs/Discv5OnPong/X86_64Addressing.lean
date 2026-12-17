import ImportedProofs.Discv5OnPong.X86_64Ranges
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

open SendMessage (Every Covers Within offset_within)

theorem mem_byte {r : Crypto.Baseline.Region} (valid : r.Valid) {j : Nat} (lt : j < r.bytes) :
    r.Contains (r.base+BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ lt


def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (outer l).Contains q ∨ Reply.Data l q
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

theorem authorize (o : Start l i d code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 393)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 393
  omega

theorem frame_access (o : Start l i d code initial) (off w : Nat) (fit : off+w ≤ 80) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 80; omega)

theorem spill_access (o : Start l i d code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (72-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 72#64 + _ = _
    have split : 72#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (72-n) := by
      rw [← BitVec.ofNat_add,show n+(72-n) = 72 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i d code initial) : Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i d code initial) :
    Operand l (some (top l-8#64,8)) := by
  intro k hk
  right; left
  have sub := o.envelope.link_inside o.arch
  exact sub.2 _ (mem_byte sub.1 hk)

theorem scratch_access {size : Nat}
    (area : Within ⟨q,size⟩ l.scratch) : Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (.inl (area.2 _ (mem_byte area.1 fit)))))

theorem size_access (o : Start l i d code initial) :
    Operand l (some (l.scratch.base+72#64,8)) :=
  scratch_access (offset_within (off := 72) o.before.valid.scratch.1
    (by have := o.before.valid.room; omega) (by decide))

theorem descriptor_access (o : Start l i d code initial) (present : ipRoot l i.query ≠ 0#64)
    (off : Nat) (ok : off+8 ≤ 32) :
    Operand l (some (ipRoot l i.query+BitVec.ofNat 64 off,8)) := by
  have sub := o.before.decoded.field_in (r := 2) o.before.valid present
  exact scratch_access ((offset_within (off := off) (n := 8) sub.1 ok (by decide)).trans sub)

theorem kind_access (o : Start l i d code initial) (present : ipRoot l i.query ≠ 0#64) :
    Operand l (some (ipRoot l i.query,8)) := by
  have use := descriptor_access o present 0 (by decide)
  change Operand l (some (ipRoot l i.query+0#64,8)) at use
  rwa [BitVec.add_zero] at use

theorem output_access (o : Start l i d code initial) (room : 80 ≤ d.capacity - 24 - d.used)
    (off : Nat) (ok : off+8 ≤ 80) :
    Operand l (some (baseAt l d off,8)) := by
  have area := piece_in o.before.valid room ok (by decide)
  exact fun _ fit => .inr (.inr (.inr (.inr (area.2 _ (mem_byte area.1 fit)))))

theorem peer_access (o : Start l i d code initial) (fit : peerOf i < NodeFind.slotCount) :
    Operand l (some (member l (peerOf i)+112#64,8)) := by
  have sub := member_in o.before.valid fit
  have area := (offset_within (off := 112) (n := 8) sub.1 (by exact of_decide_eq_true rfl) (by decide)).trans sub
  exact fun _ lt => .inr (.inr (.inl (area.2 _ (mem_byte area.1 lt))))

theorem stash_access (o : Start l i d code initial) : Operand l (some (top l,8)) := by
  have area := spill_area o
  exact fun _ lt => .inl (area.2 _ (mem_byte area.1 lt))

end Discv5.OnPong.X86_64
