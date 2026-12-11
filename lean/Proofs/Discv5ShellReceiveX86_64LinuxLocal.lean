import Proofs.Discv5ShellReceiveX86_64LinuxFetch
import Proofs.Discv5ShellReceiveX86_64LinuxStack

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister writeN_outside read_word_unchanged)

set_option maxRecDepth 4096

/-- The body only uses its local frame below the six callee-save words.
The extra thirty-two bytes at the foot are used by an outbound call and
the nested clock syscall. -/
def scratch (s : Cpu) : Region := ⟨s.regs.rsp - 248, 200⟩

def LocalWrites (s : Cpu) (a : Val) : Prop :=
  (scratch s).Contains a ∨ (eventRegion s).Contains a

def LocalFrame (s : Cpu) (before after : Mem) : Prop :=
  ∀ a, ¬ LocalWrites s a → after.read a = before.read a

theorem LocalFrame.trans {s : Cpu} {a b c : Mem} (x : LocalFrame s a b) (y : LocalFrame s b c) :
    LocalFrame s a c :=
  fun p away => (y p away).trans (x p away)

theorem LocalFrame.weak {s t u : Cpu} (x : Frame s t) (y : LocalFrame s t.mem u.mem) : Frame s u := by
  intro a away
  refine (y a ?_).trans (x a away)
  intro used
  apply away
  rcases used with inside | output
  · left
    change (s.regs.rsp - 248#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 248#64).toNat + 200 at inside
    change (s.regs.rsp - 248#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 248#64).toNat + 248
    omega
  · exact .inr output

theorem scratch_span {g table socket deadline s} (e : Entry g table socket deadline s)
    {width off i : Nat} (room : width ≤ 248) (_fit : off + i < width)
    (fitsScratch : off + i + 48 < width) :
    (scratch s).Contains (s.regs.rsp - BitVec.ofNat 64 width + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have enough := e.stackRoom
  have max := s.regs.rsp.isLt
  have size : (BitVec.ofNat 64 width).toNat = width := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offset : (BitVec.ofNat 64 (off + i)).toNat = off+i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have target : (s.regs.rsp - BitVec.ofNat 64 width + BitVec.ofNat 64 off +
      BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - width + (off+i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add,
      BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 width).toNat ≤ s.regs.rsp.toNat; rw [size]; omega), size, offset, Nat.mod_eq_of_lt (by omega)]
  change (s.regs.rsp - 248#64).toNat ≤ _ ∧ _ < (s.regs.rsp - 248#64).toNat + 200
  rw [BitVec.toNat_sub_of_le enough, target]
  change s.regs.rsp.toNat - 248 ≤ s.regs.rsp.toNat - width + (off+i) ∧
    s.regs.rsp.toNat - width + (off+i) < s.regs.rsp.toNat - 248 + 200
  omega

theorem local_write {s : Cpu} (m : Mem) (base value : Val) (n : Nat)
    (fits : ∀ i < n, LocalWrites s (base + BitVec.ofNat 64 i)) :
    LocalFrame s m (m.writeN base value n) := by
  intro a away
  apply writeN_outside
  intro i hi equal
  exact away (equal ▸ fits i hi)


def SavedWords (s : Cpu) (mem : Mem) : Prop :=
  ∀ k < 6, mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k)

theorem spill_not_local {g table socket deadline s} (e : Entry g table socket deadline s)
    {k i : Nat} (used : k < 6) (within : i < 8) :
    ¬ LocalWrites s (spillAddress s (k+1) + BitVec.ofNat 64 i) := by
  intro claimed
  rcases claimed with inside | out
  · have sp : 192 ≤ s.regs.rsp.toNat := by have := e.stackRoom; omega
    have a := stack_byte_nat sp (n := 8*(k+1)) (i := i) (by omega) (by omega)
    change (spillAddress s (k+1) + BitVec.ofNat 64 i).toNat = _ at a
    change (s.regs.rsp - 248#64).toNat ≤ _ ∧ _ < (s.regs.rsp - 248#64).toNat + 200 at inside
    rw [BitVec.toNat_sub_of_le e.stackRoom, a] at inside
    change s.regs.rsp.toNat - 248 ≤ s.regs.rsp.toNat - 8*(k+1)+i ∧
      s.regs.rsp.toNat - 8*(k+1)+i < s.regs.rsp.toNat - 248 + 200 at inside
    have := e.stackRoom
    omega
  · exact e.outputApart _ (spill_span e (n := k+1) (by omega) (by omega) within) out

theorem SavedWords.preserve {g table socket deadline s m n} (e : Entry g table socket deadline s)
    (prior : SavedWords s m) (kept : LocalFrame s m n) : SavedWords s n := by
  intro k used
  rw [← prior k used]
  apply read_word_unchanged
  intro i within
  exact kept _ (spill_not_local e used within)

theorem local_stack_store {g table socket deadline s} {u : Cpu} (e : Entry g table socket deadline s)
    (sp : u.regs.rsp = s.regs.rsp - 216) (off width : Nat) (lim : off + width ≤ 168)
    (memory : Mem) (value : Val) :
    LocalFrame s memory (memory.writeN (u.regs.rsp + BitVec.ofNat 64 off) value width) := by
  apply local_write
  intro i hi
  apply Or.inl
  rw [sp]
  exact scratch_span e (width := 216) (off := off) (by decide) (by omega) (by omega)

theorem local_call_store {g table socket deadline s} (e : Entry g table socket deadline s)
    (memory : Mem) (link : Val) :
    LocalFrame s memory (memory.writeSize .q (s.regs.rsp - 224) link) := by
  apply local_write
  intro i fit
  apply Or.inl
  change i < 8 at fit
  simpa only [BitVec.add_zero] using
    scratch_span e (width := 224) (off := 0) (i := i) (by decide) (by omega) (by omega)

theorem local_output_store {g table socket deadline s} (e : Entry g table socket deadline s)
    (offset : Nat) (fit : offset + 8 ≤ eventCapacity) (memory : Mem) (value : Val) :
    LocalFrame s memory (memory.writeSize .q (s.regs.rdx + BitVec.ofNat 64 offset) value) := by
  apply local_write
  intro i byte
  apply Or.inr
  change i < 8 at byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) (by change offset+i < eventCapacity; omega)

end Discv5.ShellReceive.X86_64.Linux
