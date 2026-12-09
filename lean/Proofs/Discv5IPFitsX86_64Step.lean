import Proofs.Discv5IPFitsX86_64Callees

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

set_option maxRecDepth 4000

def stableBytes (s t : Cpu) : Prop :=
  ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a

def workArea (s : Cpu) : Region := ⟨(stack s).base, 48⟩

theorem workInside {s : Cpu} {a : Val} (inside : (workArea s).Contains a) : (stack s).Contains a := by
  have endBound := inside.2
  change a.toNat < (stack s).base.toNat + 48 at endBound
  exact ⟨inside.1, by change a.toNat < (stack s).base.toNat + 96; omega⟩

def stableSaves (s t : Cpu) : Prop :=
  ∀ a, ¬(workArea s).Contains a → t.mem.read a = (Discv5.Bucket.X86_64.spills s 6).read a

structure Cursor (initial : Cpu) (i : Site) (s : Cpu) : Prop where
  here : s.rip = sitePC initial.rip i
  live : s.ms = none
  sp : s.regs.rsp = initial.regs.rsp - 88#64
  memory : stableBytes initial s
  saved : stableSaves initial s

theorem Cursor.loaded {g : Grants} {initial s : Cpu} {i : Site}
    (entry : Entry g initial) (atSite : Cursor initial i s) : ImageLoaded initial.rip s.mem := by
  have original := entry.callerImage
  unfold ImageLoaded at original ⊢
  rw [← original]
  unfold codeBytes
  apply List.map_congr_left
  intro i seen
  rw [atSite.memory]
  exact entry.distinctStack _ (by simp [codeLoans]) _
    (offset_in entry.codeValid (List.mem_range.mp seen))

theorem next_pc (base : Val) (i j : Site) (len : Nat)
    (delta : offsets[i.val]! + len = offsets[j.val]!) :
    sitePC base i + BitVec.ofNat 64 len = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, delta]

theorem Cursor.retireAt {g : Grants} {initial s t : Cpu} {i : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s)
    (effect : step (instructionAt i) s = t) :
    Replay initial.rip (returnPC initial) s [observe s (instructionAt i)] t :=
  retire_caller entry i (cursor.loaded entry) cursor.live cursor.here effect

theorem Cursor.keep {initial s t : Cpu} {i j : Site} (cursor : Cursor initial i s)
    (here : t.rip = sitePC initial.rip j) (running : t.ms = s.ms)
    (sp : t.regs.rsp = s.regs.rsp) (mem : t.mem = s.mem) : Cursor initial j t := by
  refine ⟨here, running.trans cursor.live, sp.trans cursor.sp, ?_, ?_⟩
  · intro a outside
    rw [mem]
    exact cursor.memory a outside
  · intro a outside
    rw [mem]
    exact cursor.saved a outside

theorem Cursor.storeFrame {initial s t : Cpu} {i j : Site} (cursor : Cursor initial i s)
    {addr value : Val}
    (here : t.rip = sitePC initial.rip j) (running : t.ms = s.ms) (sp : t.regs.rsp = s.regs.rsp)
    (mem : t.mem = s.mem.writeSize .q addr value)
    (inside : ∀ k < 8, (workArea initial).Contains (addr + BitVec.ofNat 64 k)) :
    Cursor initial j t := by
  have preserved (a : Val) (outside : ¬(workArea initial).Contains a) : t.mem.read a = s.mem.read a := by
    rw [mem, Mem.writeSize, writeN_outside]
    intro k hi eq
    exact outside (eq ▸ inside k hi)
  exact ⟨here, running.trans cursor.live, sp.trans cursor.sp,
    fun a outside => (preserved a (fun member => outside (workInside member))).trans (cursor.memory a outside),
    fun a outside => (preserved a outside).trans (cursor.saved a outside)⟩

theorem stackWord {g : Grants} {initial : Cpu} (entry : Entry g initial) {off : Nat}
    (fits : off + 8 ≤ 88) :
    ∀ k < 8, (stack initial).Contains
      (initial.regs.rsp - 88#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  intro k hi
  have base : initial.regs.rsp - 88#64 = (stack initial).base + BitVec.ofNat 64 8 := by
    change initial.regs.rsp - 88#64 = initial.regs.rsp - 96#64 + 8#64
    simp only [BitVec.sub_eq_add_neg]
    rw [BitVec.add_assoc]
    rfl
  rw [base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact offset_in (frame_valid entry) (by change 8 + (off + k) < 96; omega)

theorem workWord {g : Grants} {initial : Cpu} (entry : Entry g initial) {off : Nat}
    (fits : off + 8 ≤ 40) :
    ∀ k < 8, (workArea initial).Contains
      (initial.regs.rsp - 88#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  intro k hi
  have inStack := stackWord entry (off := off) (by omega) k hi
  refine ⟨inStack.1, ?_⟩
  have base : initial.regs.rsp - 88#64 = (stack initial).base + BitVec.ofNat 64 8 := by
    change initial.regs.rsp - 88#64 = initial.regs.rsp - 96#64 + 8#64
    simp only [BitVec.sub_eq_add_neg]
    rw [BitVec.add_assoc]
    rfl
  rw [base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have valid : (workArea initial).Valid := by
    have frame := frame_valid entry
    change (stack initial).base.toNat + 96 ≤ 2^64 at frame
    change (stack initial).base.toNat + 48 ≤ 2^64
    omega
  exact (offset_in valid (show 8 + (off + k) < 48 by omega)).2

theorem start_cursor {g : Grants} {s : Cpu} (entry : Entry g s) : Cursor s 7 (afterStack s) :=
  ⟨rfl, entry.running, allocated_frame s, fun _ => spills_frame entry 6 (by decide), fun _ _ => rfl⟩

end Discv5.IPFits.X86_64
