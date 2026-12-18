import ImportedProofs.Discv5HandleMessage.X86_64DecideRoot

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 475000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

variable {q kind w : Address}

def kindState (base q kind : Address) (s : Cpu) :=
  checkKindState base kind (missingIdState base q s)

def kindTrace (base q : Address) :=
  missingIdTrace base ++ checkKindTrace base q

theorem present_field (entry : SaveEntry initial) (cur : Cursor initial 36 s)
    (result : s.regs.rax = q) (present : q ≠ 0#64)
    (value : (byteView s.mem).read64 q = kind) (read : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (kindTrace initial.rip q) (kindState initial.rip q kind s) ∧
    Cursor initial (nestedIdTarget kind) (kindState initial.rip q kind s) := by
  obtain ⟨test,after⟩ := missingId_run entry cur result read
  have valid : missingIdTarget q = 38 := by simp [missingIdTarget,missingIdJump,present]
  rw [valid] at after
  obtain ⟨check,whereTo⟩ := checkKind_run (q := q) (kind := kind) entry after result value read
  exact ⟨test.append check,whereTo⟩

theorem kind_facts (base q kind : Address) (s : Cpu) (result : s.regs.rax = q) :
    (kindState base q kind s).mem = s.mem ∧
      (kindState base q kind s).regs.r14 = q := by
  exact ⟨rfl,result⟩

theorem size_facts (base w : Address) (t : Cpu) :
    (checkSizeState base w t).mem = t.mem ∧
      (checkSizeState base w t).regs.r14 = t.regs.r14 ∧
      (checkSizeState base w t).regs.rbp = w := by
  exact ⟨rfl,rfl,rfl⟩

theorem byte_field (entry : SaveEntry initial) (cur : Cursor initial 36 s)
    (result : s.regs.rax = q) (present : q ≠ 0#64)
    (byte : (byteView s.mem).read64 q = 1#64)
    (value : (byteView s.mem).read64 (q+16#64) = w)
    (read : canonical (sitePC initial.rip 71) = true) :
    ∃ u, Replay initial.rip (continuation initial) s (kindTrace initial.rip q ++ checkSizeTrace initial.rip q) u ∧
      Cursor initial (longIdTarget w) u ∧
      u.mem = s.mem ∧ u.regs.r14 = q ∧ u.regs.rbp = w ∧
      u = checkSizeState initial.rip w (kindState initial.rip q 1#64 s) := by
  obtain ⟨a,pc⟩ := present_field entry cur result present byte read
  let t := kindState initial.rip q 1#64 s
  obtain ⟨same,ptr⟩ := kind_facts initial.rip q 1#64 s result
  rw [show nestedIdTarget 1#64 = 41 from rfl] at pc
  rw [← same] at value
  obtain ⟨b,done⟩ := checkSize_run entry pc ptr value read
  obtain ⟨saved,addr,len⟩ := size_facts initial.rip w t
  exact ⟨_,a.append b,done,saved.trans same,addr.trans ptr,len,rfl⟩

end Discv5.HandleMessage.X86_64
