import Proofs.Discv5EntrySetX86_64Shift

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

theorem full_status {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 72 s) :
    Replay initial.rip (continuation initial) s [marked initial.rip 72]
      (movePC s .rax 1#64 (sitePC initial.rip 73)) :=
  imm_at (j:=73) entry cursor .rax 1#64 5 rfl (by decide)

def successStatus (base : Address) (s : Cpu) : Cpu :=
  (zeroed base 71 s .rax).setRip (sitePC base 73)

theorem success_status {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 70 s) :
    Replay initial.rip (continuation initial) s [marked initial.rip 70,marked initial.rip 71]
      (successStatus initial.rip s) := by
  let u := zeroed initial.rip 71 s .rax
  have next : Cursor initial.rip 71 u := ⟨cursor.loaded,cursor.live,rfl⟩
  exact (zero_at (j:=71) entry cursor .rax 2 rfl (by decide)).append
    (jump_at (j:=73) entry next 5#64 rfl (by decide))

theorem recover_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 65 s) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 65,5,some (s.regs.rsp+16#64,8),none⟩]
      (movePC s .rax (s.mem.readSize .q (s.regs.rsp+16#64)) (sitePC initial.rip 66)) := by
  apply word_read_at (j:=66) entry cursor .rax {base:=some .rsp,disp:=16} (s.regs.rsp+16#64) 5 rfl rfl
  · simp [Ea.addr,Ea.offset,Regs.get]
  · decide

end Discv5.EntrySet.X86_64
