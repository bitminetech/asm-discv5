import Proofs.Discv5EntrySetX86_64Status

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxHeartbeats 500000

def shiftStarted (initial s : Cpu) : Cpu :=
  let loaded := movePC s .rax (s.mem.readSize .q s.regs.rsp) (sitePC initial.rip 43)
  {loaded with rip := sitePC initial.rip 44, mem := loaded.mem.writeSize .q (s.regs.rsp+8#64) loaded.regs.rax}

theorem start_shift {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 42 s) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 42,4,some (s.regs.rsp,8),none⟩,
       .caller ⟨sitePC initial.rip 43,5,none,some (s.regs.rsp+8#64,8)⟩] (shiftStarted initial s) := by
  let u := movePC s .rax (s.mem.readSize .q s.regs.rsp) (sitePC initial.rip 43)
  have first := word_read_at (j:=43) entry cursor .rax {base := some .rsp} s.regs.rsp 4 rfl rfl
    (by simp [Ea.addr,Ea.offset,Regs.get]) (by decide)
  have uc : Cursor initial.rip 43 u := ⟨cursor.loaded,cursor.live,rfl⟩
  have second := word_write_at (j:=44) entry uc .rax {base := some .rsp,disp := 8} (s.regs.rsp+8#64) 5 rfl rfl
    (by simp [Ea.addr,Ea.offset,u,movePC,Regs.get,Regs.set]) (by decide)
  exact first.append second

def countCommitted (initial s : Cpu) : Cpu :=
  let a := stackArithmetic s initial.rip 54 0#64 true
  let b := movePC a .rax (a.mem.readSize .q s.regs.rsp) (sitePC initial.rip 55)
  {b with rip := sitePC initial.rip 56, mem := b.mem.writeSize .q (countAddress initial) b.regs.rax}

theorem commit_count {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 53 s) (datum : DataFrame initial s.mem)
    (args : LiveArguments initial s) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 53,4,some (s.regs.rsp,8),some (s.regs.rsp,8)⟩,
       .caller ⟨sitePC initial.rip 54,4,some (s.regs.rsp,8),none⟩,
       .caller ⟨sitePC initial.rip 55,7,none,some (countAddress initial,8)⟩]
       (countCommitted initial s) := by
  let a := stackArithmetic s initial.rip 54 0#64 true
  let b := movePC a .rax (a.mem.readSize .q s.regs.rsp) (sitePC initial.rip 55)
  have first := stack_arithmetic (j:=54) entry cursor true 0#64 4 rfl (by decide)
  rw [BitVec.add_zero] at first
  have span : Span (stack initial) (s.regs.rsp+0#64) 8 := by
    rw [args.sp,BitVec.add_zero]
    simpa using workspace_span entry (off:=0) (width:=8) (by decide)
  have aframe : DataFrame initial a.mem :=
    datum.store _ _ 8 (.inl span)
  have ac : Cursor initial.rip 54 a := ⟨aframe.caller entry,cursor.live,rfl⟩
  have second := word_read_at (j:=55) entry ac .rax {base := some .rsp} s.regs.rsp 4 rfl rfl
    (by simp [Ea.addr,Ea.offset,a,stackArithmetic,Regs.get]) (by decide)
  have bc : Cursor initial.rip 55 b := ⟨aframe.caller entry,cursor.live,rfl⟩
  have address : ({base := some .rbx,disp := 496} : Ea).addr b (b.rip+7#64) = countAddress initial := by
    simp [Ea.addr,Ea.offset,b,a,stackArithmetic,movePC,Regs.get,Regs.set,args.state,countAddress,countOffset]
  have third := word_write_at (j:=56) entry bc .rax {base := some .rbx,disp := 496} (countAddress initial) 7
    rfl rfl address (by decide)
  exact first.append (second.append third)

end Discv5.EntrySet.X86_64
