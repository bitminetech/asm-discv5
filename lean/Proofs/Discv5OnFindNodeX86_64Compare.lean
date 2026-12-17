import Proofs.Discv5OnFindNodeX86_64Kind
namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (relative)

theorem compare_word (s : Cpu) (ea : Ea) (len : Nat) (live : Live s) (plain : ea.lock = false) :
    step ⟨.bin .cmp .q (.reg .rax) (.mem ea),len⟩ s =
      {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step,stopped_of_live live,plain,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,Regs.get,Value.trunc_q] <;> rfl

def duplicateNext (pos endAt : Address) : Site :=
  if (pos == endAt) then 23 else 42

def duplicateState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (duplicateNext pos endAt)}

def duplicateTrace (base addr : Address) := [readEvent base 40 addr 8,event base 41]

theorem duplicate_run {initial s : Cpu} {pos endAt addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 40 s) (arg : s.regs.rax = pos)
    (whereAt : s.regs.get .r15 + (13280 : Address) + (s.regs.get .rcx <<< 3) = addr)
    (word : s.mem.readSize .q addr = endAt)
    (valid : canonical (sitePC initial.rip 23) = true) :
    Replay initial.rip (continuation initial) s (duplicateTrace initial.rip addr) (duplicateState initial.rip pos endAt s) ∧
      Cursor initial (duplicateNext pos endAt) (duplicateState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 41}
  have op : instructionAt 40 = ⟨.bin .cmp .q (.reg .rax) (.mem (indexed .r15 .rcx 13280)),8⟩ := rfl
  have effect : step (instructionAt 40) s = t := by
    rw [op,compare_word _ _ _ cur.live rfl,indexed_addr,whereAt,word,arg,cur.pc,site_add _ 40 41 _ rfl]
  have obs : observe s (instructionAt 40) = readEvent initial.rip 40 addr 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,indexed_addr,whereAt,cur.pc,Size.bytes]
  have ct : Cursor initial 41 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.e.eval t.flags = (pos == endAt) := sub_zf pos endAt s.flags
  have path := ct.selectAt (yes := 23) (no := 42) entry 2 .e (-67) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def mismatchNext (pos endAt : Address) : Site :=
  if !(pos == endAt) then 78 else 76

def mismatchState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (mismatchNext pos endAt)}

def mismatchTrace (base addr : Address) := [readEvent base 74 addr 8,event base 75]

theorem mismatch_run {initial s : Cpu} {pos endAt addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 74 s) (arg : s.regs.rax = pos)
    (whereAt : s.regs.get .rsp + (0 : Address) = addr)
    (word : s.mem.readSize .q addr = endAt)
    (valid : canonical (sitePC initial.rip 78) = true) :
    Replay initial.rip (continuation initial) s (mismatchTrace initial.rip addr) (mismatchState initial.rip pos endAt s) ∧
      Cursor initial (mismatchNext pos endAt) (mismatchState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 75}
  have op : instructionAt 74 = ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rsp 0)),4⟩ := rfl
  have effect : step (instructionAt 74) s = t := by
    rw [op,compare_word _ _ _ cur.live rfl,relative_addr,whereAt,word,arg,cur.pc,site_add _ 74 75 _ rfl]
  have obs : observe s (instructionAt 74) = readEvent initial.rip 74 addr 8 := by
    unfold readEvent
    rw [op]
    simp only [observe,Discv5.NodeAdd.X86_64.observe,relative_addr,whereAt,cur.pc,Size.bytes]
  have ct : Cursor initial 75 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ne.eval t.flags = !(pos == endAt) := congrArg Bool.not (sub_zf pos endAt s.flags)
  have path := ct.selectAt (yes := 78) (no := 76) entry 2 .ne (11) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.OnFindNode.X86_64
