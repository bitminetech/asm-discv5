import Proofs.Discv5PacketEncodeX86_64Word

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def fromMask1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rax}, rip := u.rip + 3#64}
def fromMask2 (s : Cpu) : Cpu :=
  let u := fromMask1 s
  {u with regs := {u.regs with rsi := s.regs.rsp + 544#64}, rip := u.rip + 8#64}
def fromMask3 (s : Cpu) : Cpu :=
  let u := fromMask2 s
  {u with regs := {u.regs with rdx := s.mem.readSize .q (s.regs.rsp + 2344#64)}, rip := u.rip + 8#64}
def fromMaskState (s : Cpu) : Cpu :=
  let u := fromMask3 s
  {u with regs := {u.regs with rdx := s.mem.readSize .q (s.regs.rsp + 2344#64) - 16#64}, rip := u.rip + 4#64, flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp + 2344#64)) 16#64 u.flags}

def fromMaskTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩),
   (fromMask1 s,⟨.lea .q .rsi (wordEA .rsp 544),8⟩),
   (fromMask2 s,⟨.mov .q (.reg .rdx) (.mem (wordEA .rsp 2344)),8⟩),
   (fromMask3 s,⟨.bin .sub .q (.reg .rdx) (.imm 16),4⟩)]

theorem fromMask_path (rel : Relocations base p calls) (start : Cursor base calls 122 s) :
    let t := fromMaskState s
    Path base s (fromMaskTrace s) t ∧ Cursor base calls 126 t ∧
    t.regs.rdi = s.regs.rax ∧
    t.regs.rsi = s.regs.rsp + 544#64 ∧
    t.regs.rdx = s.mem.readSize .q (s.regs.rsp + 2344#64) - 16#64 ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  let u1 := fromMask1 s
  have c1 : Cursor base calls 123 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : step ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩ s = u1 := by
    rw [step_mov_reg_reg .q .rdi .rax start.live]
    simp [u1,fromMask1,Value.writeView_q,Regs.set,Cpu.getReg,Regs.get]
  have e0 : Path base s [(s,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := fromMask2 s
  have c2 : Cursor base calls 124 u2 := by
    refine ⟨c1.live,?_,c1.image⟩
    change u1.rip + 8#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have a1 : step ⟨.lea .q .rsi (wordEA .rsp 544),8⟩ u1 = u2 := by
    rw [step_lea .q .rsi _ c1.live rfl]
    simp [u2,fromMask2,u1,fromMask1,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get]
  have e1 : Path base u1 [(u1,⟨.lea .q .rsi (wordEA .rsp 544),8⟩)] u2 :=
    c1.more rel rfl a1 (.done _)
  let u3 := fromMask3 s
  have c3 : Cursor base calls 125 u3 := by
    refine ⟨c2.live,?_,c2.image⟩
    change u2.rip + 8#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  have a2 : step ⟨.mov .q (.reg .rdx) (.mem (wordEA .rsp 2344)),8⟩ u2 = u3 := by
    rw [step_mov_reg_mem .q .rdx _ c2.live rfl]
    simp [u3,fromMask3,u2,fromMask2,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get,Ea.addr,fromMask1]
  have e2 : Path base u2 [(u2,⟨.mov .q (.reg .rdx) (.mem (wordEA .rsp 2344)),8⟩)] u3 :=
    c2.more rel rfl a2 (.done _)
  let u4 := fromMaskState s
  have c4 : Cursor base calls 126 u4 := by
    refine ⟨c3.live,?_,c3.image⟩
    change u3.rip + 4#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]; rfl
  have a3 : step ⟨.bin .sub .q (.reg .rdx) (.imm 16),4⟩ u3 = u4 := by
    rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ c3.live]
    simp [u4,fromMaskState,u3,fromMask3,Value.writeView_q,Regs.set,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get]
  have e3 : Path base u3 [(u3,⟨.bin .sub .q (.reg .rdx) (.imm 16),4⟩)] u4 :=
    c3.more rel rfl a3 (.done _)
  exact ⟨e0.append (e1.append (e2.append (e3))),c4,rfl,rfl,rfl,rfl,rfl⟩

def sealed1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.mem.readSize .q (s.regs.rsp + 2360#64)}, rip := u.rip + 8#64}
def sealed2 (s : Cpu) : Cpu :=
  let u := sealed1 s
  {u with regs := {u.regs with rsi := s.regs.rsp + 1064#64}, rip := u.rip + 8#64}
def sealedState (s : Cpu) : Cpu :=
  let u := sealed2 s
  {u with regs := {u.regs with rdx := s.mem.readSize .q (s.regs.rsp + 1056#64)}, rip := u.rip + 8#64}

def sealedTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.reg .rdi) (.mem (wordEA .rsp 2360)),8⟩),
   (sealed1 s,⟨.lea .q .rsi (wordEA .rsp 1064),8⟩),
   (sealed2 s,⟨.mov .q (.reg .rdx) (.mem (wordEA .rsp 1056)),8⟩)]

theorem sealed_path (rel : Relocations base p calls) (start : Cursor base calls 140 s) :
    let t := sealedState s
    Path base s (sealedTrace s) t ∧ Cursor base calls 143 t ∧
    t.regs.rdi = s.mem.readSize .q (s.regs.rsp + 2360#64) ∧
    t.regs.rsi = s.regs.rsp + 1064#64 ∧
    t.regs.rdx = s.mem.readSize .q (s.regs.rsp + 1056#64) ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  let u1 := sealed1 s
  have c1 : Cursor base calls 141 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 8#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have a0 : step ⟨.mov .q (.reg .rdi) (.mem (wordEA .rsp 2360)),8⟩ s = u1 := by
    rw [step_mov_reg_mem .q .rdi _ start.live rfl]
    simp [u1,sealed1,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get,Ea.addr]
  have e0 : Path base s [(s,⟨.mov .q (.reg .rdi) (.mem (wordEA .rsp 2360)),8⟩)] u1 :=
    start.more rel rfl a0 (.done _)
  let u2 := sealed2 s
  have c2 : Cursor base calls 142 u2 := by
    refine ⟨c1.live,?_,c1.image⟩
    change u1.rip + 8#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]; rfl
  have a1 : step ⟨.lea .q .rsi (wordEA .rsp 1064),8⟩ u1 = u2 := by
    rw [step_lea .q .rsi _ c1.live rfl]
    simp [u2,sealed2,u1,sealed1,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get]
  have e1 : Path base u1 [(u1,⟨.lea .q .rsi (wordEA .rsp 1064),8⟩)] u2 :=
    c1.more rel rfl a1 (.done _)
  let u3 := sealedState s
  have c3 : Cursor base calls 143 u3 := by
    refine ⟨c2.live,?_,c2.image⟩
    change u2.rip + 8#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]; rfl
  have a2 : step ⟨.mov .q (.reg .rdx) (.mem (wordEA .rsp 1056)),8⟩ u2 = u3 := by
    rw [step_mov_reg_mem .q .rdx _ c2.live rfl]
    simp [u3,sealedState,u2,sealed2,Value.writeView_q,Regs.set,wordEA,Ea.offset,Regs.get,Ea.addr,sealed1]
  have e2 : Path base u2 [(u2,⟨.mov .q (.reg .rdx) (.mem (wordEA .rsp 1056)),8⟩)] u3 :=
    c2.more rel rfl a2 (.done _)
  exact ⟨e0.append (e1.append (e2)),c3,rfl,rfl,rfl,rfl,rfl⟩

def bumpSize (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi + 2#64}, rip := s.rip+4#64,
          flags := Flags.add .q s.regs.rdi 2#64 s.flags}

theorem bump_path (rel : Relocations base p calls) (start : Cursor base calls 63 s) :
    let t := bumpSize s
    Path base s [(s,⟨.bin .add .q (.reg .rdi) (.imm 2),4⟩)] t ∧ Cursor base calls 64 t ∧
    t.regs.rdi = s.regs.rdi + 2#64 ∧ t.mem = s.mem := by
  have stepAt : step ⟨.bin .add .q (.reg .rdi) (.imm 2),4⟩ s = bumpSize s := by
    rw [Discv5.Bucket.X86_64.immediate_add _ _ _ _ start.live]
    simp [bumpSize,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.writeView_q]
  refine ⟨start.more rel rfl stepAt (.done _),⟨start.live,?_,start.image⟩,rfl,rfl⟩
  change s.rip + 4#64 = _
  rw [start.pc,sitePC,BitVec.add_assoc]; rfl

end Discv5.PacketEncode.X86_64
