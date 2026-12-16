import Proofs.Discv5PacketEncodeX86_64SeqArgs

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private def argEA (base : GPR) (disp : Val) : Ea := {base := some base,disp}

def ctr1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rbp}, rip := u.rip + 3#64}
def ctr2 (s : Cpu) : Cpu :=
  let u := ctr1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 0#64}, rip := u.rip + 3#64}
def ctr3 (s : Cpu) : Cpu :=
  let u := ctr2 s
  {u with regs := {u.regs with rdx := s.regs.rsp + 0#64}, rip := u.rip + 4#64}
def ctrArgs (s : Cpu) : Cpu :=
  let u := ctr3 s
  {u with regs := {u.regs with rcx := s.regs.rsp + 520#64}, rip := u.rip + 8#64}

def ctrTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩),
   (ctr1 s, ⟨.lea .q .rsi (argEA .rbx 0), 3⟩),
   (ctr2 s, ⟨.lea .q .rdx (argEA .rsp 0), 4⟩),
   (ctr3 s, ⟨.lea .q .rcx (argEA .rsp 520), 8⟩)]

theorem ctr_path (rel : Relocations base p calls) (start : Cursor base calls 110 s) :
    let t := ctrArgs s
    Path base s (ctrTrace s) t ∧ Cursor base calls 114 t ∧
    t.regs.rdi = s.regs.rbp ∧
    t.regs.rsi = s.regs.rbx + 0#64 ∧
    t.regs.rdx = s.regs.rsp + 0#64 ∧
    t.regs.rcx = s.regs.rsp + 520#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := ctr1 s
  have c1 : Cursor base calls 111 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = u1 := by
    rw [step_mov_reg_reg .q .rdi .rbp start.live]
    simp [u1,ctr1,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  let u2 := ctr2 s
  have c2 : Cursor base calls 112 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 3#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (argEA .rbx 0), 3⟩ u1 = u2 := by
    rw [step_lea .q .rsi (argEA .rbx 0) c1.live rfl]
    have ea : (argEA .rbx 0).offset u1 (u1.rip + 3#64) = s.regs.rbx + 0#64 := by
      simp [argEA,Ea.offset,Regs.get,u1,ctr1]
    rw [show BitVec.ofNat 64 3 = 3#64 from rfl,ea]
    simp [u2,ctr2,Value.writeView_q,Regs.set,u1]
  let u3 := ctr3 s
  have c3 : Cursor base calls 113 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 4#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.lea .q .rdx (argEA .rsp 0), 4⟩ u2 = u3 := by
    rw [step_lea .q .rdx (argEA .rsp 0) c2.live rfl]
    have ea : (argEA .rsp 0).offset u2 (u2.rip + 4#64) = s.regs.rsp + 0#64 := by
      simp [argEA,Ea.offset,Regs.get,u2,ctr1,ctr2]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u3,ctr3,Value.writeView_q,Regs.set,u2]
  let u4 := ctrArgs s
  have c4 : Cursor base calls 114 u4 := by
    refine ⟨start.live,?_,start.image⟩
    change u3.rip + 8#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]
    rfl
  have e3 : step ⟨.lea .q .rcx (argEA .rsp 520), 8⟩ u3 = u4 := by
    rw [step_lea .q .rcx (argEA .rsp 520) c3.live rfl]
    have ea : (argEA .rsp 520).offset u3 (u3.rip + 8#64) = s.regs.rsp + 520#64 := by
      simp [argEA,Ea.offset,Regs.get,u3,ctr1,ctr2,ctr3]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl,ea]
    simp [u4,ctrArgs,Value.writeView_q,Regs.set,u3]
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (c3.more rel rfl e3 (.done _)))),c4,rfl,rfl,rfl,rfl,rfl,rfl⟩

def gcm1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.r12}, rip := u.rip + 3#64}
def gcm2 (s : Cpu) : Cpu :=
  let u := gcm1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 16#64}, rip := u.rip + 4#64}
def gcm3 (s : Cpu) : Cpu :=
  let u := gcm2 s
  {u with regs := {u.regs with rdx := s.regs.r13}, rip := u.rip + 3#64}
def gcm4 (s : Cpu) : Cpu :=
  let u := gcm3 s
  {u with regs := {u.regs with rcx := s.regs.rbx + 528#64}, rip := u.rip + 7#64}
def gcmArgs (s : Cpu) : Cpu :=
  let u := gcm4 s
  {u with regs := {u.regs with r8 := s.regs.rsp + 1040#64}, rip := u.rip + 8#64}

def gcmTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩),
   (gcm1 s, ⟨.lea .q .rsi (argEA .rbx 16), 4⟩),
   (gcm2 s, ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩),
   (gcm3 s, ⟨.lea .q .rcx (argEA .rbx 528), 7⟩),
   (gcm4 s, ⟨.lea .q .r8 (argEA .rsp 1040), 8⟩)]

theorem gcm_path (rel : Relocations base p calls) (start : Cursor base calls 134 s) :
    let t := gcmArgs s
    Path base s (gcmTrace s) t ∧ Cursor base calls 139 t ∧
    t.regs.rdi = s.regs.r12 ∧
    t.regs.rsi = s.regs.rbx + 16#64 ∧
    t.regs.rdx = s.regs.r13 ∧
    t.regs.rcx = s.regs.rbx + 528#64 ∧
    t.regs.r8 = s.regs.rsp + 1040#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := gcm1 s
  have c1 : Cursor base calls 135 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = u1 := by
    rw [step_mov_reg_reg .q .rdi .r12 start.live]
    simp [u1,gcm1,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  let u2 := gcm2 s
  have c2 : Cursor base calls 136 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (argEA .rbx 16), 4⟩ u1 = u2 := by
    rw [step_lea .q .rsi (argEA .rbx 16) c1.live rfl]
    have ea : (argEA .rbx 16).offset u1 (u1.rip + 4#64) = s.regs.rbx + 16#64 := by
      simp [argEA,Ea.offset,Regs.get,u1,gcm1]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u2,gcm2,Value.writeView_q,Regs.set,u1]
  let u3 := gcm3 s
  have c3 : Cursor base calls 137 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 3#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ u2 = u3 := by
    rw [step_mov_reg_reg .q .rdx .r13 c2.live]
    simp [u3,gcm3,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set,u2,gcm1,gcm2]
  let u4 := gcm4 s
  have c4 : Cursor base calls 138 u4 := by
    refine ⟨start.live,?_,start.image⟩
    change u3.rip + 7#64 = _
    rw [c3.pc,sitePC,BitVec.add_assoc]
    rfl
  have e3 : step ⟨.lea .q .rcx (argEA .rbx 528), 7⟩ u3 = u4 := by
    rw [step_lea .q .rcx (argEA .rbx 528) c3.live rfl]
    have ea : (argEA .rbx 528).offset u3 (u3.rip + 7#64) = s.regs.rbx + 528#64 := by
      simp [argEA,Ea.offset,Regs.get,u3,gcm1,gcm2,gcm3]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,ea]
    simp [u4,gcm4,Value.writeView_q,Regs.set,u3]
  let u5 := gcmArgs s
  have c5 : Cursor base calls 139 u5 := by
    refine ⟨start.live,?_,start.image⟩
    change u4.rip + 8#64 = _
    rw [c4.pc,sitePC,BitVec.add_assoc]
    rfl
  have e4 : step ⟨.lea .q .r8 (argEA .rsp 1040), 8⟩ u4 = u5 := by
    rw [step_lea .q .r8 (argEA .rsp 1040) c4.live rfl]
    have ea : (argEA .rsp 1040).offset u4 (u4.rip + 8#64) = s.regs.rsp + 1040#64 := by
      simp [argEA,Ea.offset,Regs.get,u4,gcm1,gcm2,gcm3,gcm4]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl,ea]
    simp [u5,gcmArgs,Value.writeView_q,Regs.set,u4]
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (c3.more rel rfl e3 (c4.more rel rfl e4 (.done _))))),c5,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def toMask1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rsp + 24#64}, rip := u.rip + 5#64}
def toMask2 (s : Cpu) : Cpu :=
  let u := toMask1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 568#64}, rip := u.rip + 7#64}
def toMaskArgs (s : Cpu) : Cpu :=
  let u := toMask2 s
  {u with regs := {u.regs with rdx := s.regs.rcx}, rip := u.rip + 3#64}

def toMaskTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rdi (argEA .rsp 24), 5⟩),
   (toMask1 s, ⟨.lea .q .rsi (argEA .rbx 568), 7⟩),
   (toMask2 s, ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩)]

theorem toMask_path (rel : Relocations base p calls) (start : Cursor base calls 106 s) :
    let t := toMaskArgs s
    Path base s (toMaskTrace s) t ∧ Cursor base calls 109 t ∧
    t.regs.rdi = s.regs.rsp + 24#64 ∧
    t.regs.rsi = s.regs.rbx + 568#64 ∧
    t.regs.rdx = s.regs.rcx ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := toMask1 s
  have c1 : Cursor base calls 107 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 5#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rdi (argEA .rsp 24), 5⟩ s = u1 := by
    rw [step_lea .q .rdi (argEA .rsp 24) start.live rfl]
    have ea : (argEA .rsp 24).offset s (s.rip + 5#64) = s.regs.rsp + 24#64 := by
      simp [argEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 5 = 5#64 from rfl,ea]
    simp [u1,toMask1,Value.writeView_q,Regs.set]
  let u2 := toMask2 s
  have c2 : Cursor base calls 108 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 7#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (argEA .rbx 568), 7⟩ u1 = u2 := by
    rw [step_lea .q .rsi (argEA .rbx 568) c1.live rfl]
    have ea : (argEA .rbx 568).offset u1 (u1.rip + 7#64) = s.regs.rbx + 568#64 := by
      simp [argEA,Ea.offset,Regs.get,u1,toMask1]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,ea]
    simp [u2,toMask2,Value.writeView_q,Regs.set,u1]
  let u3 := toMaskArgs s
  have c3 : Cursor base calls 109 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 3#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩ u2 = u3 := by
    rw [step_mov_reg_reg .q .rdx .rcx c2.live]
    simp [u3,toMaskArgs,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set,u2,toMask1,toMask2]
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
