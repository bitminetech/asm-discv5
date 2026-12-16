import Proofs.Discv5PacketEncodeX86_64Save

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private def flagField : Ea := {base := some .rbx, disp := 32}

def input7 (s : Cpu) : Cpu :=
  {(s) with regs := {(s).regs with rbx := s.regs.rdi}, rip := (s).rip + 3#64}
def input8 (s : Cpu) : Cpu :=
  {(input7 s) with regs := {(input7 s).regs with rbp := s.regs.rsi}, rip := (input7 s).rip + 3#64}
def input9 (s : Cpu) : Cpu :=
  {(input8 s) with regs := {(input8 s).regs with r12 := s.regs.rdx}, rip := (input8 s).rip + 3#64}
def input10 (s : Cpu) : Cpu :=
  {(input9 s) with regs := {(input9 s).regs with r13 := s.regs.rcx}, rip := (input9 s).rip + 3#64}
def input11 (s : Cpu) : Cpu :=
  {(input10 s) with regs := {(input10 s).regs with r14 := s.regs.r8}, rip := (input10 s).rip + 3#64}
def input12 (s : Cpu) (flag : Val) : Cpu :=
  {(input11 s) with regs := {(input11 s).regs with r15 := flag}, rip := (input11 s).rip + 4#64}
def inputs (s : Cpu) (flag : Val) : Cpu :=
  {(input12 s flag) with regs := {(input12 s flag).regs with rcx := 32#64}, rip := (input12 s flag).rip + 5#64}

def inputTrace (s : Cpu) (flag : Val) : List (Cpu × Instr) :=
  [(s, ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩),
   ((input7 s), ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩),
   ((input8 s), ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩),
   ((input9 s), ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩),
   ((input10 s), ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩),
   ((input11 s), ⟨.mov .q (.reg .r15) (.mem flagField), 4⟩),
   ((input12 s flag), ⟨.mov .d (.reg .rcx) (.imm 32), 5⟩)]

theorem input_path (rel : Relocations base p calls) (start : Cursor base calls 7 s)
    {flag : Val} (loaded : s.mem.readSize .q (s.regs.rdi + 32#64) = flag) :
    Path base s (inputTrace s flag) (inputs s flag) ∧ Cursor base calls 14 (inputs s flag) := by
  let a := input7 s
  have ca : Cursor base calls 8 a := by
    refine ⟨start.live, ?_, start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc, sitePC, BitVec.add_assoc]
    rfl
  let b := input8 s
  have cb : Cursor base calls 9 b := by
    refine ⟨start.live, ?_, start.image⟩
    change a.rip + 3#64 = _
    rw [ca.pc, sitePC, BitVec.add_assoc]
    rfl
  let c := input9 s
  have cc : Cursor base calls 10 c := by
    refine ⟨start.live, ?_, start.image⟩
    change b.rip + 3#64 = _
    rw [cb.pc, sitePC, BitVec.add_assoc]
    rfl
  let d := input10 s
  have cd : Cursor base calls 11 d := by
    refine ⟨start.live, ?_, start.image⟩
    change c.rip + 3#64 = _
    rw [cc.pc, sitePC, BitVec.add_assoc]
    rfl
  let e := input11 s
  have ce : Cursor base calls 12 e := by
    refine ⟨start.live, ?_, start.image⟩
    change d.rip + 3#64 = _
    rw [cd.pc, sitePC, BitVec.add_assoc]
    rfl
  let f := input12 s flag
  have cf : Cursor base calls 13 f := by
    refine ⟨start.live, ?_, start.image⟩
    change e.rip + 4#64 = _
    rw [ce.pc, sitePC, BitVec.add_assoc]
    rfl
  let g := inputs s flag
  have cg : Cursor base calls 14 g := by
    refine ⟨start.live, ?_, start.image⟩
    change f.rip + 5#64 = _
    rw [cf.pc, sitePC, BitVec.add_assoc]
    rfl
  have e0 : step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = a := by
    rw [step_mov_reg_reg .q .rbx .rdi start.live]
    simp [a,input7,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have e1 : step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ a = b := by
    rw [step_mov_reg_reg .q .rbp .rsi ca.live]
    simp [b,a,input8,input7,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have e2 : step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ b = c := by
    rw [step_mov_reg_reg .q .r12 .rdx cb.live]
    simp [c,b,input9,input8,input7,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have e3 : step ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ c = d := by
    rw [step_mov_reg_reg .q .r13 .rcx cc.live]
    simp [d,c,input10,input9,input8,input7,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have e4 : step ⟨.mov .q (.reg .r14) (.reg .r8), 3⟩ d = e := by
    rw [step_mov_reg_reg .q .r14 .r8 cd.live]
    simp [e,d,input11,input10,input9,input8,input7,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  have e5 : step ⟨.mov .q (.reg .r15) (.mem flagField), 4⟩ e = f := by
    rw [step_mov_reg_mem .q .r15 flagField ce.live rfl]
    have addr : flagField.addr e (e.rip + 4#64) = s.regs.rdi + 32#64 := by
      simp [flagField,Ea.addr,Ea.offset,e,input11,Regs.get,input10,input9,input8,input7]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,addr]
    simp [f,e,input12,input11,input10,input9,input8,input7,Value.writeView_q,Regs.get,Regs.set,loaded]
  have e6 : step ⟨.mov .d (.reg .rcx) (.imm 32), 5⟩ f = g := by
    rw [step_mov_reg_imm .d .rcx 32 cf.live]
    rfl
  refine ⟨?_, cg⟩
  exact (start.more rel rfl e0 (ca.more rel rfl e1
      (cb.more rel rfl e2 (cc.more rel rfl e3
      (cd.more rel rfl e4 (ce.more rel rfl e5
      (cf.more rel rfl e6 (.done _))))))))

theorem input_abi (s : Cpu) (flag : Val) :
    let t := inputs s flag
    t.regs.rbx = s.regs.rdi ∧
    t.regs.rbp = s.regs.rsi ∧
    t.regs.r12 = s.regs.rdx ∧
    t.regs.r13 = s.regs.rcx ∧
    t.regs.r14 = s.regs.r8 ∧
    t.regs.r15 = flag ∧ t.regs.rcx = 32#64 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
