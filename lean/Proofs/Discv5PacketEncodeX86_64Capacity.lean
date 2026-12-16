import Proofs.Discv5PacketEncodeX86_64Limit

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private theorem low_step {i : Site} (rel : Relocations base p calls) (start : Cursor base calls i s)
    (canon : canonical (sitePC base 147) = true)
    (no : Site) (delta a b : Val)
    (op : (instructions base p)[i.val]! = ⟨.jcc .b delta,6⟩)
    (flags : Cc.b.eval s.flags = decide (a < b))
    (jump : BitVec.ofNat 64 offsets[i.val]! + 6#64 + delta = BitVec.ofNat 64 offsets[147]!)
    (fall : BitVec.ofNat 64 offsets[i.val]! + 6#64 = BitVec.ofNat 64 offsets[no.val]!) :
    let dst : Site := if a < b then 147 else no
    Path base s [(s,⟨.jcc .b delta,6⟩)] (s.setRip (sitePC base dst)) ∧
    Cursor base calls dst (s.setRip (sitePC base dst)) := by
  have dest : s.rip + 6#64 + delta = sitePC base 147 := by
    rw [start.pc,sitePC,BitVec.add_assoc base,BitVec.add_assoc base,jump]; rfl
  have next : s.rip + 6#64 = sitePC base no := by
    rw [start.pc,sitePC,BitVec.add_assoc,fall]; rfl
  have run : step ⟨.jcc .b delta,6⟩ s = s.setRip (sitePC base (if a < b then 147 else no)) := by
    have allowed : canonical (s.rip+6#64+delta) = true := dest.symm ▸ canon
    rw [step_jcc .b delta start.live (fun _ => allowed),flags]
    by_cases h : a < b
    · rw [decide_eq_true h,if_pos h]
      change s.setRip (s.rip+6#64+delta) = _
      rw [dest]
    · rw [decide_eq_false h,if_neg h]
      change s.setRip (s.rip+6#64) = _
      rw [next]
  exact ⟨start.more rel op run (.done _),start.live,rfl,start.image⟩

def smallStatus (s : Cpu) : Cpu := {s with regs := {s.regs with rax := 1}, rip := s.rip+5#64}
def capacityRead (s : Cpu) (cap : Val) : Cpu :=
  let a := smallStatus s
  {a with regs := {a.regs with rdx := cap},rip := a.rip+3#64}
def capacitySub (s : Cpu) (cap : Val) : Cpu :=
  let b := capacityRead s cap
  {b with regs := {b.regs with rdx := cap-24#64},flags := Flags.sub .q cap 24#64 b.flags,rip := b.rip+4#64}

def capacitySite (cap total : Val) : Site :=
  if cap < 24#64 then 147 else if cap - 24#64 < total then 147 else 41

def capacityMid (base : Val) (s : Cpu) (cap : Val) :=
  (capacitySub s cap).setRip (sitePC base 39)
def capacityCmp (base : Val) (s : Cpu) (cap : Val) :=
  compared (capacityMid base s cap) (cap-24#64) s.regs.rcx 3

def capacityState (base : Val) (s : Cpu) (cap : Val) :=
  if cap < 24#64 then (capacitySub s cap).setRip (sitePC base 147)
  else (capacityCmp base s cap).setRip (sitePC base (if cap-24#64 < s.regs.rcx then 147 else 41))

def capacityTrace (base : Val) (s : Cpu) (cap : Val) : List (Cpu × Instr) :=
  let first : List (Cpu × Instr) :=
    [(s,⟨.mov .d (.reg .rax) (.imm 1),5⟩),
     (smallStatus s,⟨.mov .q (.reg .rdx) (.mem (atReg .r14 0)),3⟩),
     (capacityRead s cap,⟨.bin .sub .q (.reg .rdx) (.imm 24),4⟩),
     (capacitySub s cap,⟨.jcc .b 564,6⟩)]
  if cap < 24#64 then first else first ++
    [(capacityMid base s cap,⟨.bin .cmp .q (.reg .rdx) (.reg .rcx),3⟩),
     (capacityCmp base s cap,⟨.jcc .b 555,6⟩)]

theorem capacity_path (rel : Relocations base p calls) (start : Cursor base calls 35 s)
    (canon : canonical (sitePC base 147) = true)
    {cap : Val} (loaded : s.mem.readSize .q s.regs.r14 = cap) :
    Path base s (capacityTrace base s cap) (capacityState base s cap) ∧
    Cursor base calls (capacitySite cap s.regs.rcx) (capacityState base s cap) := by
  let a := smallStatus s
  let b := capacityRead s cap
  let c := capacitySub s cap
  let d := capacityMid base s cap
  let e := capacityCmp base s cap
  have ca : Cursor base calls 36 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 5#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have cb : Cursor base calls 37 b := by
    refine ⟨start.live,?_,start.image⟩
    change a.rip + 3#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]; rfl
  have cc : Cursor base calls 38 c := by
    refine ⟨start.live,?_,start.image⟩
    change b.rip + 4#64 = _
    rw [cb.pc,sitePC,BitVec.add_assoc]; rfl
  have status : step ⟨.mov .d (.reg .rax) (.imm 1),5⟩ s = a := by
    rw [step_mov_reg_imm .d .rax 1 start.live]; rfl
  have load : step ⟨.mov .q (.reg .rdx) (.mem (atReg .r14 0)),3⟩ a = b := by
    rw [step_mov_reg_mem .q .rdx _ ca.live rfl]
    simp [atReg,Ea.addr,Ea.offset,Regs.get,a,b,capacityRead,smallStatus,Value.writeView_q,Regs.set,loaded]
  have sub : step ⟨.bin .sub .q (.reg .rdx) (.imm 24),4⟩ b = c := by
    rw [Discv5.Bucket.X86_64.immediate_sub _ _ _ _ cb.live]
    simp [b,c,capacityRead,capacitySub,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.writeView_q]
  have first : Path base s
      [(s,⟨.mov .d (.reg .rax) (.imm 1),5⟩),(a,⟨.mov .q (.reg .rdx) (.mem (atReg .r14 0)),3⟩),
       (b,⟨.bin .sub .q (.reg .rdx) (.imm 24),4⟩)] c :=
    start.more rel rfl status (ca.more rel rfl load (cb.more rel rfl sub (.done _)))
  have guard := low_step rel cc canon 39 564 cap 24#64 rfl (is_below _ _ b.flags) rfl rfl
  by_cases short : cap < 24#64
  · simp only [capacityTrace,capacityState,capacitySite,if_pos short] at guard ⊢
    exact ⟨first.append guard.1,guard.2⟩
  simp only [capacityTrace,capacityState,capacitySite,if_neg short] at guard ⊢
  have cd : Cursor base calls 39 d := guard.2
  have ce : Cursor base calls 40 e := by
    refine ⟨start.live,?_,start.image⟩
    change d.rip + 3#64 = _
    rw [cd.pc,sitePC,BitVec.add_assoc]; rfl
  have cmp : step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx),3⟩ d = e := by
    rw [step_cmp_reg_reg .q .rdx .rcx cd.live]
    simp only [Cpu.getReg,Value.trunc_q]
    rfl
  have last := low_step rel ce canon 41 555 (cap-24#64) s.regs.rcx rfl (is_below _ _ d.flags) rfl rfl
  exact ⟨(first.append guard.1).append (cd.more rel rfl cmp last.1),last.2⟩

theorem capacity_result (base : Val) (s : Cpu) (cap : Val) :
    let t := capacityState base s cap
    t.regs.rax = 1#64 ∧ t.regs.rcx = s.regs.rcx ∧ t.regs.r14 = s.regs.r14 ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  dsimp only [capacityState]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
