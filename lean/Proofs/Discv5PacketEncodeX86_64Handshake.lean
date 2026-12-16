import Proofs.Discv5PacketEncodeX86_64Dispatch

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private def countField : Ea := {base := some .rbx,disp := 216}

def recordCount (s : Cpu) (n : Val) : Cpu :=
  {s with regs := {s.regs with rcx := n}, rip := s.rip + 7#64}

def authAdded (s : Cpu) (n : Val) : Cpu :=
  {s with regs := {s.regs with rcx := n+131#64}, flags := Flags.add .q n 131 s.flags, rip := s.rip + 7#64}

def handshakeState (base : Val) (s : Cpu) (n : Val) :=
  let a := recordCount s n
  if 300#64 < n then selected a n 300 (sitePC base 146)
  else authAdded (selected a n 300 (sitePC base 24)) n

def handshakeTrace (base : Val) (s : Cpu) (n : Val) : List (Cpu × Instr) :=
  let a := recordCount s n
  let first : List (Cpu × Instr) := [(s,⟨.mov .q (.reg .rcx) (.mem countField),7⟩)]
  let test := compareTrace a .rcx 300 .a 634 7 6
  if 300#64 < n then first ++ test
  else first ++ (test ++ [(selected a n 300 (sitePC base 24),⟨.bin .add .q (.reg .rcx) (.imm 131),7⟩)])

theorem handshake_path (rel : Relocations base p calls) (start : Cursor base calls 21 s)
    {n : Val} (canon : ∀ i, canonical (sitePC base i) = true)
    (loaded : s.mem.readSize .q (s.regs.rbx+216#64) = n) :
    Path base s (handshakeTrace base s n) (handshakeState base s n) ∧
    Cursor base calls (if 300#64 < n then 146 else 25) (handshakeState base s n) := by
  let a := recordCount s n
  let b := selected a n 300 (sitePC base 24)
  have ca : Cursor base calls 22 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 7#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]; rfl
  have effect : step ⟨.mov .q (.reg .rcx) (.mem countField),7⟩ s = a := by
    rw [step_mov_reg_mem .q .rcx _ start.live rfl]
    have addr : countField.addr s (s.rip+7#64) = s.regs.rbx+216#64 := by
      simp [countField,Ea.addr,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,addr]
    simp [a,recordCount,Value.writeView_q,Regs.set,loaded]
  have first : Path base s [(s,⟨.mov .q (.reg .rcx) (.mem countField),7⟩)] a := start.more rel rfl effect (.done _)
  by_cases large : 300#64 < n
  · simp only [handshakeTrace,handshakeState,if_pos large]
    have test := compare_branch rel ca 23 146 .rcx 300 .a 634 7 6 true rfl rfl
      (by rw [is_higher]; exact decide_eq_true large) rfl rfl (canon _)
    exact ⟨first.append test.1,test.2⟩
  simp only [handshakeTrace,handshakeState,if_neg large]
  have test := compare_branch rel ca 23 24 .rcx 300 .a 634 7 6 false rfl rfl
    (by rw [is_higher]; exact decide_eq_false large) rfl rfl (canon _)
  have cb : Cursor base calls 24 b := test.2
  have add : step ⟨.bin .add .q (.reg .rcx) (.imm 131),7⟩ b = authAdded b n := by
    rw [Discv5.Bucket.X86_64.immediate_add _ _ _ _ cb.live]
    simp [authAdded,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.writeView_q]
    exact ⟨rfl,rfl⟩
  have last : Path base b [(b,⟨.bin .add .q (.reg .rcx) (.imm 131),7⟩)] (authAdded b n) := cb.more rel rfl add (.done _)
  refine ⟨first.append (test.1.append last),start.live,?_,start.image⟩
  change b.rip + 7#64 = _
  rw [cb.pc,sitePC,BitVec.add_assoc]; rfl

theorem handshake_result (base : Val) (s : Cpu) (n : Val) :
    let t := handshakeState base s n
    t.regs.rcx = (if 300#64 < n then n else n+131#64) ∧
    t.regs.r15 = s.regs.r15 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧
    t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem := by
  dsimp only [handshakeState]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
