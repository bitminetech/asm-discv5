import Proofs.Discv5PacketEncodeX86_64Entry

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

private def copyEA (base : GPR) (disp : Val) : Ea := {base := some base,disp}

def clearIV1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rbx + 552#64}, rip := u.rip + 7#64}
def clearIV2 (s : Cpu) : Cpu :=
  let u := clearIV1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 0#64}, rip := u.rip + 3#64}
def clearIVArgs (s : Cpu) : Cpu :=
  let u := clearIV2 s
  {u with regs := {u.regs with rdx := 16#64}, rip := u.rip + 5#64}

def clearIVTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rdi (copyEA .rbx 552), 7⟩),
   (clearIV1 s, ⟨.lea .q .rsi (copyEA .rbx 0), 3⟩),
   (clearIV2 s, ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩)]

theorem clearIV_path (rel : Relocations base p calls) (start : Cursor base calls 41 s) :
    let t := clearIVArgs s
    Path base s (clearIVTrace s) t ∧ Cursor base calls 44 t ∧
    t.regs.rdi = s.regs.rbx + 552#64 ∧
    t.regs.rsi = s.regs.rbx + 0#64 ∧ t.regs.rdx = 16#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := clearIV1 s
  have c1 : Cursor base calls 42 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 7#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rdi (copyEA .rbx 552), 7⟩ s = u1 := by
    rw [step_lea .q .rdi (copyEA .rbx 552) start.live rfl]
    have ea : (copyEA .rbx 552).offset s (s.rip + 7#64) = s.regs.rbx + 552#64 := by
      simp [copyEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,ea]
    simp [u1,clearIV1,Value.writeView_q,Regs.set]
  let u2 := clearIV2 s
  have c2 : Cursor base calls 43 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 3#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (copyEA .rbx 0), 3⟩ u1 = u2 := by
    rw [step_lea .q .rsi (copyEA .rbx 0) c1.live rfl]
    have ea : (copyEA .rbx 0).offset u1 (u1.rip + 3#64) = s.regs.rbx + 0#64 := by
      simp [copyEA,Ea.offset,Regs.get,u1,clearIV1]
    rw [show BitVec.ofNat 64 3 = 3#64 from rfl,ea]
    simp [u2,clearIV2,Value.writeView_q,Regs.set,u1]
  let u3 := clearIVArgs s
  have c3 : Cursor base calls 44 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 5#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩ u2 = u3 := by
    rw [step_mov_reg_imm .d .rdx 16 c2.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

def nonce1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rax + 3#64}, rip := u.rip + 4#64}
def nonce2 (s : Cpu) : Cpu :=
  let u := nonce1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 16#64}, rip := u.rip + 4#64}
def nonceArgs (s : Cpu) : Cpu :=
  let u := nonce2 s
  {u with regs := {u.regs with rdx := 12#64}, rip := u.rip + 5#64}

def nonceTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rdi (copyEA .rax 3), 4⟩),
   (nonce1 s, ⟨.lea .q .rsi (copyEA .rbx 16), 4⟩),
   (nonce2 s, ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩)]

theorem nonce_path (rel : Relocations base p calls) (start : Cursor base calls 52 s) :
    let t := nonceArgs s
    Path base s (nonceTrace s) t ∧ Cursor base calls 55 t ∧
    t.regs.rdi = s.regs.rax + 3#64 ∧
    t.regs.rsi = s.regs.rbx + 16#64 ∧ t.regs.rdx = 12#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := nonce1 s
  have c1 : Cursor base calls 53 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rdi (copyEA .rax 3), 4⟩ s = u1 := by
    rw [step_lea .q .rdi (copyEA .rax 3) start.live rfl]
    have ea : (copyEA .rax 3).offset s (s.rip + 4#64) = s.regs.rax + 3#64 := by
      simp [copyEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u1,nonce1,Value.writeView_q,Regs.set]
  let u2 := nonce2 s
  have c2 : Cursor base calls 54 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (copyEA .rbx 16), 4⟩ u1 = u2 := by
    rw [step_lea .q .rsi (copyEA .rbx 16) c1.live rfl]
    have ea : (copyEA .rbx 16).offset u1 (u1.rip + 4#64) = s.regs.rbx + 16#64 := by
      simp [copyEA,Ea.offset,Regs.get,u1,nonce1]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u2,nonce2,Value.writeView_q,Regs.set,u1]
  let u3 := nonceArgs s
  have c3 : Cursor base calls 55 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 5#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ u2 = u3 := by
    rw [step_mov_reg_imm .d .rdx 12 c2.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

def sender1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rsi := s.regs.rbx + 40#64}, rip := u.rip + 4#64}
def senderArgs (s : Cpu) : Cpu :=
  let u := sender1 s
  {u with regs := {u.regs with rdx := 32#64}, rip := u.rip + 5#64}

def senderTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rsi (copyEA .rbx 40), 4⟩),
   (sender1 s, ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩)]

theorem sender_path (rel : Relocations base p calls) (start : Cursor base calls 66 s) :
    let t := senderArgs s
    Path base s (senderTrace s) t ∧ Cursor base calls 68 t ∧
    t.regs.rdi = s.regs.rdi ∧
    t.regs.rsi = s.regs.rbx + 40#64 ∧ t.regs.rdx = 32#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := sender1 s
  have c1 : Cursor base calls 67 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rsi (copyEA .rbx 40), 4⟩ s = u1 := by
    rw [step_lea .q .rsi (copyEA .rbx 40) start.live rfl]
    have ea : (copyEA .rbx 40).offset s (s.rip + 4#64) = s.regs.rbx + 40#64 := by
      simp [copyEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u1,sender1,Value.writeView_q,Regs.set]
  let u2 := senderArgs s
  have c2 : Cursor base calls 68 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 5#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ u1 = u2 := by
    rw [step_mov_reg_imm .d .rdx 32 c1.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def signature1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rax + 2#64}, rip := u.rip + 4#64}
def signature2 (s : Cpu) : Cpu :=
  let u := signature1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 96#64}, rip := u.rip + 4#64}
def signatureArgs (s : Cpu) : Cpu :=
  let u := signature2 s
  {u with regs := {u.regs with rdx := 64#64}, rip := u.rip + 5#64}

def signatureTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rdi (copyEA .rax 2), 4⟩),
   (signature1 s, ⟨.lea .q .rsi (copyEA .rbx 96), 4⟩),
   (signature2 s, ⟨.mov .d (.reg .rdx) (.imm 64), 5⟩)]

theorem signature_path (rel : Relocations base p calls) (start : Cursor base calls 73 s) :
    let t := signatureArgs s
    Path base s (signatureTrace s) t ∧ Cursor base calls 76 t ∧
    t.regs.rdi = s.regs.rax + 2#64 ∧
    t.regs.rsi = s.regs.rbx + 96#64 ∧ t.regs.rdx = 64#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := signature1 s
  have c1 : Cursor base calls 74 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rdi (copyEA .rax 2), 4⟩ s = u1 := by
    rw [step_lea .q .rdi (copyEA .rax 2) start.live rfl]
    have ea : (copyEA .rax 2).offset s (s.rip + 4#64) = s.regs.rax + 2#64 := by
      simp [copyEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u1,signature1,Value.writeView_q,Regs.set]
  let u2 := signature2 s
  have c2 : Cursor base calls 75 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 4#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (copyEA .rbx 96), 4⟩ u1 = u2 := by
    rw [step_lea .q .rsi (copyEA .rbx 96) c1.live rfl]
    have ea : (copyEA .rbx 96).offset u1 (u1.rip + 4#64) = s.regs.rbx + 96#64 := by
      simp [copyEA,Ea.offset,Regs.get,u1,signature1]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u2,signature2,Value.writeView_q,Regs.set,u1]
  let u3 := signatureArgs s
  have c3 : Cursor base calls 76 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 5#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .d (.reg .rdx) (.imm 64), 5⟩ u2 = u3 := by
    rw [step_mov_reg_imm .d .rdx 64 c2.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

def ephemeral1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.rax}, rip := u.rip + 3#64}
def ephemeral2 (s : Cpu) : Cpu :=
  let u := ephemeral1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 160#64}, rip := u.rip + 7#64}
def ephemeralArgs (s : Cpu) : Cpu :=
  let u := ephemeral2 s
  {u with regs := {u.regs with rdx := 33#64}, rip := u.rip + 5#64}

def ephemeralTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩),
   (ephemeral1 s, ⟨.lea .q .rsi (copyEA .rbx 160), 7⟩),
   (ephemeral2 s, ⟨.mov .d (.reg .rdx) (.imm 33), 5⟩)]

theorem ephemeral_path (rel : Relocations base p calls) (start : Cursor base calls 77 s) :
    let t := ephemeralArgs s
    Path base s (ephemeralTrace s) t ∧ Cursor base calls 80 t ∧
    t.regs.rdi = s.regs.rax ∧
    t.regs.rsi = s.regs.rbx + 160#64 ∧ t.regs.rdx = 33#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := ephemeral1 s
  have c1 : Cursor base calls 78 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 3#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = u1 := by
    rw [step_mov_reg_reg .q .rdi .rax start.live]
    simp [u1,ephemeral1,Value.writeView_q,Cpu.getReg,Regs.get,Regs.set]
  let u2 := ephemeral2 s
  have c2 : Cursor base calls 79 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 7#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (copyEA .rbx 160), 7⟩ u1 = u2 := by
    rw [step_lea .q .rsi (copyEA .rbx 160) c1.live rfl]
    have ea : (copyEA .rbx 160).offset u1 (u1.rip + 7#64) = s.regs.rbx + 160#64 := by
      simp [copyEA,Ea.offset,Regs.get,u1,ephemeral1]
    rw [show BitVec.ofNat 64 7 = 7#64 from rfl,ea]
    simp [u2,ephemeral2,Value.writeView_q,Regs.set,u1]
  let u3 := ephemeralArgs s
  have c3 : Cursor base calls 80 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 5#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .d (.reg .rdx) (.imm 33), 5⟩ u2 = u3 := by
    rw [step_mov_reg_imm .d .rdx 33 c2.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

def idNonce1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rsi := s.regs.rbx + 72#64}, rip := u.rip + 4#64}
def idNonceArgs (s : Cpu) : Cpu :=
  let u := idNonce1 s
  {u with regs := {u.regs with rdx := 16#64}, rip := u.rip + 5#64}

def idNonceTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rsi (copyEA .rbx 72), 4⟩),
   (idNonce1 s, ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩)]

theorem idNonce_path (rel : Relocations base p calls) (start : Cursor base calls 87 s) :
    let t := idNonceArgs s
    Path base s (idNonceTrace s) t ∧ Cursor base calls 89 t ∧
    t.regs.rdi = s.regs.rdi ∧
    t.regs.rsi = s.regs.rbx + 72#64 ∧ t.regs.rdx = 16#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := idNonce1 s
  have c1 : Cursor base calls 88 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rsi (copyEA .rbx 72), 4⟩ s = u1 := by
    rw [step_lea .q .rsi (copyEA .rbx 72) start.live rfl]
    have ea : (copyEA .rbx 72).offset s (s.rip + 4#64) = s.regs.rbx + 72#64 := by
      simp [copyEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u1,idNonce1,Value.writeView_q,Regs.set]
  let u2 := idNonceArgs s
  have c2 : Cursor base calls 89 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 5#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩ u1 = u2 := by
    rw [step_mov_reg_imm .d .rdx 16 c1.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (.done _)),c2,rfl,rfl,rfl,rfl,rfl⟩

def wireIV1 (s : Cpu) : Cpu :=
  let u := s
  {u with regs := {u.regs with rdi := s.regs.r14 + 24#64}, rip := u.rip + 4#64}
def wireIV2 (s : Cpu) : Cpu :=
  let u := wireIV1 s
  {u with regs := {u.regs with rsi := s.regs.rbx + 0#64}, rip := u.rip + 3#64}
def wireIVArgs (s : Cpu) : Cpu :=
  let u := wireIV2 s
  {u with regs := {u.regs with rdx := 16#64}, rip := u.rip + 5#64}

def wireIVTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s, ⟨.lea .q .rdi (copyEA .r14 24), 4⟩),
   (wireIV1 s, ⟨.lea .q .rsi (copyEA .rbx 0), 3⟩),
   (wireIV2 s, ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩)]

theorem wireIV_path (rel : Relocations base p calls) (start : Cursor base calls 118 s) :
    let t := wireIVArgs s
    Path base s (wireIVTrace s) t ∧ Cursor base calls 121 t ∧
    t.regs.rdi = s.regs.r14 + 24#64 ∧
    t.regs.rsi = s.regs.rbx + 0#64 ∧ t.regs.rdx = 16#64 ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  let u1 := wireIV1 s
  have c1 : Cursor base calls 119 u1 := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have e0 : step ⟨.lea .q .rdi (copyEA .r14 24), 4⟩ s = u1 := by
    rw [step_lea .q .rdi (copyEA .r14 24) start.live rfl]
    have ea : (copyEA .r14 24).offset s (s.rip + 4#64) = s.regs.r14 + 24#64 := by
      simp [copyEA,Ea.offset,Regs.get]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl,ea]
    simp [u1,wireIV1,Value.writeView_q,Regs.set]
  let u2 := wireIV2 s
  have c2 : Cursor base calls 120 u2 := by
    refine ⟨start.live,?_,start.image⟩
    change u1.rip + 3#64 = _
    rw [c1.pc,sitePC,BitVec.add_assoc]
    rfl
  have e1 : step ⟨.lea .q .rsi (copyEA .rbx 0), 3⟩ u1 = u2 := by
    rw [step_lea .q .rsi (copyEA .rbx 0) c1.live rfl]
    have ea : (copyEA .rbx 0).offset u1 (u1.rip + 3#64) = s.regs.rbx + 0#64 := by
      simp [copyEA,Ea.offset,Regs.get,u1,wireIV1]
    rw [show BitVec.ofNat 64 3 = 3#64 from rfl,ea]
    simp [u2,wireIV2,Value.writeView_q,Regs.set,u1]
  let u3 := wireIVArgs s
  have c3 : Cursor base calls 121 u3 := by
    refine ⟨start.live,?_,start.image⟩
    change u2.rip + 5#64 = _
    rw [c2.pc,sitePC,BitVec.add_assoc]
    rfl
  have e2 : step ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩ u2 = u3 := by
    rw [step_mov_reg_imm .d .rdx 16 c2.live]; rfl
  exact ⟨start.more rel rfl e0 (c1.more rel rfl e1 (c2.more rel rfl e2 (.done _))),c3,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.X86_64
