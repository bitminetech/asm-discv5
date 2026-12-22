import ImportedProofs.Secp256k1Sign.DatagramDataTraceX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 56000
set_option maxHeartbeats 6400000

variable {s t : Cpu}

theorem family_events (s : Cpu) (live : s.ms = none) :
    parentTrace familyTest s = [(s.rip,compareEvent,[⟨false,s.regs.r15+40,8⟩]),
      (s.rip+5,⟨.jcc .ne 16,2⟩,[])] := by
  rw [familyTest,parentTrace,compare_effect s live]
  change (_,_,[(⟨false,s.regs.r15 + 0#64 + 40,8⟩ : Crypto.ARM64.Imported.DataAccess)]) :: _ = _
  rw [BitVec.add_zero]
  rfl

theorem clear_events (s : Cpu) (live : s.ms = none) :
    parentTrace clear s =
      [(s.rip,⟨.mov .d (.mem (fromReg .r15 52)) (.imm 0),8⟩,[⟨true,s.regs.r15+52,4⟩]),
       (s.rip+8,⟨.mov .q (.mem (fromReg .r15 56)) (.imm 0),8⟩,[⟨true,s.regs.r15+56,8⟩])] := by
  have first : step ⟨.mov .d (.mem (fromReg .r15 52)) (.imm 0),8⟩ s =
      {s with rip := s.rip+8, mem := s.mem.writeSize .d (s.regs.r15+52) 0} := by
    simp [step,live,Cpu.readOperand,Cpu.writeOperand,Cpu.stopped,wellFormed2,
      Operand.isMem,Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,fromReg,Regs.get,Operand.locked]
    rfl
  rw [clear,parentTrace,first]
  change [(_,_,[(⟨true,s.regs.r15 + 0#64 + 52,4⟩ : Crypto.ARM64.Imported.DataAccess)]),
    (_,_,[(⟨true,s.regs.r15 + 0#64 + 56,8⟩ : Crypto.ARM64.Imported.DataAccess)])] = _
  rw [BitVec.add_zero]

theorem flag_events (s : Cpu) (v : Val) (live : s.ms = none) :
    parentTrace (testFlag v) s = [(s.rip,⟨.bin .cmp .q (.reg .rax) (.imm v),4⟩,[]),
      (s.rip+4,⟨.jcc .ne 7,2⟩,[])] := by
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.imm v),4⟩ s =
      {s with rip := s.rip + 4, flags := Flags.sub .q s.regs.rax v s.flags} := by
    simp [step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,Cpu.getReg,Regs.get,
      Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.locked,Operand.isMem]
  rw [testFlag,parentTrace,cmp]
  rfl

def SameInputs (s t : Cpu) : Block → Prop
  | .entry | .exit | .call _ => s.regs.rsp = t.regs.rsp
  | .family | .clear | .decode | .message => s.regs.r15 = t.regs.r15
  | .packet => s.regs.r15 = t.regs.r15 ∧ s.regs.rbx = t.regs.rbx
  | _ => True

theorem block_public (l : LinkLayout) (b : Block) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (same : SameInputs s t b) :
    parentTrace (block l b) s = parentTrace (block l b) t := by
  cases b with
  | entry => exact prepare_same l pc same ls lt
  | exit => exact RecordChange.X86_64.exit_public pc same ls lt
  | call e => rw [call_events,call_events,pc,show s.regs.rsp = t.regs.rsp from same]
  | family => rw [family_decoded,family_events s ls,family_events t lt,pc,
      show s.regs.r15 = t.regs.r15 from same]
  | clear => rw [clear_decoded,clear_events s ls,clear_events t lt,pc,
      show s.regs.r15 = t.regs.r15 from same]
  | packet =>
    obtain ⟨ctx,ev⟩ := same
    rw [packet_decoded,packet_events s ls,packet_events t lt,ctx,ev,pc]
  | decode => rw [decode_decoded,decode_events s ls,decode_events t lt,
      show s.regs.r15 = t.regs.r15 from same,pc]
  | message =>
    have a := reset_effect s ls
    have c := reset_effect t lt
    rw [message_decoded,parent_append,parent_append,flag_events _ _ a.2.1,
      flag_events _ _ c.2.1,a.1,c.1,reset_events s ls,reset_events t lt,
      show s.regs.r15 = t.regs.r15 from same,pc]
  | challenge => rw [challenge_decoded,flag_events s _ ls,flag_events t _ lt,pc]
  | status =>
    have status (u : Cpu) (ok : u.ms = none) :
        parentTrace (block l .status) u =
          [(u.rip,checkStatus,[]),(u.rip+3,⟨.jcc .ne 71,2⟩,[])] := by
      rw [block,parentTrace,step_test_reg_reg .q .rax .rax ok]
      rfl
    rw [status s ls,status t lt,pc]
  | afterMessage | afterChallenge =>
    simp only [block,parentTrace,pc]
    rfl

end Discv5.OnDatagram.X86_64
