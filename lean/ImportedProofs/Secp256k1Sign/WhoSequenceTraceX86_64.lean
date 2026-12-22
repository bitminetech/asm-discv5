import ImportedProofs.Secp256k1Sign.WhoDecisionX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view)
open Discv5.RecordBuild.X86_64 (parent_append)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 3600000

variable {l : LinkLayout} {a b : Authority} {s t u z : Cpu} {i k : Input}
    {xs : List RequestFind.X86_64.Access}


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_imm from ImportedProofs.Secp256k1Sign.WhoDrawX86_64

variable {pt qt : Vector UInt8 33} {sig sig' : ByteArray}

theorem descriptor_events (s : Cpu) (ok : s.ms = none) :
    parentTrace attachArgs s =
      [(s.rip,⟨.lea .q .rax (fromReg .r12 200),8⟩,[]),
       (s.rip + 8,⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,[⟨true,s.regs.r12 + 216,8⟩]),
       (s.rip + 8 + 8,⟨.mov .q (.mem (fromReg .rax 0)) (.imm 324),7⟩,[⟨true,s.regs.r12 + 200,8⟩]),
       (s.rip + 8 + 8 + 7,⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,[⟨true,s.regs.r12 + 208,8⟩]),
       (s.rip + 8 + 8 + 7 + 8,⟨.mov .q (.reg .rax) (.mem (fromReg .r15 224)),7⟩,
        [⟨false,s.regs.r15 + 224,8⟩])] := by
  rw [attachArgs,parentTrace,step_lea .q .rax _ ok rfl,
    parentTrace,store_imm _ _ 0 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 324 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 24 _ (by exact ok) rfl,
    show s.regs.r12 + 216 = s.regs.r12 + 0#64 + 200 + 0#64 + 16 by simp [BitVec.add_assoc],
    show s.regs.r12 + 200 = s.regs.r12 + 0#64 + 200 + 0#64 + 0 by simp,
    show s.regs.r12 + 208 = s.regs.r12 + 0#64 + 200 + 0#64 + 8 by simp [BitVec.add_assoc],
    show s.regs.r15 + 224 = s.regs.r15 + 0#64 + 224 by simp]
  rfl

theorem sequence_events (s : Cpu) (live : s.ms = none) :
    parentTrace sequenceTest s =
      [(s.rip,compareSequence,[⟨false,s.regs.rbp + 104,8⟩]),
       (s.rip + 4,⟨.jcc .ae 35,2⟩,[])] := by
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have cmp : step compareSequence s = compared s := by
    simp [compareSequence,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Value.trunc,Size.mask,mask,
      Ea.addr,Ea.offset,Regs.get,fromReg,compared,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
      wellFormed2,Operand.locked,Operand.isMem]
  rw [sequenceTest,parentTrace,cmp,show s.regs.rbp + 104 = s.regs.rbp + 0#64 + 104 by simp]
  rfl

theorem AtSequence.events (l : LinkLayout) (a : AtSequence s i j pt keys sig t)
    (b : AtSequence u k j qt keys' sig' z) (pc : s.rip = u.rip)
    (pub : SearchPublic i k) :
    parentTrace (block l (.test .attach)) t = parentTrace (block l (.test .attach)) z := by
  obtain ⟨ip,live,_,_,_,_,_,state,_⟩ := prepare_attach t a.active.live
  obtain ⟨jp,other,_,_,_,_,_,state',_⟩ := prepare_attach z b.active.live
  have hdr : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.context
  rw [show block l (.test .attach) = attachArgs ++ sequenceTest from rfl,
    parent_append,parent_append,descriptor_events t a.active.live,descriptor_events z b.active.live,
    sequence_events _ live,sequence_events _ other,ip,jp,
    show (execute attachArgs t).regs.rbp = t.regs.rbp from state,
    show (execute attachArgs z).regs.rbp = z.regs.rbp from state',
    a.pc,b.pc,a.active.header,b.active.header,a.active.state,b.active.state,
    a.active.work,b.active.work,hdr,pc,pub.state,pub.context]

end Discv5.OnWhoareyou.X86_64
