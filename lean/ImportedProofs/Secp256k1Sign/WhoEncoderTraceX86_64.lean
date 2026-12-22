import ImportedProofs.Secp256k1Sign.WhoAtEncoderX86_64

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

private theorem encoder_pointers (s : Cpu) (ok : s.ms = none) :
    parentTrace [move .rdi .r12,move .rsi .rbx,
      ⟨.lea .q .rdx (fromReg .r13 72),4⟩,⟨.lea .q .rcx (fromReg .r15 5472),7⟩,
      ⟨.lea .q .r8 (fromReg .r15 6776),7⟩] s = [(s.rip,move .rdi .r12,[]),
       (s.rip + 3,move .rsi .rbx,[]),
       (s.rip + 3 + 3,⟨.lea .q .rdx (fromReg .r13 72),4⟩,[]),
       (s.rip + 3 + 3 + 4,⟨.lea .q .rcx (fromReg .r15 5472),7⟩,[]),
       (s.rip + 3 + 3 + 4 + 7,⟨.lea .q .r8 (fromReg .r15 6776),7⟩,[])] := by
  rw [parentTrace,move_effect _ .rdi .r12 (by exact ok),
    parentTrace,move_effect _ .rsi .rbx (by exact ok),
    parentTrace,step_lea .q .rdx _ (by exact ok) rfl,
    parentTrace,step_lea .q .rcx _ (by exact ok) rfl]
  rfl

theorem encoder_events (s : Cpu) (ok : s.ms = none) :
    parentTrace encodeArgs s =
      [(s.rip,⟨.lea .q .rax (fromReg .r15 6776),7⟩,[]),
       (s.rip + 7,⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,[⟨true,s.regs.r15 + 0#64 + 6776 + 0#64 + 16,8⟩]),
       (s.rip + 7 + 8,⟨.mov .q (.mem (fromReg .rax 0)) (.imm 1304),7⟩,[⟨true,s.regs.r15 + 0#64 + 6776 + 0#64 + 0,8⟩]),
       (s.rip + 7 + 8 + 7,⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,[⟨true,s.regs.r15 + 0#64 + 6776 + 0#64 + 8,8⟩]),
       (s.rip + 7 + 8 + 7 + 8,move .rdi .r12,[]),
       (s.rip + 7 + 8 + 7 + 8 + 3,move .rsi .rbx,[]),
       (s.rip + 7 + 8 + 7 + 8 + 3 + 3,⟨.lea .q .rdx (fromReg .r13 72),4⟩,[]),
       (s.rip + 7 + 8 + 7 + 8 + 3 + 3 + 4,⟨.lea .q .rcx (fromReg .r15 5472),7⟩,[]),
       (s.rip + 7 + 8 + 7 + 8 + 3 + 3 + 4 + 7,⟨.lea .q .r8 (fromReg .r15 6776),7⟩,[])] := by
  rw [encodeArgs,parentTrace,step_lea .q .rax _ ok rfl,
    parentTrace,store_imm _ _ 0 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 1304 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 24 _ (by exact ok) rfl,
    encoder_pointers _ (by exact ok)]
  rfl

theorem AfterMessage.events {v w : Cpu} {tr : List RequestMessage.X86_64.Access}
    (x : AfterMessage l s i j pt keys sig v t tr)
    (y : AfterMessage l u k j qt keys' sig' w z tr)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k) :
    invokeEvents l .encode t = invokeEvents l .encode z := by
  obtain ⟨ip,_,_,_,stack,_⟩ := prepare_encode t x.active.live
  obtain ⟨jp,_,_,_,top,_⟩ := prepare_encode z y.active.live
  rw [invokeEvents,invokeEvents,encode_decoded,encoder_events _ x.active.live,
    encoder_events _ y.active.live,call_events,call_events,ip,jp,
    show (execute encodeArgs t).regs.rsp = t.regs.rsp from stack,
    show (execute encodeArgs z).regs.rsp = z.regs.rsp from top,
    x.pc,y.pc,x.active.stack,y.active.stack,x.active.work,y.active.work,pub.context,pc,sp]

end Discv5.OnWhoareyou.X86_64
