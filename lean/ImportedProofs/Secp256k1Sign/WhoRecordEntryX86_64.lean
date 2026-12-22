import ImportedProofs.Secp256k1Sign.WhoMarkX86_64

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


open Discv5.Copy.X86_64

structure RecordStart (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : EthLibIdentity.Networking.Discv5.SessionKeys)
    (sig : ByteArray) (t : Cpu) : Prop where
  choice : RecordChoice s i j pt keys sig t
  yes : older i = true
  input : i.Valid
  ok : canonical (target l s.rip .copyRecord) = true
  clear : PushClear s i
  entry : Entry g (invokeSite l .copyRecord t)

variable {g f : Grants}

theorem RecordStart.prepare (x : RecordStart g l s i j pt keys sig t) :
    RecordCopy l s i j (invokeSite l .copyRecord t) ∧
    ∀ p, held i p → (byteView (invokeSite l .copyRecord t).mem).read8 p = (markedRecord i (byteView t.mem)).read8 p :=
  x.choice.active.copy_record x.choice.kept.valid x.input x.choice.data
    (x.choice.older_pc x.yes) x.ok x.clear

theorem RecordStart.advance {v tr} (x : RecordStart g l s i j pt keys sig t)
    (run : Completed (invokeSite l .copyRecord t) v tr) :
    AtMessage s i j pt keys sig v := by
  obtain ⟨call,prior⟩ := x.prepare
  obtain ⟨active,ip,data⟩ := call.include_record x.choice.data x.choice.kept.valid x.input x.yes
    prior x.entry run
  have kept := x.choice.mark x.yes x.ok
  exact ⟨kept.record call x.input x.entry run,active,ip,data⟩

theorem record_arg_events (s : Cpu) (ok : s.ms = none) :
    parentTrace copyRecordArgs s =
      [(s.rip,⟨.mov .q (.reg .rdx) (.mem (fromReg .rbp 184)),7⟩,[⟨false,s.regs.rbp + 184,8⟩]),
       (s.rip + 7,⟨.mov .q (.mem (fromReg .r12 216)) (.reg .rdx),8⟩,[⟨true,s.regs.r12 + 216,8⟩]),
       (s.rip + 7 + 8,⟨.lea .q .rdi (fromReg .r12 224),8⟩,[]),
       (s.rip + 7 + 8 + 8,⟨.lea .q .rsi (fromReg .rbp 192),7⟩,[])] := by
  rw [copyRecordArgs,parentTrace,step_mov_reg_mem .q .rdx _ ok rfl,
    parentTrace,step_mov_mem_reg .q _ .rdx (by exact ok) rfl,
    parentTrace,step_lea .q .rdi _ (by exact ok) rfl,
    show s.regs.rbp + 184 = s.regs.rbp + 0#64 + 184 by simp,
    show s.regs.r12 + 216 = s.regs.r12 + 0#64 + 216 by simp]
  rfl

theorem RecordStart.events (x : RecordStart g l s i j pt keys sig t)
    (y : RecordStart f l u k j qt keys' sig' z)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k) :
    invokeEvents l .copyRecord t = invokeEvents l .copyRecord z := by
  have hdr : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.context
  obtain ⟨ip,_,_,_,stack,_⟩ := prepare_copy_record t x.choice.active.live
  obtain ⟨jp,_,_,_,top,_⟩ := prepare_copy_record z y.choice.active.live
  rw [invokeEvents,invokeEvents,copy_record_decoded,record_arg_events _ x.choice.active.live,
    record_arg_events _ y.choice.active.live,call_events,call_events,ip,jp,
    show (execute copyRecordArgs t).regs.rsp = t.regs.rsp from stack,
    show (execute copyRecordArgs z).regs.rsp = z.regs.rsp from top,
    x.choice.older_pc x.yes,y.choice.older_pc y.yes,x.choice.active.stack,y.choice.active.stack,
    x.choice.active.header,y.choice.active.header,x.choice.active.state,y.choice.active.state,
    hdr,pub.state,pc,sp]

end Discv5.OnWhoareyou.X86_64
