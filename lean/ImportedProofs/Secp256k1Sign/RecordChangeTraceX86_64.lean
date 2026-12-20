import ImportedProofs.Secp256k1Sign.RecordChangePrepareX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeChooseX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSuccessX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeUndoX86_64
import ImportedProofs.Secp256k1Sign.RecordChangePreserveX86_64
import ImportedProofs.Secp256k1Sign.RecordStartEventsX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

theorem call_events (s : Cpu) (e : Call) :
    parentTrace [branch e] s =
      [(s.rip,branch e,[⟨true,s.regs.rsp - 8,8⟩])] := rfl

theorem adjust_events (s : Cpu) (up : Bool) :
    parentTrace [adjust up] s =
      [(s.rip,adjust up,[⟨false,s.regs.rbp + 104,8⟩,⟨true,s.regs.rbp + 104,8⟩])] := by
  cases up <;>
    simp [parentTrace,Crypto.P256.PointLoad.X86_64.Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,adjust,sequenceField,Ea.addr,Ea.offset,Regs.get]

theorem dispatch_events (s : Cpu) (live : s.ms = none) :
    parentTrace selectEvent s =
      [(s.rip,compareEvent,[⟨false,s.regs.rbx + 8,8⟩]),(s.rip + 5,⟨.jcc .ne 14,2⟩,[])] := by
  rw [selectEvent,parentTrace,compare_effect s live]
  change (s.rip,compareEvent,[(⟨false,s.regs.rbx + 0#64 + 8,8⟩ : DataAccess)]) :: _ = _
  rw [BitVec.add_zero];rfl

theorem status_events (s : Cpu) (built : Bool) (live : s.ms = none) :
    parentTrace [checkStatus,jumpStatus built] s =
      [(s.rip,checkStatus,[]),(s.rip + 3,jumpStatus built,[])] := by
  rw [parentTrace,checkStatus,step_test_reg_reg .q .rax .rax live]
  rfl

theorem endpoint_events (s : Cpu) (live : s.ms = none) :
    parentTrace endpointArgs s =
      [(s.rip,move .rdi .rbp,[]),(s.rip + 3,⟨.lea .q .rsi (fromReg .rbx 16),4⟩,[])] := by
  rw [endpointArgs,parentTrace,move_effect _ .rdi .rbp live]
  rfl

theorem restore_events (s : Cpu) (live : s.ms = none) :
    parentTrace restoreArgs s =
      [(s.rip,⟨.lea .q .rdi (fromReg .rbp 496),7⟩,[]),(s.rip + 7,move .rsi .r12,[]),
       (s.rip + 7 + 3,⟨.mov .d (.reg .rdx) (.imm 1544),5⟩,[])] := by
  rw [restoreArgs,parentTrace,step_lea .q .rdi _ live rfl,parentTrace,move_effect _ .rsi .r12 (by exact live)]
  rfl

theorem entry_events (s : Cpu) (live : s.ms = none) :
    parentTrace entryArgs s =
      [(s.rip,move .rdi .rbp,[]),(s.rip + 3,⟨.lea .q .rsi (fromReg .rbx 24),4⟩,[]),
       (s.rip + 3 + 4,⟨.mov .q (.reg .rdx) (.mem (fromReg .rbx 16)),4⟩,[⟨false,s.regs.rbx + 16,8⟩]),
       (s.rip + 3 + 4 + 4,⟨.lea .q .rcx (fromReg .rbx 48),4⟩,[]),
       (s.rip + 3 + 4 + 4 + 4,⟨.mov .q (.reg .r8) (.mem (fromReg .rbx 40)),4⟩,
         [⟨false,s.regs.rbx + 40,8⟩])] := by
  rw [entryArgs,parentTrace,move_effect _ .rdi .rbp live,parentTrace,step_lea .q .rsi _ (by exact live) rfl,
    parentTrace,step_mov_reg_mem .q .rdx _ (by exact live) rfl,parentTrace,
    step_lea .q .rcx _ (by exact live) rfl]
  change _ :: _ :: (_,_,[(⟨false,s.regs.rbx + 0#64 + 16,8⟩ : DataAccess)]) :: _ ::
    [(_,_,[(⟨false,s.regs.rbx + 0#64 + 40,8⟩ : DataAccess)])] = _
  rw [BitVec.add_zero];rfl

theorem arg_events (s : Cpu) (live : s.ms = none) :
    parentTrace arguments s =
      [(s.rip,move .r15 .rdi,[]),(s.rip + 3,move .rbx .rsi,[]),
       (s.rip + 3 + 3,⟨.mov .q (.reg .rbp) (.mem (fromReg .r15 8)),4⟩,[⟨false,s.regs.rdi + 8,8⟩]),
       (s.rip + 3 + 3 + 4,⟨.lea .q .r12 (fromReg .r15 11016),7⟩,[]),
       (s.rip + 3 + 3 + 4 + 7,move .rdi .r12,[]),
       (s.rip + 3 + 3 + 4 + 7 + 3,⟨.lea .q .rsi (fromReg .rbp 496),7⟩,[]),
       (s.rip + 3 + 3 + 4 + 7 + 3 + 7,⟨.mov .d (.reg .rdx) (.imm 1544),5⟩,[])] := by
  rw [arguments,parentTrace,move_effect _ .r15 .rdi live,parentTrace,
    move_effect _ .rbx .rsi (by exact live),parentTrace,step_mov_reg_mem .q .rbp _ (by exact live) rfl,
    parentTrace,step_lea .q .r12 _ (by exact live) rfl,parentTrace,move_effect _ .rdi .r12 (by exact live),
    parentTrace,step_lea .q .rsi _ (by exact live) rfl]
  change _ :: _ :: (_,_,[(⟨false,s.regs.rdi + 0#64 + 8,8⟩ : DataAccess)]) :: _ = _
  rw [BitVec.add_zero];rfl

end Discv5.RecordChange.X86_64
