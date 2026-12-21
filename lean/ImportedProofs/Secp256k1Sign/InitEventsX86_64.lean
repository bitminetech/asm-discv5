import ImportedProofs.Secp256k1Sign.InitPositionsX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFrameTraceX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

def linear (pc : Val) : List Instr → List (List DataAccess) → List Event
  | [], _ => []
  | ins :: rest, ds =>
    (pc,ins,ds.headD []) :: linear (pc + BitVec.ofNat 64 ins.len) rest ds.tail

theorem keyArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace keyArgs s = linear s.rip keyArgs [] := by
  rw [keyArgs,parentTrace,move_effect _ .rdi .rbx live]
  rfl

theorem copyArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace copyArgs s = linear s.rip copyArgs [] := by
  rw [copyArgs,parentTrace,move_effect _ .rdi .rbp live,
    parentTrace,move_effect _ .rsi .rbx (by exact live)]
  rfl

theorem decompressArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace decompressArgs s = linear s.rip decompressArgs [] := by
  rw [decompressArgs,parentTrace,move_effect _ .rdi .rax live]
  rfl

theorem hashArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace hashArgs s = linear s.rip hashArgs [] := by
  rw [hashArgs,parentTrace,move_effect _ .rdi .rsp live,
    parentTrace,step_mov_reg_imm .d .rsi _ (by exact live),
    parentTrace,step_lea .q .rdx _ (by exact live) rfl]
  rfl

theorem identityArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace identityArgs s = linear s.rip identityArgs [] := by
  rw [identityArgs,parentTrace,move_effect _ .rdi .rbp live,
    parentTrace,step_lea .q .rsi _ (by exact live) rfl,
    parentTrace,step_mov_reg_imm .d .rdx _ (by exact live),
    parentTrace,step_lea .q .rcx _ (by exact live) rfl]
  rfl

theorem publicArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace publicArgs s = linear s.rip publicArgs [] := by
  rw [publicArgs,parentTrace,move_effect _ .rdi .rbp live,
    parentTrace,step_lea .q .rsi _ (by exact live) rfl,
    parentTrace,step_mov_reg_imm .d .rdx _ (by exact live),
    parentTrace,step_lea .q .rcx _ (by exact live) rfl]
  rfl

theorem endpointArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace endpointArgs s = linear s.rip endpointArgs [] := by
  rw [endpointArgs,parentTrace,move_effect _ .rdi .rbp live]
  rfl

theorem buildArgs_events (s : Cpu) :
    parentTrace buildArgs s = linear s.rip buildArgs [] := rfl

theorem publishArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace publishArgs s = linear s.rip publishArgs [] := by
  rw [publishArgs,parentTrace,move_effect _ .rdi .r12 live,
    parentTrace,move_effect _ .rsi .rbp (by exact live)]
  rfl

theorem clearArgs_events (s : Cpu) (live : s.ms = none) :
    parentTrace clearArgs s = linear s.rip clearArgs [] := by
  rw [clearArgs,parentTrace,move_effect _ .rdi .rax live]
  rfl

theorem call_events (s : Cpu) (l : LinkLayout) (e : Edge) :
    parentTrace [branch l e] s = [(s.rip,branch l e,[⟨true,s.regs.get .rsp - 8,8⟩])] := rfl

theorem keyTest_events (s : Cpu) (live : s.ms = none) :
    parentTrace keyTest s = linear s.rip keyTest [] := by
  rw [keyTest,parentTrace,step_test_reg_reg .d .rax .rax live]
  rfl

theorem status_events (s : Cpu) (live : s.ms = none) :
    parentTrace status s = linear s.rip status [] := by
  rw [status,parentTrace,step_test_reg_reg .q .rax .rax live]
  rfl

theorem rejection_events (s : Cpu) (live : s.ms = none) :
    parentTrace rejection s = linear s.rip rejection [] := by
  rw [rejection,parentTrace,step_mov_reg_imm .d .rax _ live]
  rfl

theorem ok_events (s : Cpu) : parentTrace ok s = linear s.rip ok [] := rfl

end Discv5.Init.X86_64
