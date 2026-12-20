import ImportedProofs.Secp256k1Sign.RecordTransferX86_64
import ImportedProofs.Secp256k1Sign.RecordBody

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 46000
set_option maxHeartbeats 21000000

def bodyArgs : List Instr :=
  [move .rdi .rax,⟨.lea .q .rsi (fromReg .rsp 0),4⟩,move .rdx .rbp]

def bodyStart : Envelope → Val
  | .content => 140
  | .record => 268

theorem body_decode (l : LinkLayout) :
    [140,143,147,268,271,275].map (decodeAt l) =
      (bodyArgs ++ bodyArgs).map some := by
  cases l <;> decide +kernel

structure BodyArgs (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 10
  live : t.ms = none
  memory : t.mem = s.mem
  stack : t.regs.rsp = s.regs.rsp
  state : t.regs.rbx = s.regs.rbx
  count : t.regs.rbp = s.regs.rbp
  pointer : t.regs.rdi = s.regs.rax
  source : t.regs.rsi = s.regs.rsp
  size : t.regs.rdx = s.regs.rbp
  recordBase : t.regs.r12 = s.regs.r12

theorem body_args (s : Cpu) (live : s.ms = none) :
    BodyArgs s (execute bodyArgs s) := by
  simp only [bodyArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rax live,step_lea .q .rsi _ (by exact live) rfl,
    move_effect _ .rdx .rbp (by exact live)]
  constructor <;> simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc]

variable {s t : Cpu} {base : Val} {l : LinkLayout} {kind : Envelope} {x : Input}

theorem body_call (l : LinkLayout) (pc : s.rip = base + bodyStart kind)
    (live : s.ms = none) (target : canonical (base + BitVec.ofInt 64 (targetOffset l kind.bodyEdge)) = true) :
    execute (bodyArgs ++ [branch kind.bodyEdge l]) s =
      enter kind.bodyEdge l base (execute (bodyArgs) s) := by
  have a := body_args s live
  simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply enter_effect _ _ _ _ a.live _ target
  rw [a.pc,pc]
  cases kind <;> simp [BitVec.add_assoc,bodyStart,Envelope.bodyEdge,site]

theorem body_events (s : Cpu) (kind : Envelope) (l : LinkLayout) (live : s.ms = none) :
    parentTrace (bodyArgs ++ [branch kind.bodyEdge l]) s =
    [(s.rip,move .rdi .rax,[]),(s.rip + 3,⟨.lea .q .rsi (fromReg .rsp 0),4⟩,[]),
      (s.rip + 3 + 4,move .rdx .rbp,[]),
      (s.rip + 3 + 4 + 3,branch kind.bodyEdge l,[⟨true,s.regs.rsp - 8#64,8⟩])] := by
  simp only [bodyArgs,List.cons_append,List.nil_append,parentTrace]
  rw [move_effect _ .rdi .rax live,step_lea .q .rsi _ (by exact live) rfl,
    move_effect _ .rdx .rbp (by exact live)]
  rfl

end Discv5.RecordBuild.X86_64
