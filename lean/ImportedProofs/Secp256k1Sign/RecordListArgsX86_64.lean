import ImportedProofs.Secp256k1Sign.RecordListX86_64
import ImportedProofs.Secp256k1Sign.RecordGuardTraceX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 46000
set_option maxHeartbeats 21000000

def listArgs : Envelope → List Instr
  | .content => [⟨.lea .q .rdi (fromReg .rsp 1408),8⟩,move .rsi .rbp,⟨.mov .d (.reg .rdx) (.imm 192),5⟩]
  | .record => [⟨.lea .q .r12 (fromReg .rsp 1808),8⟩,move .rdi .r12,
    ⟨.lea .q .rsi (fromReg .rbp 66),4⟩,⟨.mov .d (.reg .rdx) (.imm 192),5⟩]

def listStart : Envelope → Val
  | .content => 119
  | .record => 222

theorem list_decode (l : LinkLayout) :
    [119,127,130,222,230,233,237].map (decodeAt l) =
      (listArgs .content ++ listArgs .record).map some := by
  cases l <;> decide +kernel

structure ListArgs (kind : Envelope) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (match kind with | .content => 16 | .record => 20)
  live : t.ms = none
  memory : t.mem = s.mem
  stack : t.regs.rsp = s.regs.rsp
  state : t.regs.rbx = s.regs.rbx
  count : t.regs.rbp = s.regs.rbp
  pointer : t.regs.rdi = kind.dest s.regs.rsp
  size : t.regs.rsi = s.regs.rbp + (match kind with | .content => 0 | .record => 66)
  tag : t.regs.rdx = 192
  recordBase : kind = .record → t.regs.r12 = s.regs.rsp + 1808

theorem list_args (kind : Envelope) (s : Cpu) (live : s.ms = none) :
    ListArgs kind s (execute (listArgs kind) s) := by
  cases kind <;> simp only [listArgs,execute,List.foldl_cons,List.foldl_nil]
  · rw [step_lea .q .rdi _ live rfl,move_effect _ .rsi .rbp (by exact live),
      step_mov_reg_imm .d .rdx 192 (by exact live)]
    constructor <;> simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc,
      Envelope.dest,Envelope.offset]
    rfl
  · rw [step_lea .q .r12 _ live rfl,move_effect _ .rdi .r12 (by exact live),
      step_lea .q .rsi _ (by exact live) rfl,step_mov_reg_imm .d .rdx 192 (by exact live)]
    constructor <;> simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc,
      Envelope.dest,Envelope.offset]
    rfl

variable {s t : Cpu} {base : Val} {l : LinkLayout} {kind : Envelope} {x : Input}

theorem ListArgs.position (a : ListArgs kind s t) (l : LinkLayout) (base : Val)
    (early : (payload x).length ≤ 233) (len : s.regs.rbp = BitVec.ofNat 64 (payload x).length) :
    HeaderPosition kind s.regs.rsp x (enter kind.edge l base t) := by
  refine ⟨early,a.pointer,?_,a.tag⟩
  change t.regs.rsi = _
  rw [a.size,len]
  cases kind <;> simp [Envelope.amount,BitVec.ofNat_add]

theorem list_call (l : LinkLayout) (pc : s.rip = base + listStart kind)
    (live : s.ms = none) (target : canonical (base + BitVec.ofInt 64 (targetOffset l kind.edge)) = true) :
    execute (listArgs kind ++ [branch kind.edge l]) s =
      enter kind.edge l base (execute (listArgs kind) s) := by
  have a := list_args kind s live
  simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply enter_effect _ _ _ _ a.live _ target
  rw [a.pc,pc]
  cases kind <;> simp [BitVec.add_assoc,listStart,Envelope.edge,site]

theorem list_events (s : Cpu) (kind : Envelope) (l : LinkLayout) (live : s.ms = none) :
    parentTrace (listArgs kind ++ [branch kind.edge l]) s =
    let tail : Val → List Crypto.X86_64.Event := fun pc => [(pc,⟨.mov .d (.reg .rdx) (.imm 192),5⟩,[]),
      (pc + 5,branch kind.edge l,[⟨true,s.regs.rsp - 8#64,8⟩])]
    match kind with
    | .content => (s.rip,⟨.lea .q .rdi (fromReg .rsp 1408),8⟩,[]) ::
      (s.rip + 8,move .rsi .rbp,[]) :: tail (s.rip + 8 + 3)
    | .record => (s.rip,⟨.lea .q .r12 (fromReg .rsp 1808),8⟩,[]) ::
      (s.rip + 8,move .rdi .r12,[]) :: (s.rip + 8 + 3,⟨.lea .q .rsi (fromReg .rbp 66),4⟩,[]) ::
      tail (s.rip + 8 + 3 + 4) := by
  cases kind <;> simp only [listArgs,List.cons_append,List.nil_append,parentTrace]
  · rw [step_lea .q .rdi _ live rfl,move_effect _ .rsi .rbp (by exact live),
      step_mov_reg_imm .d .rdx 192 (by exact live)]
    rfl
  · rw [step_lea .q .r12 _ live rfl,move_effect _ .rdi .r12 (by exact live),
      step_lea .q .rsi _ (by exact live) rfl,step_mov_reg_imm .d .rdx 192 (by exact live)]
    rfl

end Discv5.RecordBuild.X86_64
