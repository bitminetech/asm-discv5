import ImportedProofs.Discv5PacketEncode.X86_64HeaderBlock

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

/-- The sequence word is data, not a branch or an address. -/
inductive ChildKey where
  | none
  | copy (pc dst src : Address) (n : Nat) (sp : Address) (link : Address)
  | sequence (dst : Address) (n : Nat) (sp : Address) (link : Address)

noncomputable def BlockTrace.childKey : BlockTrace → ChildKey
  | .straight _ => .none
  | .copy _ s _ => .copy s.rip s.regs.rdi s.regs.rsi s.regs.rdx.toNat s.regs.rsp (Copy.X86_64.continuation s)
  | .sequence _ s _ => .sequence s.regs.rdi s.regs.rdx.toNat s.regs.rsp (Copy.X86_64.continuation s)

def BlockTrace.children : BlockTrace → List Copy.X86_64.Observation × List StoreBE.X86_64.Observation
  | .straight _ => ([],[])
  | .copy _ _ trace => (trace,[])
  | .sequence _ _ trace => ([],trace)

def BlockTrace.localOps : BlockTrace → LocalTrace
  | .straight ops | .copy ops .. | .sequence ops .. => ops

def BlockTrace.steps : BlockTrace → Nat
  | .straight ops => ops.length
  | .copy ops _ trace => ops.length + trace.length
  | .sequence ops _ trace => ops.length + trace.length

def ChildKey.steps : ChildKey → Nat
  | .none => 0
  | .copy _ _ _ n _ _ => n + 4
  | .sequence .. => 68

variable {t u v : Cpu} {left right : BlockTrace}

theorem BlockReplay.steps (run : BlockReplay base p g s left t) :
    left.steps = left.localOps.length + left.childKey.steps := by
  cases run with
  | straight => rfl
  | copy path effect =>
    exact congrArg (fun n => _ + n) effect.steps
  | sequence path effect => exact congrArg (fun n => _ + n) effect.length

theorem BlockReplay.public_child (copy : Equal Copy.X86_64.requirements)
    (store : Equal StoreBE.X86_64.requirements)
    (first : BlockReplay base p g s left t)
    (second : BlockReplay base p g u right v)
    (same : left.childKey = right.childKey) : left.children = right.children := by
  have copied := copy.publicTrace
  have stored := store.publicTrace
  cases first <;> cases second <;>
    simp only [BlockTrace.childKey,ChildKey.copy.injEq,ChildKey.sequence.injEq,
      reduceCtorEq] at same
  all_goals first | contradiction | rfl | skip
  · rename_i leftRun _ _ _ _ rightRun
    obtain ⟨pc,d,r,n,sp,ret⟩ := same
    have equal := copied _ _ _ _ _ _ _ _ leftRun.entry rightRun.entry
      ⟨pc,d,r,BitVec.eq_of_toNat_eq n,sp,ret⟩ leftRun.run rightRun.run
    exact congrArg (fun tr => (tr,[])) equal.1
  · rename_i leftRun _ _ _ _ rightRun
    obtain ⟨d,n,sp,ret⟩ := same
    have equal := stored _ _ _ _ _ _ _ leftRun.entry rightRun.entry
      ⟨d,n,sp,ret⟩ leftRun.run rightRun.run
    exact congrArg (fun tr => ([],tr)) equal.1

end Discv5.PacketEncode.X86_64
