import ImportedProofs.Discv5PacketEncode.RISCV64HeaderBlock

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

/-- The sequence word is data, not a branch or an address. -/
inductive ChildKey where
  | none
  | copy (pc dst src : Address) (n : Nat) (sp : Option Address) (link : Address)
  | sequence (dst : Address) (n : Nat) (sp : Option Address) (link : Address)

noncomputable def BlockTrace.childKey : BlockTrace → ChildKey
  | .straight _ => .none
  | .copy _ s _ => .copy ((s.regs.get? .PC).getD 0) (pointer s) (sourcePointer s) (count s).toNat (s.regs.get? .x2) (Copy.RISCV64.link s)
  | .sequence _ s _ => .sequence (pointer s) (count s).toNat (s.regs.get? .x2) (Copy.RISCV64.link s)

def BlockTrace.children : BlockTrace → List Copy.RISCV64.Access × List StoreBE.RISCV64.Access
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
  | .copy _ _ _ n _ _ => 7 * n + 2
  | .sequence .. => 51

variable {t u v : Machine} {left right : BlockTrace}

theorem BlockReplay.steps (run : BlockReplay linked p base stop s left t) :
    left.steps = left.localOps.length + left.childKey.steps := by
  cases run with
  | straight => rfl
  | copy path effect =>
    exact congrArg (fun n => _ + n) effect.steps
  | sequence path effect => exact congrArg (fun n => _ + n) effect.length

theorem BlockReplay.public_child (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (first : BlockReplay linked p base stop s left t)
    (second : BlockReplay linked p base stop u right v)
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
      ⟨d,r,n,sp,ret⟩ leftRun.run rightRun.run
    exact congrArg (fun tr => (tr,[])) equal.1
  · rename_i leftRun _ _ _ _ rightRun
    obtain ⟨d,n,sp,ret⟩ := same
    have equal := stored _ _ _ _ _ _ _ _ leftRun.entry rightRun.entry
      ⟨d,n,sp,ret⟩ leftRun.run rightRun.run
    exact congrArg (fun tr => ([],tr)) equal.1

end Discv5.PacketEncode.RISCV64
