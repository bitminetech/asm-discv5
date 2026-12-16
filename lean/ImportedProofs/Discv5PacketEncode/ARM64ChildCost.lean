import ImportedProofs.Discv5PacketEncode.ARM64HeaderBlock

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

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
  | .copy _ s _ => .copy s.pc (Copy.ARM64.destination s) (Copy.ARM64.source s) (Copy.ARM64.size s) s.sp (Copy.ARM64.continuation s)
  | .sequence _ s _ => .sequence (Copy.ARM64.destination s) (Copy.ARM64.size s) s.sp (Copy.ARM64.continuation s)

def BlockTrace.children : BlockTrace → List Copy.ARM64.Observation × List StoreBE.ARM64.Observation
  | .straight _ => ([],[])
  | .copy _ _ trace => (trace,[])
  | .sequence _ _ trace => ([],trace)

def BlockTrace.localOps : BlockTrace → LocalTrace
  | .straight ops | .copy ops .. | .sequence ops .. => ops

def BlockTrace.steps : BlockTrace → Nat
  | .straight ops => ops.length
  | .copy ops _ trace => ops.length + trace.length
  | .sequence ops _ _ => ops.length + 43

def ChildKey.steps : ChildKey → Nat
  | .none => 0
  | .copy _ _ _ n _ _ => 6 * (n / 8) + 5 * (n % 8) + 4
  | .sequence .. => 43

variable {t u v : State} {left right : BlockTrace}

theorem BlockReplay.steps (run : BlockReplay base p calls s left t) :
    left.steps = left.localOps.length + left.childKey.steps := by
  cases run with
  | straight => rfl
  | copy path effect =>
    exact congrArg (fun n => _ + n) effect.steps
  | sequence path effect => rfl

theorem BlockReplay.public_child (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (first : BlockReplay base p calls s left t)
    (second : BlockReplay base p calls u right v)
    (same : left.childKey = right.childKey) : left.children = right.children := by
  have copied := copy.publicTrace
  have stored := store.publicTrace
  cases first <;> cases second <;>
    simp only [BlockTrace.childKey,ChildKey.copy.injEq,ChildKey.sequence.injEq,
      reduceCtorEq] at same
  all_goals first | contradiction | rfl | skip
  · rename_i leftRun _ _ _ _ rightRun
    obtain ⟨pc,d,r,n,sp,ret⟩ := same
    have equal := copied _ _ _ _ _ _ leftRun.entry rightRun.entry
      ⟨pc,d,r,n,sp,ret⟩ leftRun.run rightRun.run
    exact congrArg (fun tr => (tr,[])) equal.1
  · rename_i leftRun _ _ _ _ rightRun
    obtain ⟨d,n,sp,ret⟩ := same
    have equal := stored _ _ _ _ _ _ _ _ _ leftRun.entry rightRun.entry
      ⟨d,n,sp,ret⟩ leftRun.run rightRun.run
    exact congrArg (fun tr => ([],tr)) equal.2.1

end Discv5.PacketEncode.ARM64
