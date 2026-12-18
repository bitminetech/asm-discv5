import ImportedProofs.Discv5HandleMessage.ARM64Begin

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def fillTrace (base dst : Address) :=
  bodyLengthTrace base (dst + 16#64) ++ capacityTrace base ++ bodyCapacityTrace base dst ++
    offsetValueTrace base ++ bodyOffsetTrace base (dst + 8#64) ++ copyBodyArgsTrace base

def fillState (base dst n : Address) (s : State) :=
  let t := bodyLengthState base (dst + 16#64) n s
  let u := bodyCapacityState base dst 1304 (capacityState base t)
  let v := bodyOffsetState base (dst + 8#64) 24 (offsetValueState base u)
  copyBodyArgsState base v

def CodeFree (initial : State) (addr : Address) :=
  ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)

theorem fill_run {dst n : Address} (entry : SaveEntry initial) (cur : Cursor initial 19 s)
    (target : s.readReg64 (.gpr 21) = dst)
    (length : s.readReg64 (.gpr 9) = n)
    (lengthWrite : s.mem.canWrite (dst + 16#64) 8 = true)
    (sizeWrite : (s.mem.write64 (dst + 16#64) n).canWrite dst 8 = true)
    (offsetWrite : ((s.mem.write64 (dst + 16#64) n).write64 dst 1304).canWrite (dst + 8#64) 8 = true)
    (sizeFree : CodeFree initial dst) (offsetFree : CodeFree initial (dst + 8#64))
    (lengthFree : CodeFree initial (dst + 16#64)) :
    Replay initial.pc (continuation initial) s (fillTrace initial.pc dst)
      (fillState initial.pc dst n s) ∧ Cursor initial 27 (fillState initial.pc dst n s) := by
  obtain ⟨a,ca⟩ := bodyLength_run entry cur (congrArg (· + 16#64) target) length lengthWrite lengthFree
  obtain ⟨b,cb⟩ := capacity_run entry ca
  obtain ⟨c,cc⟩ := bodyCapacity_run entry cb ((BitVec.add_zero _).trans target) (word := 1304) rfl sizeWrite sizeFree
  obtain ⟨d,cd⟩ := offsetValue_run entry cc
  obtain ⟨e,ce⟩ := bodyOffset_run entry cd (congrArg (· + 8#64) target) (word := 24) rfl offsetWrite offsetFree
  obtain ⟨f,cf⟩ := copyBodyArgs_run entry ce
  exact ⟨((((a.append b).append c).append d).append e).append f,cf⟩

theorem fill_args (base dst n : Address) (s : State) :
    let t := fillState base dst n s
    t.readReg64 (.gpr 0) = s.readReg64 (.gpr 21) + 24 ∧
    t.readReg64 (.gpr 1) = s.readReg64 (.gpr 19) + 1 ∧
    t.readReg64 (.gpr 2) = s.readReg64 (.gpr 20) - 1 ∧
    t.mem = ((s.mem.write64 (dst + 16#64) n).write64 dst 1304).write64 (dst + 8#64) 24 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Discv5.HandleMessage.ARM64
