import ImportedProofs.Secp256k1Sign.RecordChangeReceiptRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeResumptionRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission copy_preserved_cell)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 38000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {c : Copy.RISCV64.Placement} {m n k : RegisterMachine} {s t : CPU}
    {x : Input} {req : Request} {sk : Vector UInt8 32} {live : Addr → Prop}

open Discv5.RecordBuild.RISCV64 (execute)

def Numbered (s : CPU) (up : Bool) := execute (adjust up) s

def joinState (ep : Bool) (t : CPU) :=
  if ep then (⟨.jump 20,2⟩ : Instruction).step t else t

def checkTick (tick : Nat) (ep : Bool) :=
  if ep then tick + Segment.join.code.length else tick

def StatusRun (r : Runtime layout ordinary) (tick : Nat) (ep : Bool) (m : RegisterMachine)
    (t : CPU) (n : RegisterMachine) :=
  ∃ k, (if ep then r.localRun tick m t .join k else k = m) ∧
    r.localRun (checkTick tick ep) k (joinState ep t) .check n

theorem Running.check (h : Running r m t) (tick : Nat) {ep : Bool}
    (back : SetterReturn r.initial.pc ep s t) :
    ∃ n, StatusRun r tick ep m t n ∧ Running r n (afterSetter ep t) := by
  have start : ∃ k, (if ep then r.localRun tick m t .join k else k = m) ∧
      Running r k (joinState ep t) ∧ (joinState ep t).pc = r.initial.pc + 100 := by
    cases ep with
    | false => exact ⟨_,rfl,h,back.pc⟩
    | true =>
      obtain ⟨k,path,run⟩ := h.block tick .join back.pc (by simp [Segment.operands])
      refine ⟨k,path,run,?_⟩
      simp [joinState,Instruction.step,back.pc,BitVec.add_assoc]
  obtain ⟨k,path,ready,pc⟩ := start
  obtain ⟨n,test,done⟩ := ready.block (checkTick tick ep) .check pc (by simp [Segment.operands])
  exact ⟨n,⟨k,path,test⟩,done⟩

def CounterAccess (r : Runtime layout ordinary) :=
  ReadAccess r (rootPtr r.initial + 104) ∧
  (Access.write (rootPtr r.initial + 104) .double).permitted r.initial.mem = true

def incrementBlock (up : Bool) : Segment := if up then .increment else .decrement

theorem Running.count (h : Running r m t) (tick : Nat) (up : Bool)
    (pc : t.pc = r.initial.pc + if up then 102 else 128)
    (state : t.reg 18 = rootPtr r.initial) (access : CounterAccess r) :
    ∃ n, r.localRun tick m t (incrementBlock up) n ∧ Running r n (Numbered t up) ∧
      (Numbered t up).pc = r.initial.pc + if up then 112 else 138 := by
  have permit : SafeOperands t (incrementBlock up) := by
    intro a seen
    have choices : a = Access.read (rootPtr r.initial + 104) .double ∨
        a = Access.write (rootPtr r.initial + 104) .double := by
      rw [← state]
      cases up <;> simpa [incrementBlock,Segment.operands] using seen
    rcases choices with rfl | rfl
    · exact h.read _ access.1.1 access.1.2
    · exact h.write _ access.2
  obtain ⟨n,path,ok⟩ := h.block tick (incrementBlock up) (by cases up <;> exact pc) permit
  refine ⟨n,path,?_,?_⟩
  · cases up <;> exact ok
  · unfold Numbered
    rw [(adjust_effect up t).1,pc,BitVec.add_assoc]
    cases up <;> rfl

def InvokeRun (r : Runtime layout ordinary) (tick : Nat) (m : RegisterMachine)
    (s : CPU) (b : Segment) (c : Call) (n : RegisterMachine) :=
  ∃ k, r.localRun tick m s b k ∧ r.callRun (tick + b.code.length) k c n

theorem Running.restore_native (h : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc + 138) :
    ∃ n, InvokeRun r tick m s .restore .restore n ∧ Running r n (toRestore r.initial.pc s) := by
  obtain ⟨k,steps,ready⟩ := h.block tick .restore pc (by simp [Segment.operands])
  have sitePC : (applyArgs Segment.restore.ops s).pc = r.initial.pc + BitVec.ofNat 64 (site .restore) := by
    rw [show Segment.restore.ops = restoreArgs by rfl,(restore_args s).1,pc,BitVec.add_assoc]
    rfl
  obtain ⟨n,call,run⟩ := ready.call (tick + Segment.restore.code.length) .restore sitePC
  exact ⟨n,⟨k,steps,call⟩,run⟩

theorem Running.build_native (h : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc + 112) :
    ∃ n, InvokeRun r tick m s .build .build n ∧ Running r n (toBuild r.initial.pc s) := by
  obtain ⟨k,steps,ready⟩ := h.block tick .build pc (by simp [Segment.operands])
  have sitePC : (applyArgs Segment.build.ops s).pc = r.initial.pc + BitVec.ofNat 64 (site .build) := by
    change s.pc + 2 = _
    rw [pc,BitVec.add_assoc]
    rfl
  obtain ⟨n,call,run⟩ := ready.call (tick + Segment.build.code.length) .build sitePC
  exact ⟨n,⟨k,steps,call⟩,run⟩

theorem Running.emit_native (h : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc + 120) :
    ∃ n, InvokeRun r tick m s .emit .emit n ∧ Running r n (toEmit r.initial.pc s) := by
  obtain ⟨k,steps,ready⟩ := h.block tick .emit pc (by simp [Segment.operands])
  have sitePC : (applyArgs Segment.emit.ops s).pc = r.initial.pc + BitVec.ofNat 64 (site .emit) := by
    change s.pc + 2 = _
    rw [pc,BitVec.add_assoc]
    rfl
  obtain ⟨n,call,run⟩ := ready.call (tick + Segment.emit.code.length) .emit sitePC
  exact ⟨n,⟨k,steps,call⟩,run⟩

end Discv5.RecordChange.RISCV64
