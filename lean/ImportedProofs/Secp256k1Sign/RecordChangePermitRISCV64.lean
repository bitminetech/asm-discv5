import ImportedProofs.Secp256k1Sign.RecordChangeInitialRISCV64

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

theorem Running.read (h : Running r m s) (a : Addr)
    (span : covers r.reads a 8)
    (allowed : (Access.read a .double).permitted r.initial.mem = true) :
    (Access.read a .double).permitted s.mem = true := by
  have stable := fun p => h.permission p
  have eager := h.eager
  have preserved (p : Addr) (n : Nat) (bound : covers r.reads p n)
      (ok : r.initial.mem.allNoLazyFree p n = true) :
      s.mem.allNoLazyFree p n = true := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      simp [Arm64.Memory.allNoLazyFree] at ok ⊢
      refine ⟨eager _ (by simpa using bound 0 (by omega)) ok.1,ih _ ?_ ok.2⟩
      intro j hj
      rw [BitVec.add_assoc,show 1#64 = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
      exact bound _ (by omega)
  simp only [Access.permitted,Arm64.Memory.canRead,Bool.and_eq_true] at allowed ⊢
  refine ⟨allowed.1,?_,preserved _ _ span allowed.2.2⟩
  simpa only [Width.bytes,Arm64.Memory.allPerm,← stable] using allowed.2.1

theorem Running.write (h : Running r m s) (a : Addr)
    (allowed : (Access.write a .double).permitted r.initial.mem = true) :
    (Access.write a .double).permitted s.mem = true := by
  have stable := fun p => h.permission p
  simpa only [Access.permitted,Arm64.Memory.canWrite,Width.bytes,Arm64.Memory.allPerm,← stable]
    using allowed

def ReadAccess (r : Runtime layout ordinary) (a : Addr) :=
  covers r.reads a 8 ∧ (Access.read a .double).permitted r.initial.mem = true

def EventAccess (r : Runtime layout ordinary) (endpoint : Bool) :=
  ReadAccess r (r.initial.reg 11 + 8) ∧
  (endpoint = false →
    ReadAccess r (r.initial.reg 11 + 16) ∧
    ReadAccess r (r.initial.reg 11 + 40))

theorem Running.select_native {endpoint : Bool} (h : Running r m t)
    (tick : Nat) (start : AfterSave r.initial t x req sk) (access : EventAccess r endpoint) :
    ∃ n, r.localRun tick m t .select n ∧ Running r n (applyArgs selectEvent t) := by
  apply h.block tick .select start.pc
  intro a seen
  simp only [Segment.operands,List.mem_singleton] at seen
  rw [seen,start.regs.2.2.1]
  exact h.read _ access.1.1 access.1.2

end Discv5.RecordChange.RISCV64
