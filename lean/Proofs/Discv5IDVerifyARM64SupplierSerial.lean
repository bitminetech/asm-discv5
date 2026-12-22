import Proofs.Discv5IDVerifyARM64SupplierMapping
import Proofs.Discv5IDVerifyARM64SupplierScalar

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (CallAccess)
open Crypto.Secp256k1.Verify.ARM64 (Call borrowScope resultBuffer stepBound privateStack)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Discv5.Hash.ARM64 (stationary)
open Discv5.MessageDecrypt.ARM64 (operation_keeps_other_cells)

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {base : Addr} {c : Call base} {s t : State} {i : Input}
  {events : List InstructionObservation}

theorem serial_permission {ι : Type} {image : ι → Program}
    (run : LinkedExecution image s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step u _ op _ _ ok _ _ _ _ ih =>
    rw [ih]
    cases ok with
    | localStep h => exact Crypto.Poly1305.ARM64.local_permissions _ h u p
    | call => rfl
    | pure e => rw [e.keepsMemory]

structure Serial (b : Addr) (i : Input) (s : State)
    (events : List InstructionObservation) (t : State) : Prop where
  run : LinkedExecution (images b) s events t
  bound : events.length ≤ stepBound
  allowed : ∀ e ∈ events, CallAccess (borrowScope b s) (observedAccessEvent e)
  returned : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ j : Fin 12, t.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)
  live : t.status = .Running
  answer : Writes s.mem t.mem (s.readReg64 .x3) (t.readReg64 .x0) i

theorem Serial.outside (a : Serial base i s events t) (p : Addr)
    (off : ¬ (borrowScope base s).exclusive p) : t.mem.cells p = s.mem.cells p := by
  have access := a.allowed
  have run := a.run
  clear a
  generalize h : borrowScope base s = scope at *
  clear h
  induction run with
  | nil => rfl
  | @step u _ op _ _ ok _ _ _ _ ih =>
    have outside := fun hit => off ((access _ List.mem_cons_self).2.1 p hit)
    exact (ih (fun e he => access e (List.mem_cons_of_mem _ he))).trans
      (operation_keeps_other_cells ok _ p outside)

private theorem output_cells {u : State} (r : Readable s.mem (resultBuffer s))
    (run : LinkedExecution (images base) s events t)
    (same : PermissionRefines (borrowScope base s).protected u.mem t.mem)
    (ans : Writes (project base s).mem u.mem (s.readReg64 .x3) (t.readReg64 .x0) i)
    (bad : reference i = .invalidKey) (j : Fin 8) :
    t.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.readReg64 .x3 + BitVec.ofNat 64 j.val) := by
  let p := s.readReg64 .x3 + BitVec.ofNat 64 j.val
  have hit : (resultBuffer s).Contains p :=
    caller_region_contains_offset _ r.valid j.val j.isLt
  have on : (borrowScope base s).protected p := .inr (.inr hit)
  have mapped : (s.mem.perm p).r = true := by
    simpa only [BitVec.add_zero] using (allPerm_true_iff s.mem (·.r) p 1).mp (Bool.and_eq_true_iff.mp (r.bytes p hit)).1 0 (by decide)
  have after : (t.mem.perm p).r = true := by rw [serial_permission run]; exact mapped
  have value : u.mem.read8 p = (project base s).mem.read8 p := read8_of_cell p (ans.failure bad j)
  exact cell_of_mapping (serial_mapping run p) mapped after
    (Discv5.MessageDecrypt.ARM64.readable_materialized r p hit) (same.materialized p on)
    ((same.octets p on).symm.trans value)

theorem actual_serial {fpcr : BitVec 32} {out}
    (ready : Invocation base (project base s))
    (data : Inputs (projectedCall fpcr ready) i)
    (permit : Access s)
    (eager : ∀ p, (borrowScope base s).protected p → s.mem.isLazyFree p = false)
    (path : (projectedCall fpcr ready).Execution (stationary (borrowScope base (project base s)))
      events out) :
    ∃ t, Serial base i s events t := by
  let c := projectedCall fpcr ready
  have scope : borrowScope base c.cpu = borrowScope base s := projected_scope _ _
  have same : CPUProjection c.cpu = CPUProjection s := by cases s; rfl
  have refines : PermissionRefines (borrowScope base c.cpu).protected c.cpu.mem s.mem := by
    rw [scope]
    exact Discv5.MessageDecrypt.ARM64.viewMemory_refines _ _ eager
  have loan : Discv5.MessageDecrypt.ARM64.ChildBorrow (borrowScope base s) (borrowScope base c.cpu) := by
    rw [scope]
    exact ⟨fun _ h => h,fun _ h => h⟩
  obtain ⟨u,run,regs,mem,_⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined (linked path)
      loan (stationary _) c.grants 0 s same refines
  have h := path.2.2.1.1
  have live : u.status = .Running := (congrArg State.status regs).symm.trans h.live
  have actual := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution run live
  have ans : Writes (project base s).mem out.cpu.mem (s.readReg64 .x3) (u.readReg64 .x0) i := by
    have code : u.readReg64 .x0 = out.cpu.readReg64 .x0 :=
      by simpa only [projection_read64] using congrArg (fun x : State => x.readReg64 .x0) regs.symm
    rw [code]
    exact answer data path
  rw [scope] at mem
  refine ⟨u,actual,path.2.2.2.1,?_,(congrArg State.pc regs).symm.trans h.pc,
    (congrArg State.sp regs).symm.trans h.stack,?_,live,
    ⟨ans.code,output_cells permit.result.toReadable actual mem ans,?_⟩⟩
  · rw [← scope]; exact path.2.2.2.2
  · intro j
    exact (congrArg (fun x : State => x.readReg64 (savedRegister j.val)) regs.symm).trans (h.saved j)
  · intro b ok
    have byte (j : Nat) (hj : j < 8) : out.cpu.mem.read8 (s.readReg64 .x3 + BitVec.ofNat 64 j) =
        u.mem.read8 (s.readReg64 .x3 + BitVec.ofNat 64 j) :=
      mem.octets _ (.inr (.inr (caller_region_contains_offset (resultBuffer s)
        permit.result.toReadable.valid j hj)))
    have eq : out.cpu.mem.read64 (s.readReg64 .x3) = u.mem.read64 (s.readReg64 .x3) := by
      simp only [Memory.read64,byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),
        byte 3 (by decide),byte 4 (by decide),byte 5 (by decide),byte 6 (by decide),byte 7 (by decide)]
    exact eq.symm.trans (ans.success b ok)

end Discv5.IDVerify.Supplier.ARM64
