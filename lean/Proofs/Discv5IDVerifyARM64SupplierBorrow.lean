import Proofs.Discv5IDVerifyARM64SupplierLinked

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.Secp256k1.Verify.ARM64 (Call PublicCall borrowScope resultBuffer stepBound)
open Discv5.Hash.ARM64 (stationary)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {base : BitVec 64} {parent : BorrowScope} {c : Call base} {s t : State}
  {i : Input} {env : BorrowEnvironment parent (fun _ => True)} {tick : Nat}
  {events : List InstructionObservation}

/-- Permissions of the projected child must refine to the actual call,
    where the entire caller frame and code are still mapped. -/
structure Loan (parent : BorrowScope) (c : Call base) (s : State) : Prop where
  scope : ChildBorrow parent (borrowScope base c.cpu)
  cpu : CPUProjection c.cpu = CPUProjection s
  mem : PermissionRefines (borrowScope base c.cpu).protected c.cpu.mem s.mem

structure Scheduled (c : Call base) (i : Input) (env : BorrowEnvironment parent (fun _ => True))
    (tick : Nat) (s : State) (events : List InstructionObservation) (t : State) : Prop where
  run : LinkedSchedule (images base) env tick s events t
  bound : events.length ≤ stepBound
  allowed : ∀ e ∈ events, CallAccess parent (observedAccessEvent e)
  stable : ∀ p, parent.protected p → ¬ (borrowScope base c.cpu).exclusive p →
    t.mem.cells p = s.mem.cells p
  live : t.status = .Running
  returned : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ j : Fin 12, t.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)
  status : t.readReg64 .x0 = BitVec.ofNat 64 (reference i).status
  invalid : reference i = .invalidKey → t.mem.read64 (s.readReg64 .x3) = s.mem.read64 (s.readReg64 .x3)
  valid : ∀ b, reference i = .checked b → t.mem.read64 (s.readReg64 .x3) = (if b then 1 else 0)

private theorem register (eq : CPUProjection s = CPUProjection t) (r : Reg) :
    s.readReg64 r = t.readReg64 r := by
  simpa only [projection_read64] using congrArg (fun x : State => x.readReg64 r) eq

private theorem word {m n : Memory}
    (same : PermissionRefines (borrowScope base c.cpu).protected m n) :
    m.read64 (c.cpu.readReg64 .x3) = n.read64 (c.cpu.readReg64 .x3) := by
  have byte (j : Nat) (hj : j < 8) : m.read8 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 j) =
      n.read8 (c.cpu.readReg64 .x3 + BitVec.ofNat 64 j) :=
    same.octets _ (.inr (.inr (caller_region_contains_offset (resultBuffer c.cpu)
      c.invocation.outputArea.valid j hj)))
  simp only [Memory.read64,byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide),
    byte 4 (by decide),byte 5 (by decide),byte 6 (by decide),byte 7 (by decide)]

theorem Loan.schedule (loan : Loan parent c s) (data : Inputs c i)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) {out}
    (path : c.Execution (stationary (borrowScope base c.cpu)) events out) :
    ∃ t, Scheduled c i env tick s events t := by
  obtain ⟨u,run,regs,mem,frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined (linked path)
      loan.scope env c.grants tick s loan.cpu loan.mem
  have a := answer data path
  have h := path.2.2.1.1
  have stack := congrArg State.sp loan.cpu
  have dst := register loan.cpu .x3
  refine ⟨u,run,path.2.2.2.1,fun e he => loan.scope.access (path.2.2.2.2 e he),frame,
    (congrArg State.status regs).symm.trans h.live,
    (congrArg State.pc regs).symm.trans (h.pc.trans (register loan.cpu .lr)),
    (congrArg State.sp regs).symm.trans (h.stack.trans stack),
    fun j => (register regs _).symm.trans ((h.saved j).trans (register loan.cpu _)),
    (register regs _).symm.trans a.code,?_,?_⟩
  · intro bad
    rw [← dst,← word mem,← word loan.mem]
    exact read64_eq_of_cells _ (a.failure bad)
  · intro b good
    rw [← dst,← word mem]
    exact a.success b good

theorem scheduled_pair {d : Call base} {j : Input}
    (a : Loan parent c s) (b : Loan parent d t)
    (left : Inputs c i) (right : Inputs d j) (same : PublicCall c.cpu d.cpu)
    (first second : BorrowEnvironment parent (fun _ => True)) (time other : Nat) :
    ∃ x y trace, Scheduled c i first time s trace x ∧ Scheduled d j second other t trace y := by
  obtain ⟨u,v,tr,p,q⟩ := c.paired d (stationary _) (stationary _) same
  obtain ⟨x,run⟩ := a.schedule left first time p
  obtain ⟨y,path⟩ := b.schedule right second other q
  exact ⟨x,y,tr,run,path⟩

end Discv5.IDVerify.Supplier.ARM64
