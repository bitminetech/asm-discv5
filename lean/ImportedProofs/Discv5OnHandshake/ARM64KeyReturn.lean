import ImportedProofs.Discv5OnHandshake.ARM64KeyEntry

namespace Discv5.DeriveKeys.ARM64
open Arm64 (Memory State)
open Crypto.ARM64.Imported
open ENRDecode.ARM64 (ScalarTrace MemoryLoan)
open Hash.ARM64 (stationary ScheduledPath)
open AES128GHASH.RV64 (octets)
open OnHandshake (kept_octets read_input)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {k : LinkLayout} {s out : State} {m : Memory}

structure Returned (k : LinkLayout) (s t : State) (xs : List InstructionObservation) : Prop where
  path : ScheduledPath (program s.pc k) (stationary (scope k s)) 0 s xs t
  trace : ScalarTrace (program s.pc k) s xs t
  first : ∀ e ∈ xs, e.pc ≠ s.readReg64 .lr
  pc : t.pc = s.readReg64 .lr
  live : t.status = .Running
  stack : t.sp = s.sp
  registers : ∀ i : Fin 12,
    t.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  platform : Crypto.P256.ModPow.ARM64.SystemFrame s t
  code : t.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputs s)))
  frame : ∀ p, ¬(scope k s).exclusive p → t.mem.cells p = s.mem.cells p
  failure : reference (inputs s) = none →
    ∀ p, (buffers s).output.Contains p → t.mem.read8 p = s.mem.read8 p
  success : ∀ data, (reference (inputs s)).map encode = some data →
    octets t.mem (buffers s).keys 32 = data.data.toList

theorem from_model (c : Invocation k) (eq : c.cpu = s.setMem m)
    (host : KeyHost k s m) :
    ∃ t xs model, c.Scheduled (stationary (scope k c.cpu)) 0 xs model ∧ Returned k s t xs := by
  have pc : c.cpu.pc = s.pc := by rw [eq]; rfl
  have args : buffers c.cpu = buffers s := by rw [eq]; rfl
  have ptr : c.cpu.sp = s.sp := by rw [eq]; rfl
  have link : c.cpu.readReg64 .lr = s.readReg64 .lr := by rw [eq]; rfl
  have matchScope : scope k c.cpu = scope k s := by rw [eq]; rfl
  have same : CPUProjection c.cpu = CPUProjection s := by rw [eq]; rfl
  have grant : MemoryLoan (scope k c.cpu) c.cpu.mem s.mem := by rw [eq]; exact host.projection
  have layout : Layout s := by
    have g := c.entry.geometry
    rw [eq] at g
    exact ⟨g.room,g.aligned,g.buffersValid⟩
  have input : inputs c.cpu = inputs s := by
    rw [eq]
    exact read_input layout.buffersValid (fun p hp =>
      (host.projection.initialized p (.inl (.inl hp)) (host.ready p (.inl hp))).2)
  obtain ⟨xs,t,model,run,path,trace,modelTrace,after,mem⟩ := c.physical same grant
  have done := (c.every run).1
  have first := run.2.2
  have finish := run.2.1
  have reg (r : Arm64.Reg) : model.readReg64 r = t.readReg64 r :=
    congrArg (fun z => z.readReg64 r) after
  have back (r : Arm64.Reg) : c.cpu.readReg64 r = s.readReg64 r :=
    congrArg (fun z => z.readReg64 r) same
  have projected (p : Address) (inside : (buffers s).output.Contains p) :
      model.mem.read8 p = t.mem.read8 p := by
    have known : c.cpu.mem.isLazyFree p = false := by rw [eq]; exact host.ready p (.inr inside)
    have ready := modelTrace.initialized p (.inl known)
    exact (mem.initialized p (.inr (.inr (args.symm ▸ inside))) ready).2
  rw [pc,matchScope] at path
  rw [pc] at trace
  have frame := (OnAddNode.ARM64.retained path).2.2
  refine ⟨t,xs,model,run,path,trace,?_,(congrArg State.pc after).symm.trans (finish.trans link),
    (congrArg State.status after).symm.trans done.live,
    (congrArg State.sp after).symm.trans (done.stack.trans ptr),
    fun i => (reg _).symm.trans ((done.registers i).trans (back _)),?_,?_,frame,?_,?_⟩
  · rw [← link]; exact first
  · have sys := done.platform
    rw [eq] at sys
    exact ⟨fun r h => (reg _).symm.trans (sys.regs r h),
      (congrArg State.vregs after).symm.trans sys.vectors,
      (congrArg State.fpsr after).symm.trans sys.fpsr,
      (congrArg State.tpidrEl0 after).symm.trans sys.threadPointer⟩
  · rw [← reg,done.code,input]
  · intro failed p inside
    rw [← input] at failed
    have unchanged := done.failure failed p (args.symm ▸ inside)
    exact (projected p inside).symm.trans ((read8_of_cell _ unchanged).trans
      (grant.initialized p (.inr (.inr (args.symm ▸ inside))) (by rw [eq]; exact host.ready p (.inr inside))).2)
  · intro data ok
    rw [← input] at ok
    have success := done.success data ok
    rw [args] at success
    exact (kept_octets layout.buffersValid.keys (fun p hp => (projected p hp).symm)).trans success

end Discv5.DeriveKeys.ARM64
