import ImportedProofs.Discv5ENRDecode.X86ScheduledPath

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope CallAccess DataRace)
open Crypto.X86_64 (Event Environment platformState)
open Discv5.IDVerify.X86_64 (verifierRegion)

variable {layout : LinkLayout} {d : Deployment layout} {out : Cpu} {obs : List Observation}

open Crypto.Baseline (KeepsBorrowed)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {c : Invocation d} {env : Environment d.scope} {tick : Nat}

structure Invocation.Scheduled (c : Invocation d) (env : Environment d.scope) (tick : Nat)
    (obs : List Observation) (out : Cpu) : Prop where
  path : Interleaved env d.base layout c.caller c.point c.verify d.sha d.keccak tick c.cpu obs out
  returned : out.rip = returnPC c.cpu
  first : BeforeReturn (returnPC c.cpu) obs

theorem Invocation.Completed.schedule (run : c.Completed obs out)
    (env : Environment d.scope) (tick : Nat) :
    ∃ last : Mem, c.Scheduled env tick obs {out with mem := last} ∧
      KeepsBorrowed d.scope out.mem.read last.read := by
  obtain ⟨last, path, kept⟩ := Execution.lift c.grants c.entry.gate.code run.path env tick c.cpu.mem
    (KeepsBorrowed.refl _ _)
  exact ⟨last, ⟨path, run.atReturn, run.first⟩, kept⟩

theorem Invocation.Published.transfer (result : c.Published out)
    {last : Mem} (same : KeepsBorrowed d.scope out.mem.read last.read) :
    c.Published {out with mem := last} := by
  have octets : Unchanged out.mem last d.output 3208 := fun i fit =>
    same _ (.inr (.inr (.inl (caller_region_contains_offset _ c.storage.outputValid i fit))))
  refine ⟨result.status, ?_, result.capacity, ?_⟩
  · intro r h
    exact (result.success r h).trans (congrArg Except.ok octets.octets.symm)
  · intro short p hit
    have held : d.scope.protected p :=
      .inr (hit.imp_right fun h => .inl h)
    exact (same p held).trans (result.short short p hit)

structure ScheduledResult (c : Invocation d) (env : Environment d.scope) (tick : Nat)
    (obs : List Observation) (out : Cpu) : Prop where
  ran : c.Scheduled env tick obs out
  publication : c.Published out
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none
  bounded : obs.length ≤ instructionBudget
  access : Safe d.scope obs
  frame : ∀ p, d.scope.protected p → ¬d.scope.exclusive p → out.mem.read p = c.cpu.mem.read p
  races : ∀ event ∈ obs, ∀ time cpu, ¬DataRace event.access (env.event time cpu)

theorem Invocation.run (c : Invocation d) (env : Environment d.scope) (tick : Nat) :
    ∃ obs out, ScheduledResult c env tick obs out := by
  obtain ⟨obs, out, serial, status, done⟩ := c.complete
  obtain ⟨_, ret⟩ := done.finished.returned
  obtain ⟨last, scheduled, kept⟩ := serial.schedule env tick
  exact ⟨obs, {out with mem := last}, scheduled, status.transfer kept, ret.stack, ret.registers,
    done.platform, ret.live, done.bounded, done.safe,
    fun p held fixed => (kept p held).trans (done.preserved p fixed), done.safe.raceFree env⟩

end Discv5.ENRDecode.X86_64
