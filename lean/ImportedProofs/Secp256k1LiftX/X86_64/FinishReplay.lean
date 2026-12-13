import ImportedProofs.Secp256k1LiftX.X86_64.FinishAccess
import ImportedProofs.Secp256k1LiftX.X86_64.SquareReturn
import ImportedProofs.Secp256k1LiftX.X86_64.WorkingMemory

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

theorem Invocation.run_local_exact {s t : Cpu} {a : Authority} {prefixEvents} {off : Nat} {ops : List Instr}
    (h : Invocation s a) (past : LinkedReplay (family s.rip) a s prefixEvents t)
    (check : checkPath off ops = true) (pc : t.rip = s.rip + BitVec.ofNat 64 off)
    (data : DataGrants a ops t) (live : (execute ops t).ms = none) :
    LinkedReplay (family s.rip) a s (prefixEvents ++ parentTrace ops t) (execute ops t) := by
  have executable := h.executable .lift
  have loaded := past.keeps_code executable (h.code .lift)
  have address : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [address] at executable loaded
  exact past.append (path_replay_exact check pc loaded ⟨executable.code, executable.separate⟩ data live)

theorem Invocation.run_local {s t : Cpu} {a : Authority} {prefixEvents} {off : Nat} {ops : List Instr}
    (h : Invocation s a) (past : LinkedReplay (family s.rip) a s prefixEvents t)
    (check : checkPath off ops = true) (pc : t.rip = s.rip + BitVec.ofNat 64 off)
    (data : DataGrants a ops t) (live : (execute ops t).ms = none) :
    ∃ trace, LinkedReplay (family s.rip) a s trace (execute ops t) :=
  ⟨_, h.run_local_exact past check pc data live⟩

theorem BodyContext.local_store {s t u : Cpu} {off words len}
    (ctx : BodyContext s t) (write : LocalWrite t u off words len) : BodyContext s u := by
  have reg (r : GPR) : u.regs.get r = t.regs.get r := congrArg (fun regs : Regs => regs.get r) write.registers
  exact ⟨write.live, (reg .rsp).trans ctx.stack, (reg .rbx).trans ctx.output, (reg .rbp).trans ctx.input,
    (reg .r15).trans ctx.table⟩

theorem Invocation.write_one {s t : Cpu} {a : Authority} {pastEvents} (h : Invocation s a)
    (past : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s pastEvents t)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + 0x14b#64) :
    let u := execute storeOne t
    u.rip = s.rip + 0x17b#64 ∧ BodyContext s u ∧ PreserveFrame s t u ∧
      LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s
        (pastEvents ++ parentTrace storeOne t) u := by
  have write := one_store t ctx.live
  have data : DataGrants (restrictAuthority (scope s) a) storeOne t :=
    h.restrict.literal_data ctx 128 1 (by decide)
  refine ⟨?_, ctx.local_store write, h.local_preservesFrame ctx (off := 128) write (by decide), ?_⟩
  · rw [write.pc, pc, BitVec.add_assoc]
    rfl
  · exact h.restrict.run_local_exact past wrapper_checks.2.2.2.2.2.1 pc data write.live

theorem Invocation.write_zero {s t : Cpu} {a : Authority} {pastEvents} (h : Invocation s a)
    (past : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s pastEvents t)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + 0x1a1#64) :
    let u := execute storeZero t
    u.rip = s.rip + 0x1d1#64 ∧ BodyContext s u ∧ PreserveFrame s t u ∧
      LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s
        (pastEvents ++ parentTrace storeZero t) u := by
  have write := zero_store t ctx.live
  have data : DataGrants (restrictAuthority (scope s) a) storeZero t :=
    h.restrict.literal_data ctx 160 0 (by decide)
  refine ⟨?_, ctx.local_store write, h.local_preservesFrame ctx (off := 160) write (by decide), ?_⟩
  · rw [write.pc, pc, BitVec.add_assoc]
    rfl
  · exact h.restrict.run_local_exact past wrapper_checks.2.2.2.2.2.2.2.1 pc data write.live

end Discv5.Imported.Secp256k1LiftX.X86_64
