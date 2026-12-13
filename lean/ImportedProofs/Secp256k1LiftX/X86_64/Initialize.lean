import ImportedProofs.Secp256k1LiftX.X86_64.Parse
import ImportedProofs.Secp256k1LiftX.X86_64.StoreAccess
import ImportedProofs.Secp256k1LiftX.X86_64.LocalMemory

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

def initialized (s : Cpu) := execute storeInput (checked s)

def initialTrace (s : Cpu) : List Event := coordinateTrace s ++ parentTrace storeInput (checked s)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem Invocation.initialize {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) (reduced : (coordinate s).value < prime) :
    (initialized s).rip = s.rip + 0x8b#64 ∧ BodyContext s (initialized s) ∧
    readLimbs (initialized s).mem ((initialized s).regs.get .rsp) = coordinate s ∧
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (initialTrace s) (initialized s) := by
  obtain ⟨pc, words, _, ctx, ready⟩ := h.run_coordinate tag
  rw [if_pos reduced] at pc
  have stored := input_store (checked s) ctx.live
  let restricted := h.restrict
  have executable := restricted.executable .lift
  have image := ready.keeps_code executable (h.code .lift)
  have base : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [base] at executable image
  have rights : CodeAuthority instructions s.rip _ := ⟨executable.code, executable.separate⟩
  have writing := path_replay_exact wrapper_checks.2.2.2.1 pc image rights
    (restricted.input_store_data ctx) stored.live
  refine ⟨?_, ⟨stored.live, ?_, ?_, ?_, ?_⟩, ?_, ready.append writing⟩
  · unfold initialized
    rw [stored.pc, pc, BitVec.add_assoc]
    rfl
  · exact (congrArg (fun regs : Regs => regs.get .rsp) stored.registers).trans ctx.stack
  · exact (congrArg (fun regs : Regs => regs.get .rbx) stored.registers).trans ctx.output
  · exact (congrArg (fun regs : Regs => regs.get .rbp) stored.registers).trans ctx.input
  · exact (congrArg (fun regs : Regs => regs.get .r15) stored.registers).trans ctx.table
  · have sp : (initialized s).regs.get .rsp = (checked s).regs.get .rsp :=
      congrArg (fun regs : Regs => regs.get .rsp) stored.registers
    have storedWords : readLimbs (initialized s).mem ((checked s).regs.get .rsp + 0#64) =
        coordinate s := (local_readback stored).trans words
    rw [sp, ← BitVec.add_zero ((checked s).regs.get .rsp)]
    exact storedWords

end Discv5.Imported.Secp256k1LiftX.X86_64
