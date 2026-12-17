import ImportedProofs.Discv5LookupStart.ARM64DonePost
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : State}

theorem zero_return {xs} (en : Zero.ARM64.Entry u)
    (run : Zero.ARM64.Completed u t xs) : Returned u t := by
  have abi := ARM64.discv5_zero.equal.abi u t xs en run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) :
      t.regs.read r = u.regs.read r := by
    have eq := congrArg (fun u : State => u.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    simpa [Zero.ARM64.kept,Arm64.RegFile.read,a,b] using eq
  have sp := congrArg State.sp abi.2
  have vs := congrArg State.vregs abi.2
  have fp := congrArg State.fpsr abi.2
  have tp := congrArg State.tpidrEl0 abi.2
  have fx : fixedRegs t = fixedRegs u :=
    Prod.ext vs (Prod.ext fp (Prod.ext tp (keep 18 (by decide))))
  refine ⟨abi.1,sp,run.2.2,?_,fx⟩
  intro r lo _
  simp only [State.readReg64,keep r (by omega)]

theorem copy_return {xs} (en : Copy.ARM64.Entry u)
    (run : Copy.ARM64.Completed u t xs) : Returned u t := by
  have abi := ARM64.discv5_copy.equal.abi u t xs en run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) :
      t.regs.read r = u.regs.read r := by
    have eq := congrArg (fun u : State => u.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    have c : r ≠ 2#5 := by intro e; subst r; contradiction
    have d : r ≠ 3#5 := by intro e; subst r; contradiction
    simpa [Copy.ARM64.kept,Arm64.RegFile.read,a,b,c,d] using eq
  have sp := congrArg State.sp abi.2
  have vs := congrArg State.vregs abi.2
  have fp := congrArg State.fpsr abi.2
  have tp := congrArg State.tpidrEl0 abi.2
  have fx : fixedRegs t = fixedRegs u :=
    Prod.ext vs (Prod.ext fp (Prod.ext tp (keep 18 (by decide))))
  refine ⟨abi.1,sp,run.2.2,?_,fx⟩
  intro r lo _
  simp only [State.readReg64,keep r (by omega)]

end Discv5.LookupStart.ARM64
