import ImportedProofs.Discv5OnPong.ARM64CopyEntry
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {u : State}

theorem copy_return {ys} (entry : Copy.ARM64.Entry u)
    (run : Copy.ARM64.Completed u t ys) : Returned u t := by
  have abi := ARM64.discv5_copy.equal.abi u t ys entry run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) :
      t.regs.read r = u.regs.read r := by
    have eq := congrArg (fun s : State => s.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    have c : r ≠ 2#5 := by intro e; subst r; contradiction
    have d : r ≠ 3#5 := by intro e; subst r; contradiction
    simpa [Copy.ARM64.kept,Arm64.RegFile.read,a,b,c,d] using eq
  have sp := congrArg State.sp abi.2
  have vs := congrArg State.vregs abi.2
  have fp := congrArg State.fpsr abi.2
  have tp := congrArg State.tpidrEl0 abi.2
  refine ⟨abi.1,sp,run.2.2,?_,Prod.ext vs (Prod.ext fp (Prod.ext tp (keep 18 (by decide))))⟩
  intro r lo hi
  simp only [State.readReg64]
  rw [keep r (by omega)]

theorem copy_post {back fromAddr : Word} {off : Nat} {ys}
    (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .copy) back)
    (arg : CopyArgs (baseAt l d off) fromAddr n u)
    (mv : Move l d off fromAddr n)
    (entry : Copy.ARM64.Entry u)
    (run : Copy.ARM64.Completed u t ys) :
    Pinned l code initial back t ∧ Edit l d off n s.mem t.mem ∧
    (∀ j < n, t.mem.read8 (baseAt l d (off+j)) =
      s.mem.read8 (fromAddr+BitVec.ofNat 64 j)) := by
  have v := o.before.valid
  have copied := arg.effect (code := code) mv v entry run
  obtain ⟨keep,edit,bytes⟩ := mv.copied v o.envelope call.setup copied
  exact ⟨call.resume (copy_return entry run) keep,edit,bytes⟩

end Discv5.OnPong.ARM64
