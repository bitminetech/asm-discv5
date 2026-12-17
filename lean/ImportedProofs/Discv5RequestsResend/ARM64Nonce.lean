import ImportedProofs.Discv5RequestDispatch.Edit
import ImportedProofs.Discv5RequestDispatch.ARM64Transfer
import ImportedProofs.Discv5RequestsResend.ARM64Transit
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem nonce_frame (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code s.mem (nonceCall base s).mem :=
  fun _ _ _ => rfl

theorem nonce_args (base : Address) (h : Holding l j s) (src : s.readReg64 .x0 = l.nonce.base) :
    CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall base s) := by
  exact ⟨h.arch,h.sp,h.live,congrArg (· + 112) h.slot,src,rfl⟩

theorem nonce_entry (g : Space l i code) (h : Holding l j s) (src : s.readReg64 .x0 = l.nonce.base)
    (host : CopyMapping (nonceCall base s) code) :
    Copy.ARM64.Entry (nonceCall base s) ∧
    CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall base s) :=
  let a := nonce_args base h src
  ⟨a.enter (nonce_transfer g j) g host,a⟩

theorem nonce_return {xs} (en : Copy.ARM64.Entry (nonceCall base s))
    (run : Copy.ARM64.Completed (nonceCall base s) t xs) :
    Resumed s t (sitePC base 42) := by
  have abi := ARM64.discv5_copy.equal.abi (nonceCall base s) t xs en run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) :
      t.regs.read r = (nonceCall base s).regs.read r := by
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
  have fx : fixedRegs t = fixedRegs (nonceCall base s) :=
    Prod.ext vs (Prod.ext fp (Prod.ext tp (keep 18 (by decide))))
  refine ⟨abi.1,sp,?_,fx,run.2.2⟩
  intro r lo hi
  simp only [State.readReg64]
  rw [keep r (by omega)]
  have ne (k : Nat) (small : k ≤ 2 ∨ k = 30) : r ≠ BitVec.ofNat 5 k := by
    intro eq
    subst r
    rw [BitVec.toNat_ofNat] at lo hi
    omega
  simp [nonceCall,update,State.writeReg64,State.setPC,ne 0 (.inl (by decide)),
    ne 1 (.inl (by decide)),ne 2 (.inl (by decide)),ne 30 (.inr rfl),RegFile.read,RegFile.write]


end Discv5.RequestsResend.ARM64
