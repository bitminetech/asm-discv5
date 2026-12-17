import ImportedProofs.Discv5RequestDispatch.Edit
import ImportedProofs.Discv5RequestDispatch.ARM64Transfer
import ImportedProofs.Discv5RequestStart.ARM64Transit
namespace Discv5.RequestStart.ARM64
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


theorem node_frame (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code s.mem (nodeCall base s).mem :=
  fun _ _ _ => rfl

theorem node_args (base : Address) (h : Holding l j s) (src : s.readReg64 .x19 = q) :
    CopyArgs l (record l j.val).base q 104 (nodeCall base s) := by
  exact ⟨h.arch,h.sp,h.live,h.slot,src,rfl⟩

theorem node_entry (g : Space l i code) (h : Holding l j s) (d : Transfer l (record l j.val).base q 104) (src : s.readReg64 .x19 = q)
    (host : CopyMapping (nodeCall base s) code) :
    Copy.ARM64.Entry (nodeCall base s) ∧
    CopyArgs l (record l j.val).base q 104 (nodeCall base s) :=
  let a := node_args base h src
  ⟨a.enter d g host,a⟩

theorem node_return {xs} (en : Copy.ARM64.Entry (nodeCall base s))
    (run : Copy.ARM64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 33) := by
  have abi := ARM64.discv5_copy.equal.abi (nodeCall base s) t xs en run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) :
      t.regs.read r = (nodeCall base s).regs.read r := by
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
  have fx : fixedRegs t = fixedRegs (nodeCall base s) :=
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
  simp [nodeCall,update,State.writeReg64,State.setPC,ne 0 (.inl (by decide)),
    ne 1 (.inl (by decide)),ne 2 (.inl (by decide)),ne 30 (.inr rfl),RegFile.read,RegFile.write]


end Discv5.RequestStart.ARM64
