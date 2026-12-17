import ImportedProofs.Discv5RequestStart.ARM64Clear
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


theorem clear_return {xs} (en : Zero.ARM64.Entry (clearCall base s))
    (run : Zero.ARM64.Completed (clearCall base s) t xs) :
    Resumed s t (sitePC base 29) := by
  have abi := ARM64.discv5_zero.equal.abi (clearCall base s) t xs en run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) :
      t.regs.read r = (clearCall base s).regs.read r := by
    have eq := congrArg (fun u : State => u.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    simpa [Zero.ARM64.kept,Arm64.RegFile.read,a,b] using eq
  have sp := congrArg State.sp abi.2
  have vs := congrArg State.vregs abi.2
  have fp := congrArg State.fpsr abi.2
  have tp := congrArg State.tpidrEl0 abi.2
  have fx : fixedRegs t = fixedRegs (clearCall base s) :=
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
  simp [clearCall,update,State.writeReg64,State.setPC,ne 0 (.inl (by decide)),
    ne 1 (.inl (by decide)),ne 30 (.inr rfl),RegFile.read,RegFile.write]


theorem cleared {xs} (g : Space l i code) (h : Holding l j s)
    (en : Zero.ARM64.Entry (clearCall base s)) (run : Zero.ARM64.Completed (clearCall base s) t xs) :
    Resumed s t (sitePC base 29) ∧ Holding l j t ∧ Cleared l code j s.mem t.mem := by
  have back := clear_return en run
  have push := clear_frame base g h
  have written := (ARM64.discv5_zero.equal.reference (clearCall base s) t xs en run).2
  refine ⟨back,back.holds h,?_,?_⟩
  · intro x hit stack miss
    have length : Zero.ARM64.size (clearCall base s) = 152 := rfl
    have a := written x
    rw [clear_dest base h,length,Zero.reference,if_neg (show ¬ ((record l j.val).base.toNat ≤ x.toNat ∧ x.toNat < (record l j.val).base.toNat + 152) from miss)] at a
    exact a.trans (push _ hit stack)
  · intro x hit
    have length : Zero.ARM64.size (clearCall base s) = 152 := rfl
    have a := written x
    rw [clear_dest base h,length,Zero.reference,if_pos (show (record l j.val).base.toNat ≤ x.toNat ∧ x.toNat < (record l j.val).base.toNat + 152 from hit)] at a
    exact a

theorem node_written {xs} {before : Arm64.Memory} (g : Space l i code) (h : Holding l j s)
    (src : Source l code q) (out : Cleared l code j before s.mem)
    (args : CopyArgs l (record l j.val).base q 104 (nodeCall base s))
    (en : Copy.ARM64.Entry (nodeCall base s)) (run : Copy.ARM64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 33) ∧ Holding l j t ∧
    Prepared l code j q before t.mem := by
  have push := node_frame base g h
  have copy := args.effect (code := code) (src.transfer g.valid j) en run
  have back := node_return en run
  exact ⟨back,back.holds h,prepare g src out push copy⟩

end Discv5.RequestStart.ARM64
