import ImportedProofs.Discv5RequestsResend.ARM64Compare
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


variable {k : Fin 32}

theorem node_args (base : Address) (h : Holding l j s) (peer : s.readReg64 .x19 = (record l k.val).base) :
    Comparing l j k 0 (nodeCall base s) := by
  have z (i : Fin 32) : (field l i 0).base = (record l i.val).base := by
    simp [field,SendMessage.Layout.atOffset]
  exact ⟨h.arch,h.sp,by decide,h.slot.trans (z j).symm,peer.trans (z k).symm,rfl,h.live⟩

theorem node_entry (g : Space l i code) (h : Holding l j s)
    (peer : s.readReg64 .x19 = (record l k.val).base) (b : CompareMapping (nodeCall base s) code) :
    Requirements.ByteEqual.ARM64.Entry (nodeCall base s) ∧
    Comparing l j k 0 (nodeCall base s) :=
  let a := node_args base h peer
  ⟨a.enter g b,a⟩

theorem node_frame (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code s.mem (nodeCall base s).mem :=
  fun _ _ _ => rfl

theorem node_return {xs} (en : Requirements.ByteEqual.ARM64.Entry (nodeCall base s))
    (run : Requirements.ByteEqual.ARM64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 25) ∧ t.mem = (nodeCall base s).mem := by
  have abi := ARM64.discv5_equal.equal.abi (nodeCall base s) t xs en run
  have live := (congrArg State.status abi.2.1.ambientEq).trans en.running
  have vs := congrArg State.vregs abi.2.1.ambientEq
  have fp := congrArg State.fpsr abi.2.1.ambientEq
  have tp := congrArg State.tpidrEl0 abi.2.1.ambientEq
  have keep := abi.2.1.registers
  have fx : fixedRegs t = fixedRegs (nodeCall base s) :=
    Prod.ext vs (Prod.ext fp (Prod.ext tp (keep 18 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))))
  have mem := congrArg State.mem abi.2.1.ambientEq
  refine ⟨⟨abi.1,abi.2.2,?_,fx,live⟩,mem⟩
  intro r lo hi
  have ne (k : Nat) (small : k ≤ 5 ∨ k = 30) : r ≠ BitVec.ofNat 5 k := by
    intro eq
    subst r
    rw [BitVec.toNat_ofNat] at lo hi
    omega
  simp only [State.readReg64]
  rw [keep r (ne 0 (.inl (by decide))) (ne 1 (.inl (by decide))) (ne 2 (.inl (by decide))) (ne 3 (.inl (by decide))) (ne 4 (.inl (by decide))) (ne 5 (.inl (by decide)))]
  simp [nodeCall,update,State.writeReg64,State.setPC,ne 0 (.inl (by decide)),
    ne 1 (.inl (by decide)),ne 2 (.inl (by decide)),ne 30 (.inr rfl),RegFile.read,RegFile.write]

theorem node_test {xs} (g : Space l i code) (h : Holding l j s)
    (d : Comparing l j k 0 (nodeCall base s))
    (en : Requirements.ByteEqual.ARM64.Entry (nodeCall base s))
    (run : Requirements.ByteEqual.ARM64.Completed (nodeCall base s) t xs) :
    Resumed s t (sitePC base 25) ∧ Holding l j t ∧ Reply.CallFrame l code s.mem t.mem ∧
    t.regs.read 0#5 = pair s.mem l j k 0 := by
  obtain ⟨back,mem⟩ := node_return en run
  have push := node_frame base g h
  have value := d.value en run
  rw [pair_fixed g push j k d.fit] at value
  refine ⟨back,back.holds h,?_,value⟩
  rw [mem]; exact push

end Discv5.RequestsResend.ARM64
