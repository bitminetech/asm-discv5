import ImportedProofs.Discv5RequestsResend.ARM64Holding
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

structure Resumed (s t : State) (pc : Address) : Prop where
  pc : t.pc = pc
  sp : t.sp = s.sp
  saved : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  fixed : fixedRegs t = fixedRegs s
  live : t.status = .Running

theorem Resumed.holds {pc : Address} (back : Resumed s t pc) (h : Holding l j s) : Holding l j t := by
  exact ⟨h.arch,back.sp.trans h.sp,(back.saved 28 (by decide) (by decide)).trans h.work,
    (back.saved 20 (by decide) (by decide)).trans h.slot,back.live⟩

theorem message_return {xs} (en : RequestMessage.ARM64.Entry (messageCall base s))
    (run : RequestMessage.ARM64.completed (messageCall base s) t xs) :
    Resumed s t (sitePC base 34) := by
  have abi := ARM64.discv5_request_message.equal.abi (messageCall base s) t xs en run
  refine ⟨run.2.1,abi.1,?_,fixed_message (s := messageCall base s) en run,run.2.2⟩
  intro r lo hi
  rw [abi.2.2 r lo (by omega)]
  have ne (k : Nat) (small : k ≤ 2 ∨ k = 30) : r ≠ BitVec.ofNat 5 k := by
    intro eq
    subst r
    rw [BitVec.toNat_ofNat] at lo hi
    omega
  simp [messageCall,update,State.readReg64,State.writeReg64,State.setPC,ne 0 (.inl (by decide)),
    ne 1 (.inl (by decide)),ne 30 (.inr rfl),RegFile.read,RegFile.write]

theorem send_return (out : SendMessage.ARM64.Returned l (sendCall base s) t) :
    Resumed s t (sitePC base 38) := by
  refine ⟨out.pc,out.sp,?_,out.fixed,out.running⟩
  intro r lo hi
  rw [out.saved r lo (by omega)]
  have ne (k : Nat) (small : k ≤ 2 ∨ k = 30) : r ≠ BitVec.ofNat 5 k := by
    intro eq
    subst r
    rw [BitVec.toNat_ofNat] at lo hi
    omega
  simp [sendCall,update,State.readReg64,State.writeReg64,State.setPC,ne 0 (.inl (by decide)),
    ne 1 (.inl (by decide)),ne 2 (.inl (by decide)),ne 30 (.inr rfl),RegFile.read,RegFile.write]

end Discv5.RequestsResend.ARM64
