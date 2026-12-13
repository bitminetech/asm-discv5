import ImportedProofs.Secp256k1Verify.RISCV64.PublicIO

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModPow.RISCV64 (run)
open Secp256k1LiftX (liftX)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem CallableEntry.zero_r_trace {s : CPU} (c : CallableEntry s)
    (keyValid : liftX (inputTag s) (inputX s) ≠ none) (scalarZero : rValue s = 0) :
    ∃ t events, LiftReturned s t ∧ LiftTrace s t events ∧ t.reg 10 = 0#64 ∧
      LoadedR s t (loadedR t) ∧
      Replay (images s.pc) s (((events ++ rPrefixTrace t) ++ observations rZeroGate (loadedR t)) ++
        publishTrace (run rZeroGate (loadedR t))) (finished (run rZeroGate (loadedR t))) ∧
      (finished (run rZeroGate (loadedR t))).pc = s.reg 1 ∧
      (run rZeroGate (loadedR t)).pc = s.pc + 0x70e#64 ∧
      (run rZeroGate (loadedR t)).reg 2 = s.reg 2 - 944#64 ∧
      (run rZeroGate (loadedR t)).reg 20 = s.reg 13 := by
  let h := c.geometry
  obtain ⟨t, firstEvents, first, ret, _, lift⟩ := h.lift_return c.constants c.lift_fetch
  have key : t.reg 10 = 0#64 := by
    rw [ret.status]
    rcases lifted : liftX (inputTag s) (inputX s) with _ | p
    · exact False.elim (keyValid lifted)
    · rfl
  obtain ⟨read, data⟩ := h.read_r_stage first ret key
  obtain ⟨gate, branch⟩ := h.check_zero_r (first.append read) data
  let v := run rZeroGate (loadedR t)
  have pc : v.pc = s.pc + 0x70e#64 := by
    unfold rValue at scalarZero
    rw [branch.pc,data.scalar,h.r_preserved ret,scalarZero, if_pos rfl]
  have sp : v.reg 2 = s.reg 2 - 944#64 := (branch.registers 2 (by decide)).trans data.stack
  have dst : v.reg 20 = s.reg 13 := (branch.registers 20 (by decide)).trans data.output
  have memory : v.mem = t.mem := branch.memory.trans data.memory
  let history := (first.append read).append gate
  obtain ⟨tail, finish⟩ := h.publish_and_leave history pc sp dst
    (fun i => by rw [memory]; exact h.lift_return_saved ret i)
  exact ⟨t,firstEvents,ret,lift,key,data,history.append tail,finish.pc,pc,sp,dst⟩

theorem SamePublic.zero_r {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (keyValid : liftX (inputTag s) (inputX s) ≠ none) (scalarZero : rValue s = 0) :
    ∃ steps first second, Replay (images s.pc) s steps first ∧ Replay (images t.pc) t steps second ∧
      first.pc = s.reg 1 ∧ second.pc = t.reg 1 := by
  have keyT : liftX (inputTag t) (inputX t) ≠ none := by
    rw [← same.tag,← same.coordinate]
    exact keyValid
  obtain ⟨p,seenP,retP,liftP,keyP,loadP,left,endP,pcP,spP,dstP⟩ := h.zero_r_trace keyValid scalarZero
  obtain ⟨q,seenQ,retQ,liftQ,keyQ,loadQ,right,endQ,pcQ,spQ,dstQ⟩ :=
    k.zero_r_trace keyT (same.signatureR.symm.trans scalarZero)
  have lifted := same.lift_trace h k retP retQ liftP liftQ
  have reads := same.read_r retP retQ keyP keyQ
  have gate := zero_gate_public 0x584#64 (loadP.pc.trans ((congrArg (· + 0x17e#64) same.pc).trans loadQ.pc.symm))
  have publication := publish_public (pcP.trans ((congrArg (· + 0x70e#64) same.pc).trans pcQ.symm))
    (spP.trans ((congrArg (· - 944#64) same.stack).trans spQ.symm)) (dstP.trans (same.output.trans dstQ.symm))
  rw [← lifted,← reads,← publication] at right
  change observations rZeroGate (loadedR p) = observations rZeroGate (loadedR q) at gate
  rw [← gate] at right
  exact ⟨_,_,_,left,right,endP,endQ⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
