import ImportedProofs.Secp256k1Verify.X86_64.PublicIO
import ImportedProofs.Secp256k1Verify.X86_64.PublicFailures

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem Entry.zero_r_trace {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (zero : rValue s = 0) :
    ∃ t events, LiftReturned s t ∧ LiftTrace s t a events ∧ t.regs.get .rax = 0#64 ∧
      LoadedR s t (loadedR t) ∧
      LinkedReplay (family s.rip) a s (((events ++ rPrefixTrace t) ++ parentTrace rZeroGate (loadedR t)) ++
        publishTrace (execute rZeroGate (loadedR t))) (finished (execute rZeroGate (loadedR t))) ∧
      (finished (execute rZeroGate (loadedR t))).rip = returnPC s ∧
      (execute rZeroGate (loadedR t)).rip = s.rip + 0x453#64 ∧
      (execute rZeroGate (loadedR t)).regs.get .rsp = s.regs.get .rsp - 888#64 ∧
      (execute rZeroGate (loadedR t)).regs.get .rbx = s.regs.get .rcx ∧
      (execute rZeroGate (loadedR t)).ms = none := by
  obtain ⟨t, firstEvents, first, ret, _, lift⟩ := h.lift_return authorityScope
  have key : t.regs.get .rax = 0#64 := by
    rcases ret.status with success | failure
    · exact success
    · have contradiction := ret.value
      rw [failure, if_neg (by decide : (5#64 : Val) ≠ 0)] at contradiction
      rcases lifted : liftX (inputTag s) (inputX s) with _ | p
      · exact False.elim (validKey lifted)
      · simp [lifted] at contradiction
  let code := h.executable .verify
  obtain ⟨r, read⟩ := h.read_r_stage ret key (first.keeps_code code (h.code .verify))
  let u := loadedR t
  let v := execute rZeroGate u
  obtain ⟨z, checked⟩ := h.check_zero_r read ((first.append r).keeps_code code (h.code .verify))
  have reject : v.rip = s.rip + 0x453#64 := by
    unfold rValue at zero
    rw [checked.pc, read.scalar, h.r_preserved ret, zero, if_pos rfl]
  have sp : v.regs.get .rsp = s.regs.get .rsp - 888#64 :=
    (checked.registers .rsp (by decide)).trans read.stack
  have dst : v.regs.get .rbx = s.regs.get .rcx :=
    (checked.registers .rbx (by decide)).trans read.output
  have memory : v.mem = t.mem := checked.memory.trans read.memory
  have prefixRun := (first.append r).append z
  obtain ⟨tail, finish⟩ := h.publish_and_leave reject checked.live sp dst
    (by rw [memory]; exact h.lift_return_link ret)
    (fun i => by rw [memory]; exact h.lift_return_saved ret i)
    (prefixRun.keeps_code code (h.code .verify))
  exact ⟨t,firstEvents,ret,lift,key,read,prefixRun.append tail,finish.pc,reject,sp,dst,checked.live⟩

theorem SamePublic.zero_r {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (keyValid : liftX (inputTag s) (inputX s) ≠ none) (scalarZero : rValue s = 0) :
    ∃ steps first second, LinkedReplay (family s.rip) a s steps first ∧
      LinkedReplay (family t.rip) b t steps second ∧ first.rip = returnPC s ∧ second.rip = returnPC t := by
  have keyT : liftX (inputTag t) (inputX t) ≠ none := by
    rw [← same.tag,← same.coordinate]
    exact keyValid
  obtain ⟨p,seenP,retP,liftP,keyP,loadP,left,endP,pcP,spP,dstP,liveP⟩ :=
    h.zero_r_trace hs keyValid scalarZero
  obtain ⟨q,seenQ,retQ,liftQ,keyQ,loadQ,right,endQ,pcQ,spQ,dstQ,liveQ⟩ :=
    k.zero_r_trace ht keyT (same.signatureR.symm.trans scalarZero)
  have lifted := same.lift_trace h k hs ht retP retQ liftP liftQ
  have reads := same.read_r h k retP retQ keyP keyQ
  have gate := zero_gate_public 0x3eb#64
    (loadP.pc.trans ((congrArg (· + 0x56#64) same.pc).trans loadQ.pc.symm)) loadP.live loadQ.live
  have publication := publish_public (pcP.trans ((congrArg (· + 0x453#64) same.pc).trans pcQ.symm))
    (spP.trans ((congrArg (· - 888#64) same.sp).trans spQ.symm)) (dstP.trans (same.output.trans dstQ.symm))
    liveP liveQ
  rw [← lifted,← reads,← publication] at right
  change parentTrace rZeroGate (loadedR p) = parentTrace rZeroGate (loadedR q) at gate
  rw [← gate] at right
  exact ⟨_,_,_,left,right,endP,endQ⟩

end Discv5.Imported.Secp256k1Verify.X86_64
