import Proofs.Discv5ShellReceiveMacOSX86PairReply

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


theorem widen (x : BitVec 16) : Value.trunc .w (x.zeroExtend 64) = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc,Size.mask,BitVec.toNat_and]
  change (x.zeroExtend 64).toNat &&& (2^16 - 1) = (x.zeroExtend 64).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by rw [BitVec.toNat_setWidth_of_le (by decide)]; exact x.isLt)

theorem widened_zero (x : BitVec 16) : Value.isZero .d (x.zeroExtend 64) = decide (x = 0) := by
  have wide : (x.zeroExtend 64).toNat = x.toNat := BitVec.toNat_setWidth_of_le (by decide)
  have mask : Value.trunc .d (x.zeroExtend 64) = x.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc,Size.mask,BitVec.toNat_and]
    change (x.zeroExtend 64).toNat &&& (2^32 - 1) = (x.zeroExtend 64).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by rw [wide]; exact Nat.lt_trans x.isLt (by decide : 2^16 < 2^32))
  apply Bool.eq_iff_iff.mpr
  simp only [Value.isZero,mask,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [← wide,h];rfl
  · intro h;rw [h];rfl

theorem socket_branch (h : At s exports u 396) (a : Layout s process) (t : Targets s)
    (read : u.mem.readSize .w (sp s+158) = socket.zeroExtend 64) :
    ∃ tr v, tr.length = 3 ∧ Segment s.rip (continuation s) u tr v ∧
      At s exports v (if socket = 0 then 414 else 598) ∧ v.mem = u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = socket.zeroExtend 64 := by
  have load := h.retire a.outside 71 (by decide +kernel) pairFlagLoad (by decide +kernel)
  rw [pair_flag_load _ h.live,show u.regs.rsp = sp s from h.stack,read,widen] at load
  let x := {u with rip := u.rip+9,regs := {u.regs with r14 := socket.zeroExtend 64}}
  have f : Pure u x 9 {u.regs with r14 := socket.zeroExtend 64} := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point : At s exports x 405 := f.advance h rfl rfl rfl
  have test := point.retire a.outside 72 (by decide +kernel)
    ⟨.bin .test .d (.reg .r14) (.reg .r14),3⟩ (by decide +kernel)
  rw [test_retired _ _ _ _ point.live] at test
  have g : Pure x (testRet x .d .r14 3) 3 x.regs := ⟨point.live,rfl,rfl,rfl,rfl⟩
  have cond : Cc.ne.eval (testRet x .d .r14 3).flags = pairSocketReady x := by
    simp [testRet,pairSocketReady,Regs.get,Cc.eval,Flags.logic,Flags.fromResult,
      Value.isZero,Value.trunc,BitVec.and_assoc]
  obtain ⟨tail,k,body,post⟩ := (g.advance point rfl rfl rfl).jump a.outside 73 (by decide +kernel)
    .ne 184 6 598 414 (by decide +kernel) (by decide) rfl t.release _ cond
  have dest : (if pairSocketReady x then 598 else (414 : Nat)) =
      (if socket = 0 then 414 else 598) := by
    rw [pairSocketReady,show x.regs.r14 = socket.zeroExtend 64 by rfl,widened_zero]
    by_cases zero : socket = 0 <;> simp [zero]
  rw [← dest]
  exact ⟨_,_,by simp [k],(load.append test).append body,post,rfl,rfl,rfl⟩

theorem timer_branch (h : At s exports u 414) (a : Layout s process) (t : Targets s)
    (read : u.mem.readSize .w (sp s+166) = flags.zeroExtend 64) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧
      At s exports v (if flags = 1 then 598 else 429) ∧ v.mem = u.mem ∧ v.regs = u.regs := by
  have first := h.retire a.outside 74 (by decide +kernel) timerFlagCompare (by decide +kernel)
  let x := step timerFlagCompare u
  have f : Pure u x 9 u.regs := by
    constructor <;> simp [x,timerFlagCompare,step,Cpu.stopped,h.live,wellFormed2,Operand.isMem,
      Cpu.setRip,Cpu.setFlags,Flags.sub,Flags.fromResult,atStack]
  have cmp : Cc.e.eval x.flags = decide (flags = 1) := by
    rw [show x = step timerFlagCompare u by rfl,timer_flag_compare _ h.live,
      show u.regs.rsp = sp s from h.stack,read,widen]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      apply BitVec.eq_of_toNat_eq
      have wide : (flags.zeroExtend 64).toNat = flags.toNat := BitVec.toNat_setWidth_of_le (by decide)
      rw [← wide,eq];rfl
    · intro eq;rw [eq];rfl
  obtain ⟨tail,k,run,post⟩ := (f.advance h rfl rfl rfl).jump a.outside 75 (by decide +kernel)
    .e 169 6 598 429 (by decide +kernel) (by decide) rfl t.release _ cmp
  have dest : (if decide (flags = 1) then 598 else (429 : Nat)) =
      (if flags = 1 then 598 else 429) := by simp
  rw [← dest]
  exact ⟨_,_,by simp [k],first.append run,post,f.mem,f.result⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
