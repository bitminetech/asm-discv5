import Proofs.Discv5ShellReceiveMacOSX86TimerService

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


variable {due : Nat} {c : ClockReply}

theorem reachable_deadline (d : Decision s exports c u) (mode : waitPlan s c = .timer due) :
    u.regs.rdx.toNat ≤ maxMillisecond.toNat := by
  rw [d.deadline]
  apply Nat.le_of_not_lt
  intro high
  rw [intel_horizon_exact] at high
  have infinite : waitPlan s c = .infinite := by
    unfold waitPlan MacOSWait.plan
    exact if_pos high
  rw [infinite] at mode
  contradiction

theorem tick_product (v : Val) (bound : v.toNat ≤ maxMillisecond.toNat) :
    (Value.imulPair .q v 1000000).1 = v * 1000000 := by
  have msb : v.msb = false := by
    apply Bool.eq_false_iff.mpr
    intro set
    have large := BitVec.msb_eq_true_iff_two_mul_ge.mp set
    change v.toNat ≤ 18446744073709 at bound
    omega
  have sign : Value.msb .q v = false := msb
  have trunc64 (w : Val) : Value.trunc .q w = w := BitVec.and_allOnes
  simp only [Value.imulPair,Value.sval,sign,show Value.msb .q 1000000 = false by decide,
    Bool.false_eq_true,if_false,Value.uval,trunc64,Size.bits]
  rw [← Int.natCast_mul, show (2^128 : Int) = (↑(2^128 : Nat) : Int) by rfl,
    Int.ofNat_mod_ofNat, Int.toNat_natCast, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_mul])

structure Pure (u v : Cpu) (len : Nat) (regs : Regs) : Prop where
  active : v.ms = none
  df : v.flags.df = u.flags.df
  mem : v.mem = u.mem
  next : v.rip = u.rip + BitVec.ofNat 64 len
  result : v.regs = regs

theorem Pure.advance {len : Nat} {regs : Regs} (f : Pure u v len regs)
    (h : At s exports u pc) (stack : regs.rsp = u.regs.rsp) (socket : regs.rbx = u.regs.rbx)
    (event : regs.r12 = u.regs.r12) : At s exports v (pc + len) := by
  refine ⟨⟨f.active,f.df.trans h.forward,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [f.mem];exact h.stable
  · rw [f.result,stack];exact h.stack
  · rw [f.result,socket];exact h.socket
  · rw [f.result,event];exact h.event
  · rw [f.result,socket,f.mem];exact h.descriptor
  · rw [f.next,h.site,BitVec.ofNat_add,BitVec.add_assoc]

def scaleTick (u : Cpu) := step ⟨.imulr .q .r15 (.reg .rdx) (some 1000000),7⟩ u

theorem scale_tick (live : u.ms = none) (bound : u.regs.rdx.toNat ≤ maxMillisecond.toNat) :
    Pure u (scaleTick u) 7 {u.regs with r15 := u.regs.rdx * 1000000} := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have mul : (Value.imulPair .q u.regs.rdx 1000000#64).1 = u.regs.rdx * 1000000#64 := tick_product u.regs.rdx bound
  constructor <;> simp [scaleTick,step,Cpu.stopped,live,Cpu.getReg,Cpu.readOperand,Cpu.setFlags,
    Cpu.setReg,Cpu.setRip,Regs.set,Regs.get,Value.trunc,Size.mask,full,Cpu.undefBit,Oracle.draw,
    imulrEncodable,Flags.mulFlags,show (Size.q != Size.b) = true from rfl] <;> first | exact mul | rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
