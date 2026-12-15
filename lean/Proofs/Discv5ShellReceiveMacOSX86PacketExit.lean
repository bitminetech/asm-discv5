import Proofs.Discv5ShellReceiveMacOSX86PacketRun
import Proofs.Discv5ShellReceiveX86_64LinuxReplay

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.X86_64.Linux (event_words zeroBytes)

def padCount (len : Val) : Nat := (nativePaddingCount len).toNat

def deliveredMemory (m : Mem) (event len : Val) : Mem :=
  zeroBytes (packetMemory m event len) (event + (len + 56)) (padCount len)

theorem packet_jump {s t : Cpu} (pc : t.rip = pcAt s.rip 173) (live : t.ms = none)
    (outside : ReturnOutside s) (image : loaded t.mem s.rip linkedBody)
    (target : canonical (s.rip + 896) = true) :
    Segment s.rip (continuation s) t [observe t (instruction 173)] (t.setRip (pcAt s.rip 179)) := by
  have one := actual_step live (pc ▸ outside _) image 173 pc
  have delta : t.rip + 2#64 + 30 = pcAt s.rip 179 := by
    rw [pc]
    change s.rip + 864#64 + 2 + 30 = s.rip + 896#64
    simp [BitVec.add_assoc]
  have encoded : instruction 173 = ⟨.jmp (.rel 30), 2⟩ := by decide +kernel
  rw [encoded, step_jmp_rel 30 live (by rw [delta]; exact target), delta] at one
  rw [encoded]; exact one

/-- A padding store starts after the copied bytes. -/
def TailAccess (event : Val) (len : Nat) (o : Access) :=
  o.read = none ∧ (o.write = none ∨
    ∃ i < Discv5.ShellReceive.eventCapacity, 56 + len ≤ i ∧ o.write = some (event + BitVec.ofNat 64 i,1))

def PacketAccess (s : Cpu) (event : Val) (len : Nat) (o : Access) :=
  HeaderAccess event o ∨ TailAccess event len o ∨
    ∃ t : Cpu, t.rip = pcAt s.rip 179 ∧ t.regs.rsp = s.regs.rsp-264 ∧ t.ms = none ∧
      o ∈ epilogueAccess t

theorem packet_return {s u : Cpu}
    (pc : u.rip = pcAt s.rip 163) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 264) (forward : u.flags.df = false)
    (stable : ExitImage s u.mem) (outside : ReturnOutside s)
    (free : Excludes s (PacketApart u.regs.r12))
    (fit : u.regs.r14 ≤ 1280)
    (padding : Excludes s (fun a =>
      ApartBytes (u.regs.r12 + (u.regs.r14 + 56)) a (padCount u.regs.r14)))
    (target : canonical (s.rip + 896) = true)
    (valid : canonical (continuation s) = true) :
    ∃ trace t, Segment s.rip (continuation s) u trace t ∧
      trace.length = 20 + padCount u.regs.r14 ∧ (∀ o ∈ trace, PacketAccess s u.regs.r12 u.regs.r14.toNat o) ∧
      Restored s t ∧
      t.mem = deliveredMemory u.mem u.regs.r12 u.regs.r14 := by
  obtain ⟨first, n, fields, setup⟩ := packet_segment pc live stable outside free 9 (by decide)
  obtain ⟨next, active, memory, regs, df⟩ := packet_layout (s := s) pc live 9 (by decide)
  have saved := packet_prefix pc live stable free 9 (by decide)
  let p := packetState u 9
  have ptr : p.regs.rdi = u.regs.r12 + (u.regs.r14 + 56) := by rw [show p.regs = _ from regs]; rfl
  have count : p.regs.rcx = BitVec.ofNat 64 (padCount u.regs.r14) := by
    rw [show p.regs = _ from regs, padCount, BitVec.ofNat_toNat]; rfl
  have bound : padCount u.regs.r14 ≤ 7 := (event_words _ fit).2.2.1
  obtain ⟨middle, v, m, padSafe, padded, bytes, post, running, stk, _, grant⟩ :=
    pad_segment next active saved outside (df.trans forward) (by rw [regs]; rfl)
      _ bound count (by rw [show (packetState u 9).regs.rdi = _ from ptr]; exact padding)
  have jump := packet_jump post running outside grant.image target
  have stack : v.regs.rsp = s.regs.rsp - 264 := by rw [stk, regs]; exact sp
  obtain ⟨_, _, _, restored, mem⟩ :=
    epilogue_return (s := s) (u := v.setRip (pcAt s.rip 179)) rfl stack running grant.image
      outside grant.saved valid
  let endState := v.setRip (pcAt s.rip 179)
  have exit := epilogue_segment_exact (s := s) (u := endState) rfl stack running
    grant.image outside grant.saved.link valid
  have k : (epilogueAccess endState).length = 9 := rfl
  refine ⟨_, _, ((setup.append padded).append jump).append exit, ?_, ?_, restored, mem.trans ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, n, m, k, List.length_singleton]
    omega
  · intro o ho
    rcases List.mem_append.mp ho with firstPart|last
    · rcases List.mem_append.mp firstPart with writes|branch
      · rcases List.mem_append.mp writes with head|mid
        · exact .inl (fields o head)
        rcases padSafe o mid with ⟨rd,quiet|⟨i,hi,wr⟩⟩
        · exact .inr (.inl ⟨rd,.inl quiet⟩)
        have room : u.regs.r14.toNat + 56 + i < Discv5.ShellReceive.eventCapacity := by
          obtain ⟨lo,upper,_⟩ := event_words _ fit
          have small : u.regs.r14.toNat ≤ 1280 := fit
          have bound : (rounded u.regs.r14).toNat ≤ 1336 := upper
          have sum : (u.regs.r14+56).toNat = u.regs.r14.toNat + 56 := by
            rw [BitVec.toNat_add]
            change (u.regs.r14.toNat + 56) % 2^64 = _
            exact Nat.mod_eq_of_lt (by omega)
          unfold padCount nativePaddingCount at hi
          change u.regs.r14 + 56 ≤ rounded u.regs.r14 at lo
          rw [BitVec.toNat_sub_of_le lo,sum] at hi
          change u.regs.r14.toNat + 56 + i < 1336
          omega
        refine .inr (.inl ⟨rd,.inr ⟨_,room,by omega,?_⟩⟩)
        rw [wr,show (packetState u 9).regs.rdi = _ from ptr,BitVec.ofNat_add,BitVec.ofNat_add,
          BitVec.ofNat_toNat,BitVec.add_assoc]
        rfl
      obtain rfl := List.mem_singleton.mp branch
      exact .inl ⟨rfl,.inl rfl⟩
    exact .inr (.inr ⟨endState,rfl,stack,running,last⟩)
  · change v.mem = _
    rw [bytes, memory, show (packetState u 9).regs.rdi = _ from ptr]
    rfl

end Discv5.ShellReceive.MacOS.X86_64
