import Proofs.Discv5ShellReceiveMacOSX86ReturnRun
import Proofs.Discv5ShellReceiveMacOSX86Output

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)

def WordApart (p a : Val) := ∀ i < 8, a ≠ p + BitVec.ofNat 64 i

structure HeaderApart (event a : Val) : Prop where
  size : WordApart event a
  kind : WordApart (event + 8) a
  error : WordApart (event + 16) a

theorem WordApart.read {p a : Val} (apart : WordApart p a) (m : Mem) (v : Val) :
    (m.writeSize .q p v).read a = m.read a :=
  writeN_outside m p a v 8 apart

theorem header_outside {event a : Val} (apart : HeaderApart event a) (m : Mem) (error : Val) :
    (idleMemory m event error).read a = m.read a := by
  unfold idleMemory
  rw [apart.error.read, apart.kind.read, apart.size.read]

def TextApart (base event : Val) := ∀ i < linkedBody.length,
  HeaderApart event (base + BitVec.ofNat 64 i)

def idleAccess (u : Cpu) :=
  [observe u idleSize, observe (idleSized u) idleKind, observe (idleKinded u) idleError]

theorem idle_segment_exact {s u : Cpu} (pc : u.rip = pcAt s.rip 176) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (apart : TextApart s.rip u.regs.r12) :
    Segment s.rip (continuation s) u (idleAccess u) (idleWritten u) ∧
      loaded (idleWritten u).mem s.rip linkedBody ∧ (idleWritten u).rip = pcAt s.rip 179 := by
  obtain ⟨a, b⟩ := idle_prefix u live
  have c := idle_step u live
  have o0 : offset 176 = 874 := by decide +kernel
  have o1 : offset 177 = 882 := by decide +kernel
  have o2 : offset 178 = 891 := by decide +kernel
  have o3 : offset 179 = 896 := by decide +kernel
  have p1 : (idleSized u).rip = pcAt s.rip 177 := by
    simp [a, pc, pcAt, o0, o1, BitVec.add_assoc]
  have p2 : (idleKinded u).rip = pcAt s.rip 178 := by
    simp [b, pc, pcAt, o0, o2, BitVec.add_assoc]
  have h1 : loaded (idleSized u).mem s.rip linkedBody := by
    rw [a]
    intro i hi
    exact ((apart i hi).size.read u.mem 24).trans (image i hi)
  have h2 : loaded (idleKinded u).mem s.rip linkedBody := by
    rw [b]
    intro i hi
    exact ((apart i hi).kind.read (idleSized u).mem 8).trans (h1 i hi)
  have h3 : loaded (idleWritten u).mem s.rip linkedBody := by
    rw [c]
    intro i hi
    exact (header_outside (apart i hi) u.mem u.regs.r13).trans (image i hi)
  have first := actual_step live (pc ▸ outside 176) image 176 pc
  have second := actual_step (s := idleSized u) (by rw [a];exact live) (p1 ▸ outside 177) h1 177 p1
  have third := actual_step (s := idleKinded u) (by rw [b];exact live) (p2 ▸ outside 178) h2 178 p2
  rw [show instruction 176 = idleSize by decide +kernel] at first
  rw [show instruction 177 = idleKind by decide +kernel] at second
  rw [show instruction 178 = idleError by decide +kernel] at third
  refine ⟨first.append (second.append third), h3, ?_⟩
  simp [c, pc, pcAt, o0, o3, BitVec.add_assoc]

theorem idle_segment {s u : Cpu} (pc : u.rip = pcAt s.rip 176) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (apart : TextApart s.rip u.regs.r12) :
    ∃ trace, trace.length = 3 ∧ Segment s.rip (continuation s) u trace (idleWritten u) ∧
      loaded (idleWritten u).mem s.rip linkedBody ∧ (idleWritten u).rip = pcAt s.rip 179 :=
  ⟨idleAccess u,rfl,idle_segment_exact pc live image outside apart⟩

structure SavedFrame (s : Cpu) (m : Mem) : Prop where
  link : m.readSize .q s.regs.rsp = continuation s
  regs : ∀ k < 6, m.readSize .q (spillAddress s (k + 1)) = s.regs.get (spillRegister k)

def StackApart (s : Cpu) (event : Val) : Prop :=
  ∀ slot ≤ 6, ∀ j < 8, HeaderApart event (spillAddress s slot + BitVec.ofNat 64 j)

theorem SavedFrame.header {s : Cpu} {m : Mem} {event : Val}
    (saved : SavedFrame s m) (apart : StackApart s event) (value : Val) :
    SavedFrame s (idleMemory m event value) := by
  have preserved (i : Nat) (bound : i ≤ 6) :
      (idleMemory m event value).readSize .q (spillAddress s i) = m.readSize .q (spillAddress s i) :=
    read_word_unchanged _ fun j hj => header_outside (apart i bound j hj) _ _
  have first := preserved 0 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp by simp [spillAddress]] at first
  exact ⟨first.trans saved.link, fun k hk => (preserved (k + 1) hk).trans (saved.regs k hk)⟩

structure Restored (s t : Cpu) : Prop where
  pc : t.rip = continuation s
  sp : t.regs.rsp = s.regs.rsp + 8
  status : t.regs.rax = 0
  active : t.ms = none
  saved : ∀ k < 6, t.regs.get (spillRegister k) = s.regs.get (spillRegister k)

theorem epilogue_return {s u : Cpu} (pc : u.rip = pcAt s.rip 179)
    (sp : u.regs.rsp = s.regs.rsp - 264) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (saved : SavedFrame s u.mem) (valid : canonical (continuation s) = true) :
    let t := returned s (epilogueState u)
    ∃ trace, trace.length = 9 ∧ Segment s.rip (continuation s) u trace t ∧
      Restored s t ∧ t.mem = u.mem := by
  obtain ⟨trace, len, done⟩ := epilogue_segment pc sp live image outside saved.link valid
  obtain ⟨_, _, _, start, stack, same, active, ok⟩ := epilogue_setup s u pc sp live
  obtain ⟨running, memory, _⟩ := pop_properties s _ start stack active 6 (by decide)
  have status := pops_rax s _ start stack active 6 (by decide)
  have regs : SavedFrame s (epilogueState u).mem := by rwa [same]
  exact ⟨trace, len, done, ⟨rfl, rfl, status.trans ok, running,
    returned_saved s _ start stack active regs.regs⟩, memory.trans same⟩

theorem idle_return {s u : Cpu} (pc : u.rip = pcAt s.rip 176)
    (sp : u.regs.rsp = s.regs.rsp - 264) (live : u.ms = none)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (code : TextApart s.rip u.regs.r12) (stack : StackApart s u.regs.r12)
    (saved : SavedFrame s u.mem) (valid : canonical (continuation s) = true) :
    let t := returned s (epilogueState (idleWritten u))
    ∃ trace, trace.length = 12 ∧ Segment s.rip (continuation s) u trace t ∧
      Restored s t ∧ t.mem = idleMemory u.mem u.regs.r12 u.regs.r13 := by
  obtain ⟨front, n, before, mapped, atEnd⟩ := idle_segment pc live image outside code
  have final := idle_step u live
  obtain ⟨tail, k, after, restored, bytes⟩ := epilogue_return atEnd
    (by rw [final]; exact sp) (by rw [final]; exact live) mapped outside
    (by rw [final]; exact saved.header stack _) valid
  refine ⟨_, ?_, before.append after, restored, bytes.trans ?_⟩
  · rw [List.length_append, n, k]
  · rw [final]

end Discv5.ShellReceive.MacOS.X86_64
