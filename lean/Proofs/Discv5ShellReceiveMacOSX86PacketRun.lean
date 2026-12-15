import Proofs.Discv5ShellReceiveMacOSX86DatagramSetup
import Proofs.Discv5ShellReceiveX86_64LinuxPadding

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation read_word_unchanged)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.X86_64.Linux (zeroBytes advancePadding padding_zero padding_nonzero)

structure PacketApart (event a : Val) : Prop where
  length : WordApart (event + 48) a
  size : WordApart event a
  kind : WordApart (event + 8) a

theorem packet_outside {event a : Val} (apart : PacketApart event a) (m : Mem) (len : Val) :
    (packetMemory m event len).read a = m.read a := by
  unfold packetMemory
  rw [apart.kind.read, apart.size.read, apart.length.read]

/-- After returning from the last child there are no more imports. The
remaining stores, padding loop and epilogue use the wrapper text and spills. -/
structure ExitImage (s : Cpu) (m : Mem) : Prop where
  image : loaded m s.rip linkedBody
  saved : SavedFrame s m

theorem ExitImage.preserved {s : Cpu} {m m' : Mem} {safe : Val → Prop}
    (h : ExitImage s m) (grant : Excludes s safe)
    (frame : ∀ a, safe a → m'.read a = m.read a) : ExitImage s m' := by
  have words (k : Nat) (fit : k ≤ 6) :
      m'.readSize .q (spillAddress s k) = m.readSize .q (spillAddress s k) :=
    read_word_unchanged _ fun j hj => frame _ (grant.registers k fit j hj)
  have link := words 0 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp by simp [spillAddress]] at link
  exact ⟨fun i hi => (frame _ (grant.text i hi)).trans (h.image i hi),
    ⟨link.trans h.saved.link, fun k hk => (words _ hk).trans (h.saved.regs k hk)⟩⟩

theorem packet_prefix {s u : Cpu}
    (pc : u.rip = pcAt s.rip 163) (live : u.ms = none)
    (stable : ExitImage s u.mem) (free : Excludes s (PacketApart u.regs.r12))
    (n : Nat) (fit : n ≤ 9) : ExitImage s (packetState u n).mem := by
  obtain ⟨_, _, mem, _⟩ := packet_layout (s := s) pc live n fit
  rw [mem]
  apply stable.preserved free
  intro a apart
  split
  · rfl
  split
  · exact apart.length.read _ _
  split
  · rw [apart.size.read, apart.length.read]
  exact packet_outside apart _ _

def HeaderAccess (event : Val) (o : Access) :=
  o.read = none ∧ (o.write = none ∨ o.write = some (event+48,8) ∨
    o.write = some (event,8) ∨ o.write = some (event+8,8))

theorem packet_segment {s u : Cpu}
    (pc : u.rip = pcAt s.rip 163) (live : u.ms = none)
    (stable : ExitImage s u.mem) (outside : ReturnOutside s)
    (free : Excludes s (PacketApart u.regs.r12))
    (n : Nat) (fit : n ≤ 9) :
    ∃ trace, trace.length = n ∧ (∀ o ∈ trace, HeaderAccess u.regs.r12 o) ∧ Segment s.rip (continuation s) u trace (packetState u n) := by
  induction n with
  | zero => exact ⟨[], rfl, by simp, .done _⟩
  | succ n ih =>
    obtain ⟨front, k, safe, before⟩ := ih (by omega)
    obtain ⟨next, active, _⟩ := packet_layout (s := s) pc live n (by omega)
    have saved := packet_prefix pc live stable free n (by omega)
    have last := actual_step active (next ▸ outside _) saved.image _ next
    rw [packet_setup_instruction n (by omega)] at last
    refine ⟨_, ?_, ?_, before.append last⟩
    · rw [List.length_append, k]; rfl
    intro o m
    rcases List.mem_append.mp m with prev|final
    · exact safe o prev
    obtain rfl := List.mem_singleton.mp final
    have eq : (packetState u n).regs.r12 = u.regs.r12 := by
      rw [(packet_layout (s := s) pc live n (by omega)).2.2.2.1]
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨rfl,.inr (.inl ?_)⟩
      simp [packetInstructions,writePacketLength,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,eq]
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inl rfl⟩
    · refine ⟨rfl,.inr (.inr (.inl ?_))⟩
      simp [packetInstructions,writeEventSize,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,eq]
    · refine ⟨rfl,.inr (.inr (.inr ?_))⟩
      simp [packetInstructions,writeDatagramKind,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,eq]
    all_goals exact ⟨rfl,.inl rfl⟩

theorem Excludes.map {s : Cpu} {p q : Val → Prop} (h : Excludes s p)
    (f : ∀ a, p a → q a) : Excludes s q :=
  ⟨fun i hi => f _ (h.text i hi), fun k hk i hi => f _ (h.registers k hk i hi),
   fun i hi n hn => f _ (h.stub i hi n hn), fun i hi n hn => f _ (h.slot i hi n hn),
   fun i hi => f _ (h.endpoint i hi)⟩

/-- A padding iteration can write only the byte at the current cursor. -/
def PaddingAccess (cursor : Val) (count : Nat) (o : Access) :=
  o.read = none ∧ (o.write = none ∨ ∃ i < count, o.write = some (cursor + BitVec.ofNat 64 i,1))

theorem PaddingAccess.next {cursor count o} (h : PaddingAccess (cursor+1) count o) :
    PaddingAccess cursor (count+1) o := by
  rcases h with ⟨rd,none|⟨i,hi,wr⟩⟩
  · exact ⟨rd,.inl none⟩
  refine ⟨rd,.inr ⟨1+i,by omega,?_⟩⟩
  rw [wr,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem pad_segment {s u : Cpu}
    (pc : u.rip = pcAt s.rip 172) (live : u.ms = none)
    (stable : ExitImage s u.mem) (outside : ReturnOutside s)
    (forward : u.flags.df = false) (byte : u.regs.rax = 0)
    (n : Nat) (fit : n ≤ 7) (count : u.regs.rcx = BitVec.ofNat 64 n)
    (free : Excludes s (fun a => ApartBytes u.regs.rdi a n)) :
    ∃ trace t, trace.length = n + 1 ∧
      (∀ o ∈ trace, PaddingAccess u.regs.rdi n o) ∧ Segment s.rip (continuation s) u trace t ∧
      t.mem = zeroBytes u.mem u.regs.rdi n ∧ t.rip = pcAt s.rip 173 ∧ t.ms = none ∧
      t.regs.rsp = u.regs.rsp ∧ t.flags.df = false ∧ ExitImage s t.mem := by
  have enc : instruction 172 = paddingInstruction := by decide +kernel
  induction n generalizing u with
  | zero =>
    have one := actual_step live (pc ▸ outside _) stable.image 172 pc
    rw [enc, show step paddingInstruction u = _ from padding_zero live count] at one
    refine ⟨_, _, rfl, ?_, one, rfl, ?_, live, rfl, forward, stable⟩
    · intro o m
      obtain rfl := List.mem_singleton.mp m
      refine ⟨rfl,.inl ?_⟩
      change (if u.regs.rcx = 0 then _ else _) = _
      rw [if_pos (show u.regs.rcx = 0 from count)]
    change u.rip + 2 = s.rip + 864#64
    rw [pc, show pcAt s.rip 172 = s.rip + 862 by rfl, BitVec.add_assoc]; rfl
  | succ n ih =>
    have ne : u.regs.rcx ≠ 0 := by
      rw [count]; intro z
      have val := congrArg BitVec.toNat z
      change (n + 1) % 2^64 = 0 at val
      rw [Nat.mod_eq_of_lt (by omega)] at val
      omega
    have one := actual_step live (pc ▸ outside _) stable.image 172 pc
    rw [enc, show step paddingInstruction u = _ from padding_nonzero live forward byte ne] at one
    let v := advancePadding u
    have same : ExitImage s v.mem := by
      apply stable.preserved free
      intro a ha
      exact Mem.read_write_ne _ _ _ _ (by simpa using ha 0 (by omega))
    have rest : Excludes s (fun a => ApartBytes v.regs.rdi a n) := by
      apply free.map
      intro a h i hi
      change a ≠ u.regs.rdi + 1#64 + BitVec.ofNat 64 i
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact h (1 + i) (by omega)
    have dec : v.regs.rcx = BitVec.ofNat 64 n := by
      change u.regs.rcx - 1 = _
      rw [count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨trace, t, len, safe, run, mem, next, active, stack, df, saved⟩ :=
      ih (u := v) pc live same forward byte (by omega) dec rest
    refine ⟨_, t, ?_, ?_, one.append run, mem, next, active, stack, df, saved⟩
    · rw [List.length_append, len]; simp [Nat.add_comm]
    intro o m
    rcases List.mem_append.mp m with first | rest
    · obtain rfl := List.mem_singleton.mp first
      refine ⟨rfl,.inr ⟨0,by omega,?_⟩⟩
      change (if u.regs.rcx = 0 then none else some (u.regs.rdi,1)) = _
      rw [if_neg ne,BitVec.add_zero]
    exact (safe o rest).next

end Discv5.ShellReceive.MacOS.X86_64
