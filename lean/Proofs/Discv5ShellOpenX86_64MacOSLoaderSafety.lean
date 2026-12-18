import Proofs.Discv5ShellOpenX86_64MacOSDispatch

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

theorem dispatchWithin (e : Entry g ep s) (op : Operation) :
    TraceWithin s (dispatchTrace s.rip s.regs.rsp op) := by
  have stubCode : FetchWithin s (stub s.rip op) 6 := by
    simpa [stubText] using loaderCode e (stubMember s op) (off := 0) (width := 6) (by exact Nat.le_refl _)
  have slot : ReadsSpan s (pointer s.rip op) 8 :=
    fun _ hi => sysRead ⟨_, slotMember s op, slotInside e op hi⟩
  have front : TraceWithin s [.loader ⟨stub s.rip op,6,some (pointer s.rip op,8),none⟩] :=
    .single ⟨stubCode, AccessWithin.readOnly rfl rfl slot⟩
  apply front.append
  split
  case isFalse => simp [TraceWithin]
  have indexCode : FetchWithin s (helper s.rip op) 5 := by
    simpa [helperText] using loaderCode e (helperMember s op) (off := 0) (width := 5)
      (by change 0 + 5 ≤ 10; decide)
  have branch := loaderCode e (helperMember s op) (off := 5) (width := 5) (by change 5 + 5 ≤ 10; decide)
  have lea : FetchWithin s (resolverCode s.rip) 7 := by
    simpa [resolverText] using loaderCode e (resolverMember s) (off := 0) (width := 7)
      (by change 0 + 7 ≤ 15; decide)
  have push := loaderCode e (resolverMember s) (off := 7) (width := 2) (by change 7 + 2 ≤ 15; decide)
  have jump := loaderCode e (resolverMember s) (off := 9) (width := 6) (by change 9 + 6 ≤ 15; decide)
  have higher : WritesSpan s (s.regs.rsp - 216) 8 :=
    fun _ hi => sysWrite ⟨_,auxiliaryMember s,auxiliaryHigh e hi⟩
  have lower : WritesSpan s (s.regs.rsp - 224) 8 :=
    fun _ hi => sysWrite ⟨_,auxiliaryMember s,auxiliaryLow e hi⟩
  have binder : ReadsSpan s (resolverSlot s.rip) 8 :=
    fun _ hi => .inr (.inr (.inr (.inr (.inl (offset_in (e.loaderValid _ (by simp)) hi)))))
  intro o member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨indexCode, AccessWithin.writeOnly rfl rfl higher⟩
  · exact ⟨branch, AccessWithin.noData rfl rfl⟩
  · exact ⟨lea, AccessWithin.noData rfl rfl⟩
  · exact ⟨push, AccessWithin.writeOnly rfl rfl lower⟩
  · exact ⟨jump, AccessWithin.readOnly rfl rfl binder⟩
  · exact ⟨rfl, rfl, fun _ hi => sysRead ⟨_,auxiliaryMember s,systemInside e (auxiliaryMember s) hi⟩,
      fun _ hi => sysWrite ⟨_,slotMember s op,slotInside e op hi⟩, rfl, op, rfl, rfl⟩

theorem apiFrame (e : Entry g ep s) (t : Cpu) (flags : Clobbers) (op : Operation) :
    SystemFrame s t.mem (atApi s t flags op).mem := by
  unfold atApi
  split
  · simp only [resolved, binding_mem, binderMem, indexMem]
    exact ((indexStore e t.mem (indexWord op)).trans (cookieStore e _ (key s.rip))).trans (bindStore e _ op)
  · exact fun _ _ => rfl

theorem apiOther (e : Entry g ep s) (t : Cpu) (flags : Clobbers) (op k : Operation) (ne : k ≠ op) :
    (atApi s t flags op).mem.readSize .q (pointer s.rip k) = t.mem.readSize .q (pointer s.rip k) := by
  unfold atApi
  split
  · simp only [resolved,binding_mem,binderMem,indexMem]
    apply read_word_unchanged
    intro i hi
    have inside := slotInside e k hi
    have away := (e.slotApart k).1 _ inside
    unfold Mem.writeSize
    rw [writeN_outside,writeN_outside,writeN_outside]
    · intro j hj eq
      exact away (eq.symm ▸ auxiliaryHigh e hj)
    · intro j hj eq
      exact away (eq.symm ▸ auxiliaryLow e hj)
    · intro j hj eq
      exact (e.slotApart k).2.2 op ne _ inside (eq.symm ▸ slotInside e op hj)
  · rfl

end Discv5.ShellOpen.X86_64.MacOS
