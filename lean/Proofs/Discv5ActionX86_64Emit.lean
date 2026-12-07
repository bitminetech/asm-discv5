import Proofs.Discv5ActionX86_64Restore

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spills spillRegister writeN_outside read_word_unchanged)

set_option maxRecDepth 9500
set_option maxHeartbeats 1200000

theorem word_outside {m : Mem} {a p value : Address}
    (away : ∀ i < 8, p ≠ a + BitVec.ofNat 64 i) :
    (m.writeSize .q a value).read p = m.read p :=
  writeN_outside m a p value 8 away

theorem output_address_header {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (space : size s ≤ available s) (n : Nat) (fit : n + 8 ≤ actionHeader) :
    Span (loan s) (output s + BitVec.ofNat 64 n) 8 := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have requested := entry.requestHeader
  exact output_span entry space (n+j) (by omega)

def withSize (s : Cpu) : Cpu :=
  let c := zeroedState s
  {c with mem := c.mem.writeSize .q (output s) s.regs.rdx, rip := sitePC s.rip 25}

def withKind (s : Cpu) : Cpu :=
  let c := withSize s
  {c with mem := c.mem.writeSize .q (output s + 8#64) (kind s), rip := sitePC s.rip 26}

def emitted (s : Cpu) : Cpu := registerAt (withKind s) .rax (output s) (sitePC s.rip 27)

def emitTrace (s : Cpu) : List Access :=
  [writeAccess s 24 (output s), writeAccess s 25 (output s + 8#64), plain s 26]

theorem zero_live {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) : (zeroedState s).ms = none :=
  (callee.effects.2 g _ _ _ (zero_entry entry space) (zero_run entry space)).1

theorem size_live_eq (s : Cpu) : (withSize s).ms = (zeroedState s).ms := by
  dsimp only [withSize]

theorem kind_live_eq (s : Cpu) : (withKind s).ms = (withSize s).ms := by
  dsimp only [withKind]

theorem size_write_frame {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) : AuthorityFrame s (withSize s).mem := by
  have sizeWord : Span (loan s) (output s) 8 := by
    simpa using output_address_header entry space 0 (by decide)
  exact (zero_stable callee entry space).store (value := s.regs.rdx) (.inr sizeWord)

theorem kind_write_frame {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) : AuthorityFrame s (withKind s).mem :=
  (size_write_frame callee entry space).store
    (value := kind s) (.inr (output_address_header entry space 8 (by decide)))

theorem write_size {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) :
    Replay s.rip (continuation s) (zeroedState s) [writeAccess s 24 (output s)] (withSize s) := by
  have checked := callee.abi g _ _ _ (zero_entry entry space) (zero_run entry space)
  have at24 : (zeroedState s).rip = sitePC s.rip 24 := checked.2.2.trans (child_link s)
  have live := zero_live callee entry space
  refine store_word (u := zeroedState s) entry (zero_stable callee entry space) 24 25 live at24
    {base := some .r13} .rbp 4 rfl rfl rfl (output s) s.regs.rdx ?_ rfl
  change output s + 0#64 + 0#64 = _
  simp only [BitVec.add_zero]

theorem write_kind {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) :
    Replay s.rip (continuation s) (withSize s) [writeAccess s 25 (output s + 8#64)] (withKind s) := by
  have live := (size_live_eq s).trans (zero_live callee entry space)
  refine store_word (u := withSize s) entry (size_write_frame callee entry space) 25 26 live rfl
    {base := some .r13, disp := 8} .rbx 4 rfl rfl rfl (output s + 8#64) (kind s) ?_ rfl
  change output s + 0#64 + 8#64 = _
  simp only [BitVec.add_zero]

theorem emit {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) :
    Replay s.rip (continuation s) (zeroedState s) (emitTrace s) (emitted s) := by
  have live := (kind_live_eq s).trans ((size_live_eq s).trans (zero_live callee entry space))
  have last := register_move (u := withKind s) entry (kind_write_frame callee entry space) 26 27 live rfl .rax .r13 3 rfl rfl
  exact (write_size callee entry space).append ((write_kind callee entry space).append last)

theorem entered_kept_spill {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (i : Nat) (saved : i < 6) :
    (entered s).mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  rw [← saved_spill entry 6 (by decide) saved]
  apply read_word_unchanged
  intro j hj
  have stk := spill_span entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) j hj
  change (((spills s 6).writeSize .q (countField s) (BitVec.ofNat 64 (used s + size s))).writeSize
    .q (spillAddress s 8) (resume s.rip)).read _ = _
  rw [word_outside, word_outside]
  · intro k hk equal
    exact (entry.stackApart _ stk).2.2.2.1 (equal ▸ count_span entry k hk)
  · exact separate_spills entry (by omega) (by decide) (by omega) j hj

theorem emit_ready {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) : ReturnReady s (emitted s) := by
  have sizeWord : Span (loan s) (output s) 8 := by simpa using output_address_header entry space 0 (by decide)
  have kindWord : Span (loan s) (output s + 8#64) 8 := output_address_header entry space 8 (by decide)
  have stable : AuthorityFrame s (emitted s).mem :=
    ((zero_stable callee entry space).store (value := s.regs.rdx) (.inr sizeWord)).store
      (value := kind s) (.inr kindWord)
  have zeroAbi := callee.abi g _ _ _ (zero_entry entry space) (zero_run entry space)
  have stack : (emitted s).regs.rsp = spillAddress s 7 := zeroAbi.2.1.trans (child_returns_stack s)
  have liveEq : (emitted s).ms = (withKind s).ms := by dsimp only [emitted, registerAt]
  have live := liveEq.trans ((kind_live_eq s).trans ((size_live_eq s).trans (zero_live callee entry space)))
  refine ⟨rfl, live, stack, stable, ?_⟩
  intro i kept
  rw [← entered_kept_spill entry i kept]
  apply read_word_unchanged
  intro j hj
  have stk := spill_span entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) j hj
  have off := (entry.stackApart _ stk).2.2.2.1
  have zeroFrame := (callee.memorySafety g _ _ _ (zero_entry entry space) (zero_run entry space)).2
  change (((zeroedState s).mem.writeSize .q (output s) s.regs.rdx).writeSize .q (output s + 8#64) (kind s)).read _ = _
  rw [word_outside, word_outside, zeroFrame _ (fun h => off (child_output entry space _ h))]
  · intro k hk eq
    exact off (eq ▸ sizeWord k hk)
  · intro k hk eq
    exact off (eq ▸ kindWord k hk)

end Discv5.Action.X86_64
