import ImportedProofs.Discv5SendWhoareyouX86_64.MaskStage

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Reseed.X86_64 (read_word_congr)

structure CopyTail (p : Program) (original current : Cpu) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (fragment : Fragment) (branch : Callee) where
  copy : CopyStage p scope env (tick + (scalarEvents fragment.instructions current).length)
    branch (fragment.run current)
  saved : SavedArguments original copy.result
  forward : copy.result.flags.df = false
  layout : CopyLayout original (called (fragment.run current) p.copy) branch
  serialFrame : ∀ x, ¬scope.exclusive x → (fragment.run current).mem.read x = current.mem.read x
  scheduled : ∀ m, KeepsBorrowed scope current.mem.read m.read →
    ∃ postFragment postCall postCopy,
      Scheduled p.base p.words env tick {current with mem := m}
        (scalarEvents fragment.instructions current) {fragment.run current with mem := postFragment} ∧
      Scheduled p.base p.words env (tick + (scalarEvents fragment.instructions current).length)
        {fragment.run current with mem := postFragment}
        [CallEvent branch p.base p.copy p.ctr p.send (fragment.run current)]
        {called (fragment.run current) p.copy with mem := postCall} ∧
      CopySchedule.Scheduled p.copy (branch.resume p.base) env
        (tick + (scalarEvents fragment.instructions current).length + 1)
        {called (fragment.run current) p.copy with mem := postCall} copy.observations
        {copy.result with mem := postCopy} ∧
      KeepsBorrowed scope copy.result.mem.read postCopy.read

theorem Entry.copy_tail {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {fragment : Fragment} {branch : Callee}
    (entry : Entry p a actual s challenge) (env : Environment (p.scope s actual)) (tick : Nat)
    (kind : CopyBranch branch) (resident : Images p current) (saved : SavedArguments s current)
    (live : current.ms = none) (df : current.flags.df = false) (location : Location s fragment current)
    (middle : fragment = .iv ∨ fragment = .masked)
    (fragmentPC : current.rip = p.base + BitVec.ofNat 64 fragment.sites.head!)
    (callPC : (fragment.run current).rip = p.base + BitVec.ofNat 64 branch.site)
    (callLive : (fragment.run current).ms = none)
    (layout : CopyLayout s (called (fragment.run current) p.copy) branch) :
    Nonempty (CopyTail p s current (p.scope s actual) env tick fragment branch) := by
  have inner : fragment = .mask ∨ fragment = .iv ∨ fragment = .masked ∨ fragment = .send := by
    rcases middle with here | here
    · exact .inr (.inl here)
    · exact .inr (.inr (.inl here))
  obtain ⟨_, _, unchanged, schedule⟩ := fragment_schedule location fragmentPC live entry.stack entry.scratch
    entry.ownCode entry.relocations resident.caller entry.codeImmutable env tick
  have images := entry.images_of_frame resident (fun x hit => unchanged x (entry.noAlias x hit))
  have ready := entry.call_ready images branch callLive callPC
  have args := saved.fragment fragment live inner
  have clear := (middle_df fragment current live inner).trans df
  obtain ⟨part⟩ := entry.copy_stage kind ready layout images clear args.sp env
    (tick + (scalarEvents fragment.instructions current).length)
  refine ⟨⟨part, args.copy part.stack part.kept, part.forward.trans clear, layout, unchanged, ?_⟩⟩
  intro m held
  obtain ⟨postFragment, first, heldFragment⟩ := schedule m held
  obtain ⟨postCall, postCopy, call, path, finalHeld⟩ := part.scheduled postFragment heldFragment
  exact ⟨postFragment, postCall, postCopy, first, call, path, finalHeld⟩

theorem Entry.iv_tail {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (env : Environment (p.scope s actual)) (tick : Nat)
    (images : Images p current) (saved : SavedArguments s current)
    (live : current.ms = none) (df : current.flags.df = false)
    (resume : current.rip = Callee.ctr.resume p.base) :
    Nonempty (CopyTail p s current (p.scope s actual) env tick .iv .copyIV) := by
  obtain ⟨atCall, pc, _, _, _, _, _⟩ := iv_arguments current live
  have branch : (Fragment.iv.run current).rip = p.base + BitVec.ofNat 64 Callee.copyIV.site := by
    rw [pc, resume, Callee.resume, BitVec.add_assoc]
    rfl
  exact entry.copy_tail env tick (.inr (.inl rfl)) images saved live df (.iv saved.ctx) (.inl rfl)
    resume branch atCall (iv_call saved live p.copy)

theorem Entry.masked_tail {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (env : Environment (p.scope s actual)) (tick : Nat)
    (images : Images p current) (saved : SavedArguments s current)
    (live : current.ms = none) (df : current.flags.df = false)
    (resume : current.rip = Callee.copyIV.resume p.base)
    (append : current.regs.rax = s.regs.rdi + 6816#64) :
    Nonempty (CopyTail p s current (p.scope s actual) env tick .masked .copyMasked) := by
  obtain ⟨atCall, pc, _, _, _, _, _⟩ := masked_arguments current live
  have branch : (Fragment.masked.run current).rip = p.base + BitVec.ofNat 64 Callee.copyMasked.site := by
    rw [pc, resume, Callee.resume, BitVec.add_assoc]
    rfl
  exact entry.copy_tail env tick (.inr (.inr rfl)) images saved live df .masked (.inr rfl)
    resume branch atCall (masked_call saved live append p.copy)

end Discv5.SendWhoareyou.X86_64
