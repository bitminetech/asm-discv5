import ImportedProofs.Discv5ChallengeNew.RISCV64.HeaderMemory

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

def nonceNext (linked : LinkedImage) (t : CPU) := enteredState linked 4 (execBlock nonceBlock t)

theorem nonce_locals (locals : Locals s current) : Locals s (execBlock nonceBlock current) := by
  rw [execBlock, nonce_instructions]
  apply locals_after locals <;> simp (config := {decide := true}) only [nonceOps, Crypto.RISCV64.run,
    List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_write, if_false]

theorem nonce_path (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Field.protocol.index)
    (cursor : current.reg 10 = cell s 94) :
    LocalPath (wrappedAddress linked) current (nonceBlock.map (·.instr))
      (fetchData nonceBlock current) (execBlock nonceBlock current) ∧
    (execBlock nonceBlock current).pc = callPC linked 4 := by
  have ip : current.pc = wrappedAddress linked + 110#64 := pc.trans (by cases linked <;> rfl)
  obtain ⟨fit, align⟩ := code_geometry linked
  obtain ⟨path, next, _, _⟩ := linear_replay block_spans.2.2.2.2.2.1 (fun _ h => member_slice h) fit align ip
    (before.resources.loaded entry) (before.resources.exec entry) (by
      rw [nonce_accesses, cursor]
      intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · rw [show cell s 94 + 0 = cell s 94 from cell_at s 94 0]
        exact byte_granted entry before.resources (by decide)
      · rw [show cell s 94 + 1 = cell s 95 from cell_at s 94 1]
        exact byte_granted entry before.resources (by decide)
      · rw [show cell s 94 + 2 = cell s 96 from cell_at s 94 2]
        exact byte_granted entry before.resources (by decide))
  exact ⟨path, next⟩

theorem nonce_setup (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Field.protocol.index)
    (cursor : current.reg 10 = cell s 94) (locals : Locals s current)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start m (setupCode nonceBlock 4) child ∧
      CallerState layout ordinary linked s initial child (nonceNext linked current) ∧
      Locals s (nonceNext linked current) ∧ CopyArgs linked s (nonceNext linked current) .nonce ∧
      SlotWrite s current (nonceNext linked current) 94 3 ∧
      BytesAt (nonceNext linked current).mem (cell s 94) [0#8, 1#8, 1#8] ∧
      NativeEffects m child := by
  obtain ⟨path, next⟩ := nonce_path entry before pc cursor
  obtain ⟨write, bytes⟩ := fixed_write entry cursor
  obtain ⟨child, run, after, effects⟩ := before.setupAt entry nonceBlock 4 path
    (before.resources.linear _ (write.readOnly entry)) next plan start
  have saved := nonce_locals locals
  obtain ⟨target, back, keep, mem⟩ := entered_arguments linked 4 (execBlock nonceBlock current)
  obtain ⟨dst, src, size⟩ := nonce_effect current
  have live := saved.enter linked 4
  refine ⟨_, run, after, live, ⟨target, back, live.sp, ?_, ?_, ?_⟩, write.enter linked 4, by rw [nonceNext, mem]; exact bytes, effects⟩
  · rw [nonceNext, keep _ (by decide) (by decide), execBlock, nonce_instructions, dst, cursor]
    exact cell_at s 94 3
  · rw [nonceNext, keep _ (by decide) (by decide), execBlock, nonce_instructions, src, locals.temp,
      BitVec.add_assoc]
    rfl
  · rw [nonceNext, keep _ (by decide) (by decide), execBlock, nonce_instructions, size]
    rfl

def idNonceNext (linked : LinkedImage) (t : CPU) := enteredState linked 5 (execBlock idNonceBlock t)

theorem idNonce_locals (locals : Locals s current) : Locals s (execBlock idNonceBlock current) := by
  rw [execBlock, idNonce_instructions]
  apply locals_after locals <;> simp (config := {decide := true}) only [idNonceOps, Crypto.RISCV64.run,
    List.foldl_cons, List.foldl_nil, Instruction.step, reg_advance, reg_put, reg_write, if_false]

theorem idNonce_path (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Field.nonce.index)
    (cursor : current.reg 10 = cell s 109) :
    LocalPath (wrappedAddress linked) current (idNonceBlock.map (·.instr))
      (fetchData idNonceBlock current) (execBlock idNonceBlock current) ∧
    (execBlock idNonceBlock current).pc = callPC linked 5 := by
  have ip : current.pc = wrappedAddress linked + 138#64 := pc.trans (by cases linked <;> rfl)
  obtain ⟨fit, align⟩ := code_geometry linked
  obtain ⟨path, next, _, _⟩ := linear_replay block_spans.2.2.2.2.2.2.1 (fun _ h => member_slice h) fit align ip
    (before.resources.loaded entry) (before.resources.exec entry) (by
      rw [idNonce_accesses, cursor]
      intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [show cell s 109 + 0 = cell s 109 from cell_at s 109 0]
        exact byte_granted entry before.resources (by decide)
      · rw [show cell s 109 + 1 = cell s 110 from cell_at s 109 1]
        exact byte_granted entry before.resources (by decide))
  exact ⟨path, next⟩

theorem idNonce_setup (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Field.nonce.index)
    (cursor : current.reg 10 = cell s 109) (locals : Locals s current)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child, ExecutionAt plan (s.reg 1) start m (setupCode idNonceBlock 5) child ∧
      CallerState layout ordinary linked s initial child (idNonceNext linked current) ∧
      Locals s (idNonceNext linked current) ∧ DrawArgs linked s (idNonceNext linked current) .idNonce ∧
      SlotWrite s current (idNonceNext linked current) 109 2 ∧
      BytesAt (idNonceNext linked current).mem (cell s 109) [0#8, 24#8] ∧
      (idNonceNext linked current).reg 18 = s.reg 11 + 111#64 ∧ NativeEffects m child := by
  obtain ⟨path, next⟩ := idNonce_path entry before pc cursor
  obtain ⟨write, bytes⟩ := size_write entry cursor
  obtain ⟨child, run, after, effects⟩ := before.setupAt entry idNonceBlock 5 path
    (before.resources.linear _ (write.readOnly entry)) next plan start
  have saved := idNonce_locals locals
  obtain ⟨target, back, keep, mem⟩ := entered_arguments linked 5 (execBlock idNonceBlock current)
  obtain ⟨dst, src, size, nonce⟩ := idNonce_effect current
  have live := saved.enter linked 5
  refine ⟨_, run, after, live, ⟨target, back, live.sp, ?_, ?_, ?_⟩, write.enter linked 5, by rw [idNonceNext, mem]; exact bytes, ?_, effects⟩
  · rw [idNonceNext, keep _ (by decide) (by decide), execBlock, idNonce_instructions, dst, locals.root]
  · rw [idNonceNext, keep _ (by decide) (by decide), execBlock, idNonce_instructions, src, cursor]
    exact cell_at s 109 2
  · rw [idNonceNext, keep _ (by decide) (by decide), execBlock, idNonce_instructions, size]
    rfl
  · rw [idNonceNext, keep _ (by decide) (by decide), execBlock, idNonce_instructions, nonce, cursor]
    exact cell_at s 109 2

end Discv5.ChallengeNew.RISCV64
