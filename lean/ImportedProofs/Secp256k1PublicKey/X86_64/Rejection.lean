import ImportedProofs.Secp256k1PublicKey.X86_64.Dispatch
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.HMACSHA256.X86_64 (returnCode return_run restoredState restored_stack_and_link
  restored_register restored_status restored_live frame_saved_word savedBase savedOffset enteredFrame)

def leave : List Instr := returnCode 296#64 7

theorem leave_checked : checkFragment 0x186 leave = true := by decide +kernel

structure RejectionAdmission (base : Val) (s : Cpu) (a : Authority) : Prop where
  initial : DispatchAdmission base s a
  grants : DataGrants a leave (dispatched s)
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  linkKept : (saveState s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)

structure Rejected (s t : Cpu) : Prop where
  status : t.regs.get .rax = 4#64
  rip : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : t.mem = (saveState s).mem
  alive : t.ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem reject_replay_traced {base : Val} {s : Cpu} {a : Authority}
    (h : RejectionAdmission base s a)
    (invalid : ¬ validScalar (decodePrivate (privateBytesAt (byteView s.mem) (s.regs.get .rdi)))) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ events.length = 42 ∧ Rejected s t ∧
      events = publicEvents dispatchCode s ++ publicEvents leave (dispatched s) := by
  obtain ⟨replay, count, d⟩ := dispatch_replay_traced h.initial
  let enter := dispatched s
  let exit := execute leave enter
  have target : canonical (enter.mem.readSize .q (enter.regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [show enter.mem = _ from d.memory, show enter.regs.get .rsp = _ from d.stack,
      show s.regs.get .rsp - 344#64 + 296#64 + 48#64 = s.regs.get .rsp by bv_omega,
      h.linkKept]
    exact h.target
  have model : exit = restoredState enter 296#64 7 := return_run enter 296 7 d.live target
  have live : exit.ms = none := by rw [model, restored_live]; exact d.live
  have pc : enter.rip = base + 0x186#64 := by rw [show enter.rip = _ from d.rip, if_neg invalid]
  obtain ⟨tail, length⟩ := wrapper_fragment_traced leave_checked pc
    (replay.keeps_code h.initial.code h.initial.loaded) h.initial.code h.grants live
  have ⟨stack, link, mem⟩ := restored_stack_and_link enter 296 7
  change (restoredState enter 296#64 7).regs.get .rsp = _ at stack
  change (restoredState enter 296#64 7).rip = enter.mem.readSize .q (enter.regs.get .rsp + 296#64 + 48#64) at link
  refine ⟨_, exit, replay.append tail, ?_, ?_, rfl⟩
  · simp only [List.length_append, count, length]
    decide +kernel
  rw [model]
  refine ⟨(restored_status enter 296 7).trans d.status, ?_, ?_, ?_, mem.trans d.memory,
    (restored_live enter 296 7).trans d.live⟩
  · rw [link, show enter.mem = _ from d.memory, show enter.regs.get .rsp = _ from d.stack,
      show s.regs.get .rsp - 344#64 + 296#64 + 48#64 = s.regs.get .rsp by bv_omega, h.linkKept]
  · rw [stack, show enter.regs.get .rsp = _ from d.stack]
    bv_omega
  · intro i
    rw [restored_register, show enter.regs.get .rsp = _ from d.stack, show enter.mem = _ from d.memory,
      show s.regs.get .rsp - 344#64 + 296#64 = savedBase s by unfold savedBase; bv_omega]
    exact frame_saved_word .finish s i

theorem reject_replay {base : Val} {s : Cpu} {a : Authority}
    (h : RejectionAdmission base s a)
    (invalid : ¬ validScalar (decodePrivate (privateBytesAt (byteView s.mem) (s.regs.get .rdi)))) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ events.length = 42 ∧ Rejected s t := by
  obtain ⟨events, out, run, count, result, _⟩ := reject_replay_traced h invalid
  exact ⟨events, out, run, count, result⟩

open Crypto.Kzg.FrMul.X86_64 (observe restore_observe)
open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction releaseFrame release_step)
open Crypto.ChaCha20.X86_64 (returnInstr)

private theorem pops_observed (slots : List (GPR × Nat)) (s : Cpu) :
    publicEvents (slots.map popInstruction ++ [returnInstr]) s =
      observe (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (s.rip, popInstruction slot, (Crypto.Poly1305.X86_64.localAccesses s (popInstruction slot)).getD []) ::
        publicEvents (tail.map popInstruction ++ [returnInstr]) (step (popInstruction slot) s) =
      (s.rip, popInstruction slot, (Crypto.Kzg.FrMul.X86_64.dataAccesses s (popInstruction slot)).getD []) ::
        observe (tail.map popInstruction ++ [returnInstr]) (step (popInstruction slot) s)
    rw [ih]
    rfl

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : publicEvents leave s = publicEvents leave t := by
  change (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr]) (step ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ s) =
    (t.rip, ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩, []) ::
      publicEvents (returnSlots.map popInstruction ++ [returnInstr]) (step ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ t)
  rw [pc, release_step _ _ _ ls, release_step _ _ _ lt, pops_observed, pops_observed]
  exact congrArg (List.cons _) (restore_observe returnSlots ls lt
    (congrArg (· + 7#64) pc) (by simp [releaseFrame, Regs.get_set_same, sp]) (by decide +kernel))

end Discv5.Imported.Secp256k1PublicKey.X86_64
