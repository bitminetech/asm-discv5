import ImportedProofs.Discv5ReseedARM64.LocalSetup

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (modelAuthority)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def atCall (s : State) : State :=
  setArguments (withPayload (beforeBody s))

def childState (s : State) (target : Word) : State := linkState (atCall s) target

theorem beforeBody_pc (s : State) : (beforeBody s).pc = s.pc + 36#64 := by
  simp [beforeBody, enteredState, State.advancePC, BitVec.add_assoc]

theorem call_pc {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : (atCall s).pc = base + 100#64 := by
  change (withPayload (beforeBody s)).pc + 4#64 + 4#64 = _
  rw [(payload_staged _ (payload_access entry)).pc, beforeBody_pc, entry.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem child_registers {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    let t := childState s target
    t.sp = privateSP s ∧ t.readReg64 .x0 = privateSP s ∧
    t.readReg64 .x1 = keyAddress s ∧ t.readReg64 .x30 = base + 104#64 ∧
    t.pc = target ∧ t.status = .Running := by
  have stage := payload_staged _ (payload_access entry)
  refine ⟨stage.stack.trans (beforeBody_sp s), stage.stack.trans (beforeBody_sp s), ?_, ?_, rfl, ?_⟩
  · change (withPayload (beforeBody s)).readReg64 .x19 + 112#64 = _
    rw [stage.keyPtr, beforeBody_key]
    rfl
  · change (atCall s).pc + 4#64 = _
    rw [call_pc entry, BitVec.add_assoc]
    rfl
  · change (withPayload (beforeBody s)).status = _
    rw [stage.status]
    exact entry.running

theorem child_mem {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    (childState s target).mem =
      writeWords (beforeBody s).mem (privateSP s) (messageWord (beforeBody s)) 11 := by
  change (withPayload (beforeBody s)).mem = _
  rw [(payload_staged _ (payload_access entry)).mem, beforeBody_sp]

theorem child_has_payload {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (i : Fin 64) :
    (childState s target).mem.read8 (privateSP s + BitVec.ofNat 64 (24 + i.val)) =
      ((message s).bytes.get! i.val).toBitVec := by
  let j : Fin 8 := ⟨i.val % 8, by omega⟩
  have index := i.isLt
  have slot : 3 + i.val / 8 < 11 := by omega
  have location : 8 * (3 + i.val / 8) + j.val = 24 + i.val := by dsimp [j]; omega
  rw [child_mem entry, ← location, BitVec.ofNat_add, ← BitVec.add_assoc,
    writeWords_byte _ _ _ _ _ _ slot (by decide)]
  have lower : ¬ 3 + i.val / 8 < 3 := by omega
  simp only [messageWord, lower, if_false]
  rw [read64_byte, before_body_source_root, message_byte s i]
  have first : 3 + i.val / 8 < 7 ↔ i.val < 32 := by omega
  by_cases h : i.val < 32
  · rw [if_pos (first.mpr h), if_pos h, BitVec.add_assoc, ← BitVec.ofNat_add]
    have count : 8 * (3 + i.val / 8 - 3) + j.val = i.val := by dsimp [j]; omega
    rw [count]
    unfold Memory.read8
    rw [before_body_frame entry]
    · intro inside
      exact entry.stackState _ ⟨inside, key_inside_state entry _
        (caller_region_contains_offset (keyRegion s) (key_region_valid entry) i.val h)⟩
  · rw [if_neg (mt first.mp h), if_neg h, BitVec.add_assoc, ← BitVec.ofNat_add]
    have count : 8 * (3 + i.val / 8 - 7) + j.val = i.val - 32 := by dsimp [j]; omega
    rw [count]
    unfold Memory.read8
    rw [before_body_frame entry]
    · intro inside
      exact entry.stackEntropy _ ⟨inside,
        caller_region_contains_offset (entropyRegion s) entry.entropyValid (i.val - 32) (by change _ < 32; omega)⟩

end Discv5.Reseed.ARM64
