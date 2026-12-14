import ImportedProofs.Discv5ENRDecode.ARM64DispatchKey
import ImportedProofs.Discv5ENRDecode.ARM64DispatchShort

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

inductive FieldCase
  | ignore | id | invalidId | ipv4 | udp4 | ipv6 | udp6 | secp
  deriving DecidableEq

def fieldCase (s : State) : FieldCase :=
  if s.readReg64 .x15 = 2#64 then
    if s.mem.read16 (s.readReg64 .x14) = 0x6469#16 then
      if s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16 then .id
      else .invalidId
    else .ipv4
  else if s.readReg64 .x15 = 3#64 then
    if wireKey3 s = 0x00706475 then .udp4
    else if wireKey3 s = 0x00367069 then .ipv6 else .ignore
  else if s.readReg64 .x15 = 4#64 then
    if s.mem.read32 (s.readReg64 .x14) = 0x36706475 then .udp6 else .ignore
  else if s.readReg64 .x15 = 9#64 then
    if s.mem.read64 (s.readReg64 .x14) = 0x6b36353270636573 ∧
        s.mem.read8 (s.readReg64 .x14 + 8#64) = 0x31 then .secp else .ignore
  else .ignore

def FieldCase.destination : FieldCase → BitVec 64
  | .ignore | .id => 0x3b0
  | .invalidId => 0x494
  | .ipv4 => 0x268
  | .udp4 => 0x2b4
  | .ipv6 => 0x2f8
  | .udp6 => 0x330
  | .secp => 0x390

structure FieldSelection (base : BitVec 64) (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = .Running
  pc : t.pc = base + (fieldCase s).destination
  regs : ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → r ≠ 28#5 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  required : t.readReg64 .x28 = if fieldCase s = .id then s.readReg64 .x28 ||| 1 else s.readReg64 .x28
  ipv4Key : fieldCase s = .ipv4 → t.readReg64 .x9 = (s.mem.read16 (s.readReg64 .x14)).zeroExtend 64

theorem selectStringField {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x230) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (readKey : s.mem.canRead (s.readReg64 .x14) (s.readReg64 .x15).toNat = true)
    (readID : s.readReg64 .x15 = 2#64 → s.mem.read16 (s.readReg64 .x14) = 0x6469#16 →
      s.readReg64 .x11 = 2#64 → s.mem.canRead (s.readReg64 .x10) 2 = true) :
    ∃ t, Steps (program base target) s t ∧ FieldSelection base s t := by
  obtain ⟨a, sa, am, ar, asp, al, apc⟩ := dispatchLength_steps pc live loaded
  have aReg (r : Reg) : a.readReg64 r = s.readReg64 r := by
    cases r <;> simp [State.readReg64, ar, asp]
  have at14 := aReg .x14
  have at11 := aReg .x11
  have at10 := aReg .x10
  have at28 := aReg .x28
  have atTable : a.readReg64 .x16 = keyTableAddress base := (aReg .x16).trans x16
  have aLoaded : (program base target).CodeLoaded a.mem := am.symm ▸ loaded
  have aTable : KeyTableLoaded base a.mem := am.symm ▸ table
  have reads {n : Nat} (size : (s.readReg64 .x15).toNat = n) :
      a.mem.canRead (a.readReg64 .x14) n = true := by rw [am, at14, ← size]; exact readKey
  have aKey3 : wireKey3 a = wireKey3 s := by simp [wireKey3, am, at14]
  by_cases w2 : s.readReg64 .x15 = 2#64
  · have aPC : a.pc = base + 0x238 := apc.trans (congrArg (base + ·) (if_pos w2))
    have value : a.mem.read16 (a.readReg64 .x14) = 0x6469#16 →
        a.readReg64 .x11 = 2#64 → a.mem.canRead (a.readReg64 .x10) 2 = true := by
      rw [am, at14, at11, at10]
      exact readID w2
    obtain ⟨t, ran, tm, ts, tl, saved, tp, mask, ip⟩ :=
      dispatchCheckedId (base := base) (target := target) (s := a)
        aPC al aLoaded aTable atTable (reads (by rw [w2]; decide)) value
    refine ⟨t, appendSteps sa ran, ⟨tm.trans am, ts.trans asp, tl, ?_,
      fun r n8 n9 n28 => (saved r n8 n9 n28).trans (aReg (.gpr r)), ?_, ?_⟩⟩
    · by_cases id : s.mem.read16 (s.readReg64 .x14) = 0x6469#16
      · by_cases v4 : s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16 <;>
          simpa [fieldCase, w2, FieldCase.destination, am, at14, at11, at10, id, v4] using tp
      · simpa [fieldCase, w2, FieldCase.destination, am, at14, at11, at10, id] using tp
    · by_cases id : s.mem.read16 (s.readReg64 .x14) = 0x6469#16
      · by_cases v4 : s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16 <;>
          simpa [fieldCase, w2, am, at14, at11, at10, at28, id, v4] using mask
      · simpa [fieldCase, w2, am, at14, at11, at10, at28, id] using mask
    · intro selected
      by_cases id : s.mem.read16 (s.readReg64 .x14) = 0x6469#16
      · by_cases v4 : s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16 <;>
          simp [fieldCase, w2, id, v4] at selected
      · have miss : a.mem.read16 (a.readReg64 .x14) ≠ 0x6469#16 := by simpa only [am, at14] using id
        simpa only [am, at14] using ip miss
  by_cases w3 : s.readReg64 .x15 = 3#64
  · have aPC : a.pc = base + 0x29c := by simpa only [if_neg w2, if_pos w3] using apc
    obtain ⟨t, ran, frame, tp⟩ := dispatchName3 (base := base) (target := target) (s := a)
      aPC al aLoaded aTable atTable (reads (by rw [w3]; decide))
    have keyCase : fieldCase s = (if wireKey3 s = 0x00706475 then .udp4 else
        if wireKey3 s = 0x00367069 then .ipv6 else .ignore) := by
      simp only [fieldCase, if_neg w2, if_pos w3]
    refine ⟨t, appendSteps sa ran, ⟨frame.memory.trans am, frame.stack.trans asp, frame.status.trans al,
      ?_, fun r n8 n9 _ => (frame.regs r n8 n9).trans (aReg (.gpr r)), ?_, ?_⟩⟩
    · rw [aKey3] at tp
      rw [keyCase]
      split <;> rename_i h
      · simpa only [if_pos h, FieldCase.destination] using tp
      · rw [if_neg h] at tp
        split <;> rename_i h
        · simpa only [if_pos h, FieldCase.destination] using tp
        · simpa only [if_neg h, FieldCase.destination] using tp
    · rw [keyCase]
      split
      · exact (frame.regs 28#5 (by decide) (by decide)).trans at28
      · split <;> exact (frame.regs 28#5 (by decide) (by decide)).trans at28
    · rw [keyCase]
      split
      · intro h; cases h
      · split <;> intro h <;> cases h
  by_cases w4 : s.readReg64 .x15 = 4#64
  · have aPC : a.pc = base + 0x320 := by simpa only [if_neg w2, if_neg w3, if_pos w4] using apc
    obtain ⟨t, ran, frame, tp⟩ := dispatchName4 (base := base) (target := target) (s := a)
      aPC al aLoaded aTable atTable (reads (by rw [w4]; decide))
    have keyCase : fieldCase s = (if s.mem.read32 (s.readReg64 .x14) = 0x36706475 then .udp6 else .ignore) := by
      simp only [fieldCase, if_neg w2, if_neg w3, if_pos w4]
    refine ⟨t, appendSteps sa ran, ⟨frame.memory.trans am, frame.stack.trans asp, frame.status.trans al,
      ?_, fun r n8 n9 _ => (frame.regs r n8 n9).trans (aReg (.gpr r)), ?_, ?_⟩⟩
    · rw [am, at14] at tp
      rw [keyCase]
      split <;> rename_i h
      · simpa only [if_pos h, FieldCase.destination] using tp
      · simpa only [if_neg h, FieldCase.destination] using tp
    · rw [keyCase]
      split <;> exact (frame.regs 28#5 (by decide) (by decide)).trans at28
    · rw [keyCase]
      split <;> intro h <;> cases h
  by_cases w9 : s.readReg64 .x15 = 9#64
  · have aPC : a.pc = base + 0x370 := by simpa only [if_neg w2, if_neg w3, if_neg w4, if_pos w9] using apc
    obtain ⟨t, ran, frame, tp⟩ := dispatchSecpName (base := base) (target := target) (s := a)
      aPC al aLoaded aTable atTable (reads (by rw [w9]; decide))
    have keyCase : fieldCase s = (if s.mem.read64 (s.readReg64 .x14) = 0x6b36353270636573 ∧
        s.mem.read8 (s.readReg64 .x14 + 8#64) = 0x31 then .secp else .ignore) := by
      simp only [fieldCase, if_neg w2, if_neg w3, if_neg w4, if_pos w9]
    refine ⟨t, appendSteps sa ran, ⟨frame.memory.trans am, frame.stack.trans asp, frame.status.trans al,
      ?_, fun r n8 n9 _ => (frame.regs r n8 n9).trans (aReg (.gpr r)), ?_, ?_⟩⟩
    · rw [am, at14] at tp
      rw [keyCase]
      split <;> rename_i h
      · simpa only [if_pos h, FieldCase.destination] using tp
      · simpa only [if_neg h, FieldCase.destination] using tp
    · rw [keyCase]
      split <;> exact (frame.regs 28#5 (by decide) (by decide)).trans at28
    · rw [keyCase]
      split <;> intro h <;> cases h
  · have keyCase : fieldCase s = .ignore := by
      simp only [fieldCase, if_neg w2, if_neg w3, if_neg w4, if_neg w9]
    refine ⟨a, sa, ⟨am, asp, al, ?_, fun r _ _ _ => aReg (.gpr r), ?_, ?_⟩⟩
    · simpa only [keyCase, FieldCase.destination, if_neg w2, if_neg w3, if_neg w4, if_neg w9] using apc
    · rw [keyCase]
      exact at28
    · rw [keyCase]
      intro h; cases h

end Discv5.ENRDecode.ARM64
