import Proofs.Discv5ShellCloseX86_64WindowsSelect

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Lifecycle)
open Discv5.ShellClose.X86_64.MacOS (Writes wordWrites)
open Discv5.Bucket.X86_64 (spillAddress read_write_word)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

def stored (u : Cpu) (ptr data next : Val) : Cpu :=
  {u with mem := u.mem.writeSize .q ptr data, rip := next}

theorem fieldsValid {g : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry g targets c s) {field : Region} (member : field = socketField s ∨ field = lifecycleField s) :
    field.Valid := by
  have all : (context s).base.toNat + 64 ≤ 2^64 := entry.valid (context s) (by simp)
  rcases member with h | h
  · subst field
    change (context s).base.toNat + 8 ≤ 2^64
    omega
  · subst field
    change ((context s).base + 16).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((context s).base.toNat + 16) % (2^64) + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem storeWrites {g : Grants} {targets : ImportTargets} {c : Context} {s u : Cpu}
    (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    {field : Region} (member : field = socketField s ∨ field = lifecycleField s) (data next : Val) :
    Writes (allowedWrites s) s.mem (stored u field.base data next).mem := by
  apply writes.trans (wordWrites u.mem field.base data _)
  intro j fit
  have extent : field.size = 8 := by rcases member with rfl | rfl <;> rfl
  have includes : field ∈ allowedWrites s := by rcases member with rfl | rfl <;> simp [allowedWrites]
  exact ⟨field, includes, region_offset _ (fieldsValid entry member) _ (extent.symm ▸ fit)⟩

theorem storeLeavesSavedSpills {g : Grants} {targets : ImportTargets} {c : Context}
    {s u : Cpu} (entry : Entry g targets c s) (saved : SavedSpills s u)
    {field : Region} (member : field = socketField s ∨ field = lifecycleField s) (data next : Val) :
    SavedSpills s (stored u field.base data next) := by
  refine ⟨?_, saved.ambient⟩
  intro k kFit
  rw [← saved.words k kFit]
  apply wordApart
  intro i iFit j jFit eq
  have inside := slotInside entry (show 0 < k+1 by omega) (show k+1 ≤ 12 by omega) iFit
  have extent : field.size = 8 := by rcases member with rfl | rfl <;> rfl
  have atField := region_offset field (fieldsValid entry member) j (extent.symm ▸ jFit)
  exact entry.frameContextApart _ inside (eq.symm ▸ subField entry member atField)

theorem executeStore {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s u : Cpu} (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (site next : Site) (width : Nat) (disp data : Val)
    (live : u.ms = none) (pc : u.rip = site.pc s.rip)
    (op : site.instruction = ⟨.mov .q (.mem {base := some .rbx, disp := disp}) (.imm data), width⟩)
    (stepPC : site.offset + BitVec.ofNat 64 width = next.offset) {field : Region}
    (atField : u.regs.rbx + disp = field.base) :
    CertifiedReplay s targets replies u [observe u site.instruction] [] (stored u field.base data (next.pc s.rip)) := by
  apply executeSite entry writes site pc live
  rw [op]
  have full (word : Val) : Value.trunc .q word = word := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, wellFormed2,
    Operand.isMem, Cpu.writeMem, Op.lockIllegal, Operand.locked, Ea.addr, Ea.offset, Regs.get, full,
    pc, advanceSite s.rip site next _ stepPC, atField, stored]

private theorem fieldApart (a : Val) (i j : Nat) (iFit : i < 8) (jFit : j < 8) :
    a + BitVec.ofNat 64 i ≠ a + 16 + BitVec.ofNat 64 j := by
  intro eq
  have tiny : BitVec.ofNat 64 i = 16#64 + BitVec.ofNat 64 j := by
    change a + BitVec.ofNat 64 i = a + 16#64 + BitVec.ofNat 64 j at eq
    bv_omega
  have sum := congrArg BitVec.toNat tiny
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at sum
  omega

theorem socketEncoding (s u : Cpu) (c : Context) (data next : Val)
    (encoded : contextEncoded (context s).base u c) :
    contextEncoded (context s).base (stored u (socketField s).base data next) {c with slot := data} := by
  refine ⟨read_write_word _ _ _, ?_⟩
  apply Eq.trans _ encoded.2
  apply wordApart
  intro i valid j other
  exact Ne.symm (fieldApart (context s).base j i other valid)

theorem lifecycleEncoding (s u : Cpu) (c : Context) (life : Lifecycle) (next : Val)
    (encoded : contextEncoded (context s).base u c) :
    contextEncoded (context s).base (stored u (lifecycleField s).base life.encoding next) {c with life := life} := by
  refine ⟨?_, read_write_word _ _ _⟩
  apply Eq.trans _ encoded.1
  exact wordApart (fun i first j second => fieldApart (context s).base i j first second)

theorem executeJump {g : Grants} {targets : ImportTargets} {c : Context} {replies : Replies}
    {s u : Cpu} (entry : Entry g targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (site dest : Site) (delta : Val) (live : u.ms = none) (pc : u.rip = site.pc s.rip)
    (op : site.instruction = ⟨.jmp (.rel delta), 2⟩) (deltaPC : site.offset + (2#64 + delta) = dest.offset) :
    CertifiedReplay s targets replies u [observe u site.instruction] [] (u.setRip (dest.pc s.rip)) := by
  apply executeSite entry writes site pc live
  have target : u.rip + 2#64 + delta = dest.pc s.rip := by
    rw [pc, BitVec.add_assoc]
    exact advanceSite s.rip site dest _ deltaPC
  rw [op, step_jmp_rel delta live (target ▸ siteCanonical entry dest), target]
  rfl

end Discv5.ShellClose.X86_64.Windows
