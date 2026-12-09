import Proofs.Discv5IPFitsX86_64Step
import X86.Theorems

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4000

def moveValue (s : Cpu) (r : GPR) (value pc : Val) : Cpu := (s.setReg .q r value).setRip pc

theorem Cursor.moveReg {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (dst src : GPR) (len : Nat)
    (notStack : dst ≠ .rsp)
    (instruction : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (delta : offsets[i.val]! + len = offsets[j.val]!) :
    let t := moveValue s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, none, none⟩] t ∧
      Cursor initial j t := by
  let t := moveValue s dst (s.regs.get src) (sitePC initial.rip j)
  have pc : s.rip + BitVec.ofNat 64 len = sitePC initial.rip j := by rw [cursor.here, next_pc _ _ _ _ delta]
  have effect : step (instructionAt i) s = t := by
    rw [instruction, step_mov_reg_reg .q dst src cursor.live, pc]
    have full : s.regs.get src &&& 18446744073709551615#64 = s.regs.get src := BitVec.and_allOnes
    simp [t, moveValue, Cpu.setReg, Cpu.setRip, Cpu.getReg, Value.trunc, Value.writeView, Size.mask, full]
  have run := cursor.retireAt entry effect
  rw [instruction] at run
  change Replay initial.rip (returnPC initial) s [⟨s.rip, len, none, none⟩] t at run
  rw [cursor.here] at run
  have sp : t.regs.rsp = s.regs.rsp := by
    change (s.regs.set dst _).rsp = _
    cases dst <;> first | rfl | contradiction
  exact ⟨run, cursor.keep rfl rfl sp rfl⟩

theorem Cursor.loadWord {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (dst : GPR) (ea : Ea)
    (address : Val) (len : Nat) (notStack : dst ≠ .rsp) (unlocked : ea.lock = false)
    (located : ea.addr s (s.rip + BitVec.ofNat 64 len) = address)
    (instruction : instructionAt i = ⟨.mov .q (.reg dst) (.mem ea), len⟩)
    (delta : offsets[i.val]! + len = offsets[j.val]!) :
    let t := moveValue s dst (s.mem.readSize .q address) (sitePC initial.rip j)
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, some (address, 8), none⟩] t ∧
      Cursor initial j t := by
  let t := moveValue s dst (s.mem.readSize .q address) (sitePC initial.rip j)
  have pc : s.rip + BitVec.ofNat 64 len = sitePC initial.rip j := by rw [cursor.here, next_pc _ _ _ _ delta]
  have effect : step (instructionAt i) s = t := by
    rw [instruction, step_mov_reg_mem .q dst ea cursor.live unlocked, located, pc]
    rfl
  have run := cursor.retireAt entry effect
  rw [instruction] at run
  change Replay initial.rip (returnPC initial) s [⟨s.rip, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩] t at run
  rw [located, cursor.here] at run
  have sp : t.regs.rsp = s.regs.rsp := by
    change (s.regs.set dst _).rsp = _
    cases dst <;> first | rfl | contradiction
  exact ⟨run, cursor.keep rfl rfl sp rfl⟩

theorem Cursor.storeReg {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (src : GPR) (ea : Ea)
    (address : Val) (len : Nat) (unlocked : ea.lock = false)
    (located : ea.addr s (s.rip + BitVec.ofNat 64 len) = address)
    (instruction : instructionAt i = ⟨.mov .q (.mem ea) (.reg src), len⟩)
    (delta : offsets[i.val]! + len = offsets[j.val]!)
    (authority : ∀ k < 8, (workArea initial).Contains (address + BitVec.ofNat 64 k)) :
    let t := {s with mem := s.mem.writeSize .q address (s.regs.get src), rip := sitePC initial.rip j}
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, none, some (address, 8)⟩] t ∧ Cursor initial j t := by
  let t := {s with mem := s.mem.writeSize .q address (s.regs.get src), rip := sitePC initial.rip j}
  have pc : s.rip + BitVec.ofNat 64 len = sitePC initial.rip j := by rw [cursor.here, next_pc _ _ _ _ delta]
  have effect : step (instructionAt i) s = t := by
    rw [instruction, step_mov_mem_reg .q ea src cursor.live unlocked, located, pc]
    have full : s.regs.get src &&& 18446744073709551615#64 = s.regs.get src := BitVec.and_allOnes
    simp [t, Cpu.getReg, Value.trunc, Size.mask, full]
  have run := cursor.retireAt entry effect
  rw [instruction] at run
  change Replay initial.rip (returnPC initial) s [⟨s.rip, len, none, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8)⟩] t at run
  rw [located, cursor.here] at run
  exact ⟨run, cursor.storeFrame rfl rfl rfl rfl authority⟩

theorem Cursor.branchAt {g : Grants} {initial s : Cpu} {i yes no : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (cc : Cc) (len : Nat) (displacement : Val)
    (decision : Bool) (tested : cc.eval s.flags = decision)
    (instruction : instructionAt i = ⟨.jcc cc displacement, len⟩)
    (fall : offsets[i.val]! + len = offsets[no.val]!)
    (branch : BitVec.ofNat 64 (offsets[i.val]! + len) + displacement = BitVec.ofNat 64 offsets[yes.val]!) :
    let dest := if decision then yes else no
    let t := s.setRip (sitePC initial.rip dest)
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, none, none⟩] t ∧
      Cursor initial dest t := by
  let dest := if decision then yes else no
  let t := s.setRip (sitePC initial.rip dest)
  have skipped : s.rip + BitVec.ofNat 64 len = sitePC initial.rip no := by rw [cursor.here, next_pc _ _ _ _ fall]
  have taken : s.rip + BitVec.ofNat 64 len + displacement = sitePC initial.rip yes := by
    rw [cursor.here]
    unfold sitePC
    calc
      initial.rip + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len + displacement =
        initial.rip + ((BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len) + displacement) := by ac_rfl
      _ = _ := by rw [← BitVec.ofNat_add, branch]
  have canonicalTarget : cc.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 len + displacement) = true := by
    intro _
    rw [taken]
    exact (entry.executable _ (by simp [codeLoans]) _ (caller_site_inside entry yes)).1
  have effect : step (instructionAt i) s = t := by
    rw [instruction, step_jcc cc displacement cursor.live canonicalTarget, tested, taken, skipped]
    cases decision <;> rfl
  have run := cursor.retireAt entry effect
  rw [instruction] at run
  change Replay initial.rip (returnPC initial) s [⟨s.rip, len, none, none⟩] t at run
  rw [cursor.here] at run
  exact ⟨run, cursor.keep rfl rfl rfl rfl⟩

end Discv5.IPFits.X86_64
