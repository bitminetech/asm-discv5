import Proofs.Discv5ShellReceiveMacOSArm64Peer

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span)

set_option linter.unusedSimpArgs false

/-- Register, branch and load instructions leave the memory object unchanged. -/
theorem nonstore_memory (program : Program) (s : State) (i : Instr)
    (pure : PureInstruction i) :
    (program.evalInst i s).mem = s.mem := by
  cases i <;> simp only [PureInstruction] at pure <;> try contradiction
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execLogicalImm, execDataProc1, execDataProc2, execDataProc3]
  all_goals repeat' split <;> simp_all [State.setMem, State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
    State.setStatus]
  all_goals try simp only [State.setPC,State.writeReg64,State.writeReg,State.advancePC]
  all_goals simp only [apply_ite, ite_self]
  all_goals try (repeat' split <;> rfl)

theorem load_memory (program : Program) (s : State) (w : RegWidth) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (mode : AddrMode) :
    (program.evalInst (.ldr w sz signed rt mode) s).mem = s.mem := by
  simp only [Program.evalInst,execInstWithSvc,execLdr]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg,State.writeReg64,State.advancePC]
  all_goals simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC]

theorem pair_load_memory (program : Program) (s : State) (width : RegWidth) (rt1 rt2 : Reg) (mode : AddrMode) :
    (program.evalInst (.ldp width false rt1 rt2 mode) s).mem = s.mem := by
  simp only [Program.evalInst,execInstWithSvc,execLdp]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg,State.writeReg64,State.advancePC]
  all_goals simp only [apply_ite,ite_self]


theorem scalar_store_frame (program : Program) (s : State) (sz : MemWidth) (rt : Reg) (mode : AddrMode)
    (p : Address) (size : sz = .B8 ∨ sz = .H16 ∨ sz = .W32 ∨ sz = .X64)
    (away : ∀ j < sz.bytes, (evalAddrMode s mode).1 + BitVec.ofNat 64 j ≠ p) :
    (program.evalInst (.str sz rt mode) s).mem.cells p = s.mem.cells p := by
  have outside : (s.mem.writeSized sz (evalAddrMode s mode).1 (s.readReg64 rt)).cells p = s.mem.cells p := by
    rcases size with rfl | rfl | rfl | rfl
    · have ne : p ≠ (evalAddrMode s mode).1 := by
        have h := away 0 (by decide)
        simpa using h.symm
      simp [Memory.writeSized,Memory.write8,ne]
    · change (s.mem.write16 (evalAddrMode s mode).1 ((s.readReg64 rt).truncate 16)).cells p = _
      have a0 : p ≠ (evalAddrMode s mode).1 := by simpa using (away 0 (by decide)).symm
      have a1 : p ≠ (evalAddrMode s mode).1 + 1#64 := by
        have h : p ≠ (evalAddrMode s mode).1 + BitVec.ofNat 64 1 := (away 1 (by decide)).symm
        exact h
      simp [Memory.write16, Memory.write8, a0, a1]
    · change (s.mem.write32 (evalAddrMode s mode).1 ((s.readReg64 rt).truncate 32)).cells p = _
      rw [Discv5.ENREndpoint.ARM64.write32_bytes]
      apply Discv5.Copy.ARM64.writeBytes_outside
      rintro ⟨j,hj,eq⟩
      exact away j (by simpa using hj) eq.symm
    · apply Discv5.Bucket.ARM64.write64_outside
      rintro ⟨j,hj,eq⟩
      exact away j hj eq.symm
  simp only [Program.evalInst,execInstWithSvc,execStr]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg64,State.advancePC,State.setMem]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h,outside]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC,outside]

theorem pair_store_frame (program : Program) (s : State) (rt1 rt2 : Reg) (mode : AddrMode)
    (p : Address) (away : ∀ j < 16, (evalAddrMode s mode).1 + BitVec.ofNat 64 j ≠ p) :
    (program.evalInst (.stp .W64 rt1 rt2 mode) s).mem.cells p = s.mem.cells p := by
  let a := (evalAddrMode s mode).1
  have first : ¬Discv5.Zero.ARM64.Within a 8 p := by
    rintro ⟨j,hj,eq⟩; exact away j (by omega) eq.symm
  have second : ¬Discv5.Zero.ARM64.Within (a+8#64) 8 p := by
    rintro ⟨j,hj,eq⟩
    have eq' : a + BitVec.ofNat 64 (8+j) = p := by
      simpa [BitVec.ofNat_add,BitVec.add_assoc] using eq.symm
    exact away (8+j) (by omega) eq'
  have outside : ((s.mem.write64 a (s.readReg64 rt1)).write64 (a+8#64) (s.readReg64 rt2)).cells p = s.mem.cells p := by
    rw [Discv5.Bucket.ARM64.write64_outside _ _ _ _ second,Discv5.Bucket.ARM64.write64_outside _ _ _ _ first]
  simp only [Program.evalInst,execInstWithSvc,execStp]
  repeat' split <;> simp_all [State.setStatus,State.setPC,State.writeReg64,State.advancePC,State.setMem,Memory.writeSized]
  all_goals try simp only [apply_ite,ite_self]
  all_goals cases h : (evalAddrMode s mode).2 with
    | none => simp [h,outside,a]
    | some pair => cases pair with | mk r v => cases r <;> simp [h,State.writeReg64,State.setPC,State.advancePC,outside,a]


theorem supported_memory_frame (p : Program) (s : State) (i : Instr) (address : Address)
    (kind : supportedKind i = true)
    (away : ∀ atAddr n, (Discv5.ShellSockaddr.ARM64.observe i s).write = some (atAddr,n) →
      Apart address atAddr n) :
    (p.evalInst i s).mem.cells address = s.mem.cells address := by
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals try solve | rw [nonstore_memory p s _ (by trivial)]
  case ldr w sz signed rt mode => rw [load_memory p s w sz signed rt mode]
  case str sz rt mode =>
    cases sz <;> simp only [supportedKind] at kind <;> try contradiction
    all_goals apply scalar_store_frame p s _ rt mode address
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr rfl)) | exact away _ _ rfl
  case ldp w signed rt1 rt2 mode =>
    cases w <;> cases signed <;> simp only [supportedKind] at kind <;> try contradiction
    all_goals rw [pair_load_memory p s _ rt1 rt2 mode]
  case stp w rt1 rt2 mode =>
    cases w <;> simp only [supportedKind] at kind <;> try contradiction
    exact pair_store_frame p s rt1 rt2 mode address (away _ _ rfl)

theorem aligned_fetch {p : Program} {s : State} {ins : Instr}
    (fetched : p.fetchMem s.mem s.pc = some ins) : s.pc.toNat % 4 = 0 := by
  unfold Program.fetchMem at fetched
  split at fetched
  · cases fetched
  split at fetched
  · cases fetched
  · rename_i aligned
    exact Decidable.byContradiction aligned

theorem site_of_pc {base address : Address} {count : Nat}
    (valid : Region.Valid ⟨base, 4 * count⟩)
    (baseAligned : base.toNat % 4 = 0) (addressAligned : address.toNat % 4 = 0)
    (addressInside : Within base (4 * count) address) :
    ∃ site : Fin count, address = base + BitVec.ofNat 64 (4 * site.val) := by
  obtain ⟨raw, bounded, location⟩ := addressInside
  have bound : base.toNat + 4 * count ≤ 2^64 := valid
  have arithmetic : address.toNat = base.toNat + raw := by
    rw [location, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raw < 2^64),
      Nat.mod_eq_of_lt (by omega : base.toNat + raw < 2^64)]
  have divisible : raw % 4 = 0 := by omega
  exact ⟨⟨raw / 4, by omega⟩, by rwa [show 4 * (raw / 4) = raw by omega]⟩

theorem patch_image_word {s : State} {a : Address} (byte : BitVec 8) {p : Address}
    (away : Apart a p 4) :
    (patch s a byte).mem.canExec p 4 = s.mem.canExec p 4 ∧
      (patch s a byte).mem.read32 p = s.mem.read32 p :=
  ⟨patch_allPerm _ _ _ _ _ _, patch_read32 _ _ _ _ away⟩

theorem observe_pc (i : Instr) (s : State) :
    (Discv5.ShellSockaddr.ARM64.observe i s).pc = s.pc := by
  cases i <;> rfl

end Discv5.ShellReceive.MacOS.ARM64
