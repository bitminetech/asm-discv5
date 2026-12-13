import ImportedProofs.Discv5HashRISCV64.Deterministic

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def preservesRegister (r : Reg) : Op → Bool
  | .add d _ _ | .addw d _ _ | .and d _ _ | .or d _ _ | .xor d _ _ |
    .addi d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _ | .slliw d _ _ | .srliw d _ _ |
    .auipc d _ | .load _ d _ _ => d != r
  | .store .. | .branch .. | .jump .. | .ret => true

theorem instruction_preserves {r : Reg} {i : Instruction} {s : CPU}
    (preserves : preservesRegister r i.op = true) : (i.step s).reg r = s.reg r := by
  have kept (d : Reg) (value : Addr) (width : Nat) (other : d ≠ r) :
      ((s.advance width).put d value).reg r = s.reg r := by
    have different : d.toNat ≠ r.toNat := fun eq => other (BitVec.eq_of_toNat_eq eq)
    simp only [CPU.advance, CPU.put, CPU.reg, Vector.getElem_set, different, ↓reduceIte]
  obtain ⟨op, width⟩ := i
  cases op <;> simp only [preservesRegister, bne_iff_ne, ne_eq] at preserves
  all_goals
    first
    | rfl
    | simp only [Instruction.step]
      split <;> rfl
    | exact kept _ _ _ preserves

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem sha_preserves_registers :
    ∀ off ∈ shaStarts, (decodeAt off).all (fun i => preservesRegister 3 i.op && preservesRegister 4 i.op) = true := by
  decide +kernel

private theorem sha_path_registers {base : Addr} {s out : CPU} {code : List Instruction}
    (trace : ImageExecution base s code out) (start : (s.pc - base).toNat ∈ shaStarts) :
    out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4 := by
  induction trace with
  | nil => exact ⟨rfl, rfl⟩
  | @cons s out i tail decoded last _ ih =>
    have preserves := sha_preserves_registers _ start
    rw [decoded] at preserves
    have registers : preservesRegister 3 i.op = true ∧ preservesRegister 4 i.op = true :=
      Bool.and_eq_true_iff.mp preserves
    have gp := instruction_preserves (s := s) registers.1
    have tp := instruction_preserves (s := s) registers.2
    by_cases returned : i.op = .ret
    · have empty := last returned
      subst tail
      rename_i rest
      cases rest
      exact ⟨gp, tp⟩
    · have boundary := (sha_site start decoded).2 _ (step_offset returned)
      obtain ⟨gpAfter, tpAfter⟩ := ih boundary
      exact ⟨gpAfter.trans gp, tpAfter.trans tp⟩

open Discv5.Hash.RISCV64 (sha_deterministic)

private theorem image_execution_eager {base : Addr} {s out : CPU} {code : List Instruction}
    (path : ImageExecution base s code out) : KeepsEager s.mem out.mem := by
  induction path with
  | nil => exact fun _ ready => ready
  | cons _ _ _ ih => exact (step_eager _ _).trans ih

theorem sha_eager_projection {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} {base : Addr}
    {message : Crypto.Reference.ByteList} {extent : Nat}
    {peers : List (Option (PeerWrite layout ordinary))}
    (entry : CallerEntry base s message extent)
    (fetchTail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (startView : VirtualState layout m s)
    (ticks : peers.length = callSteps message.bytes.size) :
    ∃ final out asts,
      ObservedPeerSHAPath layout ordinary base m peers asts (publicSHAObserve s message.bytes.size) final ∧
      asts.length = peers.length ∧ VirtualState layout final out ∧ CallResult s out message ∧
      FrameResult s out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission s out ∧ KeepsEager s.mem out.mem ∧ out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4 := by
  obtain ⟨logical, path, allowed, result, frame⟩ := sha_call_path entry
  have start : (s.pc - base).toNat ∈ shaStarts := by simpa [entry.pc] using sha_entry_boundary
  have executable : s.mem.canExec base (codeEnd + 2) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) base (codeEnd + 2)).mpr
    intro j within
    by_cases text : j < codeEnd
    · exact (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) base codeEnd).mp entry.textExecute j text
    · have last := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x)
        (base + BitVec.ofNat 64 codeEnd) 2).mp fetchTail (j - codeEnd) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : codeEnd ≤ j)] at last
      exact last
  have steps : peers.length = (callCode message.bytes.size).length := by
    unfold callSteps at ticks
    rw [← call_instruction_count] at ticks
    exact ticks
  obtain ⟨final, asts, ran, cost, projected, stable, ram⟩ :=
    runObservedPeerSHA path allowed entry.imageValid entry.imageAligned executable start
      platform ready permissions metadata startView peers steps
  exact ⟨final, logical, asts, ran, cost.trans steps.symm, projected, result, frame, stable, ram,
    execution_keeps_permissions path, image_execution_eager path, sha_path_registers path start⟩

theorem sha_child_registers {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m final : RegisterMachine} {initial s observed : CPU} {base : Addr}
    {message : Crypto.Reference.ByteList} {extent : Nat}
    {peers : List (Option (PeerWrite layout ordinary))} {asts : List instruction} {events : List Access}
    (entry : CallerEntry base s message extent)
    (fetchTail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (startView : VirtualState layout m s)
    (ticks : peers.length = callSteps message.bytes.size)
    (actual : ObservedPeerSHAPath layout ordinary base m peers asts events final)
    (resultView : VirtualState layout final observed) :
    observed.reg 3 = s.reg 3 ∧ observed.reg 4 = s.reg 4 := by
  obtain ⟨logicalFinal, logical, _, ran, _, projected, _, _, _, _, _, _, gp, tp⟩ :=
    sha_eager_projection entry fetchTail platform ready permissions metadata startView ticks
  rw [sha_deterministic ran actual] at projected
  exact ⟨(Option.some.inj ((resultView.regs.gprs 3).symm.trans (projected.regs.gprs 3))).trans gp,
    (Option.some.inj ((resultView.regs.gprs 4).symm.trans (projected.regs.gprs 4))).trans tp⟩


end Discv5.IDVerify.RISCV64
