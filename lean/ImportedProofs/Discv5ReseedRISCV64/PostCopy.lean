import ImportedProofs.Discv5ReseedRISCV64.CopyPlan
import ImportedProofs.Discv5ReseedRISCV64.Payload

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry inputBytes inputBytes_length virtualMemory outputBacking)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

noncomputable def projectedMemory (layout : TranslatedMemory) (native : RegisterMachine)
    (previous : Memory) : Memory := by
  classical
  exact ⟨fun a => if layout.observed a then
    some (previous.rawPerm a, (native.mem[(layout.backing a).toNat]?).getD 0)
    else previous.cells a⟩

theorem projected_read {layout : TranslatedMemory} {out : RegisterMachine} {mem : Memory}
    {a : Addr} (observed : layout.observed a) :
    (projectedMemory layout out mem).read8 a = (out.mem[(layout.backing a).toNat]?).getD 0 := by
  classical
  change (match (if layout.observed a then some (mem.rawPerm a, _) else mem.cells a) with
    | some (_, b) => b
    | none => 0#8) = _
  rw [if_pos observed]

theorem projected_permissions (layout : TranslatedMemory) (out : RegisterMachine) (mem : Memory) (a : Addr) :
    (projectedMemory layout out mem).rawPerm a = mem.rawPerm a := by
  classical
  by_cases h : layout.observed a <;> simp [projectedMemory, Arm64.Memory.rawPerm, h]

theorem projected_permissions_rwx (layout : TranslatedMemory) (out : RegisterMachine) (mem : Memory) (a : Addr) :
    (projectedMemory layout out mem).perm a = mem.perm a := by
  have norm (m : Memory) : m.perm a = (m.rawPerm a).map Arm64.Perm.rwx := by
    cases eq : m.cells a with
    | none => simp [Arm64.Memory.perm, Arm64.Memory.rawPerm, eq]
    | some cell => rcases cell with ⟨p,b⟩; cases p <;> simp [Arm64.Memory.perm, Arm64.Memory.rawPerm, eq]
  rw [norm, norm mem, projected_permissions]

theorem copy_virtual_state {layout : TranslatedMemory} {p : CopyLayout} {base : Addr}
    {m out : RegisterMachine} {s : CPU} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events)
    (view : VirtualState layout m s) :
    VirtualState layout out (projectedCPU out (projectedMemory layout out s.mem)) :=
  ⟨projected_registers entry call view.regs _, fun _ read => (projected_read read).symm⟩

theorem copy_preserved_cell {layout : TranslatedMemory} {p : CopyLayout} {base : Addr}
    {m out : RegisterMachine} {s : CPU} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events)
    (view : VirtualState layout m s) (a : Addr)
    (outside : ¬ outputBacking p m (layout.backing a).toNat) :
    (projectedMemory layout out s.mem).read8 a = s.mem.read8 a := by
  classical
  by_cases seen : layout.observed a
  · obtain ⟨_,_,_,stays,_⟩ := _root_.RISCV64.discv5_copy.equal.memorySafety p base m out events entry call
    rw [projected_read seen, stays _ outside]
    exact view.ram a seen
  · simp [projectedMemory, Arm64.Memory.read8, seen]

private theorem inputBytes_at (layout : Placement) (m : RegisterMachine) (n : Nat) (a : Addr)
    (i : Nat) (inside : i < n) :
    (inputBytes layout m n a)[i]'(by simpa only [inputBytes_length] using inside) =
      virtualMemory layout m (a + BitVec.ofNat 64 i) := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [inputBytes]
    | succ i =>
      change (inputBytes layout m n (a + 1#64))[i]'(by rw [inputBytes_length]; omega) = _
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm]

theorem copy_output_cell {layout : TranslatedMemory} {p : CopyLayout} {base : Addr}
    {m out : RegisterMachine} {s : CPU} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m out events)
    (view : VirtualState layout m s)
    (mapping : ∀ a, p.physical a = layout.backing a) (i : Nat)
    (inside : i < (Discv5.Copy.RISCV64.output m).size)
    (destination : layout.observed (Discv5.Copy.RISCV64.pointer m + BitVec.ofNat 64 i))
    (source : layout.observed (Discv5.Copy.RISCV64.sourcePointer m + BitVec.ofNat 64 i)) :
    (projectedMemory layout out s.mem).read8 (Discv5.Copy.RISCV64.pointer m + BitVec.ofNat 64 i) =
      s.mem.read8 (Discv5.Copy.RISCV64.sourcePointer m + BitVec.ofNat 64 i) := by
  obtain ⟨copied, _⟩ := _root_.RISCV64.discv5_copy.equal.reference p base m out events entry call
  have same : inputBytes p out (Discv5.Copy.RISCV64.output m).size (Discv5.Copy.RISCV64.pointer m) =
      inputBytes p m (Discv5.Copy.RISCV64.output m).size (Discv5.Copy.RISCV64.sourcePointer m) := copied
  have sameByte := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) same
  dsimp only [] at sameByte
  rw [getElem!_pos _ _ (by rw [inputBytes_length]; omega),
    getElem!_pos _ _ (by rw [inputBytes_length]; omega),
    inputBytes_at p out _ _ _ inside, inputBytes_at p m _ _ _ inside] at sameByte
  unfold virtualMemory at sameByte
  simp only [mapping] at sameByte
  rw [projected_read destination]
  exact sameByte.trans (view.ram _ source)

end Discv5.Reseed.RISCV64
