import Proofs.Discv5ShellReceiveRISCV64LinuxProgram

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

def Local.target (operation : Local) (rf : Registers) (current next : Address) : Address :=
  match operation with
  | .equal lhs rhs sense imm =>
      if (rf lhs == rf rhs) == sense then current + imm.signExtend 64 else next
  | .atLeast lhs rhs imm =>
      if (rf rhs).toNat ≤ (rf lhs).toNat then current + imm.signExtend 64 else next
  | .below lhs rhs imm =>
      if (rf lhs).toNat < (rf rhs).toNat then current + imm.signExtend 64 else next
  | .jump _ imm => current + imm.signExtend 64
  | .returnToLink => rf .ra
  | _ => next

def Local.readAddress (operation : Local) (rf : Registers) : Option Address :=
  match operation with
  | .load64 _ src imm => some (rf src + imm.signExtend 64)
  | _ => none

def Local.writeAddress (operation : Local) (rf : Registers) : Option (Address × Nat) :=
  match operation with
  | .store _ dst imm size => some (rf dst + imm.signExtend 64, size.bytes)
  | _ => none

def Local.destination (operation : Local) (m : LinuxMapping) (rf : Registers) (next : Address) :
    Option (GPR × Address) :=
  match operation with
  | .addI dst src imm => some (dst, rf src + imm.signExtend 64)
  | .maskI dst src imm => some (dst, rf src &&& imm.signExtend 64)
  | .add dst lhs rhs => some (dst, rf lhs + rf rhs)
  | .mul dst lhs rhs => some (dst, rf lhs * rf rhs)
  | .div dst lhs _ => some (dst, BitVec.ofNat 64 ((rf lhs).toNat / 1000))
  | .rem dst lhs _ => some (dst, BitVec.ofNat 64 ((rf lhs).toNat % 1000))
  | .subtract dst lhs rhs => some (dst, rf lhs - rf rhs)
  | .upper dst imm => some (dst, (imm ++ 0#12).signExtend 64)
  | .load64 dst src imm => some (dst, mappedBytes m (rf src + imm.signExtend 64) 8)
  | .jump dst _ => some (dst, next)
  | _ => none

def Local.valueStored (operation : Local) (rf : Registers) : Option (Address × Nat × Address) :=
  match operation with
  | .store src dst imm size => some (rf dst + imm.signExtend 64, size.bytes, rf src)
  | _ => none

def Local.memory (operation : Local) (place : Placement) (rf : Registers) (s : Machine) : Machine :=
  ((operation.valueStored rf).map fun (address, width, value) => writeRAM s (place.backing address) width (value.setWidth (8 * width))).getD s

def Local.apply (operation : Local) (place : Placement) (rf : Registers)
    (current next : Address) (s : Machine) : Machine :=
  let target := operation.target rf current next
  let memory := operation.memory place rf s
  let ready := put memory .nextPC target
  ((operation.destination (memoryView place s) rf next).map fun (dst, v) => dst.write ready v).getD ready

def LoadGranted (initial : Machine) (address : Option Address) : Prop :=
  ∀ a, address = some a → a.toNat % 8 = 0 ∧
    ∀ i < 8, inRegions (readableRegions initial) (a + BitVec.ofNat 64 i)

def StoreGranted (initial : Machine) (address : Option (Address × Nat)) : Prop :=
  ∀ a width, address = some (a, width) → a.toNat % width = 0 ∧
    ∀ i < width, inRegions (writableRegions initial) (a + BitVec.ofNat 64 i)

theorem Local.nextPC (op : Local) (place : Placement) (rf : Registers)
    (current next : Address) (s : Machine) :
    (op.apply place rf current next s).regs.get? .nextPC = some (op.target rf current next) := by
  unfold Local.apply
  cases op.destination (memoryView place s) rf next with
  | none => exact read_put _ _ _
  | some pair =>
    obtain ⟨dst, value⟩ := pair
    exact (dst.writeNext _ _).trans (read_put _ _ _)

theorem Local.applyAgrees {op : Local} {place : Placement} {rf : Registers}
    {current next : Address} {s : Machine} (known : agrees s rf) :
    agrees (op.apply place rf current next s)
      (((op.destination (memoryView place s) rf next).map fun (dst, v) => update rf dst v).getD rf) := by
  have memory : agrees (op.memory place rf s) rf := by
    unfold Local.memory
    cases op.valueStored rf with
    | none => exact known
    | some pair =>
      obtain ⟨dst, width, value⟩ := pair
      intro g
      have eq : g.read (writeRAM s (place.backing dst) width (value.setWidth (8 * width))) = g.read s := by cases g <;> rfl
      exact eq.trans (known g)
  have ready := agreesNext memory (op.target rf current next)
  unfold Local.apply
  cases op.destination (memoryView place s) rf next with
  | none => exact ready
  | some pair =>
    obtain ⟨dst, value⟩ := pair
    exact agreesWrite ready dst value

def ordinaryInstruction : instruction → Bool
  | .ECALL _ => false
  | _ => true

def ArithmeticReady (op : Local) (rf : Registers) : Prop :=
  match op with
  | .div _ _ divisor | .rem _ _ divisor => rf divisor = 1000
  | _ => True

set_option linter.unusedSimpArgs false in
theorem executeLocal {place : Placement} {initial s : Machine} {table : DescriptorTable}
    {socket : Socket} {deadline : UInt64} (entry : Entry place table socket deadline initial)
    (stable : RuntimeStable place initial s) {rf : Registers} (known : agrees s rf)
    (op : Local) (ordinary : ordinaryInstruction op.lower = true) (current next : Address)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (load : LoadGranted initial (op.readAddress rf))
    (store : StoreGranted initial (op.writeAddress rf))
    (arithmetic : ArithmeticReady op rf)
    (alignment : Sail.BitVec.access (op.target rf current next) 0 = 0#1) :
    (executeScalar op.lower).run s = .ok (.Retire_Success ()) (op.apply place rf current next s) := by
  have setNext : put s .nextPC next = s := by
    cases s with
    | mk registers _ _ _ _ =>
      simp only [put]
      congr 1
      apply Std.ExtDHashMap.ext_get?
      intro q
      by_cases same : q = .nextPC
      · subst q
        simp [Std.ExtDHashMap.get?_insert, atNext]
      · simp [Std.ExtDHashMap.get?_insert, Ne.symm same]
  have extensions := entry.extensions s stable
  cases op with
  | addI dst src imm =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runAddI s rf known dst src imm
  | maskI dst src imm =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runAndI s rf known dst src imm
  | add dst lhs rhs =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runAdd s rf known dst lhs rhs
  | mul dst lhs rhs =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using run_mul s rf known dst lhs rhs
  | div dst lhs rhs =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runDiv1000 s rf known dst lhs rhs arithmetic
  | rem dst lhs rhs =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runRem1000 s rf known dst lhs rhs arithmetic
  | subtract dst lhs rhs =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runSub s rf known dst lhs rhs
  | upper dst imm =>
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runUpper s dst imm
  | load64 dst src imm =>
    obtain ⟨aligned, permission⟩ := load _ rfl
    simpa only [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored,
      Option.map_none, Option.getD_none, Option.map_some, Option.getD_some, setNext]
      using runLoad64 entry stable rf known dst src imm permission aligned
  | store src dst imm size =>
    obtain ⟨aligned, permission⟩ := store _ _ rfl
    let value := (rf src).setWidth (8 * size.bytes)
    have setNextMem : put (writeRAM s (place.backing (rf dst + imm.signExtend 64)) size.bytes value)
        .nextPC next = writeRAM s (place.backing (rf dst + imm.signExtend 64)) size.bytes value :=
      congrArg (fun st => writeRAM st (place.backing (rf dst + imm.signExtend 64)) size.bytes value) setNext
    simpa only [Local.lower, executeScalar, Local.apply, Local.destination, Local.target,
      Local.memory, Local.valueStored, Option.map_none, Option.getD_none, Option.map_some,
      Option.getD_some, setNextMem, value] using
      runStore entry stable rf known src dst imm size.bytes size.valid permission aligned
  | equal lhs rhs sense imm =>
    have yes (take : ((rf lhs == rf rhs) == sense) = true) :
        Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1 := by
      simpa [Local.target, take] using alignment
    by_cases take : ((rf lhs == rf rhs) == sense) = true
    · cases sense <;>
        simpa [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
          Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored, take, setNext]
        using runBranchEq s rf known lhs rhs _ imm current atPC yes extensions.1
    · cases sense <;>
        simpa [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
          Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored, take, setNext]
          using runBranchEq s rf known lhs rhs _ imm current atPC yes extensions.1
  | atLeast lhs rhs imm =>
    have yes (take : (rf rhs).toNat ≤ (rf lhs).toNat) :
        Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1 := by
      simpa [Local.target, take] using alignment
    by_cases take : (rf rhs).toNat ≤ (rf lhs).toNat <;>
      simpa [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
        Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored, take, setNext]
        using runBranchGeu s rf known lhs rhs imm current atPC yes extensions.1
  | below lhs rhs imm =>
    have yes (take : (rf lhs).toNat < (rf rhs).toNat) :
        Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1 := by
      simpa [Local.target, take] using alignment
    by_cases take : (rf lhs).toNat < (rf rhs).toNat <;>
      simpa [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
        Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored, take, setNext]
        using runBranchLtu s rf known lhs rhs imm current atPC yes extensions.1
  | jump dst imm =>
    simpa [Local.lower, executeScalar, Local.apply, Local.destination, Local.target,
      Local.memory, Local.valueStored] using runJump s dst imm current next atPC atNext alignment extensions.1
  | returnToLink =>
    simpa [Local.lower, executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar,
      Local.apply, Local.destination, Local.target, Local.memory, Local.valueStored]
      using run_link_return s (rf .ra) next (known .ra) atNext alignment extensions.1 extensions.2.1
  | envCall => contradiction

end Discv5.ShellReceive.RISCV64.Linux
