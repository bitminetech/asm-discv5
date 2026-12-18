import Proofs.Discv5ShellOpenRISCV64LinuxProgram
import Proofs.Discv5ShellOpenRISCV64LinuxMemory

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)
open Discv5.ShellReceive.RISCV64.Linux (runAddI runAndI runAdd run_mul runDiv1000 runRem1000 runSub
  runUpper runBranchEq runBranchGeu runBranchLtu runJump)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

def LoadGranted (initial : Machine) (address : Option Address) : Prop :=
  ∀ a, address = some a → a.toNat % 8 = 0 ∧
    ∀ i < 8, inRegions (readableRegions initial) (a + BitVec.ofNat 64 i)

def StoreGranted (initial : Machine) (address : Option (Address × Nat)) : Prop :=
  ∀ a width, address = some (a, width) → a.toNat % width = 0 ∧
    ∀ i < width, inRegions (writableRegions initial) (a + BitVec.ofNat 64 i)

set_option linter.unusedSimpArgs false in
theorem executeLocal {place : Placement} {initial s : Machine} {ep : UDPEndpoint} (entry : Entry place ep initial)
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

end Discv5.ShellOpen.RISCV64.Linux
