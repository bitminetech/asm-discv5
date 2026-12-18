import Proofs.Discv5ShellOpenRISCV64LinuxChildBoundary

import Equal.Discv5ShellSockaddrRISCV64Linux

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

local notation "ChildRegs" => Discv5.ShellSockaddr.RISCV64.Linux.Registers
local notation "ChildAgrees" => Discv5.ShellSockaddr.RISCV64.Linux.agrees
local notation "ChildKept" => Discv5.ShellSockaddr.RISCV64.Linux.Kept
local notation "ChildCompleted" => Discv5.ShellSockaddr.RISCV64.Linux.Completed
local notation "ChildOwned" => Discv5.ShellSockaddr.RISCV64.Linux.Owned

theorem childFinalRegisters {place : Discv5.ShellSockaddr.RISCV64.Linux.Placement}
    {base src dst stop : Address} {initial before after : Machine}
    {events : List Discv5.ShellSockaddr.RISCV64.Linux.Footprint}
    (run : Discv5.ShellSockaddr.RISCV64.Linux.Script place base src dst stop initial before events after)
    (full : ∃ regs, ChildAgrees before regs) :
    ∃ regs, ChildAgrees after regs := by
  induction run with
  | done => exact full
  | next _ _ _ _ _ _ _ _ head _ ih => exact ih ⟨_, head.known⟩

def resumedRegisters (before : Registers) (after : ChildRegs) : Registers
  | .t0 => after .t0
  | .t1 => after .t1
  | .t2 => after .t2
  | .t3 => after .t3
  | .a0 => after .a0
  | g => before g

theorem childPreservedRegisters {before after : Machine}
    {parent : Registers} {child : ChildRegs}
    (beforeKnown : agrees before parent) (afterKnown : ChildAgrees after child)
    (kept : ChildKept before after) : agrees after (resumedRegisters parent child) := by
  intro g
  have old := beforeKnown g
  have h0 := afterKnown .t0
  have h1 := afterKnown .t1
  have h2 := afterKnown .t2
  have h3 := afterKnown .t3
  have ha := afterKnown .a0
  cases g
  all_goals first
  | exact h0
  | exact h1
  | exact h2
  | exact h3
  | exact ha
  | exact old
  | simp only [GPR.read, resumedRegisters] at old ⊢
    rw [kept.registers _ (by decide)]
    exact old

theorem childAmbient {r : Register} (outside : localRegisters r = false) :
    Discv5.ShellSockaddr.RISCV64.Linux.volatile r = false := by
  cases r <;> simp_all [localRegisters, Discv5.ShellSockaddr.RISCV64.Linux.volatile]


end Discv5.ShellOpen.RISCV64.Linux
