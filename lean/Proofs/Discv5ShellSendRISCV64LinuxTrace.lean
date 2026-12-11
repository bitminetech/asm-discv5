import Proofs.Discv5ShellSendRISCV64LinuxRun

namespace Discv5.ShellSend.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

structure PublicAddresses where
  base : Address
  caller : Address
  frame : Address
  context : Address
  action : Address
  event : Address

def publicAddresses (initial : Machine) : PublicAddresses :=
  ⟨pc initial, link initial, (frame initial).base, contextAddress initial, actionAddress initial, eventAddress initial⟩

def plannedRead (p : PublicAddresses) (i : Slot) : Option Address :=
  match i.val with
  | 17 => some (p.action + 8#64)
  | 21 => some (p.context + 8#64)
  | 27 => some (p.context + 0#64)
  | 29 => some (p.action + 48#64)
  | 41 => some (p.frame + 0#64)
  | 42 => some (p.frame + 8#64)
  | 43 => some (p.frame + 16#64)
  | 44 => some (p.frame + 24#64)
  | 45 => some (p.frame + 32#64)
  | 46 => some (p.frame + 40#64)
  | 47 => some (p.frame + 48#64)
  | _ => none

def plannedWrite (p : PublicAddresses) (i : Slot) : Option Address :=
  match i.val with
  | 1 => some (p.frame + 0#64)
  | 2 => some (p.frame + 8#64)
  | 3 => some (p.frame + 16#64)
  | 4 => some (p.frame + 24#64)
  | 5 => some (p.frame + 32#64)
  | 6 => some (p.frame + 40#64)
  | 7 => some (p.frame + 48#64)
  | 12 => some (p.event + 0#64)
  | 14 => some (p.event + 8#64)
  | 15 | 39 => some (p.event + 16#64)
  | _ => none

def plannedNative (p : PublicAddresses) (slot : Slot) : Observation :=
  .native (sitePC p.base slot) (granulesAt (sitePC p.base slot) (siteAt slot).encoding)
    ((plannedRead p slot).map (·, 8)) ((plannedWrite p slot).map (·, 8))

def nativePlan (initial : Machine) (slots : List Slot) : List Observation :=
  slots.map (plannedNative (publicAddresses initial))

theorem Continued.plannedTrace {place : Placement} {completion : Completion} {initial : Machine}
    {action : Action} {slot : Slot} {before after : RunState} {pc' : Address}
    (continued : Continued place completion initial action slot before after pc')
    {address : Address} (reached : Reached place completion initial action before address)
    (ordinary : slot ≠ 33)
    (read : (operation slot).readAddress before.registers = plannedRead (publicAddresses initial) slot)
    (write : (operation slot).writeAddress before.registers = plannedWrite (publicAddresses initial) slot) :
    after.trace = before.trace ++ [plannedNative (publicAddresses initial) slot] := by
  rw [continued.trace]
  unfold observe
  rw [if_neg (nativeOffset ordinary), ← operationPinned, nativeData _ _ reached.regs, read, write]
  rfl

end Discv5.ShellSend.RISCV64.Linux
