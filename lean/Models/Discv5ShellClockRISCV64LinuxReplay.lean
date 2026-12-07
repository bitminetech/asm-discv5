import Models.Discv5ShellClockRISCV64LinuxBoundary
import Requirements.Discv5ShellNowLinuxRISCV64

noncomputable section

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

structure RandomCall where
  number : Address
  buffer : Address
  length : Address
  flags : Address

structure UserEvent where
  pc : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  call : Option Address
  random : Option RandomCall
  kernelWrites : List Address

inductive Observation where
  | user (event : UserEvent)
  | nested (event : Discv5.ShellNow.LinuxRISCV64.Observation)

def observedFrom (base stack output : Address) (i : Slot) : UserEvent :=
  let ip := sitePC base i
  let ins := siteAt i
  let read := match ins.scalar with
    | .LOAD (off, _, _, _, width) => some (stack + off.signExtend 64, width)
    | _ => none
  let write := match ins.scalar with
    | .STORE (off, _, .Regidx reg, width) =>
      let pointer := if reg = 2#5 then stack else output
      some (pointer + off.signExtend 64, width)
    | _ => none
  ⟨ip, granulesAt ip ins.encoding, read, write,
    if i = nestedSlot then some (nestedBase base) else none, none, []⟩

def observed (base : Address) (i : Slot) (s : Machine) : UserEvent :=
  observedFrom base (sp s) ((s.regs.get? .x9).getD 0) i

def observeRandom (base out : Address) (reply : RandomReply) : UserEvent :=
  let buffer := (entropy out).base
  ⟨sitePC base syscallSlot, granulesAt (sitePC base syscallSlot) (siteAt syscallSlot).encoding,
    none, none, none, some ⟨278, buffer, 32, 0⟩,
    (List.range reply.bytes.length).map fun i => buffer + BitVec.ofNat 64 i⟩

/-- Visible execution for the caller. The direct JAL runs before the
checked monotonic adapter. Its result and actual nested trace become part
of this execution, under the same memory and physical address map. -/
inductive Replay (place : Placement) (clock : ClockCompletion) (random : RandomReply)
    (base out stop : Address) : Machine → List Observation → Machine → Prop where
  | done (s : Machine) : Replay place clock random base out stop s [] s
  | next {s t u : Machine} {tail : List Observation} (i : Slot)
      (localStep : i ≠ nestedSlot ∧ i ≠ syscallSlot)
      (atPC : s.regs.get? .PC = some (sitePC base i)) (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s)
      (decoded : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)
      (rest : Replay place clock random base out stop t tail u) :
      Replay place clock random base out stop s (.user (observed base i s) :: tail) u
  | nested {s linked t u : Machine} {calls : List Discv5.ShellNow.LinuxRISCV64.Observation}
      {tail : List Observation}
      (atPC : s.regs.get? .PC = some (sitePC base nestedSlot)) (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt nestedSlot).encoding.fetchResult s)
      (decoded : (siteAt nestedSlot).encoding.decode.run s = .ok (siteAt nestedSlot).instr s)
      (retired : (retireDecoded (siteAt nestedSlot).encoding.width (siteAt nestedSlot).instr).run s = .ok true linked)
      (target : linked.regs.get? .PC = some (nestedBase base))
      (resume : linked.regs.get? .x1 = some (sitePC base 11))
      (callee : Discv5.ShellNow.LinuxRISCV64.finished (nestedPlacement place) clock linked t calls)
      (rest : Replay place clock random base out stop t tail u) :
      Replay place clock random base out stop s
        (.user (observed base nestedSlot s) :: calls.map Observation.nested ++ tail) u
  | random {s ready u : Machine} {tail : List Observation}
      (atPC : s.regs.get? .PC = some (sitePC base syscallSlot)) (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt syscallSlot).encoding.fetchResult s)
      (decoded : (siteAt syscallSlot).encoding.decode.run s = .ok (.ECALL ()) s)
      (trapped : (prepare 4 (.ECALL ())).run s =
        .ok (Discv5.ShellNow.LinuxRISCV64.userEnvCall (sitePC base syscallSlot)) ready)
      (number : s.regs.get? .x17 = some 278#64)
      (pointer : s.regs.get? .x10 = some (entropy out).base)
      (length : s.regs.get? .x11 = some 32#64)
      (flags : s.regs.get? .x12 = some 0#64)
      (rest : Replay place clock random base out stop
        (completeRandom place (entropy out).base (sitePC base 18) random ready) tail u) :
      Replay place clock random base out stop s (.user (observeRandom base out random) :: tail) u

end Discv5.ShellClock.RISCV64.Linux
