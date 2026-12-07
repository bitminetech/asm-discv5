import Models.Discv5ShellNowLinuxRISCV64Registers

noncomputable section

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)

structure ClockCall where
  number : Address
  clock : Address
  buffer : Address

structure Observation where
  instruction : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)
  call : Option ClockCall
  kernelWrites : List Address

def ordinaryObservation (base : Address) (slot : Slot) (s : Machine) : Observation :=
  let i := siteAt slot
  let ip := sitePC base slot
  let read := match i.scalar with
    | .LOAD (offset, _, _, _, width) => some (sp s + offset.signExtend 64, width)
    | _ => none
  ⟨ip, granulesAt ip i.encoding, read, none, []⟩

def clockObservation (base : Address) (call : ClockCall) (completion : ClockCompletion) : Observation :=
  let ip := sitePC base 4
  ⟨ip, granulesAt ip (siteAt 4).encoding, none, some call,
    completion.bytes.map fun write => call.buffer + BitVec.ofNat 64 write.1.val⟩

/-- The only named syscall edge accepts Linux RV64 clock_gettime with
CLOCK_MONOTONIC and the exact stack-frame pointer. The Sail U-mode trap is
established before Linux supplies a completion. -/
inductive Replay (place : Placement) (completion : ClockCompletion) (base stack stop : Address) :
    Machine → List Observation → Machine → Prop where
  | done (s : Machine) : Replay place completion base stack stop s [] s
  | next {s t u : Machine} {tail : List Observation} (slot : Slot)
      (ordinary : slot ≠ 4)
      (atPC : s.regs.get? .PC = some (sitePC base slot))
      (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt slot).encoding.fetchResult s)
      (decoded : (siteAt slot).encoding.decode.run s = .ok (siteAt slot).instr s)
      (retired : (retireDecoded (siteAt slot).encoding.width (siteAt slot).instr).run s = .ok true t)
      (rest : Replay place completion base stack stop t tail u) :
      Replay place completion base stack stop s (ordinaryObservation base slot s :: tail) u
  | clock {s ready u : Machine} {tail : List Observation}
      (atPC : s.regs.get? .PC = some (sitePC base 4))
      (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt 4).encoding.fetchResult s)
      (decoded : (siteAt 4).encoding.decode.run s = .ok (.ECALL ()) s)
      (trapped : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (sitePC base 4)) ready)
      (number : s.regs.get? .x17 = some 113#64)
      (clockId : s.regs.get? .x10 = some 1#64)
      (buffer : s.regs.get? .x11 = some (timespec stack).base)
      (rest : Replay place completion base stack stop
        (completeClock place (timespec stack).base (sitePC base 5) completion ready) tail u) :
      Replay place completion base stack stop s
        (clockObservation base ⟨113, 1, (timespec stack).base⟩ completion :: tail) u

end Discv5.ShellNow.LinuxRISCV64
