import Models.Discv5ShellCloseLinuxRISCV64

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (Registers agrees pc sp link userEnvCall)

structure Call where
  number : Address
  descriptor : Address
  deriving DecidableEq

structure Observation where
  instruction : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  call : Option Call
  deriving DecidableEq

def observe (base : Address) (i : Slot) (s : Machine) : Observation :=
  let p := sitePC base i
  ⟨p, granulesAt p (siteAt i).encoding,
    if i = 0 then some (input s, 8) else none,
    if i = 3 then some (input s, 8) else none,
    if i = 6 then some ⟨(s.regs.get? .x17).getD 0, input s⟩ else none⟩

def completeClose (resume : Address) (c : Completion) (s : Machine) : Machine :=
  put (put (put s .x10 c.status) .nextPC resume) .PC resume

inductive Replay (c : Completion) (base stop : Address) :
    Machine → List Observation → Machine → Prop where
  | done (s : Machine) : Replay c base stop s [] s
  | next {s t u : Machine} {tail : List Observation} (i : Slot) (ordinary : i ≠ 6)
      (atPC : s.regs.get? .PC = some (sitePC base i)) (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s)
      (decoded : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)
      (rest : Replay c base stop t tail u) : Replay c base stop s (observe base i s :: tail) u
  | close {s ready u : Machine} {tail : List Observation}
      (atPC : s.regs.get? .PC = some (sitePC base 6)) (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (siteAt 6).encoding.fetchResult s)
      (decoded : (siteAt 6).encoding.decode.run s = .ok (.ECALL ()) s)
      (trapped : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (sitePC base 6)) ready)
      (number : s.regs.get? .x17 = some 57#64)
      (rest : Replay c base stop (completeClose (sitePC base 7) c ready) tail u) :
      Replay c base stop s (observe base 6 s :: tail) u

def Finished (c : Completion) (s t : Machine) (trace : List Observation) : Prop :=
  Replay c (pc s) (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def OwnedByte (place : Placement) (s : Machine) (a : Address) : Prop :=
  ∃ v, (socketRegion (input s)).Contains v ∧ place.backing v = a

structure Entry (place : Placement) (owned : Option Socket) (table : DescriptorTable) (s : Machine) : Prop where
  ram : LinuxBoundary place (pc s) (input s) s
  loaded : ∀ i < imageBytes.length,
    place.executable.byteAt (pc s + BitVec.ofNat 64 i) = imageBytes[i]!
  codeValid : (code (pc s)).Valid
  codeAligned : (pc s).toNat % 4 = 0
  contextValid : (context (input s)).Valid
  aligned : (input s).toNat % 8 = 0
  stackAligned : (sp s).toNat % 16 = 0
  initialPC : s.regs.get? .PC = some (pc s)
  registers : ∃ rf, agrees s rf
  slotValue : found place s (input s) = slot owned
  owns : Owns table owned
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬(code (pc s)).Contains (link s)
  returnExecutable : place.executable.executable (link s)

end Discv5.ShellClose.LinuxRISCV64
