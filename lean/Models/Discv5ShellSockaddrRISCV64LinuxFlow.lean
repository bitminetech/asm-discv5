import Models.Discv5ShellSockaddrRISCV64LinuxScalar

noncomputable section

namespace Discv5.ShellSockaddr.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding granulesAt)

inductive Control where
  | advance (following : Slot)
  | branch (taken fall : Slot)
  | returnToLink
  deriving DecidableEq, Inhabited

/-- Control edges decoded from the linked encodings and independently
checked against the scalar immediate and encoded-width fields. -/
def controls : Array Control :=
  #[.advance 1, .advance 2, .advance 3, .advance 4, .advance 5, .advance 6,
    .advance 7, .advance 8, .advance 9, .advance 10, .advance 11, .advance 12,
    .branch 21 13, .branch 41 14, .advance 15, .advance 16, .advance 17, .advance 18,
    .advance 19, .advance 20, .returnToLink, .advance 22, .branch 41 23,
    .advance 24, .advance 25, .advance 26, .branch 33 27, .advance 28, .advance 29,
    .advance 30, .advance 31, .advance 32, .returnToLink, .advance 34, .branch 41 35,
    .advance 36, .advance 37, .advance 38, .advance 39, .advance 40, .returnToLink,
    .advance 42, .returnToLink]

def control (i : Slot) : Control := controls[i.val]!

def choose (c : Control) (l : Local) (rf : Registers) : Option Slot :=
  match c with
  | .advance a => some a
  | .branch yes no =>
    match l with
    | .branch lhs rhs sense _ => some (if (rf lhs == rf rhs) == sense then yes else no)
    | _ => none
  | .returnToLink => none

def successor (i : Slot) (rf : Registers) : Option Slot := choose (control i) (localAt i) rf

structure Footprint where
  slot : Slot
  read : Option (Address × Nat)
  write : Option Store

structure Result where
  registers : Registers
  events : List Footprint

def eval (mapping : LinuxMapping) : Nat → Slot → Registers → Option Result
  | 0, _, _ => none
  | fuel + 1, i, rf =>
    let updated := (localAt i).update rf mapping
    let seen : Footprint := ⟨i, (localAt i).read rf, (localAt i).write rf⟩
    match successor i rf with
    | none => some ⟨updated, [seen]⟩
    | some next => (eval mapping fuel next updated).map fun result =>
      ⟨result.registers, seen :: result.events⟩

def observationAt (base : Address) (event : Footprint) : Observation :=
  let loc := sitePC base event.slot
  ⟨loc, granulesAt loc (siteAt event.slot).encoding, event.read, event.write.map (fun w => (w.virtual, w.width))⟩

def bad : List Slot := [41,42]

def route (family tag : Address) : List Slot :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12] ++
  if family = 4#64 then
    [13] ++ if tag = 4#64 then [14,15,16,17,18,19,20] else bad
  else [21,22] ++ if family = 6#64 then
    [23,24,25,26] ++ if tag = 6#64 then [27,28,29,30,31,32]
    else [33,34] ++ if tag = 4#64 then [35,36,37,38,39,40] else bad
  else bad

def resultLength (family tag : Address) : Address :=
  if family = 4#64 ∧ tag = 4#64 then 16#64
  else if family = 6#64 ∧ (tag = 4#64 ∨ tag = 6#64) then 28#64
  else 0#64

def swappedPort (port : Address) : BitVec 16 :=
  port.extractLsb' 0 8 ++ port.extractLsb' 8 8

def readAt (p : Address) (i : Slot) : Option (Address × Nat) :=
  match i.val with
  | 0 => some (p + 8#64, 8)
  | 1 => some (p, 8)
  | 17 | 37 => some (p + 16#64, 4)
  | 27 => some (p + 16#64, 8)
  | 29 => some (p + 24#64, 8)
  | _ => none

def storeAt (p : Address) (f : Fields) (i : Slot) : Option Store :=
  match i.val with
  | 7 => some ⟨p, 8, 0⟩
  | 8 => some ⟨p + 8#64, 8, 0⟩
  | 9 => some ⟨p + 16#64, 8, 0⟩
  | 10 => some ⟨p + 24#64, 8, 0⟩
  | 15 => some ⟨p, 2, 2⟩
  | 16 | 25 => some ⟨p + 2#64, 2, swappedPort f.port⟩
  | 18 => some ⟨p + 4#64, 4, f.ipv4⟩
  | 24 => some ⟨p, 2, 10⟩
  | 28 => some ⟨p + 8#64, 8, f.ipv6Low⟩
  | 30 => some ⟨p + 16#64, 8, f.ipv6High⟩
  | 36 => some ⟨p + 18#64, 2, 0xffff#16⟩
  | 38 => some ⟨p + 20#64, 4, f.ipv4⟩
  | _ => none

def footprints (p dst : Address) (r : Fields) (indices : List Slot) : List Footprint :=
  indices.map fun i => ⟨i, readAt p i, storeAt dst r i⟩

def writeEvents (place : Placement) (s : Discv5.LoadBE.RISCV64.Machine)
    (events : List Footprint) : Discv5.LoadBE.RISCV64.Machine :=
  events.foldl (fun current e => (e.write.map (Store.commit place current)).getD current) s

def ReadGranted (p : Address) : Option (Address × Nat) → Prop
  | none => True
  | some (a, n) => (n = 4 ∨ n = 8) ∧ a.toNat % n = 0 ∧ Span (input p) a n

def WriteGranted (p : Address) : Option Store → Prop
  | none => True
  | some w => (w.width = 2 ∨ w.width = 4 ∨ w.width = 8) ∧ w.virtual.toNat % w.width = 0 ∧
    Span (output p) w.virtual w.width

end Discv5.ShellSockaddr.RISCV64.Linux
