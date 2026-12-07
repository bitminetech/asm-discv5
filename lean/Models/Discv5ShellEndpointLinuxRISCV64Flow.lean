import Models.Discv5ShellEndpointLinuxRISCV64Scalar

noncomputable section

namespace Discv5.ShellEndpoint.LinuxRISCV64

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
    .advance 13, .branch 16 14, .advance 15, .advance 27, .advance 17,
    .branch 40 18, .advance 19, .advance 20, .advance 21, .branch 32 22,
    .advance 23, .advance 24, .advance 25, .branch 32 26, .advance 27,
    .advance 28, .advance 29, .advance 30, .advance 31, .returnToLink,
    .advance 33, .advance 34, .advance 35, .advance 36, .advance 37,
    .advance 38, .advance 39, .returnToLink, .advance 41, .returnToLink]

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

def ipv4Tail : List Slot := [27,28,29,30,31]
def ipv6Tail : List Slot := [32,33,34,35,36,37,38,39]

def zeroPrefix (r : Sockaddr) : Bool :=
  r.ipv6Low == 0#64 && r.ipv6High.truncate 16 == 0#16

def tail6 (r : Sockaddr) : List Slot :=
  [18,19,20,21] ++ if zeroPrefix r then [22,23,24,25] ++
    if r.ipv6High.extractLsb' 16 16 = 65535#16 then [26] ++ ipv4Tail else ipv6Tail
  else ipv6Tail

def route (r : Sockaddr) : List Slot :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13] ++
    if r.family = 2#16 then [14,15] ++ ipv4Tail
    else [16,17] ++ if r.family = 10#16 then tail6 r else [40,41]

def readAt (p : Address) (i : Slot) : Option (Address × Nat) :=
  match i.val with
  | 4 => some (p + 2#64, 2)
  | 11 => some (p, 2)
  | 14 => some (p + 4#64, 4)
  | 18 | 32 => some (p + 8#64, 8)
  | 19 => some (p + 16#64, 2)
  | 22 => some (p + 18#64, 2)
  | 26 => some (p + 20#64, 4)
  | 34 => some (p + 16#64, 8)
  | _ => none

def storeAt (p : Address) (r : Sockaddr) (i : Slot) : Option Store :=
  match i.val with
  | 0 => some ⟨p, 8, 0⟩
  | 1 => some ⟨p + 8#64, 8, 0⟩
  | 2 => some ⟨p + 16#64, 8, 0⟩
  | 3 => some ⟨p + 24#64, 8, 0⟩
  | 10 => some ⟨p, 8, Discv5.ENREndpoint.nativePort (udpPort r)⟩
  | 27 => some ⟨p + 16#64, 4, if r.family = 2#16 then r.ipv4 else r.ipv6High.extractLsb' 32 32⟩
  | 29 => some ⟨p + 8#64, 8, 4⟩
  | 33 => some ⟨p + 16#64, 8, r.ipv6Low⟩
  | 35 => some ⟨p + 24#64, 8, r.ipv6High⟩
  | 37 => some ⟨p + 8#64, 8, 6⟩
  | _ => none

def footprints (p dst : Address) (r : Sockaddr) (indices : List Slot) : List Footprint :=
  indices.map fun i => ⟨i, readAt p i, storeAt dst r i⟩

def writeEvents (place : Placement) (s : Discv5.LoadBE.RISCV64.Machine)
    (events : List Footprint) : Discv5.LoadBE.RISCV64.Machine :=
  events.foldl (fun current e => (e.write.map (Store.commit place current)).getD current) s

def ReadGranted (p : Address) : Option (Address × Nat) → Prop
  | none => True
  | some (a, n) => (n = 2 ∨ n = 4 ∨ n = 8) ∧ a.toNat % n = 0 ∧ Span (input p) a n

def WriteGranted (p : Address) : Option Store → Prop
  | none => True
  | some w => (w.width = 4 ∨ w.width = 8) ∧ w.virtual.toNat % w.width = 0 ∧
    Span (output p) w.virtual w.width

end Discv5.ShellEndpoint.LinuxRISCV64
