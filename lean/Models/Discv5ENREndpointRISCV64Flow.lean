import Models.Discv5ENREndpointRISCV64Scalar

noncomputable section

namespace Discv5.ENREndpoint.RISCV64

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
    .advance 7, .advance 8, .branch 18 9, .advance 10, .branch 18 11, .advance 12,
    .advance 13, .advance 14, .advance 15, .advance 16, .advance 17, .returnToLink,
    .advance 19, .branch 37 20, .advance 21, .branch 26 22, .advance 23, .branch 37 24,
    .advance 25, .advance 27, .advance 27, .branch 37 28, .advance 29, .advance 30,
    .advance 31, .advance 32, .advance 33, .advance 34, .advance 35, .advance 36,
    .returnToLink, .advance 38, .returnToLink]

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

def route4 (r : RecordFields) : Bool := (r.presence &&& 3#64) == 3#64
def route6 (r : RecordFields) : Bool := r.presence.getLsbD 2

def portTail (port : Address) : List Slot :=
  [27] ++ if port = 0#64 then [37,38] else [28,29,30,31,32,33,34,35,36]

def tail6 (r : RecordFields) : List Slot :=
  [18,19] ++ if route6 r then
    [20,21] ++ if r.presence.getLsbD 3 then [26] ++ portTail r.port6
    else [22,23] ++ if r.presence.getLsbD 1 then [24,25] ++ portTail r.port4 else [37,38]
  else [37,38]

def route (r : RecordFields) : List Slot :=
  [0,1,2,3,4,5,6,7,8] ++ if route4 r then [9,10] ++
    if r.port4 = 0#64 then tail6 r else [11,12,13,14,15,16,17]
  else tail6 r

def readAt (p : Address) (i : Slot) : Option (Address × Nat) :=
  match i.val with
  | 5 => some (p + 120#64, 8)
  | 9 | 24 => some (p + 88#64, 8)
  | 14 => some (p + 80#64, 4)
  | 26 => some (p + 112#64, 8)
  | 31 => some (p + 96#64, 8)
  | 33 => some (p + 104#64, 8)
  | _ => none

def storeAt (p : Address) (r : RecordFields) (i : Slot) : Option Store :=
  match i.val with
  | 1 => some ⟨p, 8, 0⟩
  | 2 => some ⟨p + 8#64, 8, 0⟩
  | 3 => some ⟨p + 16#64, 8, 0⟩
  | 4 => some ⟨p + 24#64, 8, 0⟩
  | 11 => some ⟨p, 8, r.port4⟩
  | 13 => some ⟨p + 8#64, 8, 4⟩
  | 15 => some ⟨p + 16#64, 4, r.ip4⟩
  | 28 => some ⟨p, 8, selectedPort6 r⟩
  | 30 => some ⟨p + 8#64, 8, 6⟩
  | 32 => some ⟨p + 16#64, 8, r.ip6Low⟩
  | 34 => some ⟨p + 24#64, 8, r.ip6High⟩
  | _ => none

def footprints (p dst : Address) (r : RecordFields) (indices : List Slot) : List Footprint :=
  indices.map fun i => ⟨i, readAt p i, storeAt dst r i⟩

def writeEvents (place : Placement) (s : Discv5.LoadBE.RISCV64.Machine)
    (events : List Footprint) : Discv5.LoadBE.RISCV64.Machine :=
  events.foldl (fun current e => (e.write.map (Store.commit place current)).getD current) s

def ReadGranted (p : Address) : Option (Address × Nat) → Prop
  | none => True
  | some (a, n) => (n = 4 ∨ n = 8) ∧ a.toNat % n = 0 ∧ Span (input p) a n

def WriteGranted (p : Address) : Option Store → Prop
  | none => True
  | some w => (w.width = 4 ∨ w.width = 8) ∧ w.virtual.toNat % w.width = 0 ∧
    Span (output p) w.virtual w.width

end Discv5.ENREndpoint.RISCV64
