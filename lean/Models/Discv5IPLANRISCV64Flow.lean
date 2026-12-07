import Models.Discv5IPLANRISCV64Scalar

noncomputable section

namespace Discv5.IPLAN.RISCV64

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
  #[.advance 1, .advance 2, .advance 3, .branch 28 4, .advance 5, .advance 6,
    .branch 17 7, .advance 8, .advance 9, .branch 51 10, .advance 11, .advance 12,
    .advance 13, .advance 14, .branch 49 15, .advance 16, .advance 28, .advance 18,
    .advance 19, .advance 20, .branch 51 21, .advance 22, .branch 49 23, .advance 24,
    .advance 25, .advance 26, .branch 51 27, .advance 49, .advance 29, .advance 30,
    .advance 31, .branch 51 32, .advance 33, .branch 51 34, .advance 35, .branch 40 36,
    .advance 37, .advance 38, .branch 51 39, .advance 49, .advance 41, .branch 45 42,
    .advance 43, .branch 51 44, .advance 49, .advance 46, .branch 49 47, .advance 48,
    .branch 51 49, .advance 50, .returnToLink, .advance 52, .returnToLink]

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

structure Result where
  registers : Registers
  events : List Footprint

def eval (mapping : LinuxMapping) : Nat → Slot → Registers → Option Result
  | 0, _, _ => none
  | fuel + 1, i, rf =>
    let updated := (localAt i).update rf mapping
    let seen : Footprint := ⟨i, (localAt i).read rf⟩
    match successor i rf with
    | none => some ⟨updated, [seen]⟩
    | some next => (eval mapping fuel next updated).map fun result =>
      ⟨result.registers, seen :: result.events⟩

def observationAt (base : Address) (event : Footprint) : Observation :=
  let loc := sitePC base event.slot
  ⟨loc, granulesAt loc (siteAt event.slot).encoding, event.read⟩

def resultSlots (ok : Bool) : List Slot := if ok then [51, 52] else [49, 50]

def slots169 (a b : BitVec 8) : List Slot :=
  if a = 169#8 then [45,46,47,48] ++ resultSlots (b == 254#8) else [45,46,49,50]

def slots192 (a b : BitVec 8) : List Slot :=
  if a = 192#8 then [40,41,42,43] ++ (if b = 168#8 then [51,52] else [44,49,50])
  else [40,41] ++ slots169 a b

def slots172 (a b : BitVec 8) : List Slot :=
  if a = 172#8 then [34,35,36,37,38] ++ (if b &&& 0xf0#8 = 0x10#8 then [51,52] else [39,49,50])
  else [34,35] ++ slots192 a b

def slots10 (a b : BitVec 8) : List Slot :=
  if a = 10#8 then [32,33,51,52] else [32,33] ++ slots172 a b

def slots127 (a b : BitVec 8) : List Slot :=
  if a = 127#8 then [30,31,51,52] else [30,31] ++ slots10 a b

def quiet (indices : List Slot) : List Footprint :=
  indices.map fun i => ⟨i, none⟩

def summary (out : Result) : Address × List Footprint := (out.registers .a0, out.events)

def v4Events (p : Address) (a b : BitVec 8) : List Footprint :=
  [⟨28, some (p, 1)⟩, ⟨29, some (p + 1#64, 1)⟩] ++ quiet (slots127 a b)

def v6NonzeroEvents (p : Address) (a b : BitVec 8) : List Footprint :=
  [⟨17, some (p, 1)⟩] ++ quiet [18, 19, 20] ++
    if a &&& 0xfe#8 = 0xfc#8 then quiet [51,52]
    else quiet [21,22] ++
      if a = 254#8 then
        [⟨23, some (p + 1#64, 1)⟩] ++ quiet ([24,25,26] ++
          if b &&& 0xc0#8 = 0x80#8 then [51,52] else [27,49,50])
      else quiet [49,50]

def v6ZeroEvents (p : Address) (a : AddressBytes) : List Footprint :=
  quiet [7,8,9] ++
    if a.last = 0x0100000000000000#64 then quiet [51,52]
    else quiet [10,11,12,13,14] ++
      if a.last.extractLsb' 0 32 = 0xffff0000#32 then
        quiet [15,16] ++ v4Events (p + 12#64) a.mappedFirst a.mappedSecond
      else quiet [49,50]

def v6Events (p : Address) (a : AddressBytes) : List Footprint :=
  [⟨4, some (p, 8)⟩, ⟨5, some (p + 8#64, 8)⟩, ⟨6, none⟩] ++
    if a.first = 0#64 then v6ZeroEvents p a else v6NonzeroEvents p a.firstByte a.secondByte

def expectedEvents (p f : Address) (a : AddressBytes) : List Footprint :=
  [⟨0, some (p + 8#64, 8)⟩, ⟨1, none⟩, ⟨2, none⟩, ⟨3, none⟩] ++
    if f = 4#64 then v4Events (p + 16#64) a.firstByte a.secondByte else v6Events (p + 16#64) a

end Discv5.IPLAN.RISCV64
