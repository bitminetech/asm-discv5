import Models.Discv5ENREndpointARM64

namespace Discv5.ENREndpoint.ARM64

open Arm64

def source (s : State) : Addr := s.readReg64 .x0
def destination (s : State) : Addr := s.readReg64 (.gpr 1)
def link (s : State) : Addr := s.readReg64 .lr

def route4 (r : RecordFields) : Bool := (r.presence &&& 3#64) == 3#64
def route6 (r : RecordFields) : Bool := (r.presence &&& 12#64) == 12#64

def tail6 (r : RecordFields) : List Site :=
  [15,16,17] ++
    if route6 r then [18,19] ++
      if r.port6 = 0#64 then [27,28]
      else [20,21,22,23,24,25,26]
    else [27,28]

def route (r : RecordFields) : List Site :=
  [0,1,2,3,4,5] ++
    if route4 r then [6,7] ++
      if r.port4 = 0#64 then tail6 r
      else [8,9,10,11,12,13,14]
    else tail6 r

def observationAt (initial : State) (i : Site) : Observation :=
  let read := match i.val with
    | 2 => some (source initial + 120#64, 8)
    | 6 => some (source initial + 88#64, 8)
    | 11 => some (source initial + 80#64, 4)
    | 18 => some (source initial + 112#64, 8)
    | 23 => some (source initial + 96#64, 16)
    | _ => none
  let write := match i.val with
    | 0 => some (destination initial, 16)
    | 1 | 24 => some (destination initial + 16#64, 16)
    | 8 | 20 => some (destination initial, 8)
    | 10 | 22 => some (destination initial + 8#64, 8)
    | 12 => some (destination initial + 16#64, 4)
    | _ => none
  ⟨sitePC initial.pc i, instructionAt i, read, write⟩

end Discv5.ENREndpoint.ARM64
