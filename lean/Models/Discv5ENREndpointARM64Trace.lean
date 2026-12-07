import Models.Discv5ENREndpointARM64

namespace Discv5.ENREndpoint.ARM64

open Arm64

def source (s : State) : Addr := s.readReg64 .x0
def destination (s : State) : Addr := s.readReg64 (.gpr 1)
def link (s : State) : Addr := s.readReg64 .lr

def route4 (r : RecordFields) : Bool := (r.presence &&& 3#64) == 3#64
def route6 (r : RecordFields) : Bool := r.presence.getLsbD 2

def reject6 : List Site := [29,30]

def portTail (port : Addr) : List Site :=
  [21] ++ if port = 0#64 then reject6 else [22,23,24,25,26,27,28]

def tail6 (r : RecordFields) : List Site :=
  [15] ++ if route6 r then
    [16] ++ if r.presence.getLsbD 3 then [20] ++ portTail r.port6
    else [17] ++ if r.presence.getLsbD 1 then [18,19] ++ portTail r.port4 else reject6
  else reject6

def route (r : RecordFields) : List Site :=
  [0,1,2,3,4,5] ++
    if route4 r then [6,7] ++
      if r.port4 = 0#64 then tail6 r
      else [8,9,10,11,12,13,14]
    else tail6 r

def observationAt (initial : State) (i : Site) : Observation :=
  let read := match i.val with
    | 2 => some (source initial + 120#64, 8)
    | 6 | 18 => some (source initial + 88#64, 8)
    | 11 => some (source initial + 80#64, 4)
    | 20 => some (source initial + 112#64, 8)
    | 25 => some (source initial + 96#64, 16)
    | _ => none
  let write := match i.val with
    | 0 => some (destination initial, 16)
    | 1 | 26 => some (destination initial + 16#64, 16)
    | 8 | 22 => some (destination initial, 8)
    | 10 | 24 => some (destination initial + 8#64, 8)
    | 12 => some (destination initial + 16#64, 4)
    | _ => none
  ⟨sitePC initial.pc i, instructionAt i, read, write⟩

end Discv5.ENREndpoint.ARM64
