import Models.Discv5ENREndpointX86_64

namespace Discv5.ENREndpoint.X86_64
open X86

def source (s : Cpu) : Val := s.regs.rdi
def destination (s : Cpu) : Val := s.regs.rsi

def route4 (r : RecordFields) : Bool := (r.presence &&& 3#64) == 3#64
def route6 (r : RecordFields) : Bool := (r.presence &&& 12#64) == 12#64

def tail6 (r : RecordFields) : List Site :=
  [19,20,21,22] ++
    if route6 r then [23,24,25] ++
      if r.port6 = 0#64 then [34,35]
      else [26,27,28,29,30,31,32,33]
    else [34,35]

def route (r : RecordFields) : List Site :=
  [0,1,2,3,4,5,6,7,8,9] ++
    if route4 r then [10,11,12] ++
      if r.port4 = 0#64 then tail6 r
      else [13,14,15,16,17,18]
    else tail6 r

def observationAt (s : Cpu) (i : Site) : Observation :=
  let read := match i.val with
    | 5 => some (source s + 120#64, 8)
    | 10 => some (source s + 88#64, 8)
    | 15 => some (source s + 80#64, 4)
    | 23 => some (source s + 112#64, 8)
    | 28 => some (source s + 96#64, 8)
    | 30 => some (source s + 104#64, 8)
    | 18 | 33 | 35 => some (s.regs.rsp, 8)
    | _ => none
  let write := match i.val with
    | 1 | 13 | 26 => some (destination s, 8)
    | 2 | 14 | 27 => some (destination s + 8#64, 8)
    | 3 | 29 => some (destination s + 16#64, 8)
    | 4 | 31 => some (destination s + 24#64, 8)
    | 16 => some (destination s + 16#64, 4)
    | _ => none
  ⟨sitePC s.rip i, (instructionAt i).len, read, write⟩

end Discv5.ENREndpoint.X86_64
