import Models.Discv5ShellSendX86_64MacOSEntry
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.ShellSend.X86_64.MacOS

open X86
open Discv5.Bucket.X86_64 (spillAddress)

def ordinaryAt (s : Cpu) (off width : Nat) (rd wr : Option (Val × Nat) := none) : Observation :=
  .ordinary ⟨s.rip + BitVec.ofNat 64 off, width, rd, wr⟩

def pushTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n+1 => pushTrace s n ++
      [ordinaryAt s eagerOffsets[n]! (if n < 2 then 1 else 2) none (some (spillAddress s (n+1), 8))]

def eventTrace (s : Cpu) (n : Nat) : Observation :=
  ordinaryAt s eagerOffsets[10+n]! (if n = 0 then 8 else 9) none (some (s.regs.rdx + BitVec.ofNat 64 (8*n), 8))

def headTrace (s : Cpu) : List Observation :=
  pushTrace s 6 ++ [ordinaryAt s 10 7, ordinaryAt s 17 3, ordinaryAt s 20 3, ordinaryAt s 23 3,
    eventTrace s 0, eventTrace s 1, eventTrace s 2]

def dispatchTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 52 6, ordinaryAt s 58 5 (some (s.regs.rsi + 8, 8)), ordinaryAt s 63 2]

def childSetupTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 65 4, ordinaryAt s 69 4 (some (s.regs.rdi + 8, 8)), ordinaryAt s 73 3,
    ordinaryAt s 76 5 none (some (s.regs.rsp - 192, 8))]

def routeTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 81 6, ordinaryAt s 87 3, ordinaryAt s 90 2]

def argumentObservation (s : Cpu) : Nat → Observation
  | 0 => ordinaryAt s 92 3
  | 1 => ordinaryAt s 95 3 (some (s.regs.rdi, 8))
  | 2 => ordinaryAt s 98 4
  | 3 => ordinaryAt s 102 4 (some (s.regs.rsi + 48, 8))
  | 4 => ordinaryAt s 106 2
  | _ => ordinaryAt s 108 3

def argumentPrefixTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => argumentPrefixTrace s n ++ [argumentObservation s n]

def argumentTrace (s : Cpu) : List Observation := argumentPrefixTrace s 6

def importObservation (s : Cpu) (name : Import) : Observation :=
  .ordinary ⟨s.rip + callOffset name, 6, some (slotPC s.rip name, 8), some (s.regs.rsp - 192, 8)⟩

def replyTestTrace (s : Cpu) : List Observation := [ordinaryAt s 117 3, ordinaryAt s 120 2]

def storeTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 131 5 none (some (s.regs.rdx + 16, 8))]

def popTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n+1 => popTrace s n ++ [ordinaryAt s eagerOffsets[37+n]! (if n < 4 then 2 else 1)
        (some (spillAddress s (6-n), 8))]

def returnTailTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 136 2, ordinaryAt s 138 7] ++ popTrace s 6 ++
    [ordinaryAt s 155 1 (some (s.regs.rsp, 8))]

end Discv5.ShellSend.X86_64.MacOS
