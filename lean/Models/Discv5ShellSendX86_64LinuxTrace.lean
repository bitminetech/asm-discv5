import Models.Discv5ShellSendX86_64Linux
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.ShellSend.X86_64.Linux

open X86
open Discv5.Bucket.X86_64 (spillAddress)

def ordinaryAt (s : Cpu) (off width : Nat) (read write : Option (Val × Nat) := none) : Observation :=
  .ordinary ⟨s.rip + BitVec.ofNat 64 off, width, read, write⟩

def plain (s : Cpu) (sites : List (Nat × Nat)) : List Observation :=
  sites.map fun (off, width) => ordinaryAt s off width

def moveTrace (s : Cpu) (n : Nat) : List Observation :=
  [ordinaryAt s (17 + 3*n) 3]

def eventTrace (s : Cpu) (n : Nat) : List Observation :=
  [ordinaryAt s linuxOffsets[10+n]! (if n = 0 then 8 else 9)
    none (some (s.regs.rdx + BitVec.ofNat 64 (8*n), 8))]

def dispatchTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 52 6, ordinaryAt s 58 5 (some (s.regs.rsi + 8, 8)), ordinaryAt s 63 2]

def callTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 65 4, ordinaryAt s 69 4 (some (s.regs.rdi + 8, 8)), ordinaryAt s 73 3,
   ordinaryAt s 76 5 none (some (s.regs.rsp - 192, 8))]

def destinationTrace (s : Cpu) : List Observation :=
  plain s [(81, 6), (87, 3), (90, 2)]

def syscallSetupTrace (s : Cpu) (n : Nat) : List Observation :=
  match n with
  | 0 => [ordinaryAt s 92 3]
  | 1 => [ordinaryAt s 95 3 (some (s.regs.rdi, 8))]
  | 2 => [ordinaryAt s 98 4]
  | 3 => [ordinaryAt s 102 4 (some (s.regs.rsi + 48, 8))]
  | 4 => [ordinaryAt s 106 3]
  | 5 => [ordinaryAt s 109 3]
  | _ => [ordinaryAt s 112 5]

def syscallTrace (s : Cpu) (socket : Socket) (payloadLength addressLength : Nat) : Observation :=
  .send (s.rip + 117)
    ⟨44, socket.descriptor.toBitVec, s.regs.rsi + 56, BitVec.ofNat 64 payloadLength,
      0, sockaddrAddress s, BitVec.ofNat 64 addressLength⟩

def replyCheckTrace (s : Cpu) : List Observation := plain s [(119, 6), (125, 2)]
def replySuccessTrace (s : Cpu) : List Observation := [ordinaryAt s 127 2]
def replyErrorTrace (s : Cpu) : List Observation := plain s [(129, 3), (132, 3)]

def storeErrorTrace (s : Cpu) : List Observation :=
  [ordinaryAt s 135 5 none (some (s.regs.rdx + 16, 8))]

def afterStatusTrace (s : Cpu) : List Observation := plain s [(140, 2), (142, 7)]

def popTraceExpected (s : Cpu) (n : Nat) : List Observation :=
  (List.range n).map fun k =>
    ordinaryAt s linuxOffsets[39+k]! (if k < 4 then 2 else 1)
      (some (spillAddress s (6-k), 8))

def returnTrace (s : Cpu) : List Observation := [ordinaryAt s 159 1 (some (s.regs.rsp, 8))]

def tailTrace (s : Cpu) : List Observation :=
  afterStatusTrace s ++ popTraceExpected s 6 ++ returnTrace s

def nativeReplyTrace (s : Cpu) : Completion → List Observation
  | .accepted _ => replyCheckTrace s ++ replySuccessTrace s ++ tailTrace s
  | .rejected _ => replyCheckTrace s ++ replyErrorTrace s ++ storeErrorTrace s ++ tailTrace s

end Discv5.ShellSend.X86_64.Linux
