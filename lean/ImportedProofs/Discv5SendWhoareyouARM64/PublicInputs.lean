import ImportedProofs.Discv5SendWhoareyouARM64.Pipeline

namespace Discv5.SendWhoareyou.ARM64

open Arm64

structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  returnPC : s.readReg64 .lr = t.readReg64 .lr
  scratch : s.readReg64 .x0 = t.readReg64 .x0
  slot : s.readReg64 .x1 = t.readReg64 .x1
  buffer : Discv5.Action.ARM64.buffer s = Discv5.Action.ARM64.buffer t
  capacity : Discv5.Action.ARM64.capacity s = Discv5.Action.ARM64.capacity t
  used : Discv5.Action.ARM64.used s = Discv5.Action.ARM64.used t

end Discv5.SendWhoareyou.ARM64
