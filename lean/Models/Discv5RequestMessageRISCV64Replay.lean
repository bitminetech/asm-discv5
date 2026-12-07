import Models.Discv5RequestMessageRISCV64Boundary

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site)

def storeAccess (e : StoreBE.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, none, e.write.map (fun address => (address, 1))⟩

def uintAccess (e : RLPUInt.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, none, e.write.map (fun write => (write.1, 1))⟩

/-- Each event is one retired instruction in the wrapper or a linked callee.
The observation records successful fetch granules and data ranges. -/
inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | caller {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u
  | finish {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ MsgFinish.RISCV64.sites)
      (pc : s.regs.get? .PC = some (finishTarget base + BitVec.ofNat 64 site.offset))
      (inside : finishTarget base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (MsgFinish.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (MsgFinish.RISCV64.observed s (finishTarget base + BitVec.ofNat 64 site.offset) site :: tail) u
  | header {s t u : Machine} {tail : List Access} (site : RLPHeader.RISCV64.Site)
      (member : site ∈ RLPHeader.RISCV64.sites)
      (pc : s.regs.get? .PC = some (MsgFinish.RISCV64.headerTarget (finishTarget base) + BitVec.ofNat 64 site.offset))
      (inside : MsgFinish.RISCV64.headerTarget (finishTarget base) + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (RLPHeader.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (MsgFinish.RISCV64.headerAccess (RLPHeader.RISCV64.observe
        (MsgFinish.RISCV64.headerTarget (finishTarget base) + BitVec.ofNat 64 site.offset) site (RLPHeader.RISCV64.pointer s)
        (RLPHeader.RISCV64.storeValue s site)) :: tail) u
  | copy {s t u : Machine} {tail : List Access} (site : Discv5.LoadBE.RISCV64.Site)
      (member : site ∈ Copy.RISCV64.sites)
      (pc : s.regs.get? .PC = some (MsgFinish.RISCV64.copyTarget (finishTarget base) + BitVec.ofNat 64 site.offset))
      (inside : MsgFinish.RISCV64.copyTarget (finishTarget base) + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (Copy.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (MsgFinish.RISCV64.copyAccess (Copy.RISCV64.observe
        (MsgFinish.RISCV64.copyTarget (finishTarget base) + BitVec.ofNat 64 site.offset) site (Copy.RISCV64.pointer s)
        (Copy.RISCV64.sourcePointer s)) :: tail) u
  | store {s t u : Machine} {tail : List Access} (site : LoadBE.RISCV64.Site)
      (member : site ∈ StoreBE.RISCV64.sites)
      (pc : s.regs.get? .PC = some (storeTarget base + BitVec.ofNat 64 site.offset))
      (inside : storeTarget base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (StoreBE.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (storeAccess (StoreBE.RISCV64.observe
        (storeTarget base + BitVec.ofNat 64 site.offset) site (StoreBE.RISCV64.pointer s)) :: tail) u
  | uint {s t u : Machine} {tail : List Access} (site : RLPUInt.RISCV64.Site)
      (member : site ∈ RLPUInt.RISCV64.sites)
      (pc : s.regs.get? .PC = some (uintTarget base + BitVec.ofNat 64 site.offset))
      (inside : uintTarget base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (RLPUInt.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (uintAccess (RLPUInt.RISCV64.observe
        (uintTarget base + BitVec.ofNat 64 site.offset) site (RLPUInt.RISCV64.pointer s)
        (RLPUInt.RISCV64.storeValue s site)) :: tail) u

end Discv5.RequestMessage.RISCV64
