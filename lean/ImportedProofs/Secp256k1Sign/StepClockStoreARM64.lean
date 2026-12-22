import ImportedProofs.Secp256k1Sign.StepClockData
import ImportedProofs.Secp256k1Sign.StepClockARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Discv5.IDVerify.ARM64 (address_effect)

private theorem put_word (s : State) (d : Reg) (r : BitVec 5) (off : BitVec 64)
    (write : s.mem.canWrite (s.readReg64 (.gpr r) + off) 8 = true) :
    runDecoded [.str .X64 d (.Offset (.gpr r) off)] s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr r) + off) (s.readReg64 d))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]


attribute [local irreducible] Memory.write64 Memory.read64 runDecoded

structure ClockWrites (s : State) : Prop where
  state : s.mem.canWrite (s.readReg64 .x19 + 152) 8 = true
  clock : (s.mem.write64 (s.readReg64 .x19 + 152) (s.readReg64 .x9)).canWrite
    (s.readReg64 (.gpr 22) + 24) 8 = true
  node : ((s.mem.write64 (s.readReg64 .x19 + 152) (s.readReg64 .x9)).write64
    (s.readReg64 (.gpr 22)+24) (s.readReg64 .x9)).canWrite (s.readReg64 (.gpr 22)+8) 8 = true
  queue : (((s.mem.write64 (s.readReg64 .x19 + 152) (s.readReg64 .x9)).write64
    (s.readReg64 (.gpr 22)+24) (s.readReg64 .x9)).write64
    (s.readReg64 (.gpr 22)+8) (s.readReg64 .x19)).canWrite (s.readReg64 (.gpr 22)+16) 8 = true

structure BeforeReseed (base : Word) (s t : State) (time : Word) : Prop where
  pc : t.pc = base+536
  state : t.readReg64 .x0 = s.readReg64 .x19
  entropy : t.readReg64 .x1 = s.readReg64 .x20 + 8
  memory : t.mem = clockMemory s.mem (s.readReg64 .x19)
    (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) time
  live : t.status = s.status
  stack : t.sp = s.sp
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem store_effect (s : State) (base : Word) (pc : s.pc = base+512) (ok : ClockWrites s) :
    BeforeReseed base s (runDecoded clockStores s) (s.readReg64 .x9) := by
  let a := (s.setMem (s.mem.write64 (s.readReg64 .x19+152) (s.readReg64 .x9))).advancePC
  let b := (a.setMem (a.mem.write64 (a.readReg64 (.gpr 22)+24) (a.readReg64 .x9))).advancePC
  let c := (b.setMem (b.mem.write64 (b.readReg64 (.gpr 22)+8) (b.readReg64 .x19))).advancePC
  have one : runDecoded [.str .X64 .x9 (.Offset .x19 152)] s = a :=
    put_word s .x9 19 152 ok.state
  have two : runDecoded [.str .X64 .x9 (.Offset (.gpr 22) 24)] a = b :=
    put_word a .x9 22 24 ok.clock
  have three : runDecoded [.str .X64 .x19 (.Offset (.gpr 22) 8)] b = c :=
    put_word b .x19 22 8 ok.node
  have four := put_word c (.gpr 23) 22 16 ok.queue
  have move (u : State) :
      runDecoded [Crypto.X25519.Mul.ARM64.mov .x0 .x19] u =
        (u.writeReg64 .x0 (u.readReg64 .x19)).advancePC := move_effect u 0 19
  rw [clockStores,run_cons,one,run_cons,two,run_cons,three,run_cons,four,
    run_cons,move,address_effect]
  refine ⟨?_,rfl,rfl,?_,rfl,rfl,fun r hr => ?_⟩
  · simp [c,b,a,State.advancePC,State.writeReg64,State.setMem,pc,BitVec.add_assoc]
  · simp [c,b,a,State.advancePC,State.setMem,State.writeReg64,State.readReg64,clockMemory]
  · have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    simp [c,b,a,State.advancePC,State.writeReg64,State.setMem,State.readReg64,RegFile.write,RegFile.read,h0,h1]

theorem clock_effect (s : State) (base : Word) (pc : s.pc = base+496)
    (tick : s.mem.canRead (s.readReg64 .x20) 8 = true)
    (state : s.mem.canRead (s.readReg64 .x19+152) 8 = true)
    (write : ClockWrites (runDecoded clockTest s)) :
    BeforeReseed base s (runDecoded (clockTest ++ clockStores) s) (now s) := by
  obtain ⟨ip,val,k⟩ := time_effect s base pc tick state
  have w := store_effect _ base ip write
  rw [run_append]
  refine ⟨w.pc,w.state.trans (k.args 19 (by decide)),?_,?_,w.live.trans k.live,
    w.stack.trans k.stack,fun r hr => (w.args r hr).trans (k.args r hr)⟩
  · exact w.entropy.trans (congrArg (· + 8) (k.args 20 (by decide)))
  · rw [w.memory,k.memory,val,k.args 22 (by decide),k.args 23 (by decide)]
    exact congrArg (fun n => clockMemory s.mem n (s.readReg64 (.gpr 22))
      (s.readReg64 (.gpr 23)) (now s)) (k.args 19 (by decide))

end Discv5.Step.ARM64
