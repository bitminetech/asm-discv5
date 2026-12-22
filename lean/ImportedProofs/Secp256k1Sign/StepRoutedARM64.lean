import ImportedProofs.Secp256k1Sign.StepQueryARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def decisions (k : Word) := routeTests k choices ++ argCode (route k)

structure Routed (base : Word) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (handlerPC (route (kindWord s)))
  arg : t.readReg64 .x0 = s.readReg64 (.gpr 22)
  event : t.readReg64 .x1 = (route (kindWord s)).argument (position s)
  cursor : position t = position s + sizeWord s
  stop : limit t = limit s
  context : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

theorem Issued.select {s t : State} {base : Word} (h : Issued base s t) (l : LinkLayout) :
    Fragment l base t (decisions (kindWord s)) ∧
      Routed base s (runDecoded (decisions (kindWord s)) t) := by
  let u := runDecoded (routeTests (kindWord s) choices) t
  have f := route_fragment l t base choices_order h.pc
  have result := route_effect t base choices_order h.pc
  rw [h.kind] at f result
  rw [destination_route] at result
  obtain ⟨ip,regs,sp,ok,mem⟩ := result
  have reg (j : BitVec 5) : u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    simp [State.readReg64,show u.regs = t.regs from regs]
  have a := arg_fragment l _ ip
  obtain ⟨pc,event,arg,stack,live,memory,kept⟩ := arg_effect u base _ ip
  refine ⟨f.append a,?_⟩
  rw [decisions,run_append]
  refine ⟨pc,arg.trans ((reg 0).trans h.arg),?_,
    (kept 24 (by decide)).trans ((reg 24).trans h.cursor),
    (kept 25 (by decide)).trans ((reg 25).trans h.stop),
    (kept 22 (by decide)).trans ((reg 22).trans (h.args 22 (by decide) (by decide))),
    stack.trans (sp.trans h.stack),memory.trans (mem.trans h.memory),live.trans (ok.trans h.live)⟩
  have first : u.readReg64 .x1 = position s := (reg 1).trans h.event
  rw [(reg 27),h.saved,first] at event
  exact event

end Discv5.Step.ARM64
