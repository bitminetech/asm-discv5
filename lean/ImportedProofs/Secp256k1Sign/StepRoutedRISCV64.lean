import ImportedProofs.Secp256k1Sign.StepQueryRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def decisions (k : Word) := routeTests k choices ++ argCode (route k)

structure Routed (base : Word) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (handlerPC (route (kindWord s)))
  arg : t.reg 10 = s.reg 20
  event : t.reg 11 = (route (kindWord s)).argument (s.reg 22)
  cursor : t.reg 22 = s.reg 22 + sizeWord s
  stop : t.reg 23 = s.reg 23
  context : t.reg 20 = s.reg 20
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem

theorem Issued.select {s t : CPU} {base : Word} (h : Issued base s t) (l : LinkLayout) :
    Fragment l base t (decisions (kindWord s)) ∧
      Routed base s (execute (decisions (kindWord s)) t) := by
  let u := execute (routeTests (kindWord s) choices) t
  have f := route_fragment l t base choices_order h.pc
  have result := route_effect t base choices_order h.pc
  rw [h.kind] at f result
  rw [destination_route] at result
  obtain ⟨ip,_,ctx,item,frame⟩ := result
  have a := arg_fragment l _ ip
  obtain ⟨pc,event,arg,after⟩ := arg_effect u base _ ip
  have kept := frame.trans after
  refine ⟨f.append a,?_⟩
  rw [decisions,run_append]
  refine ⟨pc,arg.trans (ctx.trans h.arg),?_,
    (kept.args 22 (by decide)).trans h.cursor,(kept.args 23 (by decide)).trans h.stop,
    (kept.args 20 (by decide)).trans (h.args 20 (by decide) (by decide)),
    kept.stack.trans h.stack,kept.memory.trans h.memory⟩
  have first : u.reg 11 = s.reg 22 := item.trans h.event
  have saved : u.reg 25 = s.reg 22 := (frame.args 25 (by decide)).trans h.saved
  rw [saved,first] at event
  exact event

end Discv5.Step.RISCV64
